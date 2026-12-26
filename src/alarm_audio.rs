//! 闹钟铃声合成、本地音频流式播放与短命子进程文件选择器。
//!
//! 为严守主进程 3-5 MB 内存红线且不向主进程加载 Explorer/XAML 或 Media Foundation DLL：
//! - 内置 7 款多和声合成铃声与本地 WAV：在主进程以 <= 64 KB 固定分块直出 `waveOut`；
//! - 本地压缩音频（MP3/M4A/AAC/FLAC/WMA/OGG）：通过自身短命子进程 `--alarm-play` 动态调用
//!   Windows 原生 Media Foundation 流式解码，并监视父进程存活，停止或退出时立即释放全部内存；
//! - 本地音频文件选择对话框：通过自身短命子进程 `--pick-audio-file` 调用原生 `IFileOpenDialog`，
//!   选完即退，主进程零常驻 Shell/XAML DLL 增长。

use std::f32::consts::PI;
use std::ffi::c_void;
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom, Write};
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

use windows::core::{GUID, HRESULT, PCWSTR, PWSTR};
use windows::Win32::Foundation::{CloseHandle, HANDLE, HWND, S_OK, WAIT_OBJECT_0};
use windows::Win32::Media::Audio::{
    waveOutClose, waveOutOpen, waveOutPrepareHeader, waveOutReset, waveOutUnprepareHeader,
    waveOutWrite, CALLBACK_EVENT, HWAVEOUT, WAVEFORMATEX, WAVEHDR, WAVE_MAPPER, WHDR_DONE,
};
use windows::Win32::System::Com::{
    CoCreateInstance, CoInitializeEx, CoTaskMemFree, CoUninitialize, CLSCTX_INPROC_SERVER,
    COINIT_APARTMENTTHREADED, COINIT_MULTITHREADED,
};
use windows::Win32::System::LibraryLoader::{GetProcAddress, LoadLibraryW};
use windows::Win32::System::Threading::{
    CreateEventW, OpenProcess, WaitForSingleObject, CREATE_NO_WINDOW, PROCESS_SYNCHRONIZE,
};
use windows::Win32::UI::Shell::Common::COMDLG_FILTERSPEC;
use windows::Win32::UI::Shell::{
    FileOpenDialog, IFileOpenDialog, FOS_FILEMUSTEXIST, FOS_FORCEFILESYSTEM, FOS_NOCHANGEDIR,
    FOS_PATHMUSTEXIST, SIGDN_FILESYSPATH,
};

use crate::clock::AlarmRingtone;
use crate::logger;

pub const ALARM_VOLUME_MIN: u32 = 10;
pub const ALARM_VOLUME_MAX: u32 = 100;
pub const ALARM_VOLUME_DEFAULT: u32 = 85;
const RINGING_MAX_SECS: u64 = 60;
const PREVIEW_MAX_SECS: u64 = 10;
const SYNTH_SAMPLE_RATE: u32 = 44_100;
const STREAM_CHUNK_FRAMES: usize = 4096;

const CLI_PICK_AUDIO_FLAG: &str = "--pick-audio-file";
const CLI_ALARM_PLAY_FLAG: &str = "--alarm-play";

pub const SUPPORTED_AUDIO_EXTS: &[&str] = &["wav", "mp3", "m4a", "aac", "flac", "wma", "ogg"];

struct ActiveChild {
    gen: u64,
    child: Child,
}

impl Drop for ActiveChild {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

static ACTIVE_GEN: AtomicU64 = AtomicU64::new(1);
static ACTIVE_IS_PREVIEW: AtomicBool = AtomicBool::new(false);
static ACTIVE_CHILD: Mutex<Option<ActiveChild>> = Mutex::new(None);

/// 主进程入口处拦截短命子进程模式；命中并处理完毕返回 `true`。
pub fn try_run_cli_helper() -> bool {
    let mut args = std::env::args_os();
    let _exe = args.next();
    let Some(first) = args.next() else {
        return false;
    };
    if first == CLI_PICK_AUDIO_FLAG {
        let owner_raw = args
            .next()
            .and_then(|s| s.to_str().and_then(|v| v.parse::<isize>().ok()))
            .unwrap_or(0);
        let english = args.next().is_some_and(|s| s == "en");
        run_cli_pick_audio(owner_raw, english);
        return true;
    }
    if first == CLI_ALARM_PLAY_FLAG {
        let parent_pid = args
            .next()
            .and_then(|s| s.to_str().and_then(|v| v.parse::<u32>().ok()))
            .unwrap_or(0);
        let vol = args
            .next()
            .and_then(|s| s.to_str().and_then(|v| v.parse::<u32>().ok()))
            .unwrap_or(ALARM_VOLUME_DEFAULT)
            .clamp(0, 100);
        let max_secs = args
            .next()
            .and_then(|s| s.to_str().and_then(|v| v.parse::<u64>().ok()))
            .unwrap_or(PREVIEW_MAX_SECS)
            .clamp(1, 120);
        let looping = args.next().is_some_and(|s| s == "1");
        let Some(path) = args.next() else {
            std::process::exit(2);
        };
        let ok = play_via_media_foundation(Path::new(&path), parent_pid, vol, max_secs, looping);
        std::process::exit(if ok { 0 } else { 1 });
    }
    false
}

pub fn is_supported_audio_path(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| {
            SUPPORTED_AUDIO_EXTS
                .iter()
                .any(|allowed| ext.eq_ignore_ascii_case(allowed))
        })
}

pub fn display_custom_audio_name(path: &str) -> Option<String> {
    let trimmed = path.trim();
    if trimmed.is_empty() {
        return None;
    }
    let p = Path::new(trimmed);
    let name = p
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or(trimmed);
    Some(name.to_string())
}

/// 立即停止当前正在播放的闹钟铃声或试听音频（毫秒级中断）。
pub fn stop_alarm_sound() {
    ACTIVE_IS_PREVIEW.store(false, Ordering::Release);
    ACTIVE_GEN.fetch_add(1, Ordering::AcqRel);
    if let Ok(mut guard) = ACTIVE_CHILD.lock() {
        *guard = None;
    }
}

/// 仅停止试听音频，绝不打断正在响铃的正式闹钟或计时提醒。
pub fn stop_preview_sound() {
    if ACTIVE_IS_PREVIEW.swap(false, Ordering::AcqRel) {
        ACTIVE_GEN.fetch_add(1, Ordering::AcqRel);
        if let Ok(mut guard) = ACTIVE_CHILD.lock() {
            *guard = None;
        }
    }
}

/// 播放闹钟铃声（`looping = true` 用于正式响铃，最长 60 秒；`false` 用于设置页试听）。
pub fn play_alarm_sound(
    ringtone: AlarmRingtone,
    custom_path: &str,
    volume_percent: u32,
    looping: bool,
) {
    let vol = volume_percent.clamp(0, 100);
    if vol == 0 {
        stop_alarm_sound();
        return;
    }
    ACTIVE_IS_PREVIEW.store(!looping, Ordering::Release);
    let gen = ACTIVE_GEN.fetch_add(1, Ordering::AcqRel) + 1;
    if let Ok(mut guard) = ACTIVE_CHILD.lock() {
        *guard = None;
    }
    let max_secs = if looping {
        RINGING_MAX_SECS
    } else {
        PREVIEW_MAX_SECS
    };
    let custom = custom_path.trim().to_string();

    let _ = thread::Builder::new()
        .name("wacisland-alarm".into())
        .stack_size(192 * 1024)
        .spawn(move || {
            if ringtone == AlarmRingtone::Custom {
                let p = PathBuf::from(&custom);
                if !custom.is_empty() && p.is_file() {
                    if p.extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| e.eq_ignore_ascii_case("wav"))
                    {
                        if stream_wav_file(&p, vol, max_secs, looping, gen) {
                            return;
                        }
                        if ACTIVE_GEN.load(Ordering::Acquire) != gen {
                            return;
                        }
                        logger::warn(
                            "CLOCK",
                            &format!("WAV stream decode failed for '{}', falling back to Morning", custom),
                        );
                    } else {
                        if play_compressed_via_helper(&p, vol, max_secs, looping, gen) {
                            return;
                        }
                        if ACTIVE_GEN.load(Ordering::Acquire) != gen {
                            return;
                        }
                        logger::warn(
                            "CLOCK",
                            &format!("Custom audio helper failed for '{}', falling back to Morning", custom),
                        );
                    }
                } else {
                    logger::warn(
                        "CLOCK",
                        &format!("Custom alarm audio missing '{}', falling back to Morning", custom),
                    );
                }
                play_builtin_ringtone(AlarmRingtone::Morning, vol, max_secs, looping, gen);
                return;
            }
            play_builtin_ringtone(ringtone, vol, max_secs, looping, gen);
        });
}

/// 在短命子进程中打开原生 Windows 音频文件选择对话框，避免主进程加载 Shell/XAML DLL。
pub fn pick_local_audio_file_blocking(owner: HWND, english: bool) -> Result<Option<String>, String> {
    let exe = std::env::current_exe().map_err(|e| format!("无法定位程序路径: {e}"))?;
    let mut cmd = Command::new(exe);
    cmd.arg(CLI_PICK_AUDIO_FLAG)
        .arg((owner.0 as isize).to_string())
        .arg(if english { "en" } else { "zh" })
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .creation_flags(CREATE_NO_WINDOW.0);
    let output = cmd
        .output()
        .map_err(|e| format!("无法启动文件选择窗口: {e}"))?;
    if !output.status.success() {
        return Ok(None);
    }
    let path = String::from_utf8_lossy(&output.stdout).trim().to_string();
    if path.is_empty() {
        return Ok(None);
    }
    let pb = PathBuf::from(&path);
    if !pb.is_file() {
        return Err("所选音频文件不存在".to_string());
    }
    if !is_supported_audio_path(&pb) {
        return Err("不支持的音频格式（支持 WAV/MP3/M4A/AAC/FLAC/WMA/OGG）".to_string());
    }
    Ok(Some(path))
}

fn run_cli_pick_audio(owner_raw: isize, english: bool) {
    unsafe {
        let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
    }
    let picked = unsafe { show_file_open_dialog(HWND(owner_raw as *mut c_void), english) };
    unsafe {
        CoUninitialize();
    }
    if let Some(path) = picked {
        let mut out = std::io::stdout().lock();
        let _ = out.write_all(path.as_bytes());
        let _ = out.flush();
    }
}

unsafe fn show_file_open_dialog(owner: HWND, english: bool) -> Option<String> {
    let dialog: IFileOpenDialog =
        CoCreateInstance(&FileOpenDialog, None, CLSCTX_INPROC_SERVER).ok()?;
    let title: Vec<u16> = if english {
        "Select Custom Alarm Audio\0"
    } else {
        "选择自定义闹钟音频\0"
    }
    .encode_utf16()
    .collect();
    let _ = dialog.SetTitle(PCWSTR(title.as_ptr()));

    let name_audio: Vec<u16> = if english {
        "Audio Files (*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg)\0"
    } else {
        "音频文件 (*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg)\0"
    }
    .encode_utf16()
    .collect();
    let spec_audio: Vec<u16> = "*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg\0"
        .encode_utf16()
        .collect();
    let filters = [COMDLG_FILTERSPEC {
        pszName: PCWSTR(name_audio.as_ptr()),
        pszSpec: PCWSTR(spec_audio.as_ptr()),
    }];
    let _ = dialog.SetFileTypes(&filters);
    let _ = dialog.SetFileTypeIndex(1);
    if let Ok(mut opts) = dialog.GetOptions() {
        opts |= FOS_FORCEFILESYSTEM | FOS_FILEMUSTEXIST | FOS_PATHMUSTEXIST | FOS_NOCHANGEDIR;
        let _ = dialog.SetOptions(opts);
    }
    if dialog.Show(owner).is_err() {
        return None;
    }
    let item = dialog.GetResult().ok()?;
    let pwstr: PWSTR = item.GetDisplayName(SIGDN_FILESYSPATH).ok()?;
    let path = pwstr.to_string().ok();
    CoTaskMemFree(Some(pwstr.0 as *const c_void));
    path
}

fn play_compressed_via_helper(
    path: &Path,
    vol: u32,
    max_secs: u64,
    looping: bool,
    gen: u64,
) -> bool {
    let Ok(exe) = std::env::current_exe() else {
        return false;
    };
    let mut cmd = Command::new(exe);
    cmd.arg(CLI_ALARM_PLAY_FLAG)
        .arg(std::process::id().to_string())
        .arg(vol.to_string())
        .arg(max_secs.to_string())
        .arg(if looping { "1" } else { "0" })
        .arg(path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .creation_flags(CREATE_NO_WINDOW.0);
    let Ok(child) = cmd.spawn() else {
        return false;
    };
    {
        let Ok(mut guard) = ACTIVE_CHILD.lock() else {
            return false;
        };
        if ACTIVE_GEN.load(Ordering::Acquire) != gen {
            drop(ActiveChild { gen, child });
            return true;
        }
        *guard = Some(ActiveChild { gen, child });
    }

    // 轮询等待子进程结束或被停止；若迅速以非零码退出则判定解码失败并回退内置铃声
    let deadline = Instant::now() + Duration::from_secs(max_secs + 2);
    loop {
        if ACTIVE_GEN.load(Ordering::Acquire) != gen {
            return true;
        }
        let finished = {
            let Ok(mut guard) = ACTIVE_CHILD.lock() else {
                return false;
            };
            match guard.as_mut() {
                Some(ac) if ac.gen == gen => match ac.child.try_wait() {
                    Ok(Some(status)) => {
                        *guard = None;
                        Some(status.success())
                    }
                    Ok(None) => None,
                    Err(_) => {
                        *guard = None;
                        Some(false)
                    }
                },
                _ => return true,
            }
        };
        if let Some(ok) = finished {
            return ok;
        }
        if Instant::now() >= deadline {
            if let Ok(mut guard) = ACTIVE_CHILD.lock() {
                if guard.as_ref().is_some_and(|ac| ac.gen == gen) {
                    *guard = None;
                }
            }
            return true;
        }
        thread::sleep(Duration::from_millis(40));
    }
}

// =============================================================================
// 内置 7 款物理建模 / 多和声合成铃声（零外部资源、高响度柔限幅）
// =============================================================================

#[inline]
fn soft_limit(x: f32) -> f32 {
    // 软削波限幅，显著提升响度同时避免破音
    (x * 1.35).tanh()
}

/// 合成单遍内置铃声 PCM（44.1 kHz 单声道 16-bit），`volume_percent` 范围 0..=100。
pub fn synthesize_ringtone_pcm(ringtone: AlarmRingtone, volume_percent: u32) -> Vec<i16> {
    let gain = (volume_percent.clamp(0, 100) as f32 / 100.0) * 0.92;
    if gain <= 0.001 {
        return Vec::new();
    }
    let sr = SYNTH_SAMPLE_RATE as f32;
    let duration_ms: usize = match ringtone {
        AlarmRingtone::Morning | AlarmRingtone::Custom => 2250,
        AlarmRingtone::Radar => 1900,
        AlarmRingtone::Chimes => 2350,
        AlarmRingtone::Classic => 1950,
        AlarmRingtone::Harp => 2300,
        AlarmRingtone::Digital => 1650,
        AlarmRingtone::Gentle => 2150,
    };
    let total = (SYNTH_SAMPLE_RATE as usize) * duration_ms / 1000;
    let mut out = Vec::with_capacity(total);

    for i in 0..total {
        let t = i as f32 / sr;
        let raw = match ringtone {
            AlarmRingtone::Morning | AlarmRingtone::Custom => sample_morning(t),
            AlarmRingtone::Radar => sample_radar(t),
            AlarmRingtone::Chimes => sample_chimes(t),
            AlarmRingtone::Classic => sample_classic(t),
            AlarmRingtone::Harp => sample_harp(t),
            AlarmRingtone::Digital => sample_digital(t),
            AlarmRingtone::Gentle => sample_gentle(t),
        };
        let v = (soft_limit(raw) * gain).clamp(-1.0, 1.0);
        out.push((v * i16::MAX as f32) as i16);
    }
    out
}

#[inline]
fn bell_tone(t: f32, start: f32, freq: f32, decay: f32, amp: f32) -> f32 {
    if t < start {
        return 0.0;
    }
    let dt = t - start;
    if dt > 1.4 {
        return 0.0;
    }
    let attack = (dt / 0.006).min(1.0);
    let env = attack * (-dt * decay).exp();
    let w = 2.0 * PI * freq * dt;
    let body = w.sin() * 0.68 + (2.0 * w).sin() * 0.24 + (3.0 * w).sin() * 0.08;
    body * env * amp
}

fn sample_morning(t: f32) -> f32 {
    // 温暖明亮的大调钟琴琶音 C5-E5-G5-C6 -> G5-C6
    const NOTES: [(f32, f32, f32, f32); 6] = [
        (0.00, 523.25, 4.2, 0.72),
        (0.18, 659.25, 4.2, 0.72),
        (0.36, 783.99, 3.8, 0.78),
        (0.56, 1046.50, 3.0, 0.88),
        (1.06, 783.99, 4.0, 0.72),
        (1.24, 1046.50, 2.5, 0.90),
    ];
    let mut s = 0.0f32;
    for &(st, f, d, a) in &NOTES {
        s += bell_tone(t, st, f, d, a);
    }
    s
}

fn sample_radar(t: f32) -> f32 {
    // 经典节奏脉冲，穿透力强
    const PULSES: [(f32, f32, f32); 8] = [
        (0.00, 1174.66, 0.92),
        (0.13, 1567.98, 0.86),
        (0.26, 1174.66, 0.90),
        (0.39, 1760.00, 0.94),
        (0.76, 1174.66, 0.92),
        (0.89, 1567.98, 0.86),
        (1.02, 1174.66, 0.90),
        (1.15, 2349.32, 0.96),
    ];
    let mut s = 0.0f32;
    for &(st, f, a) in &PULSES {
        if t >= st && t < st + 0.14 {
            let dt = t - st;
            let env = (dt / 0.004).min(1.0) * (-dt * 18.0).exp();
            let w = 2.0 * PI * f * dt;
            s += (w.sin() * 0.72 + (2.0 * w).sin() * 0.28) * env * a;
        }
    }
    s
}

fn sample_chimes(t: f32) -> f32 {
    // 清脆风铃大七和弦连奏 D5-F#5-A5-C#6-E6
    const NOTES: [(f32, f32, f32); 6] = [
        (0.00, 587.33, 0.65),
        (0.14, 739.99, 0.68),
        (0.28, 880.00, 0.72),
        (0.42, 1108.73, 0.78),
        (0.56, 1318.51, 0.82),
        (0.95, 1174.66, 0.80),
    ];
    let mut s = 0.0f32;
    for &(st, f, a) in &NOTES {
        if t >= st {
            let dt = t - st;
            if dt < 1.5 {
                let env = (dt / 0.004).min(1.0) * (-dt * 2.6).exp();
                let w = 2.0 * PI * f * dt;
                // 风铃金属非谐泛音比例 1 : 2.756
                let shimmer = w.sin() * 0.68 + (2.756 * w).sin() * 0.22 + (2.0 * w).sin() * 0.10;
                s += shimmer * env * a;
            }
        }
    }
    s
}

fn sample_classic(t: f32) -> f32 {
    // 传统双铃机械闹钟叮铃铃双段震铃
    let active = (0.00..0.68).contains(&t) || (0.92..1.60).contains(&t);
    if !active {
        return 0.0;
    }
    let local = if t < 0.80 { t } else { t - 0.92 };
    let gate = (local / 0.012).min(1.0) * ((0.68 - local) / 0.025).clamp(0.0, 1.0);
    let strike = 0.45 + 0.55 * (2.0 * PI * 21.0 * local).sin().abs();
    let bell = (2.0 * PI * 1980.0 * t).sin() * 0.46
        + (2.0 * PI * 2640.0 * t).sin() * 0.34
        + (2.0 * PI * 3960.0 * t).sin() * 0.20;
    bell * strike * gate * 0.95
}

fn sample_harp(t: f32) -> f32 {
    // 舒缓竖琴上行大九和弦琶音
    const NOTES: [(f32, f32); 8] = [
        (0.00, 349.23), // F4
        (0.11, 440.00), // A4
        (0.22, 523.25), // C5
        (0.33, 659.25), // E5
        (0.44, 783.99), // G5
        (0.55, 880.00), // A5
        (0.68, 1046.50), // C6
        (1.05, 659.25), // E5 回应
    ];
    let mut s = 0.0f32;
    for &(st, f) in &NOTES {
        if t >= st {
            let dt = t - st;
            if dt < 1.4 {
                let env = (dt / 0.008).min(1.0) * (-dt * 2.8).exp();
                let w = 2.0 * PI * f * dt;
                // 拨弦高频随时间更快衰减
                let bright = (-dt * 7.5).exp();
                let pluck = w.sin() * 0.70 + (2.0 * w).sin() * (0.25 * bright) + (3.0 * w).sin() * (0.12 * bright);
                s += pluck * env * 0.55;
            }
        }
    }
    s
}

fn sample_digital(t: f32) -> f32 {
    // 现代电子闹钟清晰四连鸣（哔-哔-哔-哔）
    for k in 0..4 {
        let st = k as f32 * 0.16;
        if t >= st && t < st + 0.095 {
            let dt = t - st;
            let gate = (dt / 0.003).min(1.0) * ((0.095 - dt) / 0.006).clamp(0.0, 1.0);
            let w = 2.0 * PI * 2217.46 * t; // C#7
            let wave = w.sin() * 0.72 + (3.0 * w).sin() * 0.20 + (5.0 * w).sin() * 0.08;
            return wave * gate * 0.90;
        }
    }
    0.0
}

fn sample_gentle(t: f32) -> f32 {
    // 暖音三和弦微光渐入渐出（A4-C#5-E5 -> B4-D#5-F#5）
    let mut s = 0.0f32;
    for &(st, dur, freqs) in &[
        (0.00f32, 0.92f32, [440.00f32, 554.37, 659.25]),
        (0.88, 1.15, [493.88, 659.25, 783.99]),
    ] {
        if t >= st && t < st + dur {
            let dt = t - st;
            let env = (dt / 0.12).min(1.0) * ((dur - dt) / 0.25).clamp(0.0, 1.0);
            for &f in &freqs {
                s += (2.0 * PI * f * dt).sin() * env * 0.30;
            }
        }
    }
    s
}

fn play_builtin_ringtone(
    ringtone: AlarmRingtone,
    vol: u32,
    max_secs: u64,
    looping: bool,
    gen: u64,
) {
    let phrase = synthesize_ringtone_pcm(ringtone, vol);
    if phrase.is_empty() {
        return;
    }
    let deadline = Instant::now() + Duration::from_secs(max_secs);
    let mut offset = 0usize;
    let mut gap_samples_left = 0usize;
    let gap_between_loops = (SYNTH_SAMPLE_RATE as usize) * 550 / 1000;

    let _ = stream_to_waveout(SYNTH_SAMPLE_RATE, 1, gen, None, deadline, |dst| {
        dst.clear();
        while dst.len() < STREAM_CHUNK_FRAMES {
            if gap_samples_left > 0 {
                let take = gap_samples_left.min(STREAM_CHUNK_FRAMES - dst.len());
                dst.resize(dst.len() + take, 0);
                gap_samples_left -= take;
                continue;
            }
            if offset >= phrase.len() {
                if !looping {
                    break;
                }
                offset = 0;
                gap_samples_left = gap_between_loops;
                continue;
            }
            let take = (phrase.len() - offset).min(STREAM_CHUNK_FRAMES - dst.len());
            dst.extend_from_slice(&phrase[offset..offset + take]);
            offset += take;
        }
        !dst.is_empty()
    });
}

// =============================================================================
// 双缓冲 waveOut 流式输出（单/双声道 PCM16，毫秒级停止，固定 <= 32 KB 缓冲）
// =============================================================================

fn stream_to_waveout<F>(
    sample_rate: u32,
    channels: u16,
    gen: u64,
    parent_handle: Option<HANDLE>,
    deadline: Instant,
    mut fill_chunk: F,
) -> bool
where
    F: FnMut(&mut Vec<i16>) -> bool,
{
    if sample_rate == 0 || (channels != 1 && channels != 2) {
        return false;
    }
    unsafe {
        let Ok(ev) = CreateEventW(None, false, false, None) else {
            return false;
        };
        let block_align = channels * 2;
        let fmt = WAVEFORMATEX {
            wFormatTag: 1,
            nChannels: channels,
            nSamplesPerSec: sample_rate,
            nAvgBytesPerSec: sample_rate * u32::from(block_align),
            nBlockAlign: block_align,
            wBitsPerSample: 16,
            cbSize: 0,
        };
        let mut hwo = HWAVEOUT::default();
        if waveOutOpen(
            Some(&mut hwo),
            WAVE_MAPPER,
            &fmt,
            ev.0 as usize,
            0,
            CALLBACK_EVENT,
        ) != 0
        {
            let _ = CloseHandle(ev);
            return false;
        }

        let cap = STREAM_CHUNK_FRAMES * usize::from(channels);
        let mut bufs = [Vec::<i16>::with_capacity(cap), Vec::<i16>::with_capacity(cap)];
        let mut hdrs = [WAVEHDR::default(), WAVEHDR::default()];
        let mut in_flight = [false, false];
        let mut wrote_any = false;
        let mut eof = false;

        let should_stop = || {
            (gen != 0 && ACTIVE_GEN.load(Ordering::Acquire) != gen)
                || parent_handle.is_some_and(|h| WaitForSingleObject(h, 0) == WAIT_OBJECT_0)
                || Instant::now() >= deadline
        };

        // 预填充双缓冲
        for slot in 0..2 {
            if should_stop() || !fill_chunk(&mut bufs[slot]) || bufs[slot].is_empty() {
                eof = true;
                break;
            }
            if submit_wave_slot(hwo, &mut hdrs[slot], &bufs[slot]) {
                in_flight[slot] = true;
                wrote_any = true;
            } else {
                eof = true;
                break;
            }
        }

        let mut aborted = false;
        while in_flight[0] || in_flight[1] {
            if should_stop() {
                aborted = true;
                break;
            }
            let _ = WaitForSingleObject(ev, 25);
            for slot in 0..2 {
                if !in_flight[slot] {
                    continue;
                }
                std::sync::atomic::compiler_fence(Ordering::Acquire);
                let flags = std::ptr::addr_of!(hdrs[slot].dwFlags).read_unaligned();
                if (flags & WHDR_DONE) == 0 {
                    continue;
                }
                let _ = waveOutUnprepareHeader(
                    hwo,
                    &mut hdrs[slot],
                    std::mem::size_of::<WAVEHDR>() as u32,
                );
                in_flight[slot] = false;

                if !eof && !should_stop() {
                    if fill_chunk(&mut bufs[slot]) && !bufs[slot].is_empty() {
                        if submit_wave_slot(hwo, &mut hdrs[slot], &bufs[slot]) {
                            in_flight[slot] = true;
                        } else {
                            eof = true;
                        }
                    } else {
                        eof = true;
                    }
                }
            }
        }

        if aborted {
            let _ = waveOutReset(hwo);
        }
        for slot in 0..2 {
            if in_flight[slot] {
                let _ = waveOutUnprepareHeader(
                    hwo,
                    &mut hdrs[slot],
                    std::mem::size_of::<WAVEHDR>() as u32,
                );
            }
        }
        let _ = waveOutClose(hwo);
        let _ = CloseHandle(ev);
        wrote_any
    }
}

unsafe fn submit_wave_slot(hwo: HWAVEOUT, hdr: &mut WAVEHDR, pcm: &[i16]) -> bool {
    *hdr = WAVEHDR {
        lpData: windows::core::PSTR(pcm.as_ptr() as *mut u8),
        dwBufferLength: (pcm.len() * 2) as u32,
        ..Default::default()
    };
    if waveOutPrepareHeader(hwo, hdr, std::mem::size_of::<WAVEHDR>() as u32) != 0 {
        return false;
    }
    if waveOutWrite(hwo, hdr, std::mem::size_of::<WAVEHDR>() as u32) != 0 {
        let _ = waveOutUnprepareHeader(hwo, hdr, std::mem::size_of::<WAVEHDR>() as u32);
        return false;
    }
    true
}

// =============================================================================
// 纯 Rust WAV 流式解码（PCM 8/16/24/32-bit 与 IEEE Float 32-bit，零大缓冲）
// =============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct WavSpec {
    sample_rate: u32,
    channels: u16,
    bits_per_sample: u16,
    is_float: bool,
    data_offset: u64,
    data_len: u64,
}

fn parse_wav_spec<R: Read + Seek>(reader: &mut R) -> Option<WavSpec> {
    let mut riff = [0u8; 12];
    reader.read_exact(&mut riff).ok()?;
    if &riff[0..4] != b"RIFF" || &riff[8..12] != b"WAVE" {
        return None;
    }

    let mut fmt_info: Option<(u32, u16, u16, bool)> = None;
    let mut data_info: Option<(u64, u64)> = None;
    let mut chunk_hdr = [0u8; 8];

    for _ in 0..128 {
        if reader.read_exact(&mut chunk_hdr).is_err() {
            break;
        }
        let tag = &chunk_hdr[0..4];
        let size = u64::from(u32::from_le_bytes(chunk_hdr[4..8].try_into().ok()?));
        let next_pos = reader.stream_position().ok()?.checked_add(size + (size & 1))?;

        if tag == b"fmt " && size >= 16 {
            let mut fmt_buf = [0u8; 40];
            let read_len = (size as usize).min(fmt_buf.len());
            reader.read_exact(&mut fmt_buf[..read_len]).ok()?;
            let mut format_tag = u16::from_le_bytes([fmt_buf[0], fmt_buf[1]]);
            let channels = u16::from_le_bytes([fmt_buf[2], fmt_buf[3]]);
            let sample_rate = u32::from_le_bytes([fmt_buf[4], fmt_buf[5], fmt_buf[6], fmt_buf[7]]);
            let bits = u16::from_le_bytes([fmt_buf[14], fmt_buf[15]]);
            if format_tag == 0xFFFE && read_len >= 40 {
                // WAVE_FORMAT_EXTENSIBLE: SubFormat 前 2 字节即为真实格式码 (1=PCM, 3=Float)
                format_tag = u16::from_le_bytes([fmt_buf[24], fmt_buf[25]]);
            }
            let is_float = match (format_tag, bits) {
                (1, 8 | 16 | 24 | 32) => false,
                (3, 32) => true,
                _ => return None,
            };
            if channels == 0 || channels > 8 || !(8000..=192_000).contains(&sample_rate) {
                return None;
            }
            fmt_info = Some((sample_rate, channels, bits, is_float));
        } else if tag == b"data" && size > 0 {
            let pos = reader.stream_position().ok()?;
            data_info = Some((pos, size));
            if fmt_info.is_some() {
                break;
            }
        }
        reader.seek(SeekFrom::Start(next_pos)).ok()?;
    }

    let (sample_rate, channels, bits_per_sample, is_float) = fmt_info?;
    let (data_offset, data_len) = data_info?;
    Some(WavSpec {
        sample_rate,
        channels,
        bits_per_sample,
        is_float,
        data_offset,
        data_len,
    })
}

#[inline]
fn decode_wav_sample_f32(raw: &[u8], bits: u16, is_float: bool) -> f32 {
    match (is_float, bits) {
        (true, 32) => f32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]).clamp(-1.0, 1.0),
        (false, 8) => (f32::from(raw[0]) - 128.0) / 128.0,
        (false, 16) => f32::from(i16::from_le_bytes([raw[0], raw[1]])) / 32768.0,
        (false, 24) => {
            let v = ((i32::from(raw[2] as i8)) << 16) | (i32::from(raw[1]) << 8) | i32::from(raw[0]);
            v as f32 / 8_388_608.0
        }
        (false, 32) => i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as f32 / 2_147_483_648.0,
        _ => 0.0,
    }
}

fn stream_wav_file(path: &Path, vol: u32, max_secs: u64, looping: bool, gen: u64) -> bool {
    let Ok(file) = File::open(path) else {
        return false;
    };
    let mut reader = BufReader::with_capacity(32 * 1024, file);
    let Some(spec) = parse_wav_spec(&mut reader) else {
        return false;
    };
    if reader.seek(SeekFrom::Start(spec.data_offset)).is_err() {
        return false;
    }

    let out_channels: u16 = if spec.channels == 1 { 1 } else { 2 };
    let bytes_per_sample = usize::from(spec.bits_per_sample / 8);
    let frame_bytes = bytes_per_sample * usize::from(spec.channels);
    if frame_bytes == 0 || spec.data_len < frame_bytes as u64 {
        return false;
    }
    let gain = vol.clamp(0, 100) as f32 / 100.0;
    let deadline = Instant::now() + Duration::from_secs(max_secs);
    let mut remaining = spec.data_len;
    let mut raw_buf = vec![0u8; STREAM_CHUNK_FRAMES * frame_bytes];

    stream_to_waveout(spec.sample_rate, out_channels, gen, None, deadline, |dst| {
        dst.clear();
        let mut rewound = false;
        loop {
            if remaining < frame_bytes as u64 {
                if !looping || rewound {
                    return !dst.is_empty();
                }
                if reader.seek(SeekFrom::Start(spec.data_offset)).is_err() {
                    return !dst.is_empty();
                }
                remaining = spec.data_len;
                rewound = true;
            }
            let want_bytes = (remaining as usize).min(raw_buf.len());
            let aligned = want_bytes - (want_bytes % frame_bytes);
            if aligned == 0 {
                return !dst.is_empty();
            }
            let Ok(n) = reader.read(&mut raw_buf[..aligned]) else {
                return !dst.is_empty();
            };
            let valid = n - (n % frame_bytes);
            if valid == 0 {
                if !looping || rewound {
                    return !dst.is_empty();
                }
                if reader.seek(SeekFrom::Start(spec.data_offset)).is_err() {
                    return false;
                }
                remaining = spec.data_len;
                rewound = true;
                continue;
            }
            remaining = remaining.saturating_sub(valid as u64);
            for frame in raw_buf[..valid].chunks_exact(frame_bytes) {
                if out_channels == 1 {
                    let s = decode_wav_sample_f32(&frame[..bytes_per_sample], spec.bits_per_sample, spec.is_float);
                    dst.push((s * gain * i16::MAX as f32).clamp(-32768.0, 32767.0) as i16);
                } else {
                    let l = decode_wav_sample_f32(&frame[..bytes_per_sample], spec.bits_per_sample, spec.is_float);
                    let r = decode_wav_sample_f32(
                        &frame[bytes_per_sample..bytes_per_sample * 2],
                        spec.bits_per_sample,
                        spec.is_float,
                    );
                    dst.push((l * gain * i16::MAX as f32).clamp(-32768.0, 32767.0) as i16);
                    dst.push((r * gain * i16::MAX as f32).clamp(-32768.0, 32767.0) as i16);
                }
            }
            return !dst.is_empty();
        }
    })
}

// =============================================================================
// 短命子进程专用：Windows Media Foundation 流式解码（支持 MP3/M4A/AAC/FLAC/WMA/OGG）
// 仅在 `--alarm-play` 子进程中被动态加载，主进程绝不加载 mfplat.dll / mfreadwrite.dll！
// =============================================================================

const MF_VERSION_WIN7: u32 = 0x0002_0070;
const MF_VERSION_VISTA: u32 = 0x0001_0070;
const MF_SOURCE_READER_FIRST_AUDIO_STREAM: u32 = 0xFFFF_FFFD;
const MF_SOURCE_READERF_ENDOFSTREAM: u32 = 0x0000_0002;

const MF_MT_MAJOR_TYPE: GUID = GUID::from_values(
    0x48eba18e,
    0xf8c9,
    0x4687,
    [0xbf, 0x11, 0x0a, 0x74, 0xc9, 0xf9, 0x6a, 0x8f],
);
const MF_MT_SUBTYPE: GUID = GUID::from_values(
    0xf7e34c9a,
    0x42e8,
    0x4714,
    [0xb7, 0x4b, 0xcb, 0x29, 0xd7, 0x2c, 0x35, 0xe5],
);
const MF_MT_AUDIO_NUM_CHANNELS: GUID = GUID::from_values(
    0x37e48bf5,
    0x645e,
    0x4c5b,
    [0x89, 0xde, 0xad, 0xa9, 0xe2, 0x9b, 0x69, 0x6a],
);
const MF_MT_AUDIO_SAMPLES_PER_SECOND: GUID = GUID::from_values(
    0x5faeeae7,
    0x0290,
    0x4c31,
    [0x9e, 0x8a, 0xc5, 0x34, 0xf6, 0x8d, 0x9d, 0xba],
);
const MF_MT_AUDIO_BITS_PER_SAMPLE: GUID = GUID::from_values(
    0xf2deb57f,
    0x40fa,
    0x4764,
    [0xaa, 0x33, 0xed, 0x4f, 0x2d, 0x1f, 0xf6, 0x69],
);
const MF_MEDIA_TYPE_AUDIO: GUID = GUID::from_values(
    0x73647561,
    0x0000,
    0x0010,
    [0x80, 0x00, 0x00, 0xaa, 0x00, 0x38, 0x9b, 0x71],
);
const MF_AUDIO_FORMAT_PCM: GUID = GUID::from_values(
    0x00000001,
    0x0000,
    0x0010,
    [0x80, 0x00, 0x00, 0xaa, 0x00, 0x38, 0x9b, 0x71],
);

#[repr(C)]
struct PropVariantI64 {
    vt: u16,
    r1: u16,
    r2: u16,
    r3: u16,
    val: i64,
    pad: u64,
}

struct ComObj(*mut c_void);

impl ComObj {
    #[inline]
    unsafe fn vtbl_fn(&self, index: usize) -> *const c_void {
        let vtbl = *(self.0 as *const *const *const c_void);
        *vtbl.add(index)
    }
}

impl Drop for ComObj {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                let release: unsafe extern "system" fn(*mut c_void) -> u32 =
                    std::mem::transmute(self.vtbl_fn(2));
                release(self.0);
            }
        }
    }
}

fn play_via_media_foundation(
    path: &Path,
    parent_pid: u32,
    vol: u32,
    max_secs: u64,
    looping: bool,
) -> bool {
    type FnMfStartup = unsafe extern "system" fn(u32, u32) -> HRESULT;
    type FnMfShutdown = unsafe extern "system" fn() -> HRESULT;
    type FnMfCreateMediaType = unsafe extern "system" fn(*mut *mut c_void) -> HRESULT;
    type FnMfCreateReader = unsafe extern "system" fn(
        PCWSTR,
        *mut c_void,
        *mut *mut c_void,
    ) -> HRESULT;

    unsafe {
        let _ = CoInitializeEx(None, COINIT_MULTITHREADED);
        let Ok(mfplat) = LoadLibraryW(windows::core::w!("mfplat.dll")) else {
            CoUninitialize();
            return false;
        };
        let Ok(mfread) = LoadLibraryW(windows::core::w!("mfreadwrite.dll")) else {
            CoUninitialize();
            return false;
        };
        let (Some(p_start), Some(p_stop), Some(p_mtype), Some(p_reader)) = (
            GetProcAddress(mfplat, windows::core::s!("MFStartup")),
            GetProcAddress(mfplat, windows::core::s!("MFShutdown")),
            GetProcAddress(mfplat, windows::core::s!("MFCreateMediaType")),
            GetProcAddress(mfread, windows::core::s!("MFCreateSourceReaderFromURL")),
        ) else {
            CoUninitialize();
            return false;
        };

        let mf_startup: FnMfStartup = std::mem::transmute(p_start);
        let mf_shutdown: FnMfShutdown = std::mem::transmute(p_stop);
        let mf_create_media_type: FnMfCreateMediaType = std::mem::transmute(p_mtype);
        let mf_create_reader: FnMfCreateReader = std::mem::transmute(p_reader);

        let started = mf_startup(MF_VERSION_WIN7, 0) == S_OK
            || mf_startup(MF_VERSION_VISTA, 0) == S_OK;
        if !started {
            CoUninitialize();
            return false;
        }

        let wide_path: Vec<u16> = path
            .as_os_str()
            .to_string_lossy()
            .encode_utf16()
            .chain(std::iter::once(0))
            .collect();

        let create_configured_reader = || -> Option<(ComObj, u32, u16)> {
            let mut raw_reader = std::ptr::null_mut();
            if mf_create_reader(PCWSTR(wide_path.as_ptr()), std::ptr::null_mut(), &mut raw_reader)
                != S_OK
                || raw_reader.is_null()
            {
                return None;
            }
            let reader = ComObj(raw_reader);

            // 请求 PCM 16-bit 输出类型
            let mut raw_mt = std::ptr::null_mut();
            if mf_create_media_type(&mut raw_mt) != S_OK || raw_mt.is_null() {
                return None;
            }
            let req_mt = ComObj(raw_mt);
            let set_guid: unsafe extern "system" fn(*mut c_void, *const GUID, *const GUID) -> HRESULT =
                std::mem::transmute(req_mt.vtbl_fn(24));
            let set_u32: unsafe extern "system" fn(*mut c_void, *const GUID, u32) -> HRESULT =
                std::mem::transmute(req_mt.vtbl_fn(21));
            if set_guid(req_mt.0, &MF_MT_MAJOR_TYPE, &MF_MEDIA_TYPE_AUDIO) != S_OK
                || set_guid(req_mt.0, &MF_MT_SUBTYPE, &MF_AUDIO_FORMAT_PCM) != S_OK
                || set_u32(req_mt.0, &MF_MT_AUDIO_BITS_PER_SAMPLE, 16) != S_OK
            {
                return None;
            }

            let set_cur_mt: unsafe extern "system" fn(
                *mut c_void,
                u32,
                *mut u32,
                *mut c_void,
            ) -> HRESULT = std::mem::transmute(reader.vtbl_fn(7));
            if set_cur_mt(
                reader.0,
                MF_SOURCE_READER_FIRST_AUDIO_STREAM,
                std::ptr::null_mut(),
                req_mt.0,
            ) != S_OK
            {
                return None;
            }

            // 读取解码器实际协商的采样率与声道数
            let get_cur_mt: unsafe extern "system" fn(*mut c_void, u32, *mut *mut c_void) -> HRESULT =
                std::mem::transmute(reader.vtbl_fn(6));
            let mut raw_out_mt = std::ptr::null_mut();
            if get_cur_mt(reader.0, MF_SOURCE_READER_FIRST_AUDIO_STREAM, &mut raw_out_mt) != S_OK
                || raw_out_mt.is_null()
            {
                return None;
            }
            let out_mt = ComObj(raw_out_mt);
            let get_u32: unsafe extern "system" fn(*mut c_void, *const GUID, *mut u32) -> HRESULT =
                std::mem::transmute(out_mt.vtbl_fn(7));
            let mut sr = 0u32;
            let mut ch = 0u32;
            if get_u32(out_mt.0, &MF_MT_AUDIO_SAMPLES_PER_SECOND, &mut sr) != S_OK
                || get_u32(out_mt.0, &MF_MT_AUDIO_NUM_CHANNELS, &mut ch) != S_OK
                || !(8000..=192_000).contains(&sr)
                || ch == 0
                || ch > 8
            {
                return None;
            }
            Some((reader, sr, ch as u16))
        };

        let parent_handle = (parent_pid != 0)
            .then(|| OpenProcess(PROCESS_SYNCHRONIZE, false, parent_pid).ok())
            .flatten();
        let ok = if let Some((mut reader, sr, src_ch)) = create_configured_reader() {
            let out_ch: u16 = if src_ch == 1 { 1 } else { 2 };
            let gain = vol.clamp(0, 100) as f32 / 100.0;
            let deadline = Instant::now() + Duration::from_secs(max_secs);
            let mut pending: Vec<i16> = Vec::with_capacity(STREAM_CHUNK_FRAMES * usize::from(out_ch) * 2);
            let mut read_cursor = 0usize;

            let target_samples = STREAM_CHUNK_FRAMES * usize::from(out_ch);
            stream_to_waveout(sr, out_ch, 0, parent_handle, deadline, |dst| {
                dst.clear();
                let mut empty_eof_streak = 0u32;
                while dst.len() < target_samples {
                    if read_cursor < pending.len() {
                        let avail = pending.len() - read_cursor;
                        let take = avail.min(target_samples - dst.len());
                        dst.extend_from_slice(&pending[read_cursor..read_cursor + take]);
                        read_cursor += take;
                        if read_cursor >= pending.len() {
                            pending.clear();
                            read_cursor = 0;
                        }
                        continue;
                    }

                    let read_sample: unsafe extern "system" fn(
                        *mut c_void,
                        u32,
                        u32,
                        *mut u32,
                        *mut u32,
                        *mut i64,
                        *mut *mut c_void,
                    ) -> HRESULT = std::mem::transmute(reader.vtbl_fn(9));
                    let mut flags = 0u32;
                    let mut raw_sample = std::ptr::null_mut();
                    let hr = read_sample(
                        reader.0,
                        MF_SOURCE_READER_FIRST_AUDIO_STREAM,
                        0,
                        std::ptr::null_mut(),
                        &mut flags,
                        std::ptr::null_mut(),
                        &mut raw_sample,
                    );
                    if hr != S_OK {
                        break;
                    }
                    if (flags & MF_SOURCE_READERF_ENDOFSTREAM) != 0 {
                        empty_eof_streak += 1;
                        if !looping || empty_eof_streak > 2 {
                            break;
                        }
                        let set_pos: unsafe extern "system" fn(
                            *mut c_void,
                            *const GUID,
                            *const PropVariantI64,
                        ) -> HRESULT = std::mem::transmute(reader.vtbl_fn(8));
                        let zero_guid = GUID::zeroed();
                        let pos0 = PropVariantI64 {
                            vt: 20, // VT_I8
                            r1: 0,
                            r2: 0,
                            r3: 0,
                            val: 0,
                            pad: 0,
                        };
                        if set_pos(reader.0, &zero_guid, &pos0) != S_OK {
                            if let Some((new_reader, _, _)) = create_configured_reader() {
                                reader = new_reader;
                            } else {
                                break;
                            }
                        }
                        continue;
                    }
                    if raw_sample.is_null() {
                        continue;
                    }
                    empty_eof_streak = 0;
                    let sample = ComObj(raw_sample);
                    let to_buf: unsafe extern "system" fn(*mut c_void, *mut *mut c_void) -> HRESULT =
                        std::mem::transmute(sample.vtbl_fn(41));
                    let mut raw_buf = std::ptr::null_mut();
                    if to_buf(sample.0, &mut raw_buf) != S_OK || raw_buf.is_null() {
                        continue;
                    }
                    let mbuf = ComObj(raw_buf);
                    let lock_fn: unsafe extern "system" fn(
                        *mut c_void,
                        *mut *const u8,
                        *mut u32,
                        *mut u32,
                    ) -> HRESULT = std::mem::transmute(mbuf.vtbl_fn(3));
                    let unlock_fn: unsafe extern "system" fn(*mut c_void) -> HRESULT =
                        std::mem::transmute(mbuf.vtbl_fn(4));
                    let mut data_ptr = std::ptr::null();
                    let mut cur_len = 0u32;
                    if lock_fn(mbuf.0, &mut data_ptr, std::ptr::null_mut(), &mut cur_len) == S_OK
                        && !data_ptr.is_null()
                        && cur_len >= 2
                    {
                        let bytes = std::slice::from_raw_parts(data_ptr, cur_len as usize);
                        let src_stride = usize::from(src_ch) * 2;
                        for frame in bytes.chunks_exact(src_stride) {
                            if out_ch == 1 {
                                let v = f32::from(i16::from_le_bytes([frame[0], frame[1]]));
                                pending.push((v * gain).clamp(-32768.0, 32767.0) as i16);
                            } else {
                                let l = f32::from(i16::from_le_bytes([frame[0], frame[1]]));
                                let r = f32::from(i16::from_le_bytes([frame[2], frame[3]]));
                                pending.push((l * gain).clamp(-32768.0, 32767.0) as i16);
                                pending.push((r * gain).clamp(-32768.0, 32767.0) as i16);
                            }
                        }
                        let _ = unlock_fn(mbuf.0);
                    }
                }
                !dst.is_empty()
            })
        } else {
            false
        };

        if let Some(h) = parent_handle {
            let _ = CloseHandle(h);
        }
        let _ = mf_shutdown();
        CoUninitialize();
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn all_builtin_ringtones_synthesize_audible_pcm_without_clipping() {
        for &rt in AlarmRingtone::ALL.iter().filter(|&&r| r != AlarmRingtone::Custom) {
            let pcm = synthesize_ringtone_pcm(rt, ALARM_VOLUME_DEFAULT);
            assert!(pcm.len() > 60_000, "{rt:?} should synthesize full phrase");
            let peak = pcm.iter().map(|s| s.unsigned_abs()).max().unwrap_or(0);
            assert!(
                peak > 12_000,
                "{rt:?} peak amplitude {peak} should be clearly audible at default volume"
            );
            let louder = synthesize_ringtone_pcm(rt, 100);
            let quieter = synthesize_ringtone_pcm(rt, 25);
            let p_hi = louder.iter().map(|s| s.unsigned_abs()).max().unwrap_or(0);
            let p_lo = quieter.iter().map(|s| s.unsigned_abs()).max().unwrap_or(0);
            assert!(p_hi > p_lo * 2, "{rt:?} volume scaling must be monotonic");
        }
        assert!(synthesize_ringtone_pcm(AlarmRingtone::Morning, 0).is_empty());
    }

    #[test]
    fn wav_parser_skips_metadata_chunks_and_accepts_pcm_and_extensible() {
        // 构造含 JUNK 块 + fmt + data 的标准 16-bit 立体声 WAV
        let mut wav = Vec::new();
        wav.extend_from_slice(b"RIFF");
        wav.extend_from_slice(&0u32.to_le_bytes());
        wav.extend_from_slice(b"WAVE");
        wav.extend_from_slice(b"JUNK");
        wav.extend_from_slice(&3u32.to_le_bytes()); // 奇数长度测试偶数字节对齐
        wav.extend_from_slice(&[1, 2, 3, 0]);
        wav.extend_from_slice(b"fmt ");
        wav.extend_from_slice(&16u32.to_le_bytes());
        wav.extend_from_slice(&1u16.to_le_bytes()); // PCM
        wav.extend_from_slice(&2u16.to_le_bytes()); // 2ch
        wav.extend_from_slice(&48_000u32.to_le_bytes());
        wav.extend_from_slice(&(48_000u32 * 4).to_le_bytes());
        wav.extend_from_slice(&4u16.to_le_bytes());
        wav.extend_from_slice(&16u16.to_le_bytes());
        wav.extend_from_slice(b"data");
        wav.extend_from_slice(&16u32.to_le_bytes());
        let data_off = wav.len() as u64;
        wav.extend_from_slice(&[0u8; 16]);

        let spec = parse_wav_spec(&mut Cursor::new(&wav)).expect("valid wav");
        assert_eq!(spec.sample_rate, 48_000);
        assert_eq!(spec.channels, 2);
        assert_eq!(spec.bits_per_sample, 16);
        assert!(!spec.is_float);
        assert_eq!(spec.data_offset, data_off);
        assert_eq!(spec.data_len, 16);

        assert!(is_supported_audio_path(Path::new("C:/Music/wake.MP3")));
        assert!(is_supported_audio_path(Path::new("alarm.flac")));
        assert!(!is_supported_audio_path(Path::new("note.txt")));
    }
}
