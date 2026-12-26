//! 闹钟铃声合成、本地音频流式播放与短命子进程文件选择器。
//! 主进程仅保留内置铃声合成与双缓冲 `waveOut`；本地文件选择（`IFileOpenDialog`）与多格式解码
//! （Media Foundation）均在短命子进程执行，严守 3-5 MB 内存红线且主进程零重型 DLL 加载。

use std::f32::consts::PI;
use std::ffi::c_void;
use std::io::Write;
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{atomic::{AtomicBool, AtomicU64, Ordering}, Mutex};
use std::time::{Duration, Instant};
use windows::core::{GUID, HRESULT, PCWSTR, PWSTR};
use windows::Win32::Foundation::{CloseHandle, HANDLE, HWND, S_OK, WAIT_OBJECT_0};
use windows::Win32::Media::Audio::{
    waveOutClose, waveOutOpen, waveOutPrepareHeader, waveOutReset, waveOutUnprepareHeader,
    waveOutWrite, CALLBACK_EVENT, HWAVEOUT, WAVEFORMATEX, WAVEHDR, WAVE_MAPPER, WHDR_DONE,
};
use windows::Win32::System::Com::{CoCreateInstance, CoInitializeEx, CoTaskMemFree, CoUninitialize, CLSCTX_INPROC_SERVER, COINIT_APARTMENTTHREADED, COINIT_MULTITHREADED};
use windows::Win32::System::LibraryLoader::{GetProcAddress, LoadLibraryW};
use windows::Win32::System::Threading::{CreateEventW, OpenProcess, WaitForSingleObject, CREATE_NO_WINDOW, PROCESS_SYNCHRONIZE};
use windows::Win32::UI::Shell::{Common::COMDLG_FILTERSPEC, FileOpenDialog, IFileOpenDialog, FOS_FILEMUSTEXIST, FOS_FORCEFILESYSTEM, FOS_NOCHANGEDIR, FOS_PATHMUSTEXIST, SIGDN_FILESYSPATH};

use crate::clock::AlarmRingtone;
use crate::logger;

pub const ALARM_VOLUME_MIN: u32 = 10;
pub const ALARM_VOLUME_MAX: u32 = 100;
pub const ALARM_VOLUME_DEFAULT: u32 = 85;
const SYNTH_SR: u32 = 44_100;
const CHUNK_FRAMES: usize = 4096;
const CLI_PICK_FLAG: &str = "--pick-audio-file";
const CLI_PLAY_FLAG: &str = "--alarm-play";
pub const SUPPORTED_AUDIO_EXTS: &[&str] = &["wav", "mp3", "m4a", "aac", "flac", "wma", "ogg"];

struct ActiveChild { gen: u64, child: Child }
impl Drop for ActiveChild {
    fn drop(&mut self) { let _ = self.child.kill(); let _ = self.child.wait(); }
}

static ACTIVE_GEN: AtomicU64 = AtomicU64::new(1);
static ACTIVE_IS_PREVIEW: AtomicBool = AtomicBool::new(false);
static ACTIVE_CHILD: Mutex<Option<ActiveChild>> = Mutex::new(None);

fn clear_active_child() { if let Ok(mut g) = ACTIVE_CHILD.lock() { *g = None; } }

/// 主进程入口处拦截短命子进程模式；命中并处理完毕返回 `true`。
pub fn try_run_cli_helper() -> bool {
    let mut args = std::env::args_os();
    let (_, Some(first)) = (args.next(), args.next()) else { return false };
    let next_i64 = |a: &mut std::env::ArgsOs| a.next().and_then(|s| s.to_str()?.parse::<i64>().ok());
    if first == CLI_PICK_FLAG {
        let (owner, en) = (next_i64(&mut args).unwrap_or(0) as isize, args.next().is_some_and(|s| s == "en"));
        unsafe {
            let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
            if let Some(p) = show_file_open_dialog(HWND(owner as *mut c_void), en) {
                let mut out = std::io::stdout().lock();
                let _ = out.write_all(p.as_bytes()).and_then(|_| out.flush());
            }
            CoUninitialize();
        }
        return true;
    }
    if first == CLI_PLAY_FLAG {
        let pid = next_i64(&mut args).unwrap_or(0).max(0) as u32;
        let vol = next_i64(&mut args).unwrap_or(i64::from(ALARM_VOLUME_DEFAULT)).clamp(0, 100) as u32;
        let secs = next_i64(&mut args).unwrap_or(10).clamp(1, 120) as u64;
        let looping = args.next().is_some_and(|s| s == "1");
        let Some(path) = args.next() else { std::process::exit(2) };
        std::process::exit(i32::from(!play_via_media_foundation(Path::new(&path), pid, vol, secs, looping)));
    }
    false
}

pub fn is_supported_audio_path(path: &Path) -> bool {
    path.extension().and_then(|e| e.to_str()).is_some_and(|ext| SUPPORTED_AUDIO_EXTS.iter().any(|a| ext.eq_ignore_ascii_case(a)))
}

pub fn display_custom_audio_name(path: &str) -> Option<String> {
    let t = path.trim();
    (!t.is_empty()).then(|| Path::new(t).file_name().and_then(|n| n.to_str()).filter(|s| !s.is_empty()).unwrap_or(t).to_string())
}

pub fn stop_alarm_sound() {
    ACTIVE_IS_PREVIEW.store(false, Ordering::Release);
    ACTIVE_GEN.fetch_add(1, Ordering::AcqRel);
    clear_active_child();
}

/// 仅停止试听音频，绝不打断正在响铃的正式闹钟或计时提醒。
pub fn stop_preview_sound() {
    if ACTIVE_IS_PREVIEW.swap(false, Ordering::AcqRel) {
        ACTIVE_GEN.fetch_add(1, Ordering::AcqRel);
        clear_active_child();
    }
}

pub fn play_alarm_sound(ringtone: AlarmRingtone, custom_path: &str, volume_percent: u32, looping: bool) {
    let vol = volume_percent.clamp(0, 100);
    if vol == 0 { stop_alarm_sound(); return; }
    ACTIVE_IS_PREVIEW.store(!looping, Ordering::Release);
    let gen = ACTIVE_GEN.fetch_add(1, Ordering::AcqRel) + 1;
    clear_active_child();
    let (max_secs, custom) = (if looping { 60 } else { 10 }, custom_path.trim().to_string());
    let _ = std::thread::Builder::new().name("wacisland-alarm".into()).stack_size(192 * 1024).spawn(move || {
        if ringtone == AlarmRingtone::Custom {
            let p = PathBuf::from(&custom);
            if !custom.is_empty() && p.is_file() && play_via_helper(&p, vol, max_secs, looping, gen) { return; }
            if ACTIVE_GEN.load(Ordering::Acquire) != gen { return; }
            logger::warn("CLOCK", &format!("Custom alarm audio unavailable '{}', falling back to Morning", custom));
            play_builtin(AlarmRingtone::Morning, vol, max_secs, looping, gen);
        } else {
            play_builtin(ringtone, vol, max_secs, looping, gen);
        }
    });
}

/// 通过短命子进程打开原生 Windows 音频文件选择窗口，零主进程 Shell/XAML 内存污染。
pub fn pick_local_audio_file_blocking(owner: HWND, english: bool) -> Result<Option<String>, String> {
    let exe = std::env::current_exe().map_err(|e| format!("无法定位程序路径: {e}"))?;
    let out = Command::new(exe)
        .args([CLI_PICK_FLAG, &(owner.0 as isize).to_string(), if english { "en" } else { "zh" }])
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).creation_flags(CREATE_NO_WINDOW.0)
        .output().map_err(|e| format!("无法启动文件选择窗口: {e}"))?;
    if !out.status.success() { return Ok(None); }
    let path = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if path.is_empty() { return Ok(None); }
    let pb = Path::new(&path);
    if !pb.is_file() { return Err("所选音频文件不存在".to_string()); }
    if !is_supported_audio_path(pb) { return Err("不支持的音频格式（支持 WAV/MP3/M4A/AAC/FLAC/WMA/OGG）".to_string()); }
    Ok(Some(path))
}

unsafe fn show_file_open_dialog(owner: HWND, english: bool) -> Option<String> {
    let dialog: IFileOpenDialog = CoCreateInstance(&FileOpenDialog, None, CLSCTX_INPROC_SERVER).ok()?;
    let w = |s: &str| s.encode_utf16().chain(std::iter::once(0)).collect::<Vec<u16>>();
    let title = w(if english { "Select Custom Alarm Audio" } else { "选择自定义闹钟音频" });
    let name = w(if english { "Audio Files (*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg)" } else { "音频文件 (*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg)" });
    let spec = w("*.wav;*.mp3;*.m4a;*.aac;*.flac;*.wma;*.ogg");
    let _ = dialog.SetTitle(PCWSTR(title.as_ptr()));
    let _ = dialog.SetFileTypes(&[COMDLG_FILTERSPEC { pszName: PCWSTR(name.as_ptr()), pszSpec: PCWSTR(spec.as_ptr()) }]);
    let _ = dialog.SetFileTypeIndex(1);
    if let Ok(opts) = dialog.GetOptions() { let _ = dialog.SetOptions(opts | FOS_FORCEFILESYSTEM | FOS_FILEMUSTEXIST | FOS_PATHMUSTEXIST | FOS_NOCHANGEDIR); }
    dialog.Show(owner).ok()?;
    let pwstr: PWSTR = dialog.GetResult().ok()?.GetDisplayName(SIGDN_FILESYSPATH).ok()?;
    let path = pwstr.to_string().ok();
    CoTaskMemFree(Some(pwstr.0 as *const c_void));
    path
}

fn play_via_helper(path: &Path, vol: u32, max_secs: u64, looping: bool, gen: u64) -> bool {
    let Ok(exe) = std::env::current_exe() else { return false };
    let Ok(child) = Command::new(exe)
        .args([CLI_PLAY_FLAG, &std::process::id().to_string(), &vol.to_string(), &max_secs.to_string(), if looping { "1" } else { "0" }])
        .arg(path).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).creation_flags(CREATE_NO_WINDOW.0)
        .spawn() else { return false };
    {
        let Ok(mut g) = ACTIVE_CHILD.lock() else { return false };
        if ACTIVE_GEN.load(Ordering::Acquire) != gen { drop(ActiveChild { gen, child }); return true; }
        *g = Some(ActiveChild { gen, child });
    }
    let deadline = Instant::now() + Duration::from_secs(max_secs + 2);
    loop {
        if ACTIVE_GEN.load(Ordering::Acquire) != gen { return true; }
        let done = ACTIVE_CHILD.lock().ok().and_then(|mut g| match g.as_mut() {
            Some(ac) if ac.gen == gen => match ac.child.try_wait() {
                Ok(Some(st)) => { *g = None; Some(st.success()) }
                Ok(None) => None,
                Err(_) => { *g = None; Some(false) }
            },
            _ => Some(true),
        });
        if let Some(ok) = done { return ok; }
        if Instant::now() >= deadline {
            if let Ok(mut g) = ACTIVE_CHILD.lock() { if g.as_ref().is_some_and(|ac| ac.gen == gen) { *g = None; } }
            return true;
        }
        std::thread::sleep(Duration::from_millis(40));
    }
}

// ── 内置 7 款表驱动多和声合成铃声（零外部资源、柔限幅高响度） ──

#[inline]
fn synth_notes(t: f32, max_dt: f32, atk: f32, dec: f32, h2_mul: f32, h2_amp: f32, h3_amp: f32, bright_dec: f32, notes: &[(f32, f32, f32)]) -> f32 {
    notes.iter().map(|&(st, f, a)| {
        let dt = t - st;
        if dt < 0.0 || dt >= max_dt { return 0.0; }
        let (env, br, w) = ((dt / atk).min(1.0) * (-dt * dec).exp(), if bright_dec > 0.0 { (-dt * bright_dec).exp() } else { 1.0 }, 2.0 * PI * f * dt);
        (w.sin() * 0.68 + (h2_mul * w).sin() * (h2_amp * br) + (3.0 * w).sin() * (h3_amp * br)) * env * a
    }).sum()
}

/// 合成单遍内置铃声 PCM（44.1 kHz 单声道 16-bit）。
pub fn synthesize_ringtone_pcm(ringtone: AlarmRingtone, volume_percent: u32) -> Vec<i16> {
    const MORNING: &[(f32, f32, f32)] = &[(0.00, 523.25, 0.72), (0.18, 659.25, 0.72), (0.36, 783.99, 0.78), (0.56, 1046.50, 0.88), (1.06, 783.99, 0.72), (1.24, 1046.50, 0.90)];
    const RADAR: &[(f32, f32, f32)] = &[(0.00, 1174.66, 0.92), (0.13, 1567.98, 0.86), (0.26, 1174.66, 0.90), (0.39, 1760.00, 0.94), (0.76, 1174.66, 0.92), (0.89, 1567.98, 0.86), (1.02, 1174.66, 0.90), (1.15, 2349.32, 0.96)];
    const CHIMES: &[(f32, f32, f32)] = &[(0.00, 587.33, 0.65), (0.14, 739.99, 0.68), (0.28, 880.00, 0.72), (0.42, 1108.73, 0.78), (0.56, 1318.51, 0.82), (0.95, 1174.66, 0.80)];
    const HARP: &[(f32, f32, f32)] = &[(0.00, 349.23, 0.55), (0.11, 440.00, 0.55), (0.22, 523.25, 0.55), (0.33, 659.25, 0.55), (0.44, 783.99, 0.55), (0.55, 880.00, 0.55), (0.68, 1046.50, 0.55), (1.05, 659.25, 0.55)];
    let gain = (volume_percent.clamp(0, 100) as f32 / 100.0) * 0.92;
    if gain <= 0.001 { return Vec::new(); }
    let dur_ms = match ringtone { AlarmRingtone::Morning | AlarmRingtone::Custom => 2250, AlarmRingtone::Radar => 1900, AlarmRingtone::Chimes => 2350, AlarmRingtone::Classic => 1950, AlarmRingtone::Harp => 2300, AlarmRingtone::Digital => 1650, AlarmRingtone::Gentle => 2150 };
    let total = (SYNTH_SR as usize) * dur_ms / 1000;
    (0..total).map(|i| {
        let t = i as f32 / SYNTH_SR as f32;
        let raw = match ringtone {
            AlarmRingtone::Morning | AlarmRingtone::Custom => synth_notes(t, 1.4, 0.006, 3.4, 2.0, 0.24, 0.08, 0.0, MORNING),
            AlarmRingtone::Radar => synth_notes(t, 0.14, 0.004, 18.0, 2.0, 0.28, 0.0, 0.0, RADAR),
            AlarmRingtone::Chimes => synth_notes(t, 1.5, 0.004, 2.6, 2.756, 0.22, 0.10, 0.0, CHIMES),
            AlarmRingtone::Harp => synth_notes(t, 1.4, 0.008, 2.8, 2.0, 0.25, 0.12, 7.5, HARP),
            AlarmRingtone::Classic if (0.00..0.68).contains(&t) || (0.92..1.60).contains(&t) => {
                let loc = if t < 0.80 { t } else { t - 0.92 };
                let gate = (loc / 0.012).min(1.0) * ((0.68 - loc) / 0.025).clamp(0.0, 1.0);
                let strike = 0.45 + 0.55 * (2.0 * PI * 21.0 * loc).sin().abs();
                ((2.0 * PI * 1980.0 * t).sin() * 0.46 + (2.0 * PI * 2640.0 * t).sin() * 0.34 + (2.0 * PI * 3960.0 * t).sin() * 0.20) * strike * gate * 0.95
            }
            AlarmRingtone::Classic => 0.0,
            AlarmRingtone::Digital => (0..4).find_map(|k| {
                let dt = t - k as f32 * 0.16;
                (dt >= 0.0 && dt < 0.095).then(|| {
                    let w = 2.0 * PI * 2217.46 * t;
                    (w.sin() * 0.72 + (3.0 * w).sin() * 0.20 + (5.0 * w).sin() * 0.08) * (dt / 0.003).min(1.0) * ((0.095 - dt) / 0.006).clamp(0.0, 1.0) * 0.90
                })
            }).unwrap_or(0.0),
            AlarmRingtone::Gentle => [(0.00f32, 0.92f32, [440.00f32, 554.37, 659.25]), (0.88, 1.15, [493.88, 659.25, 783.99])].iter().map(|&(st, dur, fs)| {
                let dt = t - st;
                if dt < 0.0 || dt >= dur { return 0.0; }
                let env = (dt / 0.12).min(1.0) * ((dur - dt) / 0.25).clamp(0.0, 1.0) * 0.30;
                fs.iter().map(|&f| (2.0 * PI * f * dt).sin() * env).sum::<f32>()
            }).sum(),
        };
        (((raw * 1.35).tanh() * gain).clamp(-1.0, 1.0) * i16::MAX as f32) as i16
    }).collect()
}

fn play_builtin(ringtone: AlarmRingtone, vol: u32, max_secs: u64, looping: bool, gen: u64) {
    let phrase = synthesize_ringtone_pcm(ringtone, vol);
    if phrase.is_empty() { return; }
    let (mut off, mut gap, loop_gap) = (0usize, 0usize, (SYNTH_SR as usize) * 550 / 1000);
    let _ = stream_to_waveout(SYNTH_SR, 1, gen, None, Instant::now() + Duration::from_secs(max_secs), |dst| {
        dst.clear();
        while dst.len() < CHUNK_FRAMES {
            if gap > 0 { let take = gap.min(CHUNK_FRAMES - dst.len()); dst.resize(dst.len() + take, 0); gap -= take; }
            else if off >= phrase.len() { if !looping { break; } off = 0; gap = loop_gap; }
            else { let take = (phrase.len() - off).min(CHUNK_FRAMES - dst.len()); dst.extend_from_slice(&phrase[off..off + take]); off += take; }
        }
        !dst.is_empty()
    });
}

// ── 双缓冲 waveOut 流式输出（单/双声道 PCM16，毫秒级停止，缓冲 <= 32 KB） ──

fn stream_to_waveout<F: FnMut(&mut Vec<i16>) -> bool>(sr: u32, ch: u16, gen: u64, parent: Option<HANDLE>, deadline: Instant, mut fill: F) -> bool {
    if sr == 0 || (ch != 1 && ch != 2) { return false; }
    unsafe {
        let Ok(ev) = CreateEventW(None, false, false, None) else { return false };
        let fmt = WAVEFORMATEX { wFormatTag: 1, nChannels: ch, nSamplesPerSec: sr, nAvgBytesPerSec: sr * u32::from(ch * 2), nBlockAlign: ch * 2, wBitsPerSample: 16, cbSize: 0 };
        let mut hwo = HWAVEOUT::default();
        if waveOutOpen(Some(&mut hwo), WAVE_MAPPER, &fmt, ev.0 as usize, 0, CALLBACK_EVENT) != 0 { let _ = CloseHandle(ev); return false; }
        let (hdr_sz, cap) = (std::mem::size_of::<WAVEHDR>() as u32, CHUNK_FRAMES * usize::from(ch));
        let (mut bufs, mut hdrs, mut live) = ([Vec::with_capacity(cap), Vec::with_capacity(cap)], [WAVEHDR::default(); 2], [false; 2]);
        let (mut wrote, mut eof, mut aborted) = (false, false, false);
        let stop = || (gen != 0 && ACTIVE_GEN.load(Ordering::Acquire) != gen) || parent.is_some_and(|h| WaitForSingleObject(h, 0) == WAIT_OBJECT_0) || Instant::now() >= deadline;
        let submit = |h: &mut WAVEHDR, pcm: &[i16]| -> bool {
            *h = WAVEHDR { lpData: windows::core::PSTR(pcm.as_ptr() as *mut u8), dwBufferLength: (pcm.len() * 2) as u32, ..Default::default() };
            waveOutPrepareHeader(hwo, h, hdr_sz) == 0 && (waveOutWrite(hwo, h, hdr_sz) == 0 || { let _ = waveOutUnprepareHeader(hwo, h, hdr_sz); false })
        };
        for s in 0..2 {
            if stop() || !fill(&mut bufs[s]) || bufs[s].is_empty() || !submit(&mut hdrs[s], &bufs[s]) { eof = true; break; }
            live[s] = true; wrote = true;
        }
        while live[0] || live[1] {
            if stop() { aborted = true; break; }
            let _ = WaitForSingleObject(ev, 25);
            for s in 0..2 {
                std::sync::atomic::compiler_fence(Ordering::Acquire);
                if !live[s] || (std::ptr::addr_of!(hdrs[s].dwFlags).read_unaligned() & WHDR_DONE) == 0 { continue; }
                let _ = waveOutUnprepareHeader(hwo, &mut hdrs[s], hdr_sz);
                live[s] = false;
                if !eof && !stop() && fill(&mut bufs[s]) && !bufs[s].is_empty() && submit(&mut hdrs[s], &bufs[s]) { live[s] = true; } else { eof = true; }
            }
        }
        if aborted { let _ = waveOutReset(hwo); }
        for s in 0..2 { if live[s] { let _ = waveOutUnprepareHeader(hwo, &mut hdrs[s], hdr_sz); } }
        let _ = waveOutClose(hwo);
        let _ = CloseHandle(ev);
        wrote
    }
}

// ── 短命子进程专用：Windows Media Foundation 流式解码（WAV/MP3/M4A/AAC/FLAC/WMA/OGG） ──

const MF_FIRST_AUDIO: u32 = 0xFFFF_FFFD;
const MF_EOF: u32 = 0x0000_0002;
const MF_MT_MAJOR: GUID = GUID::from_values(0x48eba18e, 0xf8c9, 0x4687, [0xbf, 0x11, 0x0a, 0x74, 0xc9, 0xf9, 0x6a, 0x8f]);
const MF_MT_SUBTYPE: GUID = GUID::from_values(0xf7e34c9a, 0x42e8, 0x4714, [0xb7, 0x4b, 0xcb, 0x29, 0xd7, 0x2c, 0x35, 0xe5]);
const MF_MT_CH: GUID = GUID::from_values(0x37e48bf5, 0x645e, 0x4c5b, [0x89, 0xde, 0xad, 0xa9, 0xe2, 0x9b, 0x69, 0x6a]);
const MF_MT_SR: GUID = GUID::from_values(0x5faeeae7, 0x0290, 0x4c31, [0x9e, 0x8a, 0xc5, 0x34, 0xf6, 0x8d, 0x9d, 0xba]);
const MF_MT_BITS: GUID = GUID::from_values(0xf2deb57f, 0x40fa, 0x4764, [0xaa, 0x33, 0xed, 0x4f, 0x2d, 0x1f, 0xf6, 0x69]);
const MF_AUDIO: GUID = GUID::from_values(0x73647561, 0x0000, 0x0010, [0x80, 0x00, 0x00, 0xaa, 0x00, 0x38, 0x9b, 0x71]);
const MF_PCM: GUID = GUID::from_values(0x00000001, 0x0000, 0x0010, [0x80, 0x00, 0x00, 0xaa, 0x00, 0x38, 0x9b, 0x71]);

#[repr(C)]
struct PropVarI64 { vt: u16, r: [u16; 3], val: i64, pad: u64 }
struct ComObj(*mut c_void);
impl ComObj { #[inline] unsafe fn vtbl(&self, idx: usize) -> *const c_void { *(*(self.0 as *const *const *const c_void)).add(idx) } }
impl Drop for ComObj {
    fn drop(&mut self) { if !self.0.is_null() { unsafe { let rel: unsafe extern "system" fn(*mut c_void) -> u32 = std::mem::transmute(self.vtbl(2)); rel(self.0); } } }
}
macro_rules! com_call {
    ($obj:expr, $idx:expr, fn($($t:ty),*) -> $ret:ty, $($arg:expr),*) => {{
        let f: unsafe extern "system" fn(*mut c_void, $($t),*) -> $ret = std::mem::transmute($obj.vtbl($idx));
        f($obj.0, $($arg),*)
    }};
}

fn play_via_media_foundation(path: &Path, parent_pid: u32, vol: u32, max_secs: u64, looping: bool) -> bool {
    unsafe {
        let _ = CoInitializeEx(None, COINIT_MULTITHREADED);
        let (Ok(mfplat), Ok(mfread)) = (LoadLibraryW(windows::core::w!("mfplat.dll")), LoadLibraryW(windows::core::w!("mfreadwrite.dll"))) else { CoUninitialize(); return false };
        let (Some(p0), Some(p1), Some(p2), Some(p3)) = (
            GetProcAddress(mfplat, windows::core::s!("MFStartup")), GetProcAddress(mfplat, windows::core::s!("MFShutdown")),
            GetProcAddress(mfplat, windows::core::s!("MFCreateMediaType")), GetProcAddress(mfread, windows::core::s!("MFCreateSourceReaderFromURL")),
        ) else { CoUninitialize(); return false };
        let mf_start: unsafe extern "system" fn(u32, u32) -> HRESULT = std::mem::transmute(p0);
        let mf_stop: unsafe extern "system" fn() -> HRESULT = std::mem::transmute(p1);
        let mf_mt: unsafe extern "system" fn(*mut *mut c_void) -> HRESULT = std::mem::transmute(p2);
        let mf_rdr: unsafe extern "system" fn(PCWSTR, *mut c_void, *mut *mut c_void) -> HRESULT = std::mem::transmute(p3);
        if mf_start(0x0002_0070, 0) != S_OK && mf_start(0x0001_0070, 0) != S_OK { CoUninitialize(); return false; }

        let wide: Vec<u16> = path.as_os_str().to_string_lossy().encode_utf16().chain(std::iter::once(0)).collect();
        let open_reader = || -> Option<(ComObj, u32, u16)> {
            let (mut r_raw, mut mt_raw, mut out_raw) = (std::ptr::null_mut(), std::ptr::null_mut(), std::ptr::null_mut());
            if mf_rdr(PCWSTR(wide.as_ptr()), std::ptr::null_mut(), &mut r_raw) != S_OK || r_raw.is_null() { return None; }
            let rdr = ComObj(r_raw);
            if mf_mt(&mut mt_raw) != S_OK || mt_raw.is_null() { return None; }
            let req = ComObj(mt_raw);
            if com_call!(req, 24, fn(*const GUID, *const GUID) -> HRESULT, &MF_MT_MAJOR, &MF_AUDIO) != S_OK
                || com_call!(req, 24, fn(*const GUID, *const GUID) -> HRESULT, &MF_MT_SUBTYPE, &MF_PCM) != S_OK
                || com_call!(req, 21, fn(*const GUID, u32) -> HRESULT, &MF_MT_BITS, 16) != S_OK
                || com_call!(rdr, 7, fn(u32, *mut u32, *mut c_void) -> HRESULT, MF_FIRST_AUDIO, std::ptr::null_mut(), req.0) != S_OK
                || com_call!(rdr, 6, fn(u32, *mut *mut c_void) -> HRESULT, MF_FIRST_AUDIO, &mut out_raw) != S_OK || out_raw.is_null() { return None; }
            let (out_mt, mut sr, mut ch) = (ComObj(out_raw), 0u32, 0u32);
            if com_call!(out_mt, 7, fn(*const GUID, *mut u32) -> HRESULT, &MF_MT_SR, &mut sr) != S_OK
                || com_call!(out_mt, 7, fn(*const GUID, *mut u32) -> HRESULT, &MF_MT_CH, &mut ch) != S_OK
                || !(8000..=192_000).contains(&sr) || ch == 0 || ch > 8 { return None; }
            Some((rdr, sr, ch as u16))
        };

        let parent_h = (parent_pid != 0).then(|| OpenProcess(PROCESS_SYNCHRONIZE, false, parent_pid).ok()).flatten();
        let ok = if let Some((mut rdr, sr, src_ch)) = open_reader() {
            let (out_ch, gain) = (if src_ch == 1 { 1u16 } else { 2u16 }, vol.clamp(0, 100) as f32 / 100.0);
            let (target, mut cur) = (CHUNK_FRAMES * usize::from(out_ch), 0usize);
            let mut pend = Vec::<i16>::with_capacity(target * 2);
            stream_to_waveout(sr, out_ch, 0, parent_h, Instant::now() + Duration::from_secs(max_secs), |dst| {
                dst.clear();
                let mut eof_streak = 0u32;
                while dst.len() < target {
                    if cur < pend.len() {
                        let n = (pend.len() - cur).min(target - dst.len());
                        dst.extend_from_slice(&pend[cur..cur + n]); cur += n;
                        if cur >= pend.len() { pend.clear(); cur = 0; }
                        continue;
                    }
                    let (mut flags, mut s_raw) = (0u32, std::ptr::null_mut());
                    if com_call!(rdr, 9, fn(u32, u32, *mut u32, *mut u32, *mut i64, *mut *mut c_void) -> HRESULT, MF_FIRST_AUDIO, 0, std::ptr::null_mut(), &mut flags, std::ptr::null_mut(), &mut s_raw) != S_OK { break; }
                    if (flags & MF_EOF) != 0 {
                        eof_streak += 1;
                        if !looping || eof_streak > 2 { break; }
                        let (z, pos0) = (GUID::zeroed(), PropVarI64 { vt: 20, r: [0; 3], val: 0, pad: 0 });
                        if com_call!(rdr, 8, fn(*const GUID, *const PropVarI64) -> HRESULT, &z, &pos0) != S_OK {
                            if let Some((nr, _, _)) = open_reader() { rdr = nr; } else { break; }
                        }
                        continue;
                    }
                    if s_raw.is_null() { continue; }
                    eof_streak = 0;
                    let (sample, mut b_raw) = (ComObj(s_raw), std::ptr::null_mut());
                    if com_call!(sample, 41, fn(*mut *mut c_void) -> HRESULT, &mut b_raw) != S_OK || b_raw.is_null() { continue; }
                    let (mbuf, mut ptr, mut len) = (ComObj(b_raw), std::ptr::null(), 0u32);
                    if com_call!(mbuf, 3, fn(*mut *const u8, *mut u32, *mut u32) -> HRESULT, &mut ptr, std::ptr::null_mut(), &mut len) == S_OK && !ptr.is_null() && len >= 2 {
                        for f in std::slice::from_raw_parts(ptr, len as usize).chunks_exact(usize::from(src_ch) * 2) {
                            for c in 0..usize::from(out_ch) {
                                pend.push((f32::from(i16::from_le_bytes([f[c * 2], f[c * 2 + 1]])) * gain).clamp(-32768.0, 32767.0) as i16);
                            }
                        }
                        let _ = com_call!(mbuf, 4, fn() -> HRESULT,);
                    }
                }
                !dst.is_empty()
            })
        } else { false };
        if let Some(h) = parent_h { let _ = CloseHandle(h); }
        let _ = mf_stop();
        CoUninitialize();
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_ringtones_synthesize_audible_monotonic_pcm_and_ext_filter() {
        for &rt in AlarmRingtone::ALL.iter().filter(|&&r| r != AlarmRingtone::Custom) {
            let pcm = synthesize_ringtone_pcm(rt, ALARM_VOLUME_DEFAULT);
            let peak = |v: &[i16]| v.iter().map(|s| s.unsigned_abs()).max().unwrap_or(0);
            assert!(pcm.len() > 60_000 && peak(&pcm) > 12_000, "{rt:?} must be clearly audible");
            assert!(peak(&synthesize_ringtone_pcm(rt, 100)) > peak(&synthesize_ringtone_pcm(rt, 25)) * 2);
        }
        assert!(synthesize_ringtone_pcm(AlarmRingtone::Morning, 0).is_empty());
        assert!(is_supported_audio_path(Path::new("C:/Music/wake.MP3")) && is_supported_audio_path(Path::new("alarm.flac")));
        assert!(!is_supported_audio_path(Path::new("note.txt")));
        assert_eq!(display_custom_audio_name("C:/a/wake.mp3").as_deref(), Some("wake.mp3"));
        assert_eq!(display_custom_audio_name("   "), None);
    }
}
