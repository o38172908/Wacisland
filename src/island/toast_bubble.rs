use std::f32::consts::{PI, TAU};
use std::time::{Duration, Instant};

use windows::Win32::Graphics::Direct2D::Common::{D2D_POINT_2F, D2D_RECT_F};
use windows::Win32::Graphics::Direct2D::{
    ID2D1DeviceContext5, ID2D1SolidColorBrush, D2D1_ELLIPSE, D2D1_ROUNDED_RECT,
};

use crate::gfx::rgba;
use crate::physics::smoothstep;

use super::bridge::BRIDGE_K_DIP;
use super::renderer::Rect;

/// 泡泡完全弹出后与主胶囊之间的悬停净距（DIP）。
pub(crate) const BUBBLE_ATTACH_GAP_DIP: f32 = 8.0;
/// 泡泡弹出果冻形变与初绽虹彩持续时长（秒）。
pub(crate) const BUBBLE_POP_IN_DURATION_S: f32 = 0.52;
/// 泡泡破灭前的瞬时微胀时长（秒），提供临破张力预兆。
pub(crate) const BUBBLE_PRE_POP_S: f32 = 0.060;
/// 泡泡破灭消散动画总时长（秒，含微胀与碎片水滴消散）。
pub(crate) const BUBBLE_BURST_TOTAL_S: f32 = 0.42;
/// 破灭水波环与水滴粒子所需的画布/HRGN 外溢留白（DIP）。
pub(crate) const BUBBLE_BURST_MARGIN_DIP: f32 = 30.0;

const PARTICLE_COUNT: usize = 18;
const FILM_ARC_COUNT: usize = 8;
const PARTICLE_DRAG: f32 = 5.4;

/// 虹彩肥皂泡配色表（冰青、柔蓝、粉紫、珠白）。
const BUBBLE_PALETTE_DARK: [(f32, f32, f32); 4] = [
    (0.56, 0.94, 1.00),
    (0.46, 0.78, 1.00),
    (0.86, 0.66, 1.00),
    (0.95, 0.98, 1.00),
];
const BUBBLE_PALETTE_LIGHT: [(f32, f32, f32); 4] = [
    (0.18, 0.68, 0.96),
    (0.26, 0.54, 0.94),
    (0.66, 0.42, 0.92),
    (0.42, 0.62, 0.86),
];

#[derive(Clone, Copy, Debug)]
struct BubbleParticle {
    x0: f32,
    y0: f32,
    vx: f32,
    vy: f32,
    r0: f32,
    life_s: f32,
    alpha0: f32,
    color_idx: u8,
    hollow: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ToastBubbleBurst {
    pub origin_rect: Rect,
    pub origin_r: f32,
    pub main_rect: Rect,
    pub bottom_anchor: bool,
    pub started_at: Instant,
    particles: [BubbleParticle; PARTICLE_COUNT],
}

#[inline]
fn lerp(a: f32, b: f32, t: f32) -> f32 {
    a + (b - a) * t
}

#[inline]
fn next_u01(state: &mut u32) -> f32 {
    // 确定性 xorshift32，仅在破灭初始化时执行 18 次，零堆分配。
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    (x >> 8) as f32 * (1.0 / 16_777_216.0)
}

/// 沿圆角矩形边界按参数 t ∈ [0, 1) 采样坐标与近似单位外法线。
fn sample_perimeter_point(rect: Rect, radius: f32, t: f32) -> (f32, f32, f32, f32) {
    let hw = (rect.w * 0.5).max(1.0);
    let hh = (rect.h * 0.5).max(1.0);
    let r = radius.min(hw).min(hh).max(0.0);
    let cx = rect.x + hw;
    let cy = rect.y + hh;
    let hx = (hw - r).max(0.0);
    let hy = (hh - r).max(0.0);
    let arc = 0.5 * PI * r;
    let perim = (4.0 * hx + 4.0 * hy + 4.0 * arc).max(1.0);
    let mut d = t.rem_euclid(1.0) * perim;

    if d <= 2.0 * hx {
        return (cx - hx + d, cy - hh, 0.0, -1.0);
    }
    d -= 2.0 * hx;
    if d <= arc && r > 0.0 {
        let ang = -0.5 * PI + d / r;
        let (nx, ny) = (ang.cos(), ang.sin());
        return (cx + hx + r * nx, cy - hy + r * ny, nx, ny);
    }
    d -= arc;
    if d <= 2.0 * hy {
        return (cx + hw, cy - hy + d, 1.0, 0.0);
    }
    d -= 2.0 * hy;
    if d <= arc && r > 0.0 {
        let ang = d / r;
        let (nx, ny) = (ang.cos(), ang.sin());
        return (cx + hx + r * nx, cy + hy + r * ny, nx, ny);
    }
    d -= arc;
    if d <= 2.0 * hx {
        return (cx + hx - d, cy + hh, 0.0, 1.0);
    }
    d -= 2.0 * hx;
    if d <= arc && r > 0.0 {
        let ang = 0.5 * PI + d / r;
        let (nx, ny) = (ang.cos(), ang.sin());
        return (cx - hx + r * nx, cy + hy + r * ny, nx, ny);
    }
    d -= arc;
    if d <= 2.0 * hy {
        return (cx - hw, cy + hy - d, -1.0, 0.0);
    }
    d -= 2.0 * hy;
    let ang = PI + if r > 0.0 { (d / r).min(0.5 * PI) } else { 0.0 };
    let (nx, ny) = (ang.cos(), ang.sin());
    (cx - hx + r * nx, cy - hy + r * ny, nx, ny)
}

/// 泡泡弹出几何：初始呈小圆泡从主岛吹出，经液态拉丝脱离后以果冻弹性回稳。
#[allow(clippy::too_many_arguments)]
pub(crate) fn place_attached_bubble(
    main: Rect,
    aux_w: f32,
    aux_h: f32,
    aux_r: f32,
    progress: f32,
    pop_in_age_s: f32,
    canvas_w: f32,
    canvas_h: f32,
    bottom_anchor: bool,
) -> (Rect, f32, f32) {
    let t_size = progress.clamp(0.0, 1.08);
    let t_pos = progress.clamp(0.0, 1.12);
    let seed = main.h.min(aux_h).max(24.0);
    let w_start = (seed * 1.15).min(aux_w).max(28.0);
    let h_start = (seed * 0.72).min(aux_h).max(20.0);

    let age = pop_in_age_s.max(0.0);
    let jelly = if age < BUBBLE_POP_IN_DURATION_S {
        let env = (-6.8 * age).exp() * smoothstep(0.0, 0.045, age);
        let wave = -(age * 20.5).cos();
        wave * env * 0.055
    } else {
        0.0
    };

    let base_w = lerp(w_start, aux_w, t_size.min(1.0)) * (1.0 + jelly);
    let base_h = lerp(h_start, aux_h, t_size.min(1.0)) * (1.0 - jelly * 0.85);
    let w = base_w.clamp(28.0, (canvas_w - 8.0).max(28.0));
    let h = base_h.clamp(20.0, (canvas_h - 8.0).max(20.0));
    let round_boost = 1.0 - smoothstep(0.45, 0.90, progress);
    let r = aux_r
        .max(h * 0.5 * round_boost)
        .min(w * 0.5)
        .min(h * 0.5)
        .max(8.0);

    let max_x = (canvas_w - 4.0 - w).max(4.0);
    let x = (main.x + (main.w - w) * 0.5).clamp(4.0, max_x);
    let (start_y, final_y) = if bottom_anchor {
        (main.y - h * 0.50, main.y - h - BUBBLE_ATTACH_GAP_DIP)
    } else {
        (main.y + main.h - h * 0.50, main.y + main.h + BUBBLE_ATTACH_GAP_DIP)
    };
    let max_y = (canvas_h - 4.0 - h).max(4.0);
    let y = (start_y + (final_y - start_y) * t_pos).clamp(4.0, max_y);

    let gap = if bottom_anchor {
        main.y - (y + h)
    } else {
        y - (main.y + main.h)
    };
    // 吹出中段短暂拉丝，接近就位时平滑收细并完全脱离为独立悬停泡泡。
    let grow = smoothstep(-10.0, 2.0, gap);
    let detach = 1.0 - smoothstep(0.68, 0.93, progress);
    let bridge_k = grow * detach * BRIDGE_K_DIP;
    (Rect { x, y, w, h }, r, bridge_k)
}

impl ToastBubbleBurst {
    pub(crate) fn new(
        origin_rect: Rect,
        origin_r: f32,
        main_rect: Rect,
        bottom_anchor: bool,
        now: Instant,
        seed_bits: u32,
    ) -> Self {
        let mut rng = seed_bits ^ origin_rect.w.to_bits().rotate_left(7) ^ 0x9E37_79B9;
        if rng == 0 {
            rng = 0x517C_C1B7;
        }
        let cx = origin_rect.x + origin_rect.w * 0.5;
        let cy = origin_rect.y + origin_rect.h * 0.5;
        let away_y = if bottom_anchor { -1.0 } else { 1.0 };

        let particles = std::array::from_fn(|i| {
            let jitter = (next_u01(&mut rng) - 0.5) * 0.045;
            let (x0, y0, nx, ny, speed_scale) = if i < 14 {
                let u = (i as f32 + 0.5) / 14.0 + jitter;
                let (px, py, nx, ny) = sample_perimeter_point(origin_rect, origin_r, u);
                (px, py, nx, ny, 1.0)
            } else {
                // 4 颗内侧微泡在破开瞬间由泡泡表面中部散开，增强体积消散感。
                let k = (i - 14) as f32;
                let fx = -0.34 + 0.227 * k + (next_u01(&mut rng) - 0.5) * 0.08;
                let fy = (next_u01(&mut rng) - 0.5) * 0.36;
                let px = cx + origin_rect.w * fx;
                let py = cy + origin_rect.h * fy;
                let dx = px - cx;
                let dy = py - cy + away_y * 4.0;
                let len = dx.hypot(dy).max(1.0);
                (px, py, dx / len, dy / len, 0.68)
            };

            // 靠近主胶囊一侧的法向速度温和偏转，避免粒子窜入主条文字区域。
            let toward_main = (ny * -away_y).max(0.0);
            let mut dir_x = nx + (next_u01(&mut rng) - 0.5) * 0.42;
            let mut dir_y = ny * (1.0 - 0.65 * toward_main)
                + away_y * (0.14 + 0.22 * toward_main)
                + (next_u01(&mut rng) - 0.5) * 0.25;
            let len = dir_x.hypot(dir_y).max(0.001);
            dir_x /= len;
            dir_y /= len;

            let speed = (58.0 + next_u01(&mut rng) * 76.0) * speed_scale;
            let r0 = 1.65 + next_u01(&mut rng) * 3.15;
            let life_s = 0.21 + next_u01(&mut rng) * 0.14;
            let alpha0 = 0.72 + next_u01(&mut rng) * 0.24;
            let color_idx = ((i + (next_u01(&mut rng) * 4.0) as usize) & 3) as u8;
            let hollow = r0 >= 2.75 || (i % 3 == 0);
            BubbleParticle {
                x0,
                y0,
                vx: dir_x * speed,
                vy: dir_y * speed,
                r0,
                life_s,
                alpha0,
                color_idx,
                hollow,
            }
        });

        Self {
            origin_rect,
            origin_r,
            main_rect,
            bottom_anchor,
            started_at: now,
            particles,
        }
    }

    pub(crate) fn elapsed_s(&self, now: Instant) -> f32 {
        now.saturating_duration_since(self.started_at).as_secs_f32()
    }

    pub(crate) fn is_finished(&self, now: Instant) -> bool {
        self.elapsed_s(now) >= BUBBLE_BURST_TOTAL_S
    }

    /// 临破微胀阶段返回膨胀后的胶囊几何与进度 t ∈ [0, 1]；破开后返回 None。
    pub(crate) fn pre_pop_shape(&self, elapsed_s: f32) -> Option<(Rect, f32, f32)> {
        if !(0.0..BUBBLE_PRE_POP_S).contains(&elapsed_s) {
            return None;
        }
        let u = (elapsed_s / BUBBLE_PRE_POP_S).clamp(0.0, 1.0);
        let ease = u * u;
        let w = self.origin_rect.w * (1.0 + 0.055 * ease);
        let h = self.origin_rect.h * (1.0 + 0.085 * ease);
        let cx = self.origin_rect.x + self.origin_rect.w * 0.5;
        let cy = self.origin_rect.y + self.origin_rect.h * 0.5;
        let rect = Rect {
            x: cx - w * 0.5,
            y: cy - h * 0.5,
            w,
            h,
        };
        let r = (self.origin_r * (1.0 + 0.085 * ease))
            .min(w * 0.5)
            .min(h * 0.5);
        Some((rect, r, u))
    }

    /// 若新通知抵达时仍处于临破微胀期，立即进入纯粒子消散态避免与新附着卡片冲突。
    pub(crate) fn skip_pre_pop(&mut self, now: Instant) {
        if self.elapsed_s(now) < BUBBLE_PRE_POP_S {
            let shift = Duration::from_secs_f32(BUBBLE_PRE_POP_S + 0.001);
            if let Some(earlier) = now.checked_sub(shift) {
                self.started_at = earlier;
            }
        }
    }
}

/// 在附着泡泡卡片上叠加轻盈虹彩薄膜描边与顶部反光高光（零额外 GPU 资源）。
pub(crate) fn draw_bubble_sheen(
    dc: &ID2D1DeviceContext5,
    brush: &ID2D1SolidColorBrush,
    rect: Rect,
    radius: f32,
    pop_in_age_s: f32,
    pre_pop_t: f32,
    is_dark: bool,
) {
    if rect.w < 20.0 || rect.h < 14.0 {
        return;
    }
    let burst_flash = (1.0 - smoothstep(0.0, BUBBLE_POP_IN_DURATION_S, pop_in_age_s))
        .max(pre_pop_t);
    let rim_gain = if is_dark { 1.0 } else { 0.82 };
    let base_alpha = (0.22 + 0.36 * burst_flash) * rim_gain;
    let r = radius.min(rect.w * 0.5).min(rect.h * 0.5).max(4.0);
    let palette = if is_dark {
        &BUBBLE_PALETTE_DARK
    } else {
        &BUBBLE_PALETTE_LIGHT
    };

    unsafe {
        // 错位双色细膜描边：上沿冰青、下沿粉紫，呈现柔和肥皂泡干涉感。
        let top_rr = D2D1_ROUNDED_RECT {
            rect: D2D_RECT_F {
                left: rect.x + 0.8,
                top: rect.y + 0.6,
                right: rect.x + rect.w - 0.8,
                bottom: rect.y + rect.h - 1.2,
            },
            radiusX: (r - 0.8).max(2.0),
            radiusY: (r - 0.8).max(2.0),
        };
        let (cr, cg, cb) = palette[0];
        brush.SetColor(&rgba(cr, cg, cb, base_alpha));
        dc.DrawRoundedRectangle(&top_rr, brush, 1.05 + 0.45 * pre_pop_t, None);

        let bot_rr = D2D1_ROUNDED_RECT {
            rect: D2D_RECT_F {
                left: rect.x + 1.1,
                top: rect.y + 1.3,
                right: rect.x + rect.w - 1.1,
                bottom: rect.y + rect.h - 0.6,
            },
            radiusX: (r - 1.0).max(2.0),
            radiusY: (r - 1.0).max(2.0),
        };
        let (vr, vg, vb) = palette[2];
        brush.SetColor(&rgba(vr, vg, vb, base_alpha * 0.82));
        dc.DrawRoundedRectangle(&bot_rr, brush, 0.95 + 0.35 * pre_pop_t, None);

        // 顶部左侧精致泡泡反光光斑（长短双点），不侵占文字区域。
        let glint_alpha = (0.28 + 0.34 * burst_flash) * if is_dark { 1.0 } else { 0.72 };
        let glint_x = rect.x + (r * 0.72).clamp(12.0, 24.0);
        let glint_y = rect.y + 2.8;
        let glint_w = (rect.w * 0.14).clamp(14.0, 34.0);
        if glint_x + glint_w + 10.0 < rect.x + rect.w - 10.0 {
            brush.SetColor(&rgba(1.0, 1.0, 1.0, glint_alpha));
            dc.FillRoundedRectangle(
                &D2D1_ROUNDED_RECT {
                    rect: D2D_RECT_F {
                        left: glint_x,
                        top: glint_y,
                        right: glint_x + glint_w,
                        bottom: glint_y + 2.1,
                    },
                    radiusX: 1.05,
                    radiusY: 1.05,
                },
                brush,
            );
            dc.FillEllipse(
                &D2D1_ELLIPSE {
                    point: D2D_POINT_2F {
                        x: glint_x + glint_w + 4.8,
                        y: glint_y + 1.05,
                    },
                    radiusX: 1.35,
                    radiusY: 1.05,
                },
                brush,
            );
        }
    }
}

/// 在裁切层之外绘制泡泡破灭瞬间的碎膜弧、扩散水波环与微泡水滴消散。
pub(crate) fn draw_bubble_burst(
    dc: &ID2D1DeviceContext5,
    brush: &ID2D1SolidColorBrush,
    burst: &ToastBubbleBurst,
    elapsed_s: f32,
    is_dark: bool,
) {
    let bt = elapsed_s - BUBBLE_PRE_POP_S;
    let burst_dur = (BUBBLE_BURST_TOTAL_S - BUBBLE_PRE_POP_S).max(0.05);
    if bt < 0.0 || bt >= burst_dur {
        return;
    }
    let t = (bt / burst_dur).clamp(0.0, 1.0);
    let rect = burst.origin_rect;
    let r0 = burst.origin_r.min(rect.w * 0.5).min(rect.h * 0.5).max(4.0);
    let palette = if is_dark {
        &BUBBLE_PALETTE_DARK
    } else {
        &BUBBLE_PALETTE_LIGHT
    };
    let vis = if is_dark { 1.0 } else { 0.88 };

    unsafe {
        // 1. 极短暂中心膜裂薄雾闪光，平滑衔接实体消失瞬间。
        if t < 0.24 {
            let u = t / 0.24;
            let expand = u * 6.5;
            let alpha = (1.0 - u) * (1.0 - u) * 0.22 * vis;
            let (mr, mg, mb) = palette[3];
            brush.SetColor(&rgba(mr, mg, mb, alpha));
            dc.FillRoundedRectangle(
                &D2D1_ROUNDED_RECT {
                    rect: D2D_RECT_F {
                        left: rect.x - expand,
                        top: rect.y - expand,
                        right: rect.x + rect.w + expand,
                        bottom: rect.y + rect.h + expand,
                    },
                    radiusX: r0 + expand,
                    radiusY: r0 + expand,
                },
                brush,
            );
        }

        // 2. 8 段碎裂薄膜弧沿法线迅速外弹并收缩消失。
        if t < 0.44 {
            let u = t / 0.44;
            let ease = 1.0 - (1.0 - u) * (1.0 - u);
            let push = ease * 13.0;
            let seg_half = (1.0 - 0.72 * ease) * 0.036;
            let stroke_w = lerp(1.9, 0.45, ease);
            let alpha = (1.0 - u).powf(1.5) * 0.68 * vis;
            for i in 0..FILM_ARC_COUNT {
                let center_u = (i as f32 + 0.5) / FILM_ARC_COUNT as f32;
                let (x1, y1, nx1, ny1) = sample_perimeter_point(rect, r0, center_u - seg_half);
                let (x2, y2, nx2, ny2) = sample_perimeter_point(rect, r0, center_u + seg_half);
                let p1 = D2D_POINT_2F { x: x1 + nx1 * push, y: y1 + ny1 * push };
                let p2 = D2D_POINT_2F { x: x2 + nx2 * push, y: y2 + ny2 * push };
                if burst.main_rect.contains(0.5 * (p1.x + p2.x), 0.5 * (p1.y + p2.y)) {
                    continue;
                }
                let (cr, cg, cb) = palette[i & 3];
                brush.SetColor(&rgba(cr, cg, cb, alpha));
                dc.DrawLine(p1, p2, brush, stroke_w, None);
            }
        }

        // 3. 柔和气压扩散水波环。
        if t < 0.68 {
            let u = t / 0.68;
            let ease = 1.0 - (1.0 - u).powi(3);
            let expand = ease * 19.0;
            let stroke_w = lerp(1.55, 0.30, u);
            let alpha = (1.0 - u) * (1.0 - u) * 0.44 * vis;
            let (cr, cg, cb) = palette[0];
            brush.SetColor(&rgba(cr, cg, cb, alpha));
            dc.DrawRoundedRectangle(
                &D2D1_ROUNDED_RECT {
                    rect: D2D_RECT_F {
                        left: rect.x - expand,
                        top: rect.y - expand,
                        right: rect.x + rect.w + expand,
                        bottom: rect.y + rect.h + expand,
                    },
                    radiusX: r0 + expand,
                    radiusY: r0 + expand,
                },
                brush,
                stroke_w,
                None,
            );
        }

        // 4. 18 颗解析阻尼微泡与水滴粒子（零每帧堆分配，高帧率轨迹一致）。
        let drag_disp = (1.0 - (-PARTICLE_DRAG * bt).exp()) / PARTICLE_DRAG;
        let gravity = if burst.bottom_anchor { -24.0 } else { 28.0 };
        for p in &burst.particles {
            let lt = bt / p.life_s;
            if lt >= 1.0 {
                continue;
            }
            let px = p.x0 + p.vx * drag_disp;
            let py = p.y0 + p.vy * drag_disp + 0.5 * gravity * bt * bt;
            if burst.main_rect.contains(px, py) {
                continue;
            }
            let pr = p.r0 * (1.0 + 0.16 * (lt * PI).sin()) * (1.0 - lt * lt);
            if pr <= 0.25 {
                continue;
            }
            let alpha = (1.0 - lt).powf(1.55) * p.alpha0 * vis;
            let (cr, cg, cb) = palette[(p.color_idx as usize) & 3];
            let center = D2D_POINT_2F { x: px, y: py };
            if p.hollow {
                brush.SetColor(&rgba(cr, cg, cb, alpha * 0.90));
                dc.DrawEllipse(
                    &D2D1_ELLIPSE { point: center, radiusX: pr, radiusY: pr },
                    brush,
                    (0.95 * (1.0 - 0.35 * lt)).max(0.45),
                    None,
                );
                if pr >= 1.5 {
                    let glint_r = (pr * 0.26).max(0.45);
                    let ang = -0.75 * PI + lt * TAU * 0.05;
                    brush.SetColor(&rgba(1.0, 1.0, 1.0, alpha * 0.85));
                    dc.FillEllipse(
                        &D2D1_ELLIPSE {
                            point: D2D_POINT_2F {
                                x: px + pr * 0.42 * ang.cos(),
                                y: py + pr * 0.42 * ang.sin(),
                            },
                            radiusX: glint_r,
                            radiusY: glint_r,
                        },
                        brush,
                    );
                }
            } else {
                brush.SetColor(&rgba(cr, cg, cb, alpha * 0.85));
                dc.FillEllipse(
                    &D2D1_ELLIPSE { point: center, radiusX: pr, radiusY: pr },
                    brush,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bubble_pop_in_inflates_detaches_and_settles() {
        let main = Rect { x: 240.0, y: 8.0, w: 260.0, h: 34.0 };
        let (_, _, k_zero) =
            place_attached_bubble(main, 340.0, 54.0, 27.0, 0.0, 0.0, 760.0, 260.0, false);
        assert_eq!(k_zero, 0.0, "hidden start state must not bulge liquid bridge");

        let (early, r_early, k_early) =
            place_attached_bubble(main, 340.0, 54.0, 27.0, 0.55, 0.08, 760.0, 260.0, false);
        assert!(early.w < 260.0, "initial bubble should inflate from a compact droplet");
        assert!(r_early >= early.h * 0.45);
        assert!(k_early > 4.0, "bubble should pull a liquid neck while detaching, got {k_early}");

        let (settled, r_settled, k_settled) =
            place_attached_bubble(main, 340.0, 54.0, 27.0, 1.0, 0.80, 760.0, 260.0, false);
        assert!((settled.w - 340.0).abs() < 0.01);
        assert!((settled.h - 54.0).abs() < 0.01);
        assert!((settled.y - (main.y + main.h + BUBBLE_ATTACH_GAP_DIP)).abs() < 0.01);
        assert!((r_settled - 27.0).abs() < 0.01);
        assert_eq!(k_settled, 0.0, "settled bubble should float detached below main pill");
    }

    #[test]
    fn bubble_burst_swells_then_pops_and_expires() {
        let now = Instant::now();
        let main = Rect { x: 240.0, y: 8.0, w: 260.0, h: 34.0 };
        let origin = Rect { x: 200.0, y: 50.0, w: 340.0, h: 54.0 };
        let mut burst = ToastBubbleBurst::new(origin, 27.0, main, false, now, 42);

        let (swollen, r_swell, u) = burst.pre_pop_shape(BUBBLE_PRE_POP_S * 0.75).unwrap();
        assert!(swollen.w > origin.w && swollen.h > origin.h);
        assert!(r_swell >= 27.0 && u > 0.5);
        assert!(burst.pre_pop_shape(BUBBLE_PRE_POP_S + 0.005).is_none());
        assert!(!burst.is_finished(now + Duration::from_millis(120)));
        assert!(burst.is_finished(now + Duration::from_secs_f32(BUBBLE_BURST_TOTAL_S + 0.01)));
        assert!(burst.particles.iter().all(|p| p.r0 > 1.0 && p.life_s > 0.15));

        burst.skip_pre_pop(now + Duration::from_millis(10));
        assert!(burst.pre_pop_shape(burst.elapsed_s(now + Duration::from_millis(10))).is_none());
    }
}
