//! Deterministic `60 Hz` Q16.16 fixed-point physics engine (`0` floats anywhere!).
//!
//! Every tick advances `(x, y, vy)` in exact signed 32-bit Q16.16 tile coordinates,
//! processes all 5 dungeon tile dynamics (Obsidian pillars/spikes, Thermal Updraft/Downdraft,
//! Crumbling Ash countdown collapse, `DRGLINK` Wormhole Portal momentum-preserving teleport,
//! Treasure Crystal pickup + Exit Gate clear), records the 1-bit `flap` input into the
//! deterministic input tape, and emits a per-tick `TickTransition` witness for causal VOLE!

use dsig_field::keccak::TurboShake256;

use crate::dungeon::{DungeonGrid, GRID_CELLS, GRID_H, GRID_W, TS256_DOMAIN, TileKind};

/// 1.0 tile in Q16.16 fixed-point units (`65_536`).
pub const ONE_Q16: i32 = 1 << 16;
/// Deterministic horizontal speed: `4369 / 65536 ~= 1/15` tile/tick (`4.0` tiles/sec at `60 Hz`).
pub const VX_Q16: i32 = 4_369;
/// Deterministic downward gravity per `16.66 ms` tick.
pub const GRAVITY_Q16: i32 = 540;
/// Crisp upward flap velocity impulse (`-8400` Q16.16 tiles/tick).
pub const FLAP_VY_Q16: i32 = -8_400;
/// Terminal downward velocity clamp.
pub const MAX_FALL_VY_Q16: i32 = 13_500;
/// Terminal upward velocity clamp.
pub const MAX_RISE_VY_Q16: i32 = -13_500;
/// Thermal Updraft acceleration per tick (gentle buoyant `-140` net upward lift over gravity!).
pub const WIND_UPDRAFT_Q16: i32 = -680;
/// Thermal Downdraft acceleration per tick.
pub const WIND_DOWNDRAFT_Q16: i32 = 460;
/// Forgiving hitbox half-width in Q16.16 (`~0.24` tile).
pub const HITBOX_HALF_W_Q16: i32 = 15_700;
/// Forgiving hitbox half-height in Q16.16 (`~0.23` tile).
pub const HITBOX_HALF_H_Q16: i32 = 15_000;
/// Starting position (`x = 2.5`, `y = 6.0` tiles).
pub const START_X_Q16: i32 = (2 << 16) + (1 << 15);
pub const START_Y_Q16: i32 = 6 << 16;
/// Proximity distance in columns ahead of player at which Crumbling Ash tiles begin cracking.
pub const ASH_PROXIMITY_COLS: i32 = 3;
/// Ticks (`0.55 s` at `60 Hz`) from first crack to collapse of a Crumbling Ash tile.
pub const ASH_COLLAPSE_TICKS: u16 = 33;
/// Portal re-entry cooldown in ticks (`0.40 s`).
pub const PORTAL_COOLDOWN_TICKS: u8 = 24;

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunStatus {
    Ready = 0,
    Running = 1,
    Cleared = 2,
    Dead = 3,
}

/// Bitflags for visual/audio effects emitted during a single 60 Hz tick.
pub const EVT_FLAP: u32 = 1 << 0;
pub const EVT_UPDRAFT: u32 = 1 << 1;
pub const EVT_DOWNDRAFT: u32 = 1 << 2;
pub const EVT_ASH_CRACK: u32 = 1 << 3;
pub const EVT_ASH_COLLAPSE: u32 = 1 << 4;
pub const EVT_PORTAL_WARP: u32 = 1 << 5;
pub const EVT_CRYSTAL: u32 = 1 << 6;
pub const EVT_CLEAR: u32 = 1 << 7;
pub const EVT_CRASH: u32 = 1 << 8;

/// Exact witness of one deterministic Q16.16 60 Hz physics transition, consumed directly
/// by the per-frame `Rmfe96_320` causal VOLE prover/verifier!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TickTransition {
    pub tick: u64,
    pub flap: u8,
    pub in_updraft: u8,
    pub in_downdraft: u8,
    pub vy_prev: i32,
    pub vy_base: i32,
    pub accel: i32,
    pub vy_unclamped: i32,
    pub clamp_hi: u8,
    pub clamp_lo: u8,
    pub delta_vy: i32,
    pub vy_next: i32,
    pub y_prev: i32,
    pub y_integrated: i32,
    pub dy_applied: i32,
    pub y_next: i32,
    pub x_prev: i32,
    pub x_integrated: i32,
    pub dx_applied: i32,
    pub x_next: i32,
    pub warp_active: u8,
    pub warp_dest_x: i32,
    pub warp_dest_y: i32,
    pub hit_crystal: u8,
    pub hit_clear: u8,
    pub hit_crash: u8,
    pub col_gained: u32,
    pub score_prev: u32,
    pub score_next: u32,
    pub events: u32,
    pub prev_status: RunStatus,
    pub status: RunStatus,
    pub prev_state_digest: [u8; 32],
    pub state_digest: [u8; 32],
}

/// Deterministic Q16.16 game engine state (0 floats!).
#[derive(Clone, Debug)]
pub struct PhysicsState {
    pub tick: u64,
    pub x_q16: i32,
    pub y_q16: i32,
    pub vy_q16: i32,
    pub status: RunStatus,
    pub score: u32,
    pub crystals_collected: u32,
    pub portals_used: u32,
    pub ash_collapsed: u32,
    pub max_col_reached: u32,
    pub portal_cooldown: u8,
    pub last_events: u32,
    pub last_warp_from: (i32, i32),
    pub last_warp_to: (i32, i32),
    /// Per-cell ash timer: `0` = intact, `1..ASH_COLLAPSE_TICKS` = cracking, `>= ASH_COLLAPSE_TICKS` = collapsed!
    pub ash_timers: [u16; GRID_CELLS],
    /// Bitset of collected crystal cells (`768` bits = `12` `u64` words).
    pub collected_crystals: [u64; GRID_CELLS / 64],
    /// Packed 1-bit-per-tick deterministic flap input tape (`bit t` of word `t >> 6`).
    pub input_tape: Vec<u64>,
    /// Running TurboSHAKE256 digest of `(tick, x, y, vy, score, status, flap)`.
    pub state_digest: [u8; 32],
}

impl PhysicsState {
    pub fn new(dungeon_root: &[u8; 32]) -> Self {
        let mut s = Self {
            tick: 0,
            x_q16: START_X_Q16,
            y_q16: START_Y_Q16,
            vy_q16: 0,
            status: RunStatus::Running,
            score: 0,
            crystals_collected: 0,
            portals_used: 0,
            ash_collapsed: 0,
            max_col_reached: (START_X_Q16 >> 16) as u32,
            portal_cooldown: 0,
            last_events: 0,
            last_warp_from: (0, 0),
            last_warp_to: (0, 0),
            ash_timers: [0u16; GRID_CELLS],
            collected_crystals: [0u64; GRID_CELLS / 64],
            input_tape: Vec::with_capacity(64),
            state_digest: [0u8; 32],
        };
        s.state_digest = compute_genesis_digest(dungeon_root);
        s
    }

    #[inline]
    pub fn player_col(&self) -> usize {
        (self.x_q16 >> 16).clamp(0, (GRID_W - 1) as i32) as usize
    }

    #[inline]
    pub fn is_crystal_collected(&self, col: usize, row: usize) -> bool {
        let idx = col * GRID_H + row;
        ((self.collected_crystals[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    fn mark_crystal_collected(&mut self, col: usize, row: usize) {
        let idx = col * GRID_H + row;
        self.collected_crystals[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn is_ash_collapsed(&self, col: usize, row: usize) -> bool {
        self.ash_timers[col * GRID_H + row] >= ASH_COLLAPSE_TICKS
    }

    /// Canonical 32-byte `TurboSHAKE256` commitment to the exact recorded 1-bit input tape,
    /// tick count, and final deterministic physics state.
    pub fn input_tape_commit(&self, dungeon_root: &[u8; 32]) -> [u8; 32] {
        let mut h = TurboShake256::new(TS256_DOMAIN);
        h.absorb(b"FLAPPY_DREGGON/TAPE/v1");
        h.absorb(dungeon_root);
        h.absorb_u64(self.tick);
        for &w in &self.input_tape {
            h.absorb_u64(w);
        }
        h.absorb_u32(self.x_q16 as u32);
        h.absorb_u32(self.y_q16 as u32);
        h.absorb_u32(self.vy_q16 as u32);
        h.absorb_u32(self.score);
        h.absorb(&[self.status as u8]);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }

    /// Advance the deterministic Q16.16 simulation by exactly 1 tick (`16.6667 ms`).
    pub fn step(&mut self, grid: &DungeonGrid, flap: bool) -> Option<TickTransition> {
        if self.status != RunStatus::Running {
            return None;
        }
        let seq = self.tick;
        let flap_bit = u8::from(flap);

        // Record 1-bit flap into packed input tape.
        let word_idx = (seq >> 6) as usize;
        if word_idx >= self.input_tape.len() {
            self.input_tape.resize(word_idx + 1, 0);
        }
        if flap {
            self.input_tape[word_idx] |= 1u64 << (seq & 63);
        }

        let vy_prev = self.vy_q16;
        let y_prev = self.y_q16;
        let x_prev = self.x_q16;
        let score_prev = self.score;
        let prev_status = self.status;
        let prev_state_digest = self.state_digest;
        let mut events = if flap { EVT_FLAP } else { 0 };

        // 1. Flap impulse + gravity + thermal wind fields.
        let vy_base = if flap { FLAP_VY_Q16 } else { vy_prev };
        let mut accel = GRAVITY_Q16;

        let (in_updraft, in_downdraft) = self.sample_wind_overlap(grid);
        if in_updraft {
            accel += WIND_UPDRAFT_Q16;
            events |= EVT_UPDRAFT;
        }
        if in_downdraft {
            accel += WIND_DOWNDRAFT_Q16;
            events |= EVT_DOWNDRAFT;
        }

        let vy_unclamped = vy_base.saturating_add(accel);
        let clamp_hi = u8::from(vy_unclamped > MAX_FALL_VY_Q16);
        let clamp_lo = u8::from(vy_unclamped < MAX_RISE_VY_Q16);
        let vy_next = vy_unclamped.clamp(MAX_RISE_VY_Q16, MAX_FALL_VY_Q16);
        let delta_vy = vy_next.wrapping_sub(vy_base);

        // 2. Integrate position.
        let x_integrated = x_prev.saturating_add(VX_Q16);
        let y_integrated = y_prev.saturating_add(vy_next);
        let mut x_next = x_integrated;
        let mut y_next = y_integrated;

        self.vy_q16 = vy_next;
        self.x_q16 = x_next;
        self.y_q16 = y_next;

        // 3. Crumbling Ash proximity trigger & countdown update.
        let cur_col = (x_next >> 16).clamp(0, (GRID_W - 1) as i32);
        let trigger_max = (cur_col + ASH_PROXIMITY_COLS).min((GRID_W - 1) as i32) as usize;
        let trigger_min = (cur_col - 2).max(0) as usize;
        for c in 0..GRID_W {
            for r in 0..GRID_H {
                if grid.get(c, r) == TileKind::CrumblingAsh {
                    let idx = c * GRID_H + r;
                    let t = self.ash_timers[idx];
                    if t > 0 && t < ASH_COLLAPSE_TICKS {
                        let nt = t + 1;
                        self.ash_timers[idx] = nt;
                        if nt == ASH_COLLAPSE_TICKS {
                            self.ash_collapsed += 1;
                            events |= EVT_ASH_COLLAPSE;
                        }
                    } else if t == 0 && c >= trigger_min && c <= trigger_max {
                        self.ash_timers[idx] = 1;
                        events |= EVT_ASH_CRACK;
                    }
                }
            }
        }

        let mut hit_crystal = 0u8;
        let mut warp_active = 0u8;
        let mut warp_dest_x = 0i32;
        let mut warp_dest_y = 0i32;
        let mut hit_clear_flag = 0u8;
        let mut hit_crash_flag = 0u8;

        // 4. Bounds check (ceiling / floor).
        if y_next - HITBOX_HALF_H_Q16 < 0 || y_next + HITBOX_HALF_H_Q16 >= (GRID_H as i32) * ONE_Q16 {
            self.status = RunStatus::Dead;
            hit_crash_flag = 1;
            events |= EVT_CRASH;
        }

        // 5. Tile interactions & collisions across hitbox AABB.
        if self.status == RunStatus::Running {
            let min_c = ((x_next - HITBOX_HALF_W_Q16) >> 16).clamp(0, (GRID_W - 1) as i32) as usize;
            let max_c = ((x_next + HITBOX_HALF_W_Q16) >> 16).clamp(0, (GRID_W - 1) as i32) as usize;
            let min_r = ((y_next - HITBOX_HALF_H_Q16) >> 16).clamp(0, (GRID_H - 1) as i32) as usize;
            let max_r = ((y_next + HITBOX_HALF_H_Q16) >> 16).clamp(0, (GRID_H - 1) as i32) as usize;

            let mut warp_dest: Option<(usize, usize)> = None;
            let mut hit_exit = false;
            let mut hit_fatal = false;

            for c in min_c..=max_c {
                for r in min_r..=max_r {
                    match grid.get(c, r) {
                        TileKind::Crystal => {
                            if !self.is_crystal_collected(c, r) {
                                self.mark_crystal_collected(c, r);
                                self.crystals_collected += 1;
                                hit_crystal = hit_crystal.saturating_add(1);
                                self.score = self.score.saturating_add(100);
                                events |= EVT_CRYSTAL;
                            }
                        }
                        TileKind::PortalAIn => {
                            if self.portal_cooldown == 0 && warp_dest.is_none() {
                                warp_dest = grid.find_tile(TileKind::PortalAOut);
                            }
                        }
                        TileKind::PortalBIn => {
                            if self.portal_cooldown == 0 && warp_dest.is_none() {
                                warp_dest = grid.find_tile(TileKind::PortalBOut);
                            }
                        }
                        TileKind::ExitGate => {
                            hit_exit = true;
                        }
                        TileKind::Obsidian => {
                            hit_fatal = true;
                        }
                        TileKind::CrumblingAsh => {
                            if !self.is_ash_collapsed(c, r) {
                                hit_fatal = true;
                            }
                        }
                        _ => {}
                    }
                }
            }

            if let Some((dc, dr)) = warp_dest {
                self.last_warp_from = (x_next, y_next);
                x_next = ((dc as i32) << 16) + (ONE_Q16 / 2);
                y_next = ((dr as i32) << 16) + (ONE_Q16 / 2);
                warp_active = 1;
                warp_dest_x = x_next;
                warp_dest_y = y_next;
                self.x_q16 = x_next;
                self.y_q16 = y_next;
                self.last_warp_to = (x_next, y_next);
                self.portal_cooldown = PORTAL_COOLDOWN_TICKS;
                self.portals_used += 1;
                self.score = self.score.saturating_add(50);
                events |= EVT_PORTAL_WARP;
                // Momentum `vy_q16` is intentionally preserved across DRGLINK wormholes!
            } else if hit_exit {
                self.status = RunStatus::Cleared;
                hit_clear_flag = 1;
                self.score = self.score.saturating_add(500);
                events |= EVT_CLEAR;
            } else if hit_fatal {
                self.status = RunStatus::Dead;
                hit_crash_flag = 1;
                events |= EVT_CRASH;
            }
        }

        // 6. Monotonic forward progress score (+2 per newly cleared column) + end-of-map clear.
        let new_col = (x_next >> 16).clamp(0, (GRID_W - 1) as i32) as u32;
        let mut col_gained = 0u32;
        if new_col > self.max_col_reached && self.status != RunStatus::Dead {
            col_gained = new_col - self.max_col_reached;
            self.max_col_reached = new_col;
            self.score = self.score.saturating_add(col_gained * 2);
        }
        if self.status == RunStatus::Running && x_next >= ((GRID_W as i32 - 1) << 16) {
            self.status = RunStatus::Cleared;
            hit_clear_flag = 1;
            self.score = self.score.saturating_add(500);
            events |= EVT_CLEAR;
        }

        self.portal_cooldown = self.portal_cooldown.saturating_sub(1);
        self.last_events = events;
        self.tick = seq + 1;

        let dx_applied = x_next.wrapping_sub(x_prev);
        let dy_applied = y_next.wrapping_sub(y_prev);

        // 7. Chain deterministic per-tick state digest.
        self.state_digest = compute_tick_state_digest(
            &prev_state_digest,
            seq,
            flap_bit,
            self.status,
            x_next,
            y_next,
            vy_next,
            self.score,
            events,
        );

        Some(TickTransition {
            tick: seq,
            flap: flap_bit,
            in_updraft: u8::from(in_updraft),
            in_downdraft: u8::from(in_downdraft),
            vy_prev,
            vy_base,
            accel,
            vy_unclamped,
            clamp_hi,
            clamp_lo,
            delta_vy,
            vy_next,
            y_prev,
            y_integrated,
            dy_applied,
            y_next,
            x_prev,
            x_integrated,
            dx_applied,
            x_next,
            warp_active,
            warp_dest_x,
            warp_dest_y,
            hit_crystal,
            hit_clear: hit_clear_flag,
            hit_crash: hit_crash_flag,
            col_gained,
            score_prev,
            score_next: self.score,
            events,
            prev_status,
            status: self.status,
            prev_state_digest,
            state_digest: self.state_digest,
        })
    }

    fn sample_wind_overlap(&self, grid: &DungeonGrid) -> (bool, bool) {
        let min_c = ((self.x_q16 - HITBOX_HALF_W_Q16) >> 16).clamp(0, (GRID_W - 1) as i32) as usize;
        let max_c = ((self.x_q16 + HITBOX_HALF_W_Q16) >> 16).clamp(0, (GRID_W - 1) as i32) as usize;
        let min_r = ((self.y_q16 - HITBOX_HALF_H_Q16) >> 16).clamp(0, (GRID_H - 1) as i32) as usize;
        let max_r = ((self.y_q16 + HITBOX_HALF_H_Q16) >> 16).clamp(0, (GRID_H - 1) as i32) as usize;
        let mut up = false;
        let mut down = false;
        for c in min_c..=max_c {
            for r in min_r..=max_r {
                match grid.get(c, r) {
                    TileKind::Updraft => up = true,
                    TileKind::Downdraft => down = true,
                    _ => {}
                }
            }
        }
        (up, down)
    }
}

pub fn compute_genesis_digest(dungeon_root: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/GENESIS/v1");
    h.absorb(dungeon_root);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

#[allow(clippy::too_many_arguments)]
pub fn compute_tick_state_digest(
    prev_state_digest: &[u8; 32],
    seq: u64,
    flap_bit: u8,
    status: RunStatus,
    x_next: i32,
    y_next: i32,
    vy_next: i32,
    score: u32,
    events: u32,
) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/TICK/v1");
    h.absorb(prev_state_digest);
    h.absorb_u64(seq);
    h.absorb(&[flap_bit & 1, status as u8]);
    h.absorb_u32(x_next as u32);
    h.absorb_u32(y_next as u32);
    h.absorb_u32(vy_next as u32);
    h.absorb_u32(score);
    h.absorb_u32(events);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}
