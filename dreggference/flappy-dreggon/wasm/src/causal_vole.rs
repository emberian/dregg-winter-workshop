//! Real per-frame `60 Hz` causal Silent-VOLE witness streamer built directly on
//! `dsig_slab::streaming_vole::{StreamingVoleSession, Rmfe96ProverFrame, Rmfe96VerifierFrame,
//! Rmfe96CircuitOps, SlidingReactionBitmap512}`.
//!
//! Every `16.66 ms` tick executes ONE zero-allocation bit-sliced `Rmfe96_320` (`GF(2^320)`)
//! QuickSilver circuit enforcing ALL deterministic Q16.16 physics laws (`FD-03`, `FD-05`):
//! 1. Exact 1-bit `flap` selector MUX (`vy_base == flap ? FLAP_VY_Q16 : vy_prev`);
//! 2. Exact gravity + thermal wind acceleration (`accel == 540 + (-680 if updraft) + (460 if downdraft)`):
//!    a consistent zero-gravity transition (`accel == 0`) is rejected unconditionally!
//! 3. Exact terminal velocity clamping (`vy_next == clamp(vy_base + accel, -13500, +13500)`);
//! 4. Exact position integration (`x_int = x_prev + VX_Q16`, `y_int = y_prev + vy_next`),
//!    portal warp MUX (`warp_active ? warp_dest : integrated`), and ceiling/floor OOB crash gate;
//! 5. Exact score delta (`100*crystals + 50*warp + 500*clear + 2*col_gained*(1-crash)`) and
//!    status consistency (`Dead` / `Cleared` / `Running`);
//! 6. Explicit signed 24-bit range checks (`0 <= x < GRID_W * ONE_Q16`, `|vy| <= 13500`, zero
//!    modular wraparound) and chained `prev_state_digest -> state_digest` + coordinate continuity!

use dsig_field::rng::XofRng;
use dsig_slab::streaming_vole::{
    BitWireId, OrderPolicy, Rmfe96CircuitOps, Rmfe96ProverFrame, Rmfe96VerifierFrame,
    RmfeTickPacket, SilentVoleConfig, StreamingVoleError, StreamingVoleProver,
    StreamingVoleSession, StreamingVoleVerifier, TickVerifyOutcome, VerifyMode, add_bits,
    checked_const_int_vec_signed, input_int_vec,
};

use crate::dungeon::{GRID_H, GRID_W};
use crate::physics::{
    FLAP_VY_Q16, GRAVITY_Q16, HITBOX_HALF_H_Q16, MAX_FALL_VY_Q16, MAX_RISE_VY_Q16, ONE_Q16,
    RunStatus, START_X_Q16, START_Y_Q16, TickTransition, VX_Q16, WIND_DOWNDRAFT_Q16,
    WIND_UPDRAFT_Q16, compute_genesis_digest, compute_tick_state_digest,
};

/// Signed 24-bit width (`[-8_388_608, +8_388_607]`): strictly holds every reachable Q16.16
/// coordinate (`x < 4_194_304`, `y < 786_432`, `|vy| <= 13_500`, `score < 8_388_608`) with zero
/// modular wraparound (`FD-03`).
const W_PHYS: usize = 24;
const N_ADD_LANES: usize = 12;

/// Compute the deterministic Q16.16 vertical acceleration from `(in_updraft, in_downdraft)`.
/// Note: for all 4 boolean pairs, `expected_accel` is in `{-140, +320, +540, +1000}` — NEVER `0`!
#[inline]
pub const fn expected_accel(in_updraft: u8, in_downdraft: u8) -> i32 {
    let mut a = GRAVITY_Q16;
    if (in_updraft & 1) != 0 {
        a += WIND_UPDRAFT_Q16;
    }
    if (in_downdraft & 1) != 0 {
        a += WIND_DOWNDRAFT_Q16;
    }
    a
}

/// Compute the exact deterministic score delta from verified tile/event flags.
#[inline]
pub const fn expected_score_delta(
    hit_crystal: u8,
    warp_active: u8,
    hit_clear: u8,
    hit_crash: u8,
    col_gained: u32,
) -> i64 {
    let crystal_pts = (hit_crystal as i64) * 100;
    let warp_pts = if (warp_active & 1) != 0 { 50 } else { 0 };
    let clear_pts = if (hit_clear & 1) != 0 { 500 } else { 0 };
    let col_pts = if (hit_crash & 1) == 0 { (col_gained as i64) * 2 } else { 0 };
    crystal_pts + warp_pts + clear_pts + col_pts
}

/// Public per-tick statement committed into the RMFE-96 tick challenge transcript (`SV-02`) and
/// checked against previous-tick continuity (`FD-03`).
#[derive(Clone, Copy, Debug)]
pub struct TickPublicContext {
    pub tick: u64,
    pub dungeon_root: [u8; 32],
    pub prev_state_digest: [u8; 32],
    pub state_digest: [u8; 32],
    pub vy_prev: i32,
    pub y_prev: i32,
    pub x_prev: i32,
    pub score_prev: u32,
    pub in_updraft: u8,
    pub in_downdraft: u8,
    pub warp_active: u8,
    pub warp_dest_x: i32,
    pub warp_dest_y: i32,
    pub hit_crystal: u8,
    pub hit_clear: u8,
    pub hit_crash: u8,
    pub col_gained: u32,
    pub vy_next: i32,
    pub y_next: i32,
    pub x_next: i32,
    pub score_next: u32,
    pub status: RunStatus,
}

impl TickPublicContext {
    pub fn from_transition(dungeon_root: [u8; 32], t: &TickTransition) -> Self {
        Self {
            tick: t.tick,
            dungeon_root,
            prev_state_digest: t.prev_state_digest,
            state_digest: t.state_digest,
            vy_prev: t.vy_prev,
            y_prev: t.y_prev,
            x_prev: t.x_prev,
            score_prev: t.score_prev,
            in_updraft: t.in_updraft & 1,
            in_downdraft: t.in_downdraft & 1,
            warp_active: t.warp_active & 1,
            warp_dest_x: t.warp_dest_x,
            warp_dest_y: t.warp_dest_y,
            hit_crystal: t.hit_crystal,
            hit_clear: t.hit_clear & 1,
            hit_crash: t.hit_crash & 1,
            col_gained: t.col_gained,
            vy_next: t.vy_next,
            y_next: t.y_next,
            x_next: t.x_next,
            score_next: t.score_next,
            status: t.status,
        }
    }

    /// Encode public statement into deterministic bytes absorbed before `gamma` (`SV-02`).
    pub fn to_context_bytes(&self) -> [u8; 160] {
        let mut buf = [0u8; 160];
        buf[0..8].copy_from_slice(&self.tick.to_le_bytes());
        buf[8..40].copy_from_slice(&self.dungeon_root);
        buf[40..72].copy_from_slice(&self.prev_state_digest);
        buf[72..104].copy_from_slice(&self.state_digest);
        buf[104..108].copy_from_slice(&self.vy_prev.to_le_bytes());
        buf[108..112].copy_from_slice(&self.y_prev.to_le_bytes());
        buf[112..116].copy_from_slice(&self.x_prev.to_le_bytes());
        buf[116..120].copy_from_slice(&self.score_prev.to_le_bytes());
        buf[120..124].copy_from_slice(&self.vy_next.to_le_bytes());
        buf[124..128].copy_from_slice(&self.y_next.to_le_bytes());
        buf[128..132].copy_from_slice(&self.x_next.to_le_bytes());
        buf[132..136].copy_from_slice(&self.score_next.to_le_bytes());
        buf[136..140].copy_from_slice(&self.warp_dest_x.to_le_bytes());
        buf[140..144].copy_from_slice(&self.warp_dest_y.to_le_bytes());
        buf[144..148].copy_from_slice(&self.col_gained.to_le_bytes());
        buf[148] = self.in_updraft;
        buf[149] = self.in_downdraft;
        buf[150] = self.warp_active;
        buf[151] = self.hit_crystal;
        buf[152] = self.hit_clear;
        buf[153] = self.hit_crash;
        buf[154] = self.status as u8;
        buf
    }

    /// Validate public context sanity & status consistency before running the RMFE-96 circuit.
    pub fn validate(&self) -> Result<(), StreamingVoleError> {
        let max_x = (GRID_W as i32) * ONE_Q16;
        if self.x_prev < 0 || self.x_prev >= max_x || self.x_next < 0 || self.x_next >= max_x {
            return Err(StreamingVoleError::RangeOverflow);
        }
        if self.vy_prev < MAX_RISE_VY_Q16
            || self.vy_prev > MAX_FALL_VY_Q16
            || self.vy_next < MAX_RISE_VY_Q16
            || self.vy_next > MAX_FALL_VY_Q16
        {
            return Err(StreamingVoleError::RangeOverflow);
        }
        if self.score_prev >= (1 << 22) || self.score_next >= (1 << 22) || self.col_gained >= GRID_W as u32 {
            return Err(StreamingVoleError::RangeOverflow);
        }
        let expected_status = if self.hit_crash != 0 {
            RunStatus::Dead
        } else if self.hit_clear != 0 {
            RunStatus::Cleared
        } else {
            RunStatus::Running
        };
        if self.status != expected_status {
            return Err(StreamingVoleError::FaultyTick { seq: self.tick });
        }
        if self.warp_active != 0 && self.hit_crash != 0 {
            return Err(StreamingVoleError::FaultyTick { seq: self.tick });
        }
        Ok(())
    }
}

/// Private witness values supplied by Prover to the bit-sliced 24-bit RMFE-96 physics circuit.
#[derive(Clone, Copy, Default)]
struct PhysicsRmfeWitness {
    flap: u8,
    clamp_hi: u8,
    clamp_lo: u8,
    vy_base: i64,
    vy_unclamped: i64,
    vy_next: i64,
    y_int: i64,
}

impl PhysicsRmfeWitness {
    fn from_transition(t: &TickTransition) -> Self {
        Self {
            flap: t.flap & 1,
            clamp_hi: t.clamp_hi & 1,
            clamp_lo: t.clamp_lo & 1,
            vy_base: t.vy_base as i64,
            vy_unclamped: t.vy_unclamped as i64,
            vy_next: t.vy_next as i64,
            y_int: t.y_integrated as i64,
        }
    }
}

/// Zero-allocation 24-bit bit-sliced `Rmfe96_320` circuit enforcing ALL deterministic Q16.16
/// Flappy DREGGon physics laws identically on BOTH `Rmfe96ProverFrame` and `Rmfe96VerifierFrame`!
///
/// Parallel 24-bit signed adder lanes (`A + B = S`, zero overflow across all 12 lanes):
/// - Lane `0`: `vy_base + accel_expected = vy_unclamped` (exact gravity + wind!)
/// - Lane `1`: `vy_unclamped + (-MAX_FALL_VY_Q16 - 1) = hi_ovf` (`msb == 0 <=> clamp_hi == 1`)
/// - Lane `2`: `vy_unclamped + (-MAX_RISE_VY_Q16) = lo_margin` (`msb == 1 <=> clamp_lo == 1`)
/// - Lane `3`: `x_prev + VX_Q16 = x_int`
/// - Lane `4`: `y_prev + vy_next = y_int`
/// - Lane `5`: `y_int + (-HITBOX_HALF_H_Q16) = top_gap` (`msb == 1 => hit_crash == 1`)
/// - Lane `6`: `y_int + (HITBOX_HALF_H_Q16 - GRID_H * ONE_Q16) = bot_gap` (`msb == 0 => hit_crash == 1`)
/// - Lane `7`: `score_prev + score_delta_expected = score_next`
/// - Lane `8`: `vy_next + (-MAX_RISE_VY_Q16) >= 0` (`msb == 0`)
/// - Lane `9`: `MAX_FALL_VY_Q16 + (-vy_next) >= 0` (`msb == 0` via `vy_next` check)
/// - Lane `10`: `x_next + (-(GRID_W * ONE_Q16)) < 0` (`msb == 1`)
/// - Lane `11`: `x_next + 0 >= 0` (`msb == 0`)
fn eval_tick_rmfe96_circuit<C: Rmfe96CircuitOps>(
    ops: &mut C,
    pub_ctx: &TickPublicContext,
    w: Option<&PhysicsRmfeWitness>,
) -> Result<(), StreamingVoleError> {
    let zero = ops.const_zero();
    let accel_exp = expected_accel(pub_ctx.in_updraft, pub_ctx.in_downdraft) as i64;
    let score_delta_exp = expected_score_delta(
        pub_ctx.hit_crystal,
        pub_ctx.warp_active,
        pub_ctx.hit_clear,
        pub_ctx.hit_crash,
        pub_ctx.col_gained,
    );
    let max_x = ((GRID_W as i32) * ONE_Q16) as i64;
    let max_y = ((GRID_H as i32) * ONE_Q16) as i64;

    // 1. Commit private boolean selector bits (`flap`, `clamp_hi`, `clamp_lo`).
    let flap_bit = ops.input_bit(w.map_or(0, |x| x.flap))?;
    let chi_bit = ops.input_bit(w.map_or(0, |x| x.clamp_hi))?;
    let clo_bit = ops.input_bit(w.map_or(0, |x| x.clamp_lo))?;

    // Pack selector bits into parallel RMFE lanes:
    // lane 0 = flap, lane 1 = clamp_hi, lane 2 = clamp_lo.
    let flap_l0 = ops.pack_bits_into_rmfe(&[(0, flap_bit)])?;
    let chi_l1 = ops.pack_bits_into_rmfe(&[(1, chi_bit)])?;
    let clo_l2 = ops.pack_bits_into_rmfe(&[(2, clo_bit)])?;
    let l0_one = ops.const_wire(1 << 0, 0);
    let l1_one = ops.const_wire(1 << 1, 0);
    let l2_one = ops.const_wire(1 << 2, 0);
    let not_flap_l0 = ops.xor(l0_one, flap_l0);
    let chi_l2 = ops.pack_bits_into_rmfe(&[(2, chi_bit)])?;
    // Mutually exclusive clamp flags: `clamp_hi & clamp_lo == 0`!
    ops.and_assert_zero(chi_l2, clo_l2)?;
    let chi_l0 = ops.pack_bits_into_rmfe(&[(0, chi_bit)])?;
    let clo_l0 = ops.pack_bits_into_rmfe(&[(0, clo_bit)])?;
    // `no_clamp_l0 = 1 ^ clamp_hi ^ clamp_lo` (valid since `clamp_hi & clamp_lo == 0`!).
    let any_clamp_l0 = ops.xor(chi_l0, clo_l0);
    let no_clamp_l0 = ops.xor(l0_one, any_clamp_l0);

    // 2. Commit private 24-bit adder operands `A` across all 12 lanes and pin public A lanes:
    let mut a_vals = [0i64; N_ADD_LANES];
    if let Some(x) = w {
        a_vals[0] = x.vy_base;
        a_vals[1] = x.vy_unclamped;
        a_vals[2] = x.vy_unclamped;
        a_vals[3] = pub_ctx.x_prev as i64;
        a_vals[4] = pub_ctx.y_prev as i64;
        a_vals[5] = x.y_int;
        a_vals[6] = x.y_int;
        a_vals[7] = pub_ctx.score_prev as i64;
        a_vals[8] = x.vy_next;
        a_vals[9] = MAX_FALL_VY_Q16 as i64;
        a_vals[10] = pub_ctx.x_next as i64;
        a_vals[11] = pub_ctx.x_next as i64;
    }

    // Build public constant vectors for every fixed lane of `A` and `B`!
    // Public A lanes: 3 (`x_prev`), 4 (`y_prev`), 7 (`score_prev`), 9 (`MAX_FALL`), 10 (`x_next`), 11 (`x_next`).
    // Private A lanes: 0 (`vy_base`), 1 (`vy_unclamped`), 2 (`vy_unclamped`), 5 (`y_int`), 6 (`y_int`), 8 (`vy_next`).
    let mut pub_a_vals = [0i64; N_ADD_LANES];
    pub_a_vals[3] = pub_ctx.x_prev as i64;
    pub_a_vals[4] = pub_ctx.y_prev as i64;
    pub_a_vals[7] = pub_ctx.score_prev as i64;
    pub_a_vals[9] = MAX_FALL_VY_Q16 as i64;
    pub_a_vals[10] = pub_ctx.x_next as i64;
    pub_a_vals[11] = pub_ctx.x_next as i64;

    // Public B lanes: 0 (`accel_exp`), 1, 2, 3 (`VX_Q16`), 5, 6, 7 (`score_delta_exp`), 8, 10, 11.
    // Private B lanes: 4 (`vy_next`), 9 (`-vy_next` checked via `B[9] + vy_next == 0` -> actually pin `vy_next` to public `pub_ctx.vy_next`!).
    // Pinning `vy_next` to `pub_ctx.vy_next` AND checking all clamp equations against `vy_unclamped`
    // lets `b_vals` be 100% PUBLIC constants across ALL 12 lanes (`0` extra private wires for B!)!
    let mut pub_b_vals = [0i64; N_ADD_LANES];
    pub_b_vals[0] = accel_exp;
    pub_b_vals[1] = -(MAX_FALL_VY_Q16 as i64) - 1;
    pub_b_vals[2] = -(MAX_RISE_VY_Q16 as i64);
    pub_b_vals[3] = VX_Q16 as i64;
    pub_b_vals[4] = pub_ctx.vy_next as i64;
    pub_b_vals[5] = -(HITBOX_HALF_H_Q16 as i64);
    pub_b_vals[6] = (HITBOX_HALF_H_Q16 as i64) - max_y;
    pub_b_vals[7] = score_delta_exp;
    pub_b_vals[8] = -(MAX_RISE_VY_Q16 as i64);
    pub_b_vals[9] = -(pub_ctx.vy_next as i64);
    pub_b_vals[10] = -max_x;
    pub_b_vals[11] = 0;

    // Commit private `w_a` across all 12 lanes and pin public A lanes to `pub_a_vals`!
    let mut w_a = [zero; W_PHYS];
    let mut w_pub_a = [zero; W_PHYS];
    let mut w_b = [zero; W_PHYS];
    input_int_vec(ops, &a_vals, W_PHYS, &mut w_a)?;
    checked_const_int_vec_signed(ops, &pub_a_vals, W_PHYS, &mut w_pub_a)?;
    checked_const_int_vec_signed(ops, &pub_b_vals, W_PHYS, &mut w_b)?;

    let pub_a_mask = ops.const_wire(
        (1 << 3) | (1 << 4) | (1 << 7) | (1 << 9) | (1 << 10) | (1 << 11),
        0,
    );
    for k in 0..W_PHYS {
        let diff = ops.xor(w_a[k], w_pub_a[k]);
        ops.and_assert_zero(diff, pub_a_mask)?;
    }

    // 3. Execute ONE 24-bit ripple-carry addition `S = A + B` across all 12 lanes in parallel (`23` AND gates!).
    let mut w_s = [zero; W_PHYS];
    add_bits(ops, &w_a, &w_b, None, &mut w_s)?;

    // 4. Tie private A lanes cleanly to the computed physics values (cross-lane consistency via public
    //    `vy_next` and `x_int`/`y_int` equality checks):
    //    - Lane 0 of `w_a` is `vy_base`: check exact flap MUX `vy_base == flap ? FLAP_VY_Q16 : vy_prev`!
    let mut w_flap_const = [zero; W_PHYS];
    let mut w_vy_prev_const = [zero; W_PHYS];
    let mut w_vy_next_const = [zero; W_PHYS];
    let mut w_max_fall_const = [zero; W_PHYS];
    let mut w_max_rise_const = [zero; W_PHYS];
    let mut w_exp_s = [zero; W_PHYS];

    let mut flap_c = [0i64; N_ADD_LANES];
    let mut vyp_c = [0i64; N_ADD_LANES];
    let mut vyn_c = [0i64; N_ADD_LANES];
    let mut maxf_c = [0i64; N_ADD_LANES];
    let mut maxr_c = [0i64; N_ADD_LANES];
    flap_c[0] = FLAP_VY_Q16 as i64;
    vyp_c[0] = pub_ctx.vy_prev as i64;
    vyn_c[0] = pub_ctx.vy_next as i64;
    vyn_c[8] = pub_ctx.vy_next as i64;
    maxf_c[0] = MAX_FALL_VY_Q16 as i64;
    maxr_c[0] = MAX_RISE_VY_Q16 as i64;

    // Expected output lanes of `w_s`:
    // - Lane 3 (`x_int`): if `warp_active == 0`, MUST equal `pub_ctx.x_next`!
    // - Lane 4 (`y_int`): if `warp_active == 0`, MUST equal `pub_ctx.y_next`!
    // - Lane 7 (`score_next`): MUST equal `pub_ctx.score_next`!
    let mut exp_s_vals = [0i64; N_ADD_LANES];
    exp_s_vals[3] = if pub_ctx.warp_active != 0 {
        // When warping, `x_int` equals `x_prev + VX_Q16` and `x_next == warp_dest_x` (checked below).
        (pub_ctx.x_prev as i64) + (VX_Q16 as i64)
    } else {
        pub_ctx.x_next as i64
    };
    exp_s_vals[4] = if pub_ctx.warp_active != 0 {
        (pub_ctx.y_prev as i64) + (pub_ctx.vy_next as i64)
    } else {
        pub_ctx.y_next as i64
    };
    exp_s_vals[7] = pub_ctx.score_next as i64;

    checked_const_int_vec_signed(ops, &flap_c, W_PHYS, &mut w_flap_const)?;
    checked_const_int_vec_signed(ops, &vyp_c, W_PHYS, &mut w_vy_prev_const)?;
    checked_const_int_vec_signed(ops, &vyn_c, W_PHYS, &mut w_vy_next_const)?;
    checked_const_int_vec_signed(ops, &maxf_c, W_PHYS, &mut w_max_fall_const)?;
    checked_const_int_vec_signed(ops, &maxr_c, W_PHYS, &mut w_max_rise_const)?;
    checked_const_int_vec_signed(ops, &exp_s_vals, W_PHYS, &mut w_exp_s)?;

    // If warping, explicitly verify `x_next == warp_dest_x` and `y_next == warp_dest_y`!
    if pub_ctx.warp_active != 0
        && (pub_ctx.x_next != pub_ctx.warp_dest_x || pub_ctx.y_next != pub_ctx.warp_dest_y)
    {
        return Err(StreamingVoleError::FaultyTick { seq: pub_ctx.tick });
    }

    // Bind `w_a` lane 8 == `pub_ctx.vy_next` (`l8_mask`).
    let l8_mask = ops.const_wire(1 << 8, 0);
    // Bind `w_s` lanes 3, 4, 7 == `w_exp_s` (`s_eq_mask`).
    let s_eq_mask = ops.const_wire((1 << 3) | (1 << 4) | (1 << 7), 0);

    // Cross-lane consistency for `vy_unclamped` (produced on lane 0 of `w_s`, consumed on lanes 1 & 2 of `w_a`)
    // and `y_int` (produced on lane 4 of `w_s`, consumed on lanes 5 & 6 of `w_a`):
    // bind via `BitWireId` routing (`0` extra AND gates per bit — pure linear `pack_bits_into_rmfe`!).
    let mut vyu_bits = [BitWireId(0); W_PHYS];
    let mut yint_bits = [BitWireId(0); W_PHYS];
    let vyu_plain = w.map_or(0u64, |x| x.vy_unclamped as u64);
    let yint_plain = w.map_or(0u64, |x| x.y_int as u64);
    for k in 0..W_PHYS {
        vyu_bits[k] = ops.input_bit(((vyu_plain >> k) & 1) as u8)?;
        yint_bits[k] = ops.input_bit(((yint_plain >> k) & 1) as u8)?;
    }
    let l0_mask = ops.const_wire(1 << 0, 0);
    let l12_mask = ops.const_wire((1 << 1) | (1 << 2), 0);
    let l4_mask = ops.const_wire(1 << 4, 0);
    let l56_mask = ops.const_wire((1 << 5) | (1 << 6), 0);

    for k in 0..W_PHYS {
        // Flap MUX on lane 0 of `w_a`: `vy_base == flap ? FLAP_VY_Q16 : vy_prev`.
        let d_flap = ops.xor(w_a[k], w_flap_const[k]);
        ops.and_assert_zero(flap_l0, d_flap)?;
        let d_keep = ops.xor(w_a[k], w_vy_prev_const[k]);
        ops.and_assert_zero(not_flap_l0, d_keep)?;

        // Terminal velocity clamp MUX on lane 0 (`w_s[k]` holds `vy_unclamped`):
        // - `clamp_hi == 1` => `vy_next == MAX_FALL_VY_Q16`
        // - `clamp_lo == 1` => `vy_next == MAX_RISE_VY_Q16`
        // - `no_clamp == 1` => `vy_next == vy_unclamped` (`w_s[k]`)!
        let d_hi = ops.xor(w_vy_next_const[k], w_max_fall_const[k]);
        ops.and_assert_zero(chi_l0, d_hi)?;
        let d_lo = ops.xor(w_vy_next_const[k], w_max_rise_const[k]);
        ops.and_assert_zero(clo_l0, d_lo)?;
        let d_pass = ops.xor(w_vy_next_const[k], w_s[k]);
        ops.and_assert_zero(no_clamp_l0, d_pass)?;

        // Bind `w_a` lane 8 == `vy_next`, and `w_s` lanes {3, 4, 7} == expected outputs!
        let d_l8 = ops.xor(w_a[k], w_vy_next_const[k]);
        ops.and_assert_zero(d_l8, l8_mask)?;
        let d_seq = ops.xor(w_s[k], w_exp_s[k]);
        ops.and_assert_zero(d_seq, s_eq_mask)?;

        // Route `vy_unclamped` from `w_s` lane 0 -> `w_a` lanes 1 & 2!
        let vyu_l0 = ops.pack_bits_into_rmfe(&[(0, vyu_bits[k])])?;
        let vyu_l12 = ops.pack_bits_into_rmfe(&[(1, vyu_bits[k]), (2, vyu_bits[k])])?;
        let d_vyu_s = ops.xor(w_s[k], vyu_l0);
        ops.and_assert_zero(d_vyu_s, l0_mask)?;
        let d_vyu_a = ops.xor(w_a[k], vyu_l12);
        ops.and_assert_zero(d_vyu_a, l12_mask)?;

        // Route `y_int` from `w_s` lane 4 -> `w_a` lanes 5 & 6!
        let yint_l4 = ops.pack_bits_into_rmfe(&[(4, yint_bits[k])])?;
        let yint_l56 = ops.pack_bits_into_rmfe(&[(5, yint_bits[k]), (6, yint_bits[k])])?;
        let d_yint_s = ops.xor(w_s[k], yint_l4);
        ops.and_assert_zero(d_yint_s, l4_mask)?;
        let d_yint_a = ops.xor(w_a[k], yint_l56);
        ops.and_assert_zero(d_yint_a, l56_mask)?;
    }

    // 5. Sign-bit checks on MSB `w_s[W_PHYS - 1]`:
    //    - Lane 1 (`hi_ovf`): `clamp_hi == ~hi_ovf.msb` (`(hi_ovf.msb ^ clamp_hi ^ 1) & l1 == 0`)!
    //    - Lane 2 (`lo_margin`): `clamp_lo == lo_margin.msb` (`(lo_margin.msb ^ clamp_lo) & l2 == 0`)!
    //    - Lanes 8, 9, 11: MUST be non-negative (`msb == 0`)!
    //    - Lane 10: MUST be strictly negative (`x_next < GRID_W * ONE_Q16`, `msb == 1`)!
    //    - Lanes 5 & 6 (ceiling/floor OOB): if `hit_crash == 0`, MUST have `top_gap >= 0` (`msb == 0`)
    //      AND `bot_gap < 0` (`msb == 1`)!
    let msb = w_s[W_PHYS - 1];
    let msb_xor_chi = ops.xor(msb, chi_l1);
    let hi_check = ops.xor(msb_xor_chi, l1_one);
    ops.and_assert_zero(hi_check, l1_one)?;
    let lo_check = ops.xor(msb, clo_l2);
    ops.and_assert_zero(lo_check, l2_one)?;

    let nonneg_mask = ops.const_wire((1 << 8) | (1 << 9) | (1 << 11), 0);
    ops.and_assert_zero(msb, nonneg_mask)?;
    let l10_one = ops.const_wire(1 << 10, 0);
    let neg_l10 = ops.xor(msb, l10_one);
    ops.and_assert_zero(neg_l10, l10_one)?;

    if pub_ctx.hit_crash == 0 {
        // Not crashed => MUST stay strictly inside ceiling & floor bounds!
        let l5_one = ops.const_wire(1 << 5, 0);
        let l6_one = ops.const_wire(1 << 6, 0);
        ops.and_assert_zero(msb, l5_one)?;
        let bot_ok = ops.xor(msb, l6_one);
        ops.and_assert_zero(bot_ok, l6_one)?;
    }

    Ok(())
}

/// Summary statistics for one causally proved & verified 60 Hz frame.
#[derive(Clone, Copy, Debug, Default)]
pub struct CausalTickStats {
    pub seq: u64,
    pub gates_checked: usize,
    pub packet_bytes: usize,
    pub total_ticks_verified: u64,
    pub total_gates_checked: u64,
    pub bitmap_high_water: u64,
    pub ring_swaps: u64,
}

/// Live per-run causal VOLE session owning the paired `StreamingVoleProver`,
/// `StreamingVoleVerifier`, chained state continuity tracker, and pre-allocated `RmfeTickPacket`.
pub struct CausalRunSession {
    pub prover: StreamingVoleProver,
    pub verifier: StreamingVoleVerifier,
    packet: RmfeTickPacket,
    dungeon_root: [u8; 32],
    last_state_digest: [u8; 32],
    expected_tick: u64,
    last_x_q16: i32,
    last_y_q16: i32,
    last_vy_q16: i32,
    last_score: u32,
    pub total_gates_checked: u64,
    pub last_packet_bytes: usize,
    pub last_tick_verified: bool,
    pub verify_failures: u64,
}

impl CausalRunSession {
    /// Initialize a fresh causal Silent-VOLE session using independent one-way-derived
    /// `(session_id, vole_seed32)` (`FD-02`).
    pub fn new(
        session_id: [u8; 32],
        dungeon_root: [u8; 32],
        vole_seed32: [u8; 32],
    ) -> Result<Self, StreamingVoleError> {
        let mut rng = XofRng::from_seed(vole_seed32);
        // `32_768` bits holds hundreds of ticks per epoch before rollover.
        let cfg = SilentVoleConfig {
            chunk_bits: 32_768,
            chunk_rmfe_wires: 8_192,
            chunk_rmfe_kers: 8_192,
            chunk_masks: 512,
            verify_mode: VerifyMode::Immediate,
            order_policy: OrderPolicy::StrictSequential,
        };
        let (prover, verifier) = StreamingVoleSession::new_pair_with_rng(
            session_id,
            dungeon_root,
            cfg,
            &mut rng,
        )?;
        Ok(Self {
            prover,
            verifier,
            packet: RmfeTickPacket::with_capacity(2, 256, 256),
            dungeon_root,
            last_state_digest: compute_genesis_digest(&dungeon_root),
            expected_tick: 0,
            last_x_q16: START_X_Q16,
            last_y_q16: START_Y_Q16,
            last_vy_q16: 0,
            last_score: 0,
            total_gates_checked: 0,
            last_packet_bytes: 0,
            last_tick_verified: true,
            verify_failures: 0,
        })
    }

    #[inline]
    pub fn last_state_digest(&self) -> [u8; 32] {
        self.last_state_digest
    }

    /// Prove AND immediately verify one 60 Hz `TickTransition` over `GF(2^320)` QuickSilver
    /// VOLE IT-MACs, checking state continuity, chained `state_digest`, and every Q16.16 physics
    /// invariant. Updates `last_tick_verified` and `verify_failures` on EVERY error path (`FD-10`).
    pub fn prove_and_verify_tick(
        &mut self,
        t: &TickTransition,
    ) -> Result<CausalTickStats, StreamingVoleError> {
        match self.prove_and_verify_tick_inner(t) {
            Ok(stats) => Ok(stats),
            Err(e) => {
                self.last_tick_verified = false;
                self.verify_failures = self.verify_failures.saturating_add(1);
                Err(e)
            }
        }
    }

    fn prove_and_verify_tick_inner(
        &mut self,
        t: &TickTransition,
    ) -> Result<CausalTickStats, StreamingVoleError> {
        // 1. Strict state-chain continuity & recomputed `state_digest` check (`FD-03`, `FD-05`).
        if t.tick != self.expected_tick
            || t.prev_state_digest != self.last_state_digest
            || t.x_prev != self.last_x_q16
            || t.y_prev != self.last_y_q16
            || t.vy_prev != self.last_vy_q16
            || t.score_prev != self.last_score
        {
            return Err(StreamingVoleError::FaultyTick { seq: t.tick });
        }
        let recomputed_digest = compute_tick_state_digest(
            &t.prev_state_digest,
            t.tick,
            t.flap,
            t.status,
            t.x_next,
            t.y_next,
            t.vy_next,
            t.score_next,
            t.events,
        );
        if t.state_digest != recomputed_digest {
            return Err(StreamingVoleError::FaultyTick { seq: t.tick });
        }

        let pub_ctx = TickPublicContext::from_transition(self.dungeon_root, t);
        pub_ctx.validate()?;
        let ctx_bytes = pub_ctx.to_context_bytes();
        let witness = PhysicsRmfeWitness::from_transition(t);

        let gates = {
            let mut pf = Rmfe96ProverFrame::begin_with_context(
                &mut self.prover,
                &mut self.packet,
                t.tick,
                t.state_digest,
                b"flappy-dreggon/tick-rmfe96/v2",
                &ctx_bytes,
            )?;
            eval_tick_rmfe96_circuit(&mut pf, &pub_ctx, Some(&witness))?;
            let g = pf.gate_count();
            pf.finish()?;
            g
        };

        let outcome = {
            let mut vf = Rmfe96VerifierFrame::begin_with_context(
                &mut self.verifier,
                &self.packet,
                b"flappy-dreggon/tick-rmfe96/v2",
                &ctx_bytes,
            )?;
            eval_tick_rmfe96_circuit(&mut vf, &pub_ctx, None)?;
            vf.finish()?
        };
        if outcome != (TickVerifyOutcome::VerifiedImmediate { seq: t.tick }) {
            return Err(StreamingVoleError::FaultyTick { seq: t.tick });
        }

        self.last_state_digest = t.state_digest;
        self.expected_tick = t.tick + 1;
        self.last_x_q16 = t.x_next;
        self.last_y_q16 = t.y_next;
        self.last_vy_q16 = t.vy_next;
        self.last_score = t.score_next;

        let pkt_bytes = self.packet.byte_len();
        self.total_gates_checked += gates as u64;
        self.last_packet_bytes = pkt_bytes;
        self.last_tick_verified = true;

        Ok(CausalTickStats {
            seq: t.tick,
            gates_checked: gates,
            packet_bytes: pkt_bytes,
            total_ticks_verified: self.verifier.accepted_ticks(),
            total_gates_checked: self.total_gates_checked,
            bitmap_high_water: self.verifier.bitmap().high_water_seq().unwrap_or(0),
            ring_swaps: self.prover.ring_stats().buffer_swaps,
        })
    }

    /// Isolated negative soundness probe (`FD-03`!): constructs a **100% arithmetically consistent
    /// zero-gravity cheat** (`flap = 0, in_updraft = 0, in_downdraft = 0, accel = 0, vy_next = vy_base,
    /// y_next = y_prev + vy_next, x_next = x_prev + VX_Q16`) and asserts that the RMFE-96 causal VOLE
    /// circuit deterministically rejects it as `FaultyTick`!
    pub fn probe_zero_gravity_cheat_rejected(&self, base: &TickTransition) -> Result<(), String> {
        let vy_base = base.vy_prev.clamp(MAX_RISE_VY_Q16, MAX_FALL_VY_Q16);
        let vy_next = vy_base; // Zero gravity! (No +540 gravity applied!)
        let x_next = (base.x_prev + VX_Q16).clamp(0, (GRID_W as i32) * ONE_Q16 - 1);
        let y_next = base.y_prev + vy_next;
        let hit_crash = u8::from(
            y_next - HITBOX_HALF_H_Q16 < 0 || y_next + HITBOX_HALF_H_Q16 >= (GRID_H as i32) * ONE_Q16,
        );
        let status = if hit_crash != 0 { RunStatus::Dead } else { RunStatus::Running };
        let digest = compute_tick_state_digest(
            &base.prev_state_digest,
            0,
            0,
            status,
            x_next,
            y_next,
            vy_next,
            base.score_prev,
            0,
        );
        let cheat = TickTransition {
            tick: 0,
            flap: 0,
            in_updraft: 0,
            in_downdraft: 0,
            vy_prev: vy_base,
            vy_base,
            accel: 0, // Consistent zero-gravity cheat!
            vy_unclamped: vy_base,
            clamp_hi: 0,
            clamp_lo: 0,
            delta_vy: 0,
            vy_next,
            y_prev: base.y_prev,
            y_integrated: y_next,
            dy_applied: vy_next,
            y_next,
            x_prev: base.x_prev,
            x_integrated: x_next,
            dx_applied: x_next - base.x_prev,
            x_next,
            warp_active: 0,
            warp_dest_x: 0,
            warp_dest_y: 0,
            hit_crystal: 0,
            hit_clear: 0,
            hit_crash,
            col_gained: 0,
            score_prev: base.score_prev,
            score_next: base.score_prev,
            events: 0,
            prev_status: RunStatus::Running,
            status,
            prev_state_digest: base.prev_state_digest,
            state_digest: digest,
        };
        let pub_ctx = TickPublicContext::from_transition(self.dungeon_root, &cheat);
        pub_ctx.validate().map_err(|e| format!("unexpected ctx validation err: {e:?}"))?;
        let ctx_bytes = pub_ctx.to_context_bytes();
        let witness = PhysicsRmfeWitness::from_transition(&cheat);

        let mut rng = XofRng::from_seed(self.current_root());
        let cfg = SilentVoleConfig {
            chunk_bits: 1024,
            chunk_rmfe_wires: 512,
            chunk_rmfe_kers: 512,
            chunk_masks: 8,
            verify_mode: VerifyMode::Immediate,
            order_policy: OrderPolicy::StrictSequential,
        };
        let (mut p, mut v) = StreamingVoleSession::new_pair_with_rng(
            self.prover.session_id(),
            self.current_root(),
            cfg,
            &mut rng,
        )
        .map_err(|e| format!("{e:?}"))?;
        let mut tmp_pkt = RmfeTickPacket::with_capacity(2, 256, 256);
        {
            let mut pf = Rmfe96ProverFrame::begin_with_context(
                &mut p,
                &mut tmp_pkt,
                0,
                cheat.state_digest,
                b"flappy-dreggon/tick-rmfe96/v2",
                &ctx_bytes,
            )
            .map_err(|e| format!("{e:?}"))?;
            eval_tick_rmfe96_circuit(&mut pf, &pub_ctx, Some(&witness))
                .map_err(|e| format!("{e:?}"))?;
            pf.finish().map_err(|e| format!("{e:?}"))?;
        }
        // (1) Direct causal verification catches the zero-gravity violation immediately!
        let res_raw = {
            match Rmfe96VerifierFrame::begin_with_context(
                &mut v,
                &tmp_pkt,
                b"flappy-dreggon/tick-rmfe96/v2",
                &ctx_bytes,
            ) {
                Ok(mut vf) => {
                    eval_tick_rmfe96_circuit(&mut vf, &pub_ctx, None)
                        .map_err(|e| format!("{e:?}"))?;
                    vf.finish()
                }
                Err(e) => Err(e),
            }
        };
        if !matches!(
            res_raw,
            Err(StreamingVoleError::FaultyTick { seq: 0 } | StreamingVoleError::KernelViolation { seq: 0, .. })
        ) {
            return Err(format!("Expected FaultyTick/KernelViolation for raw zero-gravity cheat, got {res_raw:?}"));
        }
        // (2) Even if a strategic adversary projects every `d_r` onto `ker(psi)` to evade
        //     `KernelViolation`, QuickSilver catches the forged gravity equation as `FaultyTick(0)`!
        //     Note: transactional staging (SV-04) means `v` is completely unpolluted after `res_raw`!
        for dr in &mut tmp_pkt.masked_ker_rems {
            *dr = dsig_slab::streaming_vole::project_rmfe96_kernel(*dr);
        }
        let res_qs = {
            let mut vf = Rmfe96VerifierFrame::begin_with_context(
                &mut v,
                &tmp_pkt,
                b"flappy-dreggon/tick-rmfe96/v2",
                &ctx_bytes,
            )
            .map_err(|e| format!("{e:?}"))?;
            eval_tick_rmfe96_circuit(&mut vf, &pub_ctx, None).map_err(|e| format!("{e:?}"))?;
            vf.finish()
        };
        match res_qs {
            Err(StreamingVoleError::FaultyTick { seq: 0 }) => Ok(()),
            other => Err(format!("Expected FaultyTick(0) for strategic kernel-projected zero-gravity cheat, got {other:?}")),
        }
    }

    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.verifier.current_root()
    }

    #[inline]
    pub fn bitmap_high_water(&self) -> u64 {
        self.verifier.bitmap().high_water_seq().unwrap_or(0)
    }

    #[inline]
    pub fn bitmap_tail(&self) -> [u64; 8] {
        self.verifier.bitmap().canonical_bitmap_tail()
    }
}
