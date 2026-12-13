//! Real per-frame `60 Hz` causal Silent-VOLE witness streamer built directly on
//! `dsig_slab::streaming_vole::{StreamingVoleSession, Rmfe96ProverFrame, Rmfe96VerifierFrame,
//! Rmfe96CircuitOps, SlidingReactionBitmap512}`.
//!
//! Every `16.66 ms` tick executes ONE zero-allocation bit-sliced `Rmfe96_320` (`GF(2^320)`)
//! QuickSilver circuit proving:
//! 1. Exact 1-bit `flap` selector MUX on lane 0 (`16`-bit signed Q16.16 `vy_base == flap ? FLAP_VY_Q16 : vy_prev`),
//! 2. Exact parallel fixed-point Q16.16 additions across all 3 physical state coordinates packed
//!    into ONE 96-lane RMFE wire (`16`-bit signed `vy` in `[-32768, 32767]`, `21`-bit `y` in
//!    `[0, 12<<16]`, `23`-bit `x` in `[0, 64<<16]` = `60` exact bits, zero truncation!),
//!    with carry shifts authenticated through shared scalar `BitWireId`s (`pack_bits_into_rmfe`).
//!
//! Verified in `VerifyMode::Immediate` with `0` lookahead and `SlidingReactionBitmap512`
//! strict at-most-once sequence enforcement!

use dsig_field::rng::XofRng;
use dsig_slab::streaming_vole::{
    BitWireId, Rmfe96CircuitOps, Rmfe96ProverFrame, Rmfe96VerifierFrame, RmfeTickPacket,
    SilentVoleConfig, StreamingVoleError, StreamingVoleProver, StreamingVoleSession,
    StreamingVoleVerifier, TickVerifyOutcome, VerifyMode,
};

use crate::physics::{FLAP_VY_Q16, TickTransition};

// Exact bit widths covering the entire reachable Q16.16 state space with zero truncation:
// - `vy`: signed 16-bit (`[-32_768, +32_767]`, clamped to `[-13_500, +13_500]`) -> bits `0..16`
// - `y`:  signed 21-bit (`[-1_048_576, +1_048_575]`, bounds `[0, 786_432]`)    -> bits `16..37`
// - `x`:  signed 23-bit (`[-4_194_304, +4_194_303]`, bounds `[0, 4_194_304]`)  -> bits `37..60`
const VY_BITS: usize = 16;
const Y_BITS: usize = 21;
const X_BITS: usize = 23;
const TOTAL_BITS: usize = VY_BITS + Y_BITS + X_BITS; // 60 bits (fits cleanly in low u64!)
const TOTAL_CIN_BITS: usize = (VY_BITS - 1) + (Y_BITS - 1) + (X_BITS - 1); // 57 bits

const VY_MASK: u64 = (1u64 << VY_BITS) - 1;
const Y_MASK: u64 = (1u64 << Y_BITS) - 1;
const X_MASK: u64 = (1u64 << X_BITS) - 1;

const Y_SHIFT: usize = VY_BITS;
const X_SHIFT: usize = VY_BITS + Y_BITS;

/// Pack `(vy_16, y_21, x_23)` into the low 60 lanes of a 96-lane RMFE wire `(lo, 0)`.
#[inline(always)]
const fn pack_phys60(vy: i32, y: i32, x: i32) -> u64 {
    ((vy as u64) & VY_MASK)
        | (((y as u64) & Y_MASK) << Y_SHIFT)
        | (((x as u64) & X_MASK) << X_SHIFT)
}

/// Exact `width`-bit unsigned/two's-complement addition carry-out bitmask for `(a + b) mod 2^width`.
#[inline(always)]
fn adder_carries_n(a: u32, b: u32, width: usize) -> u32 {
    let mut c_out = 0u32;
    let mut cin = 0u32;
    for k in 0..width {
        let ak = (a >> k) & 1;
        let bk = (b >> k) & 1;
        let cout = (ak & bk) | ((ak ^ bk) & cin);
        c_out |= cout << k;
        cin = cout;
    }
    c_out
}

#[derive(Clone, Copy, Default)]
struct PhysicsRmfeWitness {
    flap: u8,
    vy_prev_u16: u64,
    a_packed: u64,
    b_packed: u64,
    s_packed: u64,
    c_vy: u32,
    c_y: u32,
    c_x: u32,
}

impl PhysicsRmfeWitness {
    fn from_transition(t: &TickTransition) -> Self {
        let vy_base_u = (t.vy_base as u32) & (VY_MASK as u32);
        let dvy_u = (t.delta_vy as u32) & (VY_MASK as u32);
        let y_prev_u = (t.y_prev as u32) & (Y_MASK as u32);
        let dy_u = (t.dy_applied as u32) & (Y_MASK as u32);
        let x_prev_u = (t.x_prev as u32) & (X_MASK as u32);
        let dx_u = (t.dx_applied as u32) & (X_MASK as u32);
        Self {
            flap: t.flap & 1,
            vy_prev_u16: (t.vy_prev as u64) & VY_MASK,
            a_packed: pack_phys60(t.vy_base, t.y_prev, t.x_prev),
            b_packed: pack_phys60(t.delta_vy, t.dy_applied, t.dx_applied),
            s_packed: pack_phys60(t.vy_next, t.y_next, t.x_next),
            c_vy: adder_carries_n(vy_base_u, dvy_u, VY_BITS),
            c_y: adder_carries_n(y_prev_u, dy_u, Y_BITS),
            c_x: adder_carries_n(x_prev_u, dx_u, X_BITS),
        }
    }
}

/// Zero-allocation bit-sliced `Rmfe96_320` circuit executed identically on BOTH
/// `Rmfe96ProverFrame` and `Rmfe96VerifierFrame`!
fn eval_tick_rmfe96_circuit<C: Rmfe96CircuitOps>(
    ops: &mut C,
    w: &PhysicsRmfeWitness,
) -> Result<(), StreamingVoleError> {
    // 1. Commit 1-bit `flap` selector and replicate linearly across the 16 `vy` lanes (`0..16`).
    let flap_bit = ops.input_bit(w.flap)?;
    let flap_entries: [(usize, BitWireId); VY_BITS] = core::array::from_fn(|b| (b, flap_bit));
    let flap_mask = ops.pack_bits_into_rmfe(&flap_entries);
    let vy_lane_ones = ops.const_wire(VY_MASK, 0);
    let not_flap_mask = ops.xor(vy_lane_ones, flap_mask);

    // 2. Commit all 60 exact carry bits into fixed stack arrays (0 heap allocations!) and pack
    //    linearly into `c_out` and `c_in = (c_out << 1)` (bit 0 of each coordinate lane = 0!).
    let mut c_out_entries = [(0usize, BitWireId(0)); TOTAL_BITS];
    let mut c_in_entries = [(0usize, BitWireId(0)); TOTAL_CIN_BITS];
    let mut out_pos = 0usize;
    let mut in_pos = 0usize;

    let lanes = [
        (0usize, VY_BITS, w.c_vy),
        (Y_SHIFT, Y_BITS, w.c_y),
        (X_SHIFT, X_BITS, w.c_x),
    ];
    for (base, width, c_word) in lanes {
        for k in 0..width {
            let bit_val = ((c_word >> k) & 1) as u8;
            let bid = ops.input_bit(bit_val)?;
            c_out_entries[out_pos] = (base + k, bid);
            out_pos += 1;
            if k + 1 < width {
                c_in_entries[in_pos] = (base + k + 1, bid);
                in_pos += 1;
            }
        }
    }
    let c_out_wire = ops.pack_bits_into_rmfe(&c_out_entries);
    let c_in_wire = ops.pack_bits_into_rmfe(&c_in_entries);

    // 3. Commit packed 60-bit Q16.16 physics operands inside 96-lane RMFE wires.
    let prev_vy_wire = ops.input_rmfe(w.vy_prev_u16, 0)?;
    let a_wire = ops.input_rmfe(w.a_packed, 0)?;
    let b_wire = ops.input_rmfe(w.b_packed, 0)?;
    let s_wire = ops.input_rmfe(w.s_packed, 0)?;

    // 4. Gates 1 & 2: Exact 16-bit flap MUX (`vy_base == flap ? FLAP_VY_Q16 : vy_prev`).
    let flap_const = ops.const_wire((FLAP_VY_Q16 as u64) & VY_MASK, 0);
    let diff_flap = ops.xor(a_wire, flap_const);
    ops.and_assert_zero(flap_mask, diff_flap)?;

    let diff_keep = ops.xor(a_wire, prev_vy_wire);
    ops.and_assert_zero(not_flap_mask, diff_keep)?;

    // 5. Linear sum identity across all 60 bits (`0` degree-2 gates!): `A ^ B ^ C_in == S`.
    let axb = ops.xor(a_wire, b_wire);
    let sum_pred = ops.xor(axb, c_in_wire);
    ops.assert_eq(sum_pred, s_wire);

    // 6. Gates 3 & 4: Carry-out identity across all 60 bits (`2` RMFE-96 AND gates!):
    //    `C_out == (A & B) ^ ((A ^ B) & C_in)`.
    let ab = ops.and(a_wire, b_wire)?;
    let axb_cin = ops.and(axb, c_in_wire)?;
    let carry_pred = ops.xor(ab, axb_cin);
    ops.assert_eq(carry_pred, c_out_wire);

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
/// `StreamingVoleVerifier`, and pre-allocated `RmfeTickPacket` (`0` hot-path allocs).
pub struct CausalRunSession {
    pub prover: StreamingVoleProver,
    pub verifier: StreamingVoleVerifier,
    packet: RmfeTickPacket,
    pub total_gates_checked: u64,
    pub last_packet_bytes: usize,
    pub last_tick_verified: bool,
    pub verify_failures: u64,
}

impl CausalRunSession {
    /// Initialize a fresh causal Silent-VOLE session using WebCrypto entropy (`seed32`).
    pub fn new(session_id: [u8; 32], start_root: [u8; 32], seed32: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed32);
        // `32_768` bits holds `537` ticks (~9 seconds at 60 Hz) per epoch before zero-alloc rollover.
        let cfg = SilentVoleConfig {
            chunk_bits: 32_768,
            chunk_rmfe_wires: 2_048,
            chunk_rmfe_kers: 2_048,
            chunk_masks: 512,
            verify_mode: VerifyMode::Immediate,
        };
        let (prover, verifier) = StreamingVoleSession::new_pair_with_rng(
            session_id,
            start_root,
            cfg,
            &mut rng,
        );
        Self {
            prover,
            verifier,
            packet: RmfeTickPacket::with_capacity(2, 16, 16),
            total_gates_checked: 0,
            last_packet_bytes: 0,
            last_tick_verified: true,
            verify_failures: 0,
        }
    }

    /// Prove AND immediately verify one 60 Hz `TickTransition` over `GF(2^320)` QuickSilver
    /// VOLE IT-MACs, advancing `SlidingReactionBitmap512` and chaining `current_root`.
    pub fn prove_and_verify_tick(
        &mut self,
        t: &TickTransition,
    ) -> Result<CausalTickStats, StreamingVoleError> {
        let witness = PhysicsRmfeWitness::from_transition(t);

        let gates = {
            let mut pf = Rmfe96ProverFrame::begin(
                &mut self.prover,
                &mut self.packet,
                t.tick,
                t.state_digest,
            )?;
            eval_tick_rmfe96_circuit(&mut pf, &witness)?;
            let g = pf.gate_count();
            pf.finish()?;
            g
        };

        let dummy = PhysicsRmfeWitness::default();
        let outcome = {
            let mut vf = Rmfe96VerifierFrame::begin(&mut self.verifier, &self.packet)?;
            eval_tick_rmfe96_circuit(&mut vf, &dummy)?;
            vf.finish()?
        };
        debug_assert_eq!(outcome, TickVerifyOutcome::VerifiedImmediate { seq: t.tick });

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

    /// Isolated negative soundness probe: runs a forged `vy_next` (ignoring gravity) through an
    /// ephemeral `(StreamingVoleProver, StreamingVoleVerifier)` pair so the live game's
    /// `SlidingReactionBitmap512` and correlation ring remain completely unpolluted!
    pub fn probe_forged_tick_rejected(&self, base: &TickTransition) -> Result<(), String> {
        let mut bad = *base;
        bad.vy_next = bad.vy_next.wrapping_add(1);
        let witness = PhysicsRmfeWitness::from_transition(&bad);

        let mut rng = XofRng::from_seed(self.current_root());
        let cfg = SilentVoleConfig {
            chunk_bits: 128,
            chunk_rmfe_wires: 16,
            chunk_rmfe_kers: 16,
            chunk_masks: 4,
            verify_mode: VerifyMode::Immediate,
        };
        let (mut p, mut v) = StreamingVoleSession::new_pair_with_rng(
            self.prover.session_id(),
            self.current_root(),
            cfg,
            &mut rng,
        );
        let mut tmp_pkt = RmfeTickPacket::with_capacity(2, 16, 16);
        let probe_seq = base.tick;
        {
            let mut pf = Rmfe96ProverFrame::begin(&mut p, &mut tmp_pkt, probe_seq, bad.state_digest)
                .map_err(|e| format!("{e:?}"))?;
            eval_tick_rmfe96_circuit(&mut pf, &witness).map_err(|e| format!("{e:?}"))?;
            pf.finish().map_err(|e| format!("{e:?}"))?;
        }
        let dummy = PhysicsRmfeWitness::default();
        let res = {
            let mut vf = Rmfe96VerifierFrame::begin(&mut v, &tmp_pkt)
                .map_err(|e| format!("{e:?}"))?;
            eval_tick_rmfe96_circuit(&mut vf, &dummy).map_err(|e| format!("{e:?}"))?;
            vf.finish()
        };
        match res {
            Err(StreamingVoleError::FaultyTick { seq }) if seq == probe_seq => Ok(()),
            other => Err(format!("Expected FaultyTick({probe_seq}), got {other:?}")),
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
