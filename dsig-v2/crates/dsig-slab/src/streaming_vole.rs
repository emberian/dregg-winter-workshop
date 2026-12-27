//! Causal `1 kHz – 4 kHz` interactive Silent-VOLE witness streamer (`StreamingVoleSession` ↔
//! [`MicroVoleithProof`] cold checkpoint freeze) & live `> 2 kHz` multi-body rigid contact KKT
//! complementarity physics witness engine (`kkt_physics`).
//!
//! # Architecture
//!
//! Block-buffered Merkle Fiat–Shamir SNARKs require full-block lookahead to form a Merkle root,
//! making `380 Hz – 4 kHz` (`250 µs`) causal interactive witnessing impossible. By keeping a
//! pre-expanded Silent-PCG VOLE IT-MAC correlation (`K_i = M_i ^ (x_i * Delta)` over
//! [`BinExt`] = `GF(2^320)`) open across frames in a double-buffered background-replenished ring
//! buffer, the prover streams masked substep witnesses with **0 hot-path heap allocations, 0
//! lookahead, and 0 Merkle trees**, while the verifier checks each substep causally on packet
//! arrival:
//!
//! 1. **[`SlidingReactionBitmap512`]** (`~0.3 ns`, `64 B` ring bit-wheel + `u64` monotonic cursor,
//!    `0` hashes/trees): strict at-most-once sequence consumption across out-of-order datagrams,
//!    collapsing to `(session_id, high_water_seq, bitmap_tail)` on cold checkpoints.
//! 2. **Double-buffered Silent-PCG VOLE ring buffer** (punctured Half-Tree `TurboSHAKE128` GGM
//!    SPCOT + sparse Dual-LPN local expansion in a persistent background worker thread): serves
//!    four correlated `BinExt` channels over one long-lived 320-bit verifier MAC secret `Delta`:
//!    * scalar bit-VOLEs for `Word64` / [`WordSystem`] (`(A & B) ^ C = 0` + `ShiftOp`) and exact
//!      cross-lane bit routing;
//!    * [`Rmfe96_320`] SIMD packed wire VOLEs (`phi(x) in Im(phi_{96,320})`) authenticating `96`
//!      parallel boolean lanes inside ONE `40 B` `BinExt` IT-MAC;
//!    * `ker(psi_{96,320})` remainder VOLEs (`psi(r) == 0`) enforcing exact `96`-wide parallel
//!      bit-ANDs via ONE `BinExt` QuickSilver degree-2 check
//!      `phi(a) * phi(b) ^ phi(1) * phi(c) ^ r = 0`;
//!    * fresh one-time 320-bit uniform `BinExt` QuickSilver hiding pads `(u*, v*)` (`q* = v* ^ u* * Delta`).
//! 3. **Immediate LAN & `K`-Frame Pipelined WAN Verification with Deterministic Cheat Localization:**
//!    * [`VerifyMode::Immediate`] checks each tick in `< 5–20 µs` on arrival (`0` lookahead);
//!    * [`VerifyMode::Pipelined`] folds `K` ticks into one rolling `BinExt` MAC opening and, on
//!      any mismatch, deterministically pinpoints the earliest offending [`StreamingVoleError::FaultyTick`].
//! 4. **Cold Checkpoint Bridge ([`StreamingVoleProver::freeze_checkpoint_to_micro_voleith`]):**
//!    At any frame `seq`, folds `(session_id, start_root, current_root, final_seq, accepted_ticks,
//!    bitmap_tail)` into a standard publicly verifiable non-interactive [`MicroVoleithProof`]
//!    (`Fast128` / `Compact128` / `Qrom128`) over an exact RFC 9861 `Keccak-p[1600, 12]`
//!    [`WordSystem`], allowing offline third parties to verify the net session transition in `~1 ms`
//!    without replaying 100,000 frames.
//! 5. **Live `> 2 kHz` Multi-Body Rigid Contact KKT Complementarity Witness Engine ([`kkt_physics`]):**
//!    16-body fixed-point rigid-disk contact + restitution + Coulomb friction + Cauchy–Schwarz
//!    separating-axis KKT/LCP certificate witnessed inside [`StreamingVoleSession`] with exact
//!    integer conservation of linear momentum, non-penetration, impulse non-negativity, exact
//!    complementarity, and separating-axis planes across all 120 pairs and 64 wall bounds.

use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Condvar, Mutex};
use std::sync::OnceLock;
#[cfg(not(target_arch = "wasm32"))]
use std::thread::{self, JoinHandle};

use dsig_binfield::ext::{
    BIN_EXT_BYTES, BinExt, dot, dot2_shared_lhs, dot3_shared_lhs, mul_add_slice, mul_slice,
    scale_slice,
};
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::rmfe::Rmfe96_320;
use dsig_field::keccak::{RATE_128, State, digest50_to_words, keccak_p12, keccak_p12_batch};
use dsig_field::rng::{SplitMix64, XofRng};

use crate::blinded_port::{
    BLIND_PORT_ANCHOR_BYTES, BLIND_PORT_DOMAIN_BYTE, SELLER_LEG_SLBC, compute_blinded_port_anchor,
    encode_blinded_port_preimage, salt_words, turboshake12_commit_trace,
};
use crate::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver, Ts128,
    absorb_word_system_and_pub_io, apply_shift_xor_ext, chi_powers_64,
};
use crate::slab_circuit::LoadedSlabCircuit;
use crate::word_ops::{WordBlockRef, WordOpsError, WordSystem};

const DOM_TS128: u8 = 0x46;
const DOM_HALF_TREE: u8 = 0x47;
const DOM_LEAF_EXP: u8 = 0x48;
const RATE128_LANES: usize = RATE_128 / 8; // 21 u64 lanes = 168 bytes
const SIMD_BATCH: usize = 8;

/// Dense LPN seed dimension for Silent-VOLE local expansion.
const LPN_SEED_LEN: usize = 128;
/// Punctured Half-Tree GGM noise trees per Silent-VOLE SPCOT base.
const SPCOT_TREES: usize = 8;
/// Depth of each punctured Half-Tree GGM (`2^7 = 128` leaves/tree, `1,024` sparse entries).
const SPCOT_DEPTH: usize = 7;
const SPCOT_LEAVES: usize = 1 << SPCOT_DEPTH;
const SPCOT_TOTAL: usize = SPCOT_TREES * SPCOT_LEAVES; // 1,024

/// Default ring-buffer chunk capacity per channel (pre-allocated once, zero hot-path allocs).
pub const DEFAULT_CHUNK_BITS: usize = 16_384;
pub const DEFAULT_CHUNK_RMFE_WIRES: usize = 16_384;
pub const DEFAULT_CHUNK_RMFE_KERS: usize = 16_384;
pub const DEFAULT_CHUNK_MASKS: usize = 512;

/// Public `phi(1^96) in BinExt` constant (`Y + Y^2 + Y^3 + Y^4`, degree 0 in `X`) cached once.
#[inline]
pub fn rmfe96_all_ones() -> BinExt {
    static E1: OnceLock<BinExt> = OnceLock::new();
    *E1.get_or_init(|| Rmfe96_320::encode96(u64::MAX, u32::MAX))
}

/// Exact zero-`clmul` multiplication by `e1 = phi_96_320(1^96) = Y + Y^2 + Y^3 + Y^4` in `BinExt`
/// (`10` `u64` XORs, `~0.8 ns` vs `~20 ns` for a full `BinExt` multiply!).
#[inline(always)]
fn mul_by_e1(z: BinExt) -> BinExt {
    let z0 = z.0[0].0;
    let z1 = z.0[1].0;
    let z2 = z.0[2].0;
    let z3 = z.0[3].0;
    let z4 = z.0[4].0;
    let z02 = z0 ^ z2;
    let z13 = z1 ^ z3;
    let z23 = z2 ^ z3;
    BinExt([
        GF2_64(z1 ^ z23),
        GF2_64(z0 ^ z23 ^ z4),
        GF2_64(z02 ^ z4),
        GF2_64(z0 ^ z13),
        GF2_64(z02 ^ z1 ^ z4),
    ])
}

/// Exact `F_2`-linear projection `Pi_ker(x) = x ^ (phi(1) * phi(psi(x)))` onto `ker(psi_{96,320})`.
///
/// Satisfies `Rmfe96_320::decode96_product(project_rmfe96_kernel(x)) == (0, 0)` identically for
/// every `x in BinExt`, and acts as the identity on `ker(psi_{96,320})`.
#[inline]
pub fn project_rmfe96_kernel(x: BinExt) -> BinExt {
    let (z_lo, z_hi) = Rmfe96_320::decode96_product(x);
    x ^ mul_by_e1(Rmfe96_320::encode96(z_lo, z_hi))
}

// ------------------------------------------------------------------------------------------------
// Volatile Zeroization & Constant-Time Helpers (SEC-01, SEC-02)
// ------------------------------------------------------------------------------------------------

#[inline]
pub(super) fn zeroize_slice<T: Copy>(slice: &mut [T], zero: T) {
    for slot in slice.iter_mut() {
        // SAFETY: `slot` is a valid, aligned, writable reference to `T`.
        unsafe { core::ptr::write_volatile(slot, zero) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[inline]
fn zeroize_val<T: Copy>(val: &mut T, zero: T) {
    // SAFETY: `val` is a valid, aligned, writable reference to `T`.
    unsafe { core::ptr::write_volatile(val, zero) };
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Branch-free conditional `BinExt` XOR: returns `dst ^ (if bit != 0 { val } else { 0 })`.
#[inline(always)]
fn ct_xor_binext_if(dst: BinExt, val: BinExt, bit: u64) -> BinExt {
    let mask = 0u64.wrapping_sub(bit & 1);
    BinExt([
        GF2_64(dst.0[0].0 ^ (val.0[0].0 & mask)),
        GF2_64(dst.0[1].0 ^ (val.0[1].0 & mask)),
        GF2_64(dst.0[2].0 ^ (val.0[2].0 & mask)),
        GF2_64(dst.0[3].0 ^ (val.0[3].0 & mask)),
        GF2_64(dst.0[4].0 ^ (val.0[4].0 & mask)),
    ])
}

#[inline(always)]
fn load_le64(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

#[inline(always)]
fn rng_ext(rng: &mut XofRng) -> BinExt {
    let mut b = [0u8; BIN_EXT_BYTES];
    rng.fill(&mut b);
    BinExt::from_bytes(&b)
}

#[inline(always)]
fn build_short_ts128_state(iv: [u64; 2], tag: u64, key: &[u8; 16], domain: u8) -> State {
    let mut s = [0u64; 25];
    s[0] = iv[0];
    s[1] = iv[1];
    s[2] = tag;
    s[3] = load_le64(&key[0..8]);
    s[4] = load_le64(&key[8..16]);
    s[5] = domain as u64;
    s[RATE128_LANES - 1] = 0x8000_0000_0000_0000;
    s
}

fn expand_half_tree_16(root: &[u8; 16], iv: [u64; 2], tree: u32, depth: usize) -> Vec<[u8; 16]> {
    let n = 1usize << depth;
    let mut heap = vec![[0u8; 16]; 2 * n];
    heap[1] = *root;
    let mut states = [[0u64; 25]; SIMD_BATCH];
    for level in 0..depth {
        let start = 1usize << level;
        let mut off = 0usize;
        while off < start {
            let take = SIMD_BATCH.min(start - off);
            for k in 0..take {
                let node = (start + off + k) as u64;
                let tag = (tree as u64) | (node << 32);
                states[k] = build_short_ts128_state(iv, tag, &heap[start + off + k], DOM_HALF_TREE);
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                let pi = start + off + k;
                let mut left = [0u8; 16];
                left[0..8].copy_from_slice(&states[k][0].to_le_bytes());
                left[8..16].copy_from_slice(&states[k][1].to_le_bytes());
                let mut right = [0u8; 16];
                for j in 0..16 {
                    right[j] = heap[pi][j] ^ left[j];
                }
                heap[2 * pi] = left;
                heap[2 * pi + 1] = right;
            }
            off += take;
        }
    }
    heap
}

fn open_half_tree_16(heap: &[[u8; 16]], depth: usize, hidden: usize) -> Vec<[u8; 16]> {
    let mut sibs = Vec::with_capacity(depth);
    let mut node = (1usize << depth) + hidden;
    for _ in 0..depth {
        sibs.push(heap[node ^ 1]);
        node >>= 1;
    }
    sibs
}

fn reconstruct_half_tree_16(
    siblings: &[[u8; 16]],
    iv: [u64; 2],
    tree: u32,
    depth: usize,
    hidden: usize,
) -> Vec<Option<[u8; 16]>> {
    let n = 1usize << depth;
    let mut heap: Vec<Option<[u8; 16]>> = vec![None; 2 * n];
    let mut node = n + hidden;
    for sib in siblings.iter().take(depth) {
        heap[node ^ 1] = Some(*sib);
        node >>= 1;
    }
    let mut states = [[0u64; 25]; SIMD_BATCH];
    let mut batch_idx = [0usize; SIMD_BATCH];
    for level in 0..depth {
        let start = 1usize << level;
        let mut b = 0usize;
        for pi in start..2 * start {
            if let Some(parent) = heap[pi] {
                let tag = (tree as u64) | ((pi as u64) << 32);
                states[b] = build_short_ts128_state(iv, tag, &parent, DOM_HALF_TREE);
                batch_idx[b] = pi;
                b += 1;
                if b == SIMD_BATCH {
                    keccak_p12_batch(&mut states[..b]);
                    for k in 0..b {
                        let p = batch_idx[k];
                        let par = heap[p].unwrap();
                        let mut left = [0u8; 16];
                        left[0..8].copy_from_slice(&states[k][0].to_le_bytes());
                        left[8..16].copy_from_slice(&states[k][1].to_le_bytes());
                        let mut right = [0u8; 16];
                        for j in 0..16 {
                            right[j] = par[j] ^ left[j];
                        }
                        heap[2 * p] = Some(left);
                        heap[2 * p + 1] = Some(right);
                    }
                    b = 0;
                }
            }
        }
        if b > 0 {
            keccak_p12_batch(&mut states[..b]);
            for k in 0..b {
                let p = batch_idx[k];
                let par = heap[p].unwrap();
                let mut left = [0u8; 16];
                left[0..8].copy_from_slice(&states[k][0].to_le_bytes());
                left[8..16].copy_from_slice(&states[k][1].to_le_bytes());
                let mut right = [0u8; 16];
                for j in 0..16 {
                    right[j] = par[j] ^ left[j];
                }
                heap[2 * p] = Some(left);
                heap[2 * p + 1] = Some(right);
            }
        }
    }
    heap.split_off(n)
}

#[inline(always)]
fn leaf_seed_to_binext(seed: &[u8; 16], iv: [u64; 2], tree: u32, leaf: u32, channel: u8) -> BinExt {
    let tag = (tree as u64) | ((leaf as u64) << 16) | ((channel as u64) << 48);
    let mut st = build_short_ts128_state(iv, tag, seed, DOM_LEAF_EXP);
    keccak_p12(&mut st);
    BinExt([GF2_64(st[0]), GF2_64(st[1]), GF2_64(st[2]), GF2_64(st[3]), GF2_64(st[4])])
}

// ================================================================================================
// 1. SlidingReactionBitmap512 (0.3 ns hot path, 64 B ring window + u64 cursor, 0 hashes/trees)
// ================================================================================================

/// Rejection reason returned by [`SlidingReactionBitmap512::consume`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitmapError {
    /// Sequence number equals `u64::MAX`, which cannot advance the exclusive high-water cursor.
    SequenceOverflow,
    /// Sequence number was already consumed within the 512-frame sliding window.
    Replay { seq: u64 },
    /// Sequence number fell strictly behind `[high_water_seq - 511, high_water_seq]`.
    Expired { seq: u64, high_water: u64 },
}

/// Collapsed cold-checkpoint summary of a [`SlidingReactionBitmap512`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReactionBitmapCheckpoint {
    pub session_id: [u8; 32],
    pub high_water_seq: u64,
    pub has_seen: bool,
    /// Canonical relative 512-bit tail: bit `d in 0..512` (`word = d >> 6`, `bit = d & 63`) is `1`
    /// iff `high_water_seq - d` has been consumed.
    pub bitmap_tail: [u64; 8],
}

/// Zero-hash, zero-allocation 512-frame monotonic sliding reaction bitmap enforcing strict
/// at-most-once consumption across out-of-order datagrams.
///
/// Internally stores a cache-line-aligned `64 B` modular bit-wheel (`bits: [u64; 8]`, slot
/// `seq & 511`) paired with the exclusive high-water cursor `window_end = high_water_seq + 1`
/// (`0` when empty). In-order arrival (`seq == window_end`) performs one bit set and one integer
/// increment (`~0.3 ns`, zero multi-word shifting!).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SlidingReactionBitmap512 {
    bits: [u64; 8],
    window_end: u64,
}

impl SlidingReactionBitmap512 {
    /// Window width in sequence frames (`512`).
    pub const WINDOW_BITS: u64 = 512;

    /// Create an empty bitmap with no consumed sequences.
    #[inline]
    pub const fn new() -> Self {
        Self { bits: [0u64; 8], window_end: 0 }
    }

    /// Highest accepted sequence number so far, or `None` if no sequence has been consumed yet.
    #[inline]
    pub const fn high_water_seq(&self) -> Option<u64> {
        self.window_end.checked_sub(1)
    }

    /// Exclusive upper bound (`high_water_seq + 1`, or `0` when empty).
    #[inline]
    pub const fn window_end(&self) -> u64 {
        self.window_end
    }

    /// Raw 64-byte ring-wheel state.
    #[inline]
    pub const fn raw_wheel(&self) -> &[u64; 8] {
        &self.bits
    }

    /// Returns `true` iff `seq` is within the active 512-frame window and marked consumed.
    #[inline]
    pub const fn is_consumed_in_window(&self, seq: u64) -> bool {
        if seq >= self.window_end {
            return false;
        }
        if self.window_end - seq > Self::WINDOW_BITS {
            return false;
        }
        let word = ((seq >> 6) & 7) as usize;
        ((self.bits[word] >> (seq & 63)) & 1) != 0
    }

    /// Consume `seq` strictly at-most-once.
    ///
    /// * In-order `seq == window_end`: sets slot `seq & 511` and increments `window_end` (`~0.3 ns`).
    /// * Forward jump `seq > window_end`: clears skipped slots `[window_end, seq)` (or zeroes all
    ///   `64 B` if `seq - window_end >= 512`), sets slot `seq & 511`, and sets `window_end = seq + 1`.
    /// * Out-of-order `seq < window_end`: rejects expired (`window_end - seq > 512`) or already-set
    ///   replays; otherwise marks slot `seq & 511` and returns `Ok(())`.
    #[inline(always)]
    pub fn consume(&mut self, seq: u64) -> Result<(), BitmapError> {
        let we = self.window_end;
        if seq == we {
            if seq == u64::MAX {
                return Err(BitmapError::SequenceOverflow);
            }
            let word = ((seq >> 6) & 7) as usize;
            self.bits[word] |= 1u64 << (seq & 63);
            self.window_end = seq + 1;
            return Ok(());
        }
        if seq > we {
            if seq == u64::MAX {
                return Err(BitmapError::SequenceOverflow);
            }
            let gap = seq - we;
            if gap >= Self::WINDOW_BITS {
                self.bits = [0u64; 8];
            } else {
                // Clear skipped slots `t in [we, seq)` modulo 512 in <= 9 masked word ops.
                let mut cur = we;
                while cur < seq {
                    let word = ((cur >> 6) & 7) as usize;
                    let bit_lo = (cur & 63) as u32;
                    let rem = seq - cur;
                    let take = (64 - bit_lo as u64).min(rem) as u32;
                    let mask = if take == 64 {
                        u64::MAX
                    } else {
                        ((1u64 << take) - 1) << bit_lo
                    };
                    self.bits[word] &= !mask;
                    cur += take as u64;
                }
            }
            let word = ((seq >> 6) & 7) as usize;
            self.bits[word] |= 1u64 << (seq & 63);
            self.window_end = seq + 1;
            return Ok(());
        }
        // Out-of-order arrival: `seq < we`.
        if we - seq > Self::WINDOW_BITS {
            return Err(BitmapError::Expired { seq, high_water: we - 1 });
        }
        let word = ((seq >> 6) & 7) as usize;
        let mask = 1u64 << (seq & 63);
        if (self.bits[word] & mask) != 0 {
            return Err(BitmapError::Replay { seq });
        }
        self.bits[word] |= mask;
        Ok(())
    }

    /// Canonical relative 512-bit tail for cold checkpoint serialization: bit `d in 0..512` is `1`
    /// iff `high_water_seq >= d` and `high_water_seq - d` was consumed.
    pub fn canonical_bitmap_tail(&self) -> [u64; 8] {
        let Some(hw) = self.high_water_seq() else {
            return [0u64; 8];
        };
        let mut tail = [0u64; 8];
        let limit = (hw + 1).min(Self::WINDOW_BITS);
        for d in 0..limit {
            let s = hw - d;
            if self.is_consumed_in_window(s) {
                tail[(d >> 6) as usize] |= 1u64 << (d & 63);
            }
        }
        tail
    }

    /// Collapse bitmap state to `(session_id, high_water_seq, bitmap_tail)` for cold checkpoints.
    pub fn checkpoint_summary(&self, session_id: [u8; 32]) -> ReactionBitmapCheckpoint {
        match self.high_water_seq() {
            Some(hw) => ReactionBitmapCheckpoint {
                session_id,
                high_water_seq: hw,
                has_seen: true,
                bitmap_tail: self.canonical_bitmap_tail(),
            },
            None => ReactionBitmapCheckpoint {
                session_id,
                high_water_seq: 0,
                has_seen: false,
                bitmap_tail: [0u64; 8],
            },
        }
    }
}

// ================================================================================================
// 2. Double-Buffered Silent-PCG VOLE Correlation Ring Buffer (Half-Tree GGM SPCOT + Dual-LPN)
// ================================================================================================

/// Ordering and VOLE correlation indexing policy for [`StreamingVoleSession`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderPolicy {
    /// Strict canonical sequence order (`0, 1, 2, ...`): out-of-order packets are rejected
    /// *before* consuming any VOLE ring correlations, preserving exact chained `prev_root -> next_root`
    /// semantics and maximum zero-alloc double-buffered ring throughput (`> 2 kHz`).
    StrictSequential,
    /// Out-of-order delivery within [`SlidingReactionBitmap512`]'s 512-frame sliding window:
    /// per-tick VOLE correlations are derived deterministically by `(session_seed, seq, channel)`
    /// from the Silent-PCG base, and `verified_root` folds per-tick leaf commitments commutatively
    /// so arbitrary network reordering arrives at the identical verified state.
    OutOfOrderWindow512,
}

/// Per-channel chunk capacities for [`SilentVoleConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SilentVoleConfig {
    pub chunk_bits: usize,
    pub chunk_rmfe_wires: usize,
    pub chunk_rmfe_kers: usize,
    pub chunk_masks: usize,
    pub verify_mode: VerifyMode,
    pub order_policy: OrderPolicy,
}

impl SilentVoleConfig {
    /// Validate that all ring capacities and pipelined window sizes are strictly positive.
    pub fn validate(&self) -> Result<(), StreamingVoleError> {
        if self.chunk_bits == 0
            || self.chunk_rmfe_wires == 0
            || self.chunk_rmfe_kers == 0
            || self.chunk_masks == 0
        {
            return Err(StreamingVoleError::InvalidConfig);
        }
        if let VerifyMode::Pipelined { window_k } = self.verify_mode {
            if window_k == 0 {
                return Err(StreamingVoleError::InvalidConfig);
            }
        }
        Ok(())
    }
}

impl Default for SilentVoleConfig {
    fn default() -> Self {
        Self {
            chunk_bits: DEFAULT_CHUNK_BITS,
            chunk_rmfe_wires: DEFAULT_CHUNK_RMFE_WIRES,
            chunk_rmfe_kers: DEFAULT_CHUNK_RMFE_KERS,
            chunk_masks: DEFAULT_CHUNK_MASKS,
            verify_mode: VerifyMode::Immediate,
            order_policy: OrderPolicy::StrictSequential,
        }
    }
}

/// Causal verification cadence for [`StreamingVoleVerifier`] / [`StreamingVoleProver`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyMode {
    /// Immediate per-tick QuickSilver opening (`0`-frame lookahead, ideal for `1–4 kHz` LAN closed-loop).
    Immediate,
    /// `K`-frame pipelined rolling MAC opening (ideal for WAN conveyor-belt streaming) with
    /// deterministic [`StreamingVoleError::FaultyTick`] localization on mismatch.
    Pipelined { window_k: usize },
}

/// Telemetry from the double-buffered Silent-PCG VOLE correlation ring buffer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RingBufferStats {
    pub chunks_expanded: u64,
    pub buffer_swaps: u64,
    pub bit_consumed: u64,
    pub rmfe_wire_consumed: u64,
    pub rmfe_ker_consumed: u64,
    pub mask_consumed: u64,
}

/// Pre-allocated Prover VOLE correlation chunk (reused in-place across background refills).
struct ProverVoleChunk {
    epoch: u64,
    bit_u: Vec<u8>,
    bit_m: Vec<BinExt>,
    rmfe_lo: Vec<u64>,
    rmfe_hi: Vec<u32>,
    rmfe_m: Vec<BinExt>,
    ker_u: Vec<BinExt>,
    ker_m: Vec<BinExt>,
    mask_u: Vec<BinExt>,
    mask_v: Vec<BinExt>,
}

impl ProverVoleChunk {
    fn alloc(cfg: SilentVoleConfig) -> Self {
        Self {
            epoch: 0,
            bit_u: vec![0u8; cfg.chunk_bits],
            bit_m: vec![BinExt::ZERO; cfg.chunk_bits],
            rmfe_lo: vec![0u64; cfg.chunk_rmfe_wires],
            rmfe_hi: vec![0u32; cfg.chunk_rmfe_wires],
            rmfe_m: vec![BinExt::ZERO; cfg.chunk_rmfe_wires],
            ker_u: vec![BinExt::ZERO; cfg.chunk_rmfe_kers],
            ker_m: vec![BinExt::ZERO; cfg.chunk_rmfe_kers],
            mask_u: vec![BinExt::ZERO; cfg.chunk_masks],
            mask_v: vec![BinExt::ZERO; cfg.chunk_masks],
        }
    }
}

impl Drop for ProverVoleChunk {
    fn drop(&mut self) {
        zeroize_slice(&mut self.bit_u, 0);
        zeroize_slice(&mut self.bit_m, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_lo, 0);
        zeroize_slice(&mut self.rmfe_hi, 0);
        zeroize_slice(&mut self.rmfe_m, BinExt::ZERO);
        zeroize_slice(&mut self.ker_u, BinExt::ZERO);
        zeroize_slice(&mut self.ker_m, BinExt::ZERO);
        zeroize_slice(&mut self.mask_u, BinExt::ZERO);
        zeroize_slice(&mut self.mask_v, BinExt::ZERO);
    }
}

/// Pre-allocated Verifier VOLE correlation chunk (reused in-place across background refills).
struct VerifierVoleChunk {
    epoch: u64,
    bit_k: Vec<BinExt>,
    rmfe_k: Vec<BinExt>,
    ker_k: Vec<BinExt>,
    mask_q: Vec<BinExt>,
}

impl VerifierVoleChunk {
    fn alloc(cfg: SilentVoleConfig) -> Self {
        Self {
            epoch: 0,
            bit_k: vec![BinExt::ZERO; cfg.chunk_bits],
            rmfe_k: vec![BinExt::ZERO; cfg.chunk_rmfe_wires],
            ker_k: vec![BinExt::ZERO; cfg.chunk_rmfe_kers],
            mask_q: vec![BinExt::ZERO; cfg.chunk_masks],
        }
    }
}

impl Drop for VerifierVoleChunk {
    fn drop(&mut self) {
        zeroize_slice(&mut self.bit_k, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_k, BinExt::ZERO);
        zeroize_slice(&mut self.ker_k, BinExt::ZERO);
        zeroize_slice(&mut self.mask_q, BinExt::ZERO);
    }
}

/// Prover-side Silent-PCG base state: dense LPN seed + punctured Half-Tree GGM SPCOT sparse vectors
/// (holds zero knowledge of Verifier's secret `Delta`).
struct ProverPcgBase {
    session_seed: u64,
    bit_seed_u: [u8; LPN_SEED_LEN],
    bit_seed_m: [BinExt; LPN_SEED_LEN],
    bit_sparse_u: Vec<u8>,
    bit_sparse_m: Vec<BinExt>,

    rmfe_seed_lo: [u64; LPN_SEED_LEN],
    rmfe_seed_hi: [u32; LPN_SEED_LEN],
    rmfe_seed_m: [BinExt; LPN_SEED_LEN],
    rmfe_sparse_lo: Vec<u64>,
    rmfe_sparse_hi: Vec<u32>,
    rmfe_sparse_m: Vec<BinExt>,

    ker_seed_u: [BinExt; LPN_SEED_LEN],
    ker_seed_m: [BinExt; LPN_SEED_LEN],
    ker_sparse_u: Vec<BinExt>,
    ker_sparse_m: Vec<BinExt>,

    mask_seed_u: [BinExt; LPN_SEED_LEN],
    mask_seed_v: [BinExt; LPN_SEED_LEN],
    mask_sparse_u: Vec<BinExt>,
    mask_sparse_v: Vec<BinExt>,
}

/// Verifier-side Silent-PCG base state: dense LPN keys + full Half-Tree GGM SPCOT keys
/// (holds zero knowledge of Prover's punctured indices `alpha_t` or masks `u`).
struct VerifierPcgBase {
    session_seed: u64,
    bit_seed_k: [BinExt; LPN_SEED_LEN],
    bit_sparse_k: Vec<BinExt>,
    rmfe_seed_k: [BinExt; LPN_SEED_LEN],
    rmfe_sparse_k: Vec<BinExt>,
    ker_seed_k: [BinExt; LPN_SEED_LEN],
    ker_sparse_k: Vec<BinExt>,
    mask_seed_q: [BinExt; LPN_SEED_LEN],
    mask_sparse_q: Vec<BinExt>,
}

impl Drop for ProverPcgBase {
    fn drop(&mut self) {
        zeroize_val(&mut self.session_seed, 0);
        zeroize_slice(&mut self.bit_seed_u, 0);
        zeroize_slice(&mut self.bit_seed_m, BinExt::ZERO);
        zeroize_slice(&mut self.bit_sparse_u, 0);
        zeroize_slice(&mut self.bit_sparse_m, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_seed_lo, 0);
        zeroize_slice(&mut self.rmfe_seed_hi, 0);
        zeroize_slice(&mut self.rmfe_seed_m, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_sparse_lo, 0);
        zeroize_slice(&mut self.rmfe_sparse_hi, 0);
        zeroize_slice(&mut self.rmfe_sparse_m, BinExt::ZERO);
        zeroize_slice(&mut self.ker_seed_u, BinExt::ZERO);
        zeroize_slice(&mut self.ker_seed_m, BinExt::ZERO);
        zeroize_slice(&mut self.ker_sparse_u, BinExt::ZERO);
        zeroize_slice(&mut self.ker_sparse_m, BinExt::ZERO);
        zeroize_slice(&mut self.mask_seed_u, BinExt::ZERO);
        zeroize_slice(&mut self.mask_seed_v, BinExt::ZERO);
        zeroize_slice(&mut self.mask_sparse_u, BinExt::ZERO);
        zeroize_slice(&mut self.mask_sparse_v, BinExt::ZERO);
    }
}

impl Drop for VerifierPcgBase {
    fn drop(&mut self) {
        zeroize_val(&mut self.session_seed, 0);
        zeroize_slice(&mut self.bit_seed_k, BinExt::ZERO);
        zeroize_slice(&mut self.bit_sparse_k, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_seed_k, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_sparse_k, BinExt::ZERO);
        zeroize_slice(&mut self.ker_seed_k, BinExt::ZERO);
        zeroize_slice(&mut self.ker_sparse_k, BinExt::ZERO);
        zeroize_slice(&mut self.mask_seed_q, BinExt::ZERO);
        zeroize_slice(&mut self.mask_sparse_q, BinExt::ZERO);
    }
}

/// Deterministic sequence-indexed correlation stream for [`OrderPolicy::OutOfOrderWindow512`].
struct SeqCorrPrngs {
    bit: SplitMix64,
    rmfe: SplitMix64,
    ker: SplitMix64,
    mask: SplitMix64,
}

impl SeqCorrPrngs {
    #[inline]
    fn for_seq(session_seed: u64, seq: u64) -> Self {
        let s = seq.wrapping_add(1);
        Self {
            bit: SplitMix64::new(session_seed ^ s.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA111_0001),
            rmfe: SplitMix64::new(session_seed ^ s.wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ 0xA222_0002),
            ker: SplitMix64::new(session_seed ^ s.wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0xA333_0003),
            mask: SplitMix64::new(session_seed ^ s.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ 0xA444_0004),
        }
    }

    #[inline]
    fn for_window(session_seed: u64, window_id: u64) -> SplitMix64 {
        SplitMix64::new(
            session_seed
                ^ window_id.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
                ^ 0xB555_0005,
        )
    }
}

impl ProverPcgBase {
    #[inline]
    fn sample_bit(&self, prng: &mut SplitMix64) -> (u8, BinExt) {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        let u = self.bit_seed_u[a]
            ^ self.bit_seed_u[b]
            ^ self.bit_seed_u[c]
            ^ self.bit_seed_u[d]
            ^ self.bit_sparse_u[sp];
        let m = self.bit_seed_m[a]
            ^ self.bit_seed_m[b]
            ^ self.bit_seed_m[c]
            ^ self.bit_seed_m[d]
            ^ self.bit_sparse_m[sp];
        (u, m)
    }

    #[inline]
    fn sample_rmfe_wire(&self, prng: &mut SplitMix64) -> (u64, u32, BinExt) {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        let lo = self.rmfe_seed_lo[a]
            ^ self.rmfe_seed_lo[b]
            ^ self.rmfe_seed_lo[c]
            ^ self.rmfe_seed_lo[d]
            ^ self.rmfe_sparse_lo[sp];
        let hi = self.rmfe_seed_hi[a]
            ^ self.rmfe_seed_hi[b]
            ^ self.rmfe_seed_hi[c]
            ^ self.rmfe_seed_hi[d]
            ^ self.rmfe_sparse_hi[sp];
        let m = self.rmfe_seed_m[a]
            ^ self.rmfe_seed_m[b]
            ^ self.rmfe_seed_m[c]
            ^ self.rmfe_seed_m[d]
            ^ self.rmfe_sparse_m[sp];
        (lo, hi, m)
    }

    #[inline]
    fn sample_rmfe_ker(&self, prng: &mut SplitMix64) -> (BinExt, BinExt) {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        let u = self.ker_seed_u[a]
            ^ self.ker_seed_u[b]
            ^ self.ker_seed_u[c]
            ^ self.ker_seed_u[d]
            ^ self.ker_sparse_u[sp];
        let m = self.ker_seed_m[a]
            ^ self.ker_seed_m[b]
            ^ self.ker_seed_m[c]
            ^ self.ker_seed_m[d]
            ^ self.ker_sparse_m[sp];
        (u, m)
    }

    #[inline]
    fn sample_mask(&self, prng: &mut SplitMix64) -> (BinExt, BinExt) {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        let u = self.mask_seed_u[a]
            ^ self.mask_seed_u[b]
            ^ self.mask_seed_u[c]
            ^ self.mask_seed_u[d]
            ^ self.mask_sparse_u[sp];
        let v = self.mask_seed_v[a]
            ^ self.mask_seed_v[b]
            ^ self.mask_seed_v[c]
            ^ self.mask_seed_v[d]
            ^ self.mask_sparse_v[sp];
        (u, v)
    }
}

impl VerifierPcgBase {
    #[inline]
    fn sample_bit(&self, prng: &mut SplitMix64) -> BinExt {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        self.bit_seed_k[a]
            ^ self.bit_seed_k[b]
            ^ self.bit_seed_k[c]
            ^ self.bit_seed_k[d]
            ^ self.bit_sparse_k[sp]
    }

    #[inline]
    fn sample_rmfe_wire(&self, prng: &mut SplitMix64) -> BinExt {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        self.rmfe_seed_k[a]
            ^ self.rmfe_seed_k[b]
            ^ self.rmfe_seed_k[c]
            ^ self.rmfe_seed_k[d]
            ^ self.rmfe_sparse_k[sp]
    }

    #[inline]
    fn sample_rmfe_ker(&self, prng: &mut SplitMix64) -> BinExt {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        self.ker_seed_k[a]
            ^ self.ker_seed_k[b]
            ^ self.ker_seed_k[c]
            ^ self.ker_seed_k[d]
            ^ self.ker_sparse_k[sp]
    }

    #[inline]
    fn sample_mask(&self, prng: &mut SplitMix64) -> BinExt {
        let ([a, b, c, d], sp) = lpn_row_indices(prng);
        self.mask_seed_q[a]
            ^ self.mask_seed_q[b]
            ^ self.mask_seed_q[c]
            ^ self.mask_seed_q[d]
            ^ self.mask_sparse_q[sp]
    }
}

#[inline(always)]
fn lpn_row_indices(prng: &mut SplitMix64) -> ([usize; 4], usize) {
    let w = prng.next_u64();
    let i0 = (w as usize) & (LPN_SEED_LEN - 1);
    let i1 = ((w >> 8) as usize) & (LPN_SEED_LEN - 1);
    let i2 = ((w >> 16) as usize) & (LPN_SEED_LEN - 1);
    let i3 = ((w >> 24) as usize) & (LPN_SEED_LEN - 1);
    let sp = ((w >> 32) as usize) & (SPCOT_TOTAL - 1);
    ([i0, i1, i2, i3], sp)
}

impl ProverPcgBase {
    fn expand_chunk_in_place(&self, epoch: u64, out: &mut ProverVoleChunk) {
        out.epoch = epoch;
        // Channel 0: Scalar Bit-VOLEs
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1111);
        for i in 0..out.bit_u.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.bit_u[i] = self.bit_seed_u[a]
                ^ self.bit_seed_u[b]
                ^ self.bit_seed_u[c]
                ^ self.bit_seed_u[d]
                ^ self.bit_sparse_u[sp];
            out.bit_m[i] = self.bit_seed_m[a]
                ^ self.bit_seed_m[b]
                ^ self.bit_seed_m[c]
                ^ self.bit_seed_m[d]
                ^ self.bit_sparse_m[sp];
        }
        // Channel 1: RMFE-96 Wire VOLEs (`phi` is F_2-linear, so XOR preserves Im(phi)!)
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ 0x2222);
        for i in 0..out.rmfe_lo.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.rmfe_lo[i] = self.rmfe_seed_lo[a]
                ^ self.rmfe_seed_lo[b]
                ^ self.rmfe_seed_lo[c]
                ^ self.rmfe_seed_lo[d]
                ^ self.rmfe_sparse_lo[sp];
            out.rmfe_hi[i] = self.rmfe_seed_hi[a]
                ^ self.rmfe_seed_hi[b]
                ^ self.rmfe_seed_hi[c]
                ^ self.rmfe_seed_hi[d]
                ^ self.rmfe_sparse_hi[sp];
            out.rmfe_m[i] = self.rmfe_seed_m[a]
                ^ self.rmfe_seed_m[b]
                ^ self.rmfe_seed_m[c]
                ^ self.rmfe_seed_m[d]
                ^ self.rmfe_sparse_m[sp];
        }
        // Channel 2: RMFE-96 Kernel VOLEs (`ker(psi)` is F_2-linear, so XOR preserves ker(psi)!)
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0x3333);
        for i in 0..out.ker_u.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.ker_u[i] = self.ker_seed_u[a]
                ^ self.ker_seed_u[b]
                ^ self.ker_seed_u[c]
                ^ self.ker_seed_u[d]
                ^ self.ker_sparse_u[sp];
            out.ker_m[i] = self.ker_seed_m[a]
                ^ self.ker_seed_m[b]
                ^ self.ker_seed_m[c]
                ^ self.ker_seed_m[d]
                ^ self.ker_sparse_m[sp];
        }
        // Channel 3: QuickSilver uniform 320-bit hiding masks `(u*, v*)`
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ 0x4444);
        for i in 0..out.mask_u.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.mask_u[i] = self.mask_seed_u[a]
                ^ self.mask_seed_u[b]
                ^ self.mask_seed_u[c]
                ^ self.mask_seed_u[d]
                ^ self.mask_sparse_u[sp];
            out.mask_v[i] = self.mask_seed_v[a]
                ^ self.mask_seed_v[b]
                ^ self.mask_seed_v[c]
                ^ self.mask_seed_v[d]
                ^ self.mask_sparse_v[sp];
        }
    }
}

impl VerifierPcgBase {
    fn expand_chunk_in_place(&self, epoch: u64, out: &mut VerifierVoleChunk) {
        out.epoch = epoch;
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1111);
        for i in 0..out.bit_k.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.bit_k[i] = self.bit_seed_k[a]
                ^ self.bit_seed_k[b]
                ^ self.bit_seed_k[c]
                ^ self.bit_seed_k[d]
                ^ self.bit_sparse_k[sp];
        }
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ 0x2222);
        for i in 0..out.rmfe_k.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.rmfe_k[i] = self.rmfe_seed_k[a]
                ^ self.rmfe_seed_k[b]
                ^ self.rmfe_seed_k[c]
                ^ self.rmfe_seed_k[d]
                ^ self.rmfe_sparse_k[sp];
        }
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0x94D0_49BB_1331_11EB) ^ 0x3333);
        for i in 0..out.ker_k.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.ker_k[i] = self.ker_seed_k[a]
                ^ self.ker_seed_k[b]
                ^ self.ker_seed_k[c]
                ^ self.ker_seed_k[d]
                ^ self.ker_sparse_k[sp];
        }
        let mut prng = SplitMix64::new(self.session_seed ^ epoch.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ 0x4444);
        for i in 0..out.mask_q.len() {
            let ([a, b, c, d], sp) = lpn_row_indices(&mut prng);
            out.mask_q[i] = self.mask_seed_q[a]
                ^ self.mask_seed_q[b]
                ^ self.mask_seed_q[c]
                ^ self.mask_seed_q[d]
                ^ self.mask_sparse_q[sp];
        }
    }
}

/// Construct synchronized `(ProverPcgBase, VerifierPcgBase)` via Half-Tree GGM SPCOT + base VOLEs.
///
/// For each of the `SPCOT_TREES` trees, Verifier expands the full Half-Tree GGM from a secret root
/// seed; Prover receives the punctured siblings excluding secret noise index `alpha_t` plus the
/// single 1-time base-OT tree sum `T_t = (XOR_j Q_j) ^ (e_t * Delta)`. Prover reconstructs all
/// non-punctured leaves and solves `V[alpha_t] = (XOR_{j != alpha_t} V[j]) ^ T_t = Q[alpha_t] ^ e_t * Delta`.
fn setup_silent_pcg_pair(
    session_id: [u8; 32],
    delta: BinExt,
    rng: &mut XofRng,
) -> (ProverPcgBase, VerifierPcgBase) {
    let mut iv_bytes = [0u8; 16];
    rng.fill(&mut iv_bytes);
    let iv = [load_le64(&iv_bytes[0..8]), load_le64(&iv_bytes[8..16])];
    let session_seed = load_le64(&session_id[0..8]) ^ load_le64(&session_id[8..16]);

    // 1. Dense base VOLE correlations (`LPN_SEED_LEN` per channel).
    let mut bit_seed_u = [0u8; LPN_SEED_LEN];
    let mut bit_seed_m = [BinExt::ZERO; LPN_SEED_LEN];
    let mut bit_seed_k = [BinExt::ZERO; LPN_SEED_LEN];
    let mut rmfe_seed_lo = [0u64; LPN_SEED_LEN];
    let mut rmfe_seed_hi = [0u32; LPN_SEED_LEN];
    let mut rmfe_seed_m = [BinExt::ZERO; LPN_SEED_LEN];
    let mut rmfe_seed_k = [BinExt::ZERO; LPN_SEED_LEN];
    let mut ker_seed_u = [BinExt::ZERO; LPN_SEED_LEN];
    let mut ker_seed_m = [BinExt::ZERO; LPN_SEED_LEN];
    let mut ker_seed_k = [BinExt::ZERO; LPN_SEED_LEN];
    let mut mask_seed_u = [BinExt::ZERO; LPN_SEED_LEN];
    let mut mask_seed_v = [BinExt::ZERO; LPN_SEED_LEN];
    let mut mask_seed_q = [BinExt::ZERO; LPN_SEED_LEN];

    for i in 0..LPN_SEED_LEN {
        let bu = (rng.next_u64() & 1) as u8;
        let bm = rng_ext(rng);
        bit_seed_u[i] = bu;
        bit_seed_m[i] = bm;
        bit_seed_k[i] = ct_xor_binext_if(bm, delta, bu as u64);

        let rlo = rng.next_u64();
        let rhi = rng.next_u64() as u32;
        let rm = rng_ext(rng);
        rmfe_seed_lo[i] = rlo;
        rmfe_seed_hi[i] = rhi;
        rmfe_seed_m[i] = rm;
        rmfe_seed_k[i] = rm ^ (Rmfe96_320::encode96(rlo, rhi) * delta);

        let ku = project_rmfe96_kernel(rng_ext(rng));
        let km = rng_ext(rng);
        ker_seed_u[i] = ku;
        ker_seed_m[i] = km;
        ker_seed_k[i] = km ^ (ku * delta);

        let mu = rng_ext(rng);
        let mv = rng_ext(rng);
        mask_seed_u[i] = mu;
        mask_seed_v[i] = mv;
        mask_seed_q[i] = mv ^ (mu * delta);
    }

    // 2. Punctured Half-Tree GGM SPCOT sparse vectors (`SPCOT_TREES` trees x `SPCOT_LEAVES` leaves).
    let mut bit_sparse_u = vec![0u8; SPCOT_TOTAL];
    let mut bit_sparse_m = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut bit_sparse_k = vec![BinExt::ZERO; SPCOT_TOTAL];

    let mut rmfe_sparse_lo = vec![0u64; SPCOT_TOTAL];
    let mut rmfe_sparse_hi = vec![0u32; SPCOT_TOTAL];
    let mut rmfe_sparse_m = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut rmfe_sparse_k = vec![BinExt::ZERO; SPCOT_TOTAL];

    let mut ker_sparse_u = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut ker_sparse_m = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut ker_sparse_k = vec![BinExt::ZERO; SPCOT_TOTAL];

    let mut mask_sparse_u = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut mask_sparse_v = vec![BinExt::ZERO; SPCOT_TOTAL];
    let mut mask_sparse_q = vec![BinExt::ZERO; SPCOT_TOTAL];

    for t in 0..SPCOT_TREES {
        let mut root = [0u8; 16];
        rng.fill(&mut root);
        let alpha = (rng.next_u64() as usize) & (SPCOT_LEAVES - 1);

        // Verifier expands full Half-Tree GGM from `root`.
        let v_heap = expand_half_tree_16(&root, iv, t as u32, SPCOT_DEPTH);
        let v_leaves = &v_heap[SPCOT_LEAVES..2 * SPCOT_LEAVES];

        // 1-out-of-2^d punctured sibling opening handed to Prover (Verifier never learns `alpha`).
        let sibs = open_half_tree_16(&v_heap, SPCOT_DEPTH, alpha);
        let p_leaves = reconstruct_half_tree_16(&sibs, iv, t as u32, SPCOT_DEPTH, alpha);

        // Noise payloads at the punctured leaf `alpha` for all 4 channels.
        let e_bit = 1u8;
        let e_rmfe_lo = rng.next_u64() | 1;
        let e_rmfe_hi = rng.next_u64() as u32;
        let e_ker = project_rmfe96_kernel(rng_ext(rng));
        let e_mask = rng_ext(rng);

        let mut sum_q_bit = BinExt::ZERO;
        let mut sum_q_rmfe = BinExt::ZERO;
        let mut sum_q_ker = BinExt::ZERO;
        let mut sum_q_mask = BinExt::ZERO;

        let base_off = t * SPCOT_LEAVES;
        for j in 0..SPCOT_LEAVES {
            let qb = leaf_seed_to_binext(&v_leaves[j], iv, t as u32, j as u32, 0);
            let qr = leaf_seed_to_binext(&v_leaves[j], iv, t as u32, j as u32, 1);
            let qk = leaf_seed_to_binext(&v_leaves[j], iv, t as u32, j as u32, 2);
            let qm = leaf_seed_to_binext(&v_leaves[j], iv, t as u32, j as u32, 3);
            bit_sparse_k[base_off + j] = qb;
            rmfe_sparse_k[base_off + j] = qr;
            ker_sparse_k[base_off + j] = qk;
            mask_sparse_q[base_off + j] = qm;
            sum_q_bit ^= qb;
            sum_q_rmfe ^= qr;
            sum_q_ker ^= qk;
            sum_q_mask ^= qm;
        }

        // Base-OT tree sums delivered to Prover: `T = (XOR_all Q) ^ (e * Delta)`.
        let t_bit = sum_q_bit ^ delta;
        let t_rmfe = sum_q_rmfe ^ (Rmfe96_320::encode96(e_rmfe_lo, e_rmfe_hi) * delta);
        let t_ker = sum_q_ker ^ (e_ker * delta);
        let t_mask = sum_q_mask ^ (e_mask * delta);

        // Prover fills all `j != alpha` from reconstructed leaves and solves `j == alpha` via `T`.
        let mut p_sum_bit = BinExt::ZERO;
        let mut p_sum_rmfe = BinExt::ZERO;
        let mut p_sum_ker = BinExt::ZERO;
        let mut p_sum_mask = BinExt::ZERO;
        for j in 0..SPCOT_LEAVES {
            if let Some(ref sd) = p_leaves[j] {
                let pb = leaf_seed_to_binext(sd, iv, t as u32, j as u32, 0);
                let pr = leaf_seed_to_binext(sd, iv, t as u32, j as u32, 1);
                let pk = leaf_seed_to_binext(sd, iv, t as u32, j as u32, 2);
                let pm = leaf_seed_to_binext(sd, iv, t as u32, j as u32, 3);
                bit_sparse_m[base_off + j] = pb;
                rmfe_sparse_m[base_off + j] = pr;
                ker_sparse_m[base_off + j] = pk;
                mask_sparse_v[base_off + j] = pm;
                p_sum_bit ^= pb;
                p_sum_rmfe ^= pr;
                p_sum_ker ^= pk;
                p_sum_mask ^= pm;
            }
        }
        bit_sparse_u[base_off + alpha] = e_bit;
        bit_sparse_m[base_off + alpha] = p_sum_bit ^ t_bit;
        rmfe_sparse_lo[base_off + alpha] = e_rmfe_lo;
        rmfe_sparse_hi[base_off + alpha] = e_rmfe_hi;
        rmfe_sparse_m[base_off + alpha] = p_sum_rmfe ^ t_rmfe;
        ker_sparse_u[base_off + alpha] = e_ker;
        ker_sparse_m[base_off + alpha] = p_sum_ker ^ t_ker;
        mask_sparse_u[base_off + alpha] = e_mask;
        mask_sparse_v[base_off + alpha] = p_sum_mask ^ t_mask;
        zeroize_slice(&mut root, 0);
    }
    zeroize_slice(&mut iv_bytes, 0);

    (
        ProverPcgBase {
            session_seed,
            bit_seed_u,
            bit_seed_m,
            bit_sparse_u,
            bit_sparse_m,
            rmfe_seed_lo,
            rmfe_seed_hi,
            rmfe_seed_m,
            rmfe_sparse_lo,
            rmfe_sparse_hi,
            rmfe_sparse_m,
            ker_seed_u,
            ker_seed_m,
            ker_sparse_u,
            ker_sparse_m,
            mask_seed_u,
            mask_seed_v,
            mask_sparse_u,
            mask_sparse_v,
        },
        VerifierPcgBase {
            session_seed,
            bit_seed_k,
            bit_sparse_k,
            rmfe_seed_k,
            rmfe_sparse_k,
            ker_seed_k,
            ker_sparse_k,
            mask_seed_q,
            mask_sparse_q,
        },
    )
}

/// Staged transactional cursor over [`DoubleBufferedRing`] so rejected packets consume zero
/// correlations and cannot desynchronize an honest continuing session (`SV-04`).
#[derive(Clone, Copy)]
struct StagedRingCursor {
    use_next: bool,
    bit_cursor: usize,
    rmfe_cursor: usize,
    ker_cursor: usize,
    mask_cursor: usize,
    bit_delta: u64,
    rmfe_delta: u64,
    ker_delta: u64,
    mask_delta: u64,
}

/// Generic double-buffered background-replenished ring buffer (`0` hot-path heap allocations).
#[cfg(not(target_arch = "wasm32"))]
struct DoubleBufSlot<C> {
    /// Buffer handed back to the worker to refill in-place for `next_epoch`.
    to_fill: Option<(u64, Box<C>)>,
    /// Pre-filled back buffer ready for O(1) foreground swap.
    ready: Option<Box<C>>,
    shutdown: bool,
}

#[cfg(not(target_arch = "wasm32"))]
struct DoubleBufferedRing<C: Send + 'static> {
    front: Box<C>,
    /// Pre-fetched next-epoch chunk held non-destructively during transactional staging.
    staged_next: Option<Box<C>>,
    shared: Arc<(Mutex<DoubleBufSlot<C>>, Condvar)>,
    worker: Option<JoinHandle<()>>,
    next_epoch: u64,
    bit_cursor: usize,
    rmfe_cursor: usize,
    ker_cursor: usize,
    mask_cursor: usize,
    stats: RingBufferStats,
}

#[cfg(not(target_arch = "wasm32"))]
impl<C: Send + 'static> DoubleBufferedRing<C> {
    fn new<F>(mut front: Box<C>, back: Box<C>, mut fill_fn: F) -> Self
    where
        F: FnMut(u64, &mut C) + Send + 'static,
    {
        // Populate epoch 0 synchronously into `front`, then hand `back` (epoch 1) to the worker.
        fill_fn(0, &mut front);
        let shared = Arc::new((
            Mutex::new(DoubleBufSlot {
                to_fill: Some((1, back)),
                ready: None,
                shutdown: false,
            }),
            Condvar::new(),
        ));
        let bg = Arc::clone(&shared);
        let worker = thread::spawn(move || {
            let (lock, cv) = &*bg;
            loop {
                let task = {
                    let mut guard = lock.lock().unwrap();
                    while guard.to_fill.is_none() && !guard.shutdown {
                        guard = cv.wait(guard).unwrap();
                    }
                    if guard.shutdown {
                        return;
                    }
                    guard.to_fill.take()
                };
                if let Some((epoch, mut buf)) = task {
                    fill_fn(epoch, &mut buf);
                    let mut guard = lock.lock().unwrap();
                    guard.ready = Some(buf);
                    cv.notify_all();
                }
            }
        });
        Self {
            front,
            staged_next: None,
            shared,
            worker: Some(worker),
            next_epoch: 2,
            bit_cursor: 0,
            rmfe_cursor: 0,
            ker_cursor: 0,
            mask_cursor: 0,
            stats: RingBufferStats { chunks_expanded: 1, ..RingBufferStats::default() },
        }
    }

    #[inline]
    fn begin_staged(&self) -> StagedRingCursor {
        StagedRingCursor {
            use_next: false,
            bit_cursor: self.bit_cursor,
            rmfe_cursor: self.rmfe_cursor,
            ker_cursor: self.ker_cursor,
            mask_cursor: self.mask_cursor,
            bit_delta: 0,
            rmfe_delta: 0,
            ker_delta: 0,
            mask_delta: 0,
        }
    }

    /// Populate `self.staged_next` from the worker WITHOUT overwriting `self.front` (so rollback
    /// on a rejected packet is 100% lossless!).
    #[cold]
    fn ensure_staged_next(&mut self) {
        if self.staged_next.is_some() {
            return;
        }
        let (lock, cv) = &*self.shared;
        let mut guard = lock.lock().unwrap();
        while guard.ready.is_none() {
            guard = cv.wait(guard).unwrap();
        }
        self.staged_next = guard.ready.take();
    }

    /// Commit a staged cursor after a tick verifies cleanly.
    #[inline]
    fn commit_staged(&mut self, staged: StagedRingCursor) {
        if staged.use_next {
            let fresh = self.staged_next.take().expect("staged_next populated before use_next");
            let spent = core::mem::replace(&mut self.front, fresh);
            let (lock, cv) = &*self.shared;
            let mut guard = lock.lock().unwrap();
            guard.to_fill = Some((self.next_epoch, spent));
            self.next_epoch += 1;
            cv.notify_all();
            drop(guard);
            self.stats.chunks_expanded += 1;
            self.stats.buffer_swaps += 1;
        }
        self.bit_cursor = staged.bit_cursor;
        self.rmfe_cursor = staged.rmfe_cursor;
        self.ker_cursor = staged.ker_cursor;
        self.mask_cursor = staged.mask_cursor;
        self.stats.bit_consumed += staged.bit_delta;
        self.stats.rmfe_wire_consumed += staged.rmfe_delta;
        self.stats.rmfe_ker_consumed += staged.ker_delta;
        self.stats.mask_consumed += staged.mask_delta;
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl<C: Send + 'static> Drop for DoubleBufferedRing<C> {
    fn drop(&mut self) {
        {
            let (lock, cv) = &*self.shared;
            let mut guard = lock.lock().unwrap();
            guard.shutdown = true;
            cv.notify_all();
        }
        if let Some(h) = self.worker.take() {
            let _ = h.join();
        }
        // Drop queued chunks explicitly after worker exit so `C::drop` zeroizes them deterministically.
        self.staged_next = None;
        let (lock, _) = &*self.shared;
        if let Ok(mut guard) = lock.lock() {
            guard.to_fill = None;
            guard.ready = None;
        }
    }
}

/// Single-threaded `wasm32` ring buffer: keeps a secondary staging chunk so rejected ticks roll
/// back without losing `front` (`0` threads, `0` hot-path allocations).
#[cfg(target_arch = "wasm32")]
struct DoubleBufferedRing<C: 'static> {
    front: Box<C>,
    back: Box<C>,
    staged_next_ready: bool,
    fill_fn: Box<dyn FnMut(u64, &mut C)>,
    next_epoch: u64,
    bit_cursor: usize,
    rmfe_cursor: usize,
    ker_cursor: usize,
    mask_cursor: usize,
    stats: RingBufferStats,
}

#[cfg(target_arch = "wasm32")]
impl<C: 'static> DoubleBufferedRing<C> {
    fn new<F>(mut front: Box<C>, back: Box<C>, mut fill_fn: F) -> Self
    where
        F: FnMut(u64, &mut C) + 'static,
    {
        fill_fn(0, &mut front);
        Self {
            front,
            back,
            staged_next_ready: false,
            fill_fn: Box::new(fill_fn),
            next_epoch: 1,
            bit_cursor: 0,
            rmfe_cursor: 0,
            ker_cursor: 0,
            mask_cursor: 0,
            stats: RingBufferStats { chunks_expanded: 1, ..RingBufferStats::default() },
        }
    }

    #[inline]
    fn begin_staged(&self) -> StagedRingCursor {
        StagedRingCursor {
            use_next: false,
            bit_cursor: self.bit_cursor,
            rmfe_cursor: self.rmfe_cursor,
            ker_cursor: self.ker_cursor,
            mask_cursor: self.mask_cursor,
            bit_delta: 0,
            rmfe_delta: 0,
            ker_delta: 0,
            mask_delta: 0,
        }
    }

    #[cold]
    fn ensure_staged_next(&mut self) {
        if !self.staged_next_ready {
            (self.fill_fn)(self.next_epoch, &mut self.back);
            self.staged_next_ready = true;
        }
    }

    #[inline]
    fn commit_staged(&mut self, staged: StagedRingCursor) {
        if staged.use_next {
            debug_assert!(self.staged_next_ready);
            core::mem::swap(&mut self.front, &mut self.back);
            self.staged_next_ready = false;
            self.next_epoch += 1;
            self.stats.chunks_expanded += 1;
            self.stats.buffer_swaps += 1;
        }
        self.bit_cursor = staged.bit_cursor;
        self.rmfe_cursor = staged.rmfe_cursor;
        self.ker_cursor = staged.ker_cursor;
        self.mask_cursor = staged.mask_cursor;
        self.stats.bit_consumed += staged.bit_delta;
        self.stats.rmfe_wire_consumed += staged.rmfe_delta;
        self.stats.rmfe_ker_consumed += staged.ker_delta;
        self.stats.mask_consumed += staged.mask_delta;
    }
}

impl DoubleBufferedRing<ProverVoleChunk> {
    #[inline(always)]
    fn active_chunk(&self, use_next: bool) -> &ProverVoleChunk {
        if !use_next {
            &self.front
        } else {
            #[cfg(not(target_arch = "wasm32"))]
            {
                self.staged_next.as_deref().expect("staged_next populated")
            }
            #[cfg(target_arch = "wasm32")]
            {
                &self.back
            }
        }
    }

    #[inline(always)]
    fn staged_roll_to_next(&mut self, staged: &mut StagedRingCursor) -> Result<(), StreamingVoleError> {
        if staged.use_next {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        self.ensure_staged_next();
        staged.use_next = true;
        staged.bit_cursor = 0;
        staged.rmfe_cursor = 0;
        staged.ker_cursor = 0;
        staged.mask_cursor = 0;
        Ok(())
    }

    #[inline(always)]
    fn staged_ensure_capacity(
        &mut self,
        staged: &mut StagedRingCursor,
        bits: usize,
        rmfe: usize,
        ker: usize,
        masks: usize,
    ) -> Result<(), StreamingVoleError> {
        let ch = self.active_chunk(staged.use_next);
        if staged.bit_cursor.saturating_add(bits) > ch.bit_u.len()
            || staged.rmfe_cursor.saturating_add(rmfe) > ch.rmfe_lo.len()
            || staged.ker_cursor.saturating_add(ker) > ch.ker_u.len()
            || staged.mask_cursor.saturating_add(masks) > ch.mask_u.len()
        {
            self.staged_roll_to_next(staged)?;
            let ch2 = self.active_chunk(true);
            if bits > ch2.bit_u.len()
                || rmfe > ch2.rmfe_lo.len()
                || ker > ch2.ker_u.len()
                || masks > ch2.mask_u.len()
            {
                return Err(StreamingVoleError::ChunkCapacityExceeded);
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn staged_take_bit(&mut self, staged: &mut StagedRingCursor) -> Result<(u8, BinExt), StreamingVoleError> {
        if staged.bit_cursor >= self.active_chunk(staged.use_next).bit_u.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.bit_cursor;
        if idx >= ch.bit_u.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.bit_cursor += 1;
        staged.bit_delta += 1;
        Ok((ch.bit_u[idx], ch.bit_m[idx]))
    }

    #[inline(always)]
    fn staged_take_rmfe_wire(
        &mut self,
        staged: &mut StagedRingCursor,
    ) -> Result<(u64, u32, BinExt), StreamingVoleError> {
        if staged.rmfe_cursor >= self.active_chunk(staged.use_next).rmfe_lo.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.rmfe_cursor;
        if idx >= ch.rmfe_lo.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.rmfe_cursor += 1;
        staged.rmfe_delta += 1;
        Ok((ch.rmfe_lo[idx], ch.rmfe_hi[idx], ch.rmfe_m[idx]))
    }

    #[inline(always)]
    fn staged_take_rmfe_ker(
        &mut self,
        staged: &mut StagedRingCursor,
    ) -> Result<(BinExt, BinExt), StreamingVoleError> {
        if staged.ker_cursor >= self.active_chunk(staged.use_next).ker_u.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.ker_cursor;
        if idx >= ch.ker_u.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.ker_cursor += 1;
        staged.ker_delta += 1;
        Ok((ch.ker_u[idx], ch.ker_m[idx]))
    }

    #[inline(always)]
    fn staged_take_mask(
        &mut self,
        staged: &mut StagedRingCursor,
    ) -> Result<(BinExt, BinExt), StreamingVoleError> {
        if staged.mask_cursor >= self.active_chunk(staged.use_next).mask_u.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.mask_cursor;
        if idx >= ch.mask_u.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.mask_cursor += 1;
        staged.mask_delta += 1;
        Ok((ch.mask_u[idx], ch.mask_v[idx]))
    }
}

impl DoubleBufferedRing<VerifierVoleChunk> {
    #[inline(always)]
    fn active_chunk(&self, use_next: bool) -> &VerifierVoleChunk {
        if !use_next {
            &self.front
        } else {
            #[cfg(not(target_arch = "wasm32"))]
            {
                self.staged_next.as_deref().expect("staged_next populated")
            }
            #[cfg(target_arch = "wasm32")]
            {
                &self.back
            }
        }
    }

    #[inline(always)]
    fn staged_roll_to_next(&mut self, staged: &mut StagedRingCursor) -> Result<(), StreamingVoleError> {
        if staged.use_next {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        self.ensure_staged_next();
        staged.use_next = true;
        staged.bit_cursor = 0;
        staged.rmfe_cursor = 0;
        staged.ker_cursor = 0;
        staged.mask_cursor = 0;
        Ok(())
    }

    #[inline(always)]
    fn staged_ensure_capacity(
        &mut self,
        staged: &mut StagedRingCursor,
        bits: usize,
        rmfe: usize,
        ker: usize,
        masks: usize,
    ) -> Result<(), StreamingVoleError> {
        let ch = self.active_chunk(staged.use_next);
        if staged.bit_cursor.saturating_add(bits) > ch.bit_k.len()
            || staged.rmfe_cursor.saturating_add(rmfe) > ch.rmfe_k.len()
            || staged.ker_cursor.saturating_add(ker) > ch.ker_k.len()
            || staged.mask_cursor.saturating_add(masks) > ch.mask_q.len()
        {
            self.staged_roll_to_next(staged)?;
            let ch2 = self.active_chunk(true);
            if bits > ch2.bit_k.len()
                || rmfe > ch2.rmfe_k.len()
                || ker > ch2.ker_k.len()
                || masks > ch2.mask_q.len()
            {
                return Err(StreamingVoleError::ChunkCapacityExceeded);
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn staged_take_bit(&mut self, staged: &mut StagedRingCursor) -> Result<BinExt, StreamingVoleError> {
        if staged.bit_cursor >= self.active_chunk(staged.use_next).bit_k.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.bit_cursor;
        if idx >= ch.bit_k.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.bit_cursor += 1;
        staged.bit_delta += 1;
        Ok(ch.bit_k[idx])
    }

    #[inline(always)]
    fn staged_take_rmfe_wire(
        &mut self,
        staged: &mut StagedRingCursor,
    ) -> Result<BinExt, StreamingVoleError> {
        if staged.rmfe_cursor >= self.active_chunk(staged.use_next).rmfe_k.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.rmfe_cursor;
        if idx >= ch.rmfe_k.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.rmfe_cursor += 1;
        staged.rmfe_delta += 1;
        Ok(ch.rmfe_k[idx])
    }

    #[inline(always)]
    fn staged_take_rmfe_ker(
        &mut self,
        staged: &mut StagedRingCursor,
    ) -> Result<BinExt, StreamingVoleError> {
        if staged.ker_cursor >= self.active_chunk(staged.use_next).ker_k.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.ker_cursor;
        if idx >= ch.ker_k.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.ker_cursor += 1;
        staged.ker_delta += 1;
        Ok(ch.ker_k[idx])
    }

    #[inline(always)]
    fn staged_take_mask(&mut self, staged: &mut StagedRingCursor) -> Result<BinExt, StreamingVoleError> {
        if staged.mask_cursor >= self.active_chunk(staged.use_next).mask_q.len() {
            self.staged_roll_to_next(staged)?;
        }
        let ch = self.active_chunk(staged.use_next);
        let idx = staged.mask_cursor;
        if idx >= ch.mask_q.len() {
            return Err(StreamingVoleError::ChunkCapacityExceeded);
        }
        staged.mask_cursor += 1;
        staged.mask_delta += 1;
        Ok(ch.mask_q[idx])
    }
}

// ================================================================================================
// 3. Causal Interactive StreamingVoleSession (Immediate + Pipelined K-Frame + MicroVoleith Freeze)
// ================================================================================================

/// Errors returned by [`StreamingVoleProver`] / [`StreamingVoleVerifier`] and cold checkpointing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamingVoleError {
    OsEntropy,
    /// Invalid [`SilentVoleConfig`] (e.g. zero ring capacity or `window_k == 0`).
    InvalidConfig,
    /// Single tick exceeded the configured ring chunk capacity.
    ChunkCapacityExceeded,
    /// Packet arrived out of sequence in [`OrderPolicy::StrictSequential`] mode (rejected before
    /// consuming any VOLE correlations).
    OutOfOrder { expected: u64, got: u64 },
    /// Pipelined window already contains `window_k` unverified frames; flush and verify first.
    PipelineWindowFull { window_k: usize },
    /// Prover already flushed the active pipelined window and must receive a verified receipt
    /// before buffering additional ticks.
    PipelineAwaitingAck,
    /// Attempted to freeze or match a cold checkpoint while `pending_len > 0` pipelined ticks
    /// remain unverified (`SV-01`).
    UnverifiedPendingWindow { pending_len: usize },
    Bitmap(BitmapError),
    /// Deterministic cheat localization identifying the exact offending sequence frame.
    FaultyTick { seq: u64 },
    /// Malicious `d_r` outside `ker(psi_{96,320})` caught immediately on packet arrival.
    KernelViolation { seq: u64, gate_idx: usize },
    /// Pipelined window commitment mismatch during dispute localization.
    CommitmentMismatch { seq: u64 },
    PipelineDesync { expected_len: usize, got_len: usize },
    InvalidSystem(WordOpsError),
    WitnessLength,
    PubIoOutOfRange,
    PubIoMismatch(usize),
    UnsatisfiedRow(usize),
    BadPacketFormat,
    /// Invalid circuit gadget parameter (e.g. out-of-range RMFE lane, empty reduction, bad width).
    InvalidCircuitParam,
    /// Signed/unsigned constant or witness value exceeds the exact checked bit width.
    RangeOverflow,
    /// Public KKT / protocol header failed total validation prior to indexing or arithmetic.
    InvalidHeader(&'static str),
    MicroVoleith(MicroVoleithError),
    CheckpointMismatch,
}

impl From<BitmapError> for StreamingVoleError {
    fn from(e: BitmapError) -> Self {
        Self::Bitmap(e)
    }
}

impl From<MicroVoleithError> for StreamingVoleError {
    fn from(e: MicroVoleithError) -> Self {
        Self::MicroVoleith(e)
    }
}

/// Outcome of verifying one causal tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TickVerifyOutcome {
    /// Immediate mode: tick QuickSilver identity verified on packet arrival (`0` lookahead).
    VerifiedImmediate { seq: u64 },
    /// Pipelined mode: tick absorbed into rolling window; `pending_in_window` frames buffered.
    BufferedPipelined { seq: u64, pending_in_window: usize },
}

/// Causal wire packet for a `Word64` / [`WordSystem`] tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordTickPacket {
    pub seq: u64,
    pub state_digest: [u8; 32],
    /// Masked 64-bit witness words `d_words[w] = witness[w] ^ u_words[w]`.
    pub d_words: Vec<u64>,
    /// Immediate opening `(a_tilde, b_tilde)` in [`VerifyMode::Immediate`].
    pub immediate_opening: Option<(BinExt, BinExt)>,
    /// Pinned tick opening commitment `H(a_tilde, b_tilde)` in [`VerifyMode::Pipelined`].
    pub tick_com: [u8; 32],
}

/// Reusable causal wire packet for an [`Rmfe96_320`] SIMD bit-sliced tick (`0` hot-path allocs).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RmfeTickPacket {
    pub seq: u64,
    pub state_digest: [u8; 32],
    /// Masked scalar bit-VOLE words packed 64 bits per `u64` (used for cross-lane wire binding).
    pub masked_bits_len: usize,
    pub masked_bits_words: Vec<u64>,
    /// Masked 96-lane private RMFE wire inputs `(d_lo, d_hi)`.
    pub masked_rmfe_wires: Vec<(u64, u32)>,
    /// Masked `ker(psi_{96,320})` product remainders `d_r` (each checked `psi(d_r) == (0, 0)`).
    pub masked_ker_rems: Vec<BinExt>,
    /// Immediate opening `(a_tilde, b_tilde)` in [`VerifyMode::Immediate`].
    pub immediate_opening: Option<(BinExt, BinExt)>,
    /// Pinned tick opening commitment `H(a_tilde, b_tilde)` in [`VerifyMode::Pipelined`].
    pub tick_com: [u8; 32],
}

impl RmfeTickPacket {
    /// Pre-allocate buffers to sustain zero-allocation hot-path streaming.
    pub fn with_capacity(bit_words: usize, rmfe_wires: usize, ker_rems: usize) -> Self {
        Self {
            seq: 0,
            state_digest: [0u8; 32],
            masked_bits_len: 0,
            masked_bits_words: Vec::with_capacity(bit_words),
            masked_rmfe_wires: Vec::with_capacity(rmfe_wires),
            masked_ker_rems: Vec::with_capacity(ker_rems),
            immediate_opening: None,
            tick_com: [0u8; 32],
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.masked_bits_len = 0;
        self.masked_bits_words.clear();
        self.masked_rmfe_wires.clear();
        self.masked_ker_rems.clear();
        self.immediate_opening = None;
        self.tick_com = [0u8; 32];
    }

    /// Exact payload byte length of this causal tick packet.
    pub fn byte_len(&self) -> usize {
        8 + 32
            + 4
            + self.masked_bits_words.len() * 8
            + self.masked_rmfe_wires.len() * 12
            + self.masked_ker_rems.len() * BIN_EXT_BYTES
            + if self.immediate_opening.is_some() { 2 * BIN_EXT_BYTES } else { 32 }
    }
}

/// One batched rolling MAC opening covering `window_len` pipelined frames (`80 B` opening!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PipelinedWindowOpening {
    pub window_id: u64,
    pub first_seq: u64,
    pub last_seq: u64,
    pub window_len: usize,
    pub win_a_tilde: BinExt,
    pub win_b_tilde: BinExt,
}

/// Per-tick masked opening revealed only on a pipelined window dispute for deterministic
/// cheat localization ([`StreamingVoleVerifier::localize_faulty_tick`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TickDisputeOpening {
    pub seq: u64,
    pub a_tilde: BinExt,
    pub b_tilde: BinExt,
}

/// Verifier-issued acceptance receipt for a verified pipelined window, consumed by
/// [`StreamingVoleProver::ack_pipeline_window`] to keep endpoint state machines synchronized (`SV-07`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PipelineWindowReceipt {
    pub session_id: [u8; 32],
    pub window_id: u64,
    pub first_seq: u64,
    pub last_seq: u64,
    pub window_len: usize,
    pub verified_root: [u8; 32],
    pub verified_ticks: u64,
}

#[derive(Clone, Copy)]
struct ProverPendingTick {
    seq: u64,
    a0: BinExt,
    a1: BinExt,
    a_tilde: BinExt,
    b_tilde: BinExt,
}

#[derive(Clone, Copy)]
struct VerifierPendingTick {
    seq: u64,
    b_gate: BinExt,
    q_star: BinExt,
    tick_com: [u8; 32],
}

/// Key-holder boundary attestation checkpoint frozen from a verified [`StreamingVoleSession`] into
/// a non-interactive [`MicroVoleithProof`] (`Fast128` / `Compact128` / `Qrom128`).
///
/// Offline verification via [`verify_frozen_checkpoint`] requires caller-supplied expected
/// `(expected_session_id, expected_start_root, expected_verifier_key_commit)` anchors (`SV-05`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrozenCheckpointProof {
    pub profile: MicroVoleithProfile,
    pub session_id: [u8; 32],
    pub start_root: [u8; 32],
    pub current_root: [u8; 32],
    pub final_seq: u64,
    pub has_seen: bool,
    pub window_id: u64,
    pub accepted_ticks: u64,
    pub bitmap_tail: [u64; 8],
    /// Public 256-bit prefix of `checkpoint_anchor` tying the private session anchor key to
    /// the public session boundary `(session_id, start_root, current_root, final_seq, bitmap_tail)`.
    pub checkpoint_digest: [u8; 32],
    /// Full 400-bit (`50 B`) Lean-authored `TurboShake12` `SLBC` checkpoint port anchor.
    pub checkpoint_anchor: [u8; BLIND_PORT_ANCHOR_BYTES],
    /// Public commitment to the private session authentication key (`start_anchor_digest`).
    pub session_key_commit: [u8; 32],
    /// Standard non-interactive `MicroVoleithProof` over the Lean-emitted `SLBC` circuit,
    /// verifiable offline in `~1–5 ms`.
    pub proof: MicroVoleithProof,
}

// ------------------------------------------------------------------------------------------------
// Canonical Bounded Wire Codecs for Streaming Packets & Checkpoints (FUNGUS-01)
// ------------------------------------------------------------------------------------------------

const MAX_WIRE_WORDS: usize = 1 << 20;
const MAX_WIRE_RMFE: usize = 1 << 20;

struct WireCursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireCursor<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take_bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.remaining() < n {
            return None;
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Some(s)
    }

    fn take_u8(&mut self) -> Option<u8> {
        Some(self.take_bytes(1)?[0])
    }

    fn take_u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take_bytes(4)?.try_into().ok()?))
    }

    fn take_u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take_bytes(8)?.try_into().ok()?))
    }

    fn take_32(&mut self) -> Option<[u8; 32]> {
        self.take_bytes(32)?.try_into().ok()
    }

    fn take_ext(&mut self) -> Option<BinExt> {
        let b: [u8; BIN_EXT_BYTES] = self.take_bytes(BIN_EXT_BYTES)?.try_into().ok()?;
        Some(BinExt::from_bytes(&b))
    }

    fn check_count(&self, count: usize, elem_bytes: usize, max_count: usize) -> Option<()> {
        if count > max_count {
            return None;
        }
        let need = count.checked_mul(elem_bytes)?;
        if self.remaining() < need {
            return None;
        }
        Some(())
    }

    fn finish(self) -> Option<()> {
        if self.pos == self.buf.len() { Some(()) } else { None }
    }
}

impl WordTickPacket {
    /// Serialize to canonical bounded wire bytes (`"SVWP"` || v1).
    pub fn to_bytes(&self) -> Vec<u8> {
        let cap = 5 + 8 + 32 + 4 + self.d_words.len() * 8 + 1 + 2 * BIN_EXT_BYTES + 32;
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(b"SVWP");
        out.push(1);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.state_digest);
        out.extend_from_slice(&(self.d_words.len() as u32).to_le_bytes());
        for &w in &self.d_words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        match self.immediate_opening {
            Some((a, b)) => {
                out.push(1);
                out.extend_from_slice(&a.to_bytes());
                out.extend_from_slice(&b.to_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&self.tick_com);
        out
    }

    /// Decode from canonical bounded wire bytes, checking count bounds before any allocation.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = WireCursor::new(bytes);
        if cur.take_bytes(4)? != b"SVWP" || cur.take_u8()? != 1 {
            return None;
        }
        let seq = cur.take_u64()?;
        let state_digest = cur.take_32()?;
        let n_words = cur.take_u32()? as usize;
        cur.check_count(n_words, 8, MAX_WIRE_WORDS)?;
        let mut d_words = Vec::with_capacity(n_words);
        for _ in 0..n_words {
            d_words.push(cur.take_u64()?);
        }
        let immediate_opening = match cur.take_u8()? {
            0 => None,
            1 => Some((cur.take_ext()?, cur.take_ext()?)),
            _ => return None,
        };
        let tick_com = cur.take_32()?;
        cur.finish()?;
        Some(Self { seq, state_digest, d_words, immediate_opening, tick_com })
    }
}

impl RmfeTickPacket {
    /// Serialize to canonical bounded wire bytes (`"SVRP"` || v1).
    pub fn to_bytes(&self) -> Vec<u8> {
        let cap = 5 + self.byte_len() + 16;
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(b"SVRP");
        out.push(1);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.state_digest);
        out.extend_from_slice(&(self.masked_bits_len as u32).to_le_bytes());
        out.extend_from_slice(&(self.masked_bits_words.len() as u32).to_le_bytes());
        for &w in &self.masked_bits_words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&(self.masked_rmfe_wires.len() as u32).to_le_bytes());
        for &(lo, hi) in &self.masked_rmfe_wires {
            out.extend_from_slice(&lo.to_le_bytes());
            out.extend_from_slice(&hi.to_le_bytes());
        }
        out.extend_from_slice(&(self.masked_ker_rems.len() as u32).to_le_bytes());
        for &r in &self.masked_ker_rems {
            out.extend_from_slice(&r.to_bytes());
        }
        match self.immediate_opening {
            Some((a, b)) => {
                out.push(1);
                out.extend_from_slice(&a.to_bytes());
                out.extend_from_slice(&b.to_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&self.tick_com);
        out
    }

    /// Decode from canonical bounded wire bytes, checking count bounds before any allocation.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = WireCursor::new(bytes);
        if cur.take_bytes(4)? != b"SVRP" || cur.take_u8()? != 1 {
            return None;
        }
        let seq = cur.take_u64()?;
        let state_digest = cur.take_32()?;
        let masked_bits_len = cur.take_u32()? as usize;
        let n_bit_words = cur.take_u32()? as usize;
        if n_bit_words != masked_bits_len.div_ceil(64) {
            return None;
        }
        cur.check_count(n_bit_words, 8, MAX_WIRE_WORDS)?;
        let mut masked_bits_words = Vec::with_capacity(n_bit_words);
        for _ in 0..n_bit_words {
            masked_bits_words.push(cur.take_u64()?);
        }
        let n_rmfe = cur.take_u32()? as usize;
        cur.check_count(n_rmfe, 12, MAX_WIRE_RMFE)?;
        let mut masked_rmfe_wires = Vec::with_capacity(n_rmfe);
        for _ in 0..n_rmfe {
            let lo = cur.take_u64()?;
            let hi = cur.take_u32()?;
            masked_rmfe_wires.push((lo, hi));
        }
        let n_ker = cur.take_u32()? as usize;
        cur.check_count(n_ker, BIN_EXT_BYTES, MAX_WIRE_RMFE)?;
        let mut masked_ker_rems = Vec::with_capacity(n_ker);
        for _ in 0..n_ker {
            masked_ker_rems.push(cur.take_ext()?);
        }
        let immediate_opening = match cur.take_u8()? {
            0 => None,
            1 => Some((cur.take_ext()?, cur.take_ext()?)),
            _ => return None,
        };
        let tick_com = cur.take_32()?;
        cur.finish()?;
        Some(Self {
            seq,
            state_digest,
            masked_bits_len,
            masked_bits_words,
            masked_rmfe_wires,
            masked_ker_rems,
            immediate_opening,
            tick_com,
        })
    }
}

impl PipelinedWindowOpening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(5 + 24 + 4 + 2 * BIN_EXT_BYTES);
        out.extend_from_slice(b"SVWO");
        out.push(1);
        out.extend_from_slice(&self.window_id.to_le_bytes());
        out.extend_from_slice(&self.first_seq.to_le_bytes());
        out.extend_from_slice(&self.last_seq.to_le_bytes());
        out.extend_from_slice(&(self.window_len as u32).to_le_bytes());
        out.extend_from_slice(&self.win_a_tilde.to_bytes());
        out.extend_from_slice(&self.win_b_tilde.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = WireCursor::new(bytes);
        if cur.take_bytes(4)? != b"SVWO" || cur.take_u8()? != 1 {
            return None;
        }
        let window_id = cur.take_u64()?;
        let first_seq = cur.take_u64()?;
        let last_seq = cur.take_u64()?;
        let window_len = cur.take_u32()? as usize;
        let win_a_tilde = cur.take_ext()?;
        let win_b_tilde = cur.take_ext()?;
        cur.finish()?;
        Some(Self { window_id, first_seq, last_seq, window_len, win_a_tilde, win_b_tilde })
    }
}

impl TickDisputeOpening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(5 + 8 + 2 * BIN_EXT_BYTES);
        out.extend_from_slice(b"SVDO");
        out.push(1);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.a_tilde.to_bytes());
        out.extend_from_slice(&self.b_tilde.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = WireCursor::new(bytes);
        if cur.take_bytes(4)? != b"SVDO" || cur.take_u8()? != 1 {
            return None;
        }
        let seq = cur.take_u64()?;
        let a_tilde = cur.take_ext()?;
        let b_tilde = cur.take_ext()?;
        cur.finish()?;
        Some(Self { seq, a_tilde, b_tilde })
    }
}

impl FrozenCheckpointProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(320 + proof_bytes.len());
        out.extend_from_slice(b"SVCP");
        out.push(2);
        out.push(self.profile.id());
        out.extend_from_slice(&self.session_id);
        out.extend_from_slice(&self.start_root);
        out.extend_from_slice(&self.current_root);
        out.extend_from_slice(&self.final_seq.to_le_bytes());
        out.push(u8::from(self.has_seen));
        out.extend_from_slice(&self.window_id.to_le_bytes());
        out.extend_from_slice(&self.accepted_ticks.to_le_bytes());
        for &w in &self.bitmap_tail {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.checkpoint_digest);
        out.extend_from_slice(&self.checkpoint_anchor);
        out.extend_from_slice(&self.session_key_commit);
        out.extend_from_slice(&(proof_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof_bytes);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = WireCursor::new(bytes);
        if cur.take_bytes(4)? != b"SVCP" || cur.take_u8()? != 2 {
            return None;
        }
        let profile = MicroVoleithProfile::from_id(cur.take_u8()?)?;
        let session_id = cur.take_32()?;
        let start_root = cur.take_32()?;
        let current_root = cur.take_32()?;
        let final_seq = cur.take_u64()?;
        let has_seen = match cur.take_u8()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let window_id = cur.take_u64()?;
        let accepted_ticks = cur.take_u64()?;
        let mut bitmap_tail = [0u64; 8];
        for slot in &mut bitmap_tail {
            *slot = cur.take_u64()?;
        }
        let checkpoint_digest = cur.take_32()?;
        let checkpoint_anchor: [u8; BLIND_PORT_ANCHOR_BYTES] =
            cur.take_bytes(BLIND_PORT_ANCHOR_BYTES)?.try_into().ok()?;
        let session_key_commit = cur.take_32()?;
        let proof_len = cur.take_u32()? as usize;
        let proof_slice = cur.take_bytes(proof_len)?;
        let proof = MicroVoleithProof::from_bytes(proof_slice)?;
        cur.finish()?;
        Some(Self {
            profile,
            session_id,
            start_root,
            current_root,
            final_seq,
            has_seen,
            window_id,
            accepted_ticks,
            bitmap_tail,
            checkpoint_digest,
            checkpoint_anchor,
            session_key_commit,
            proof,
        })
    }
}

#[inline]
fn commit_tick_opening(session_id: &[u8; 32], seq: u64, a_tilde: BinExt, b_tilde: BinExt) -> [u8; 32] {
    let mut h = Ts128::new(b"dsig-slab/sv/tick-com/v1");
    h.absorb(session_id);
    h.absorb_u64(seq);
    h.absorb_ext(a_tilde);
    h.absorb_ext(b_tilde);
    h.squeeze_32()
}

#[inline]
fn derive_window_beta(session_id: &[u8; 32], window_id: u64, tick_coms: &[[u8; 32]]) -> BinExt {
    let mut h = Ts128::new(b"dsig-slab/sv/win-beta/v1");
    h.absorb(session_id);
    h.absorb_u64(window_id);
    for c in tick_coms {
        h.absorb(c);
    }
    h.squeeze_ext()
}

#[inline]
fn chain_state_root(
    order_policy: OrderPolicy,
    session_id: &[u8; 32],
    prev_root: &[u8; 32],
    seq: u64,
    state_digest: &[u8; 32],
) -> [u8; 32] {
    match order_policy {
        OrderPolicy::StrictSequential => {
            let mut h = Ts128::new(b"dsig-slab/sv/root/v1");
            h.absorb(session_id);
            h.absorb(prev_root);
            h.absorb_u64(seq);
            h.absorb(state_digest);
            h.squeeze_32()
        }
        OrderPolicy::OutOfOrderWindow512 => {
            // Commutative XOR-set fold over domain-separated per-tick leaf hashes so arbitrary
            // network reordering inside the 512-frame window converges to the identical root!
            let mut h = Ts128::new(b"dsig-slab/sv/ooo-leaf/v1");
            h.absorb(session_id);
            h.absorb_u64(seq);
            h.absorb(state_digest);
            let leaf = h.squeeze_32();
            core::array::from_fn(|i| prev_root[i] ^ leaf[i])
        }
    }
}

/// Unified commit-before-challenge Fiat–Shamir derivation for `WordSystem` streaming ticks (`SV-02`,
/// `FUNGUS-02`): absorbs `session_id`, `anchor_root`, `seq`, `state_digest`, canonical `WordSystem`
/// + `pub_io` (via the shared `micro_voleith::absorb_word_system_and_pub_io`), AND every masked
/// witness word `d_words` *before* squeezing `gamma`.
fn derive_word_tick_gamma(
    session_id: &[u8; 32],
    anchor_root: &[u8; 32],
    seq: u64,
    state_digest: &[u8; 32],
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    d_words: &[u64],
) -> BinExt {
    let mut h = Ts128::new(b"dsig-slab/sv/word-gamma/v2");
    h.absorb(session_id);
    h.absorb(anchor_root);
    h.absorb_u64(seq);
    h.absorb(state_digest);
    absorb_word_system_and_pub_io(&mut h, system, pub_io);
    h.absorb_u64(d_words.len() as u64);
    for &dw in d_words {
        h.absorb_u64(dw);
    }
    h.squeeze_ext()
}

/// Interactive causal Silent-VOLE prover endpoint paired with [`StreamingVoleVerifier`].
pub struct StreamingVoleProver {
    session_id: [u8; 32],
    start_root: [u8; 32],
    /// Strictly verified checkpointable root (only advances on verified Immediate ticks or verified
    /// Pipelined window receipts — NEVER on unverified buffered ticks, `SV-01`!).
    verified_root: [u8; 32],
    buffered_root: [u8; 32],
    /// Private 256-bit session checkpoint key committed at session genesis.
    session_auth_key: [u8; 32],
    session_key_commit: [u8; 32],
    verify_mode: VerifyMode,
    order_policy: OrderPolicy,
    expected_next_seq: u64,
    verified_bitmap: SlidingReactionBitmap512,
    buffered_bitmap: SlidingReactionBitmap512,
    verified_ticks: u64,
    buffered_ticks: u64,
    ring: DoubleBufferedRing<ProverVoleChunk>,
    pcg_base: Arc<ProverPcgBase>,
    // Pre-allocated pipelined window state
    window_id: u64,
    pending: Vec<ProverPendingTick>,
    pending_coms: Vec<[u8; 32]>,
    flushed_opening: Option<PipelinedWindowOpening>,
    // Reusable hot-path scratch buffers (0 heap allocations during streaming ticks)
    word_u_scratch: Vec<u64>,
    word_v_scratch: Vec<BinExt>,
    rmfe_vals: Vec<(u64, u32)>,
    rmfe_phis: Vec<BinExt>,
    rmfe_macs: Vec<BinExt>,
    bit_vals: Vec<u8>,
    bit_macs: Vec<BinExt>,
    qs_a0_scratch: Vec<BinExt>,
    qs_a1_scratch: Vec<BinExt>,
}

impl Drop for StreamingVoleProver {
    fn drop(&mut self) {
        zeroize_slice(&mut self.session_auth_key, 0);
        zeroize_slice(&mut self.word_u_scratch, 0);
        zeroize_slice(&mut self.word_v_scratch, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_vals, (0, 0));
        zeroize_slice(&mut self.rmfe_phis, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_macs, BinExt::ZERO);
        zeroize_slice(&mut self.bit_vals, 0);
        zeroize_slice(&mut self.bit_macs, BinExt::ZERO);
        zeroize_slice(&mut self.qs_a0_scratch, BinExt::ZERO);
        zeroize_slice(&mut self.qs_a1_scratch, BinExt::ZERO);
        for p in &mut self.pending {
            zeroize_val(&mut p.a0, BinExt::ZERO);
            zeroize_val(&mut p.a1, BinExt::ZERO);
            zeroize_val(&mut p.a_tilde, BinExt::ZERO);
            zeroize_val(&mut p.b_tilde, BinExt::ZERO);
        }
    }
}

/// Interactive causal Silent-VOLE verifier endpoint paired with [`StreamingVoleProver`].
pub struct StreamingVoleVerifier {
    session_id: [u8; 32],
    start_root: [u8; 32],
    /// Strictly verified checkpointable root (`SV-01`).
    verified_root: [u8; 32],
    buffered_root: [u8; 32],
    session_key_commit: [u8; 32],
    delta: BinExt,
    verify_mode: VerifyMode,
    order_policy: OrderPolicy,
    expected_next_seq: u64,
    verified_bitmap: SlidingReactionBitmap512,
    buffered_bitmap: SlidingReactionBitmap512,
    verified_ticks: u64,
    buffered_ticks: u64,
    ring: DoubleBufferedRing<VerifierVoleChunk>,
    pcg_base: Arc<VerifierPcgBase>,
    // Pre-allocated pipelined window state
    window_id: u64,
    pending: Vec<VerifierPendingTick>,
    pending_coms: Vec<[u8; 32]>,
    // Reusable hot-path scratch buffers (0 heap allocations during streaming ticks)
    word_q_scratch: Vec<BinExt>,
    rmfe_keys: Vec<BinExt>,
    bit_keys: Vec<BinExt>,
    qs_ab_scratch: Vec<BinExt>,
    qs_lin_scratch: Vec<BinExt>,
    qs_dr_scratch: Vec<BinExt>,
}

impl Drop for StreamingVoleVerifier {
    fn drop(&mut self) {
        zeroize_val(&mut self.delta, BinExt::ZERO);
        zeroize_slice(&mut self.word_q_scratch, BinExt::ZERO);
        zeroize_slice(&mut self.rmfe_keys, BinExt::ZERO);
        zeroize_slice(&mut self.bit_keys, BinExt::ZERO);
        zeroize_slice(&mut self.qs_ab_scratch, BinExt::ZERO);
        zeroize_slice(&mut self.qs_lin_scratch, BinExt::ZERO);
        zeroize_slice(&mut self.qs_dr_scratch, BinExt::ZERO);
        for p in &mut self.pending {
            zeroize_val(&mut p.b_gate, BinExt::ZERO);
            zeroize_val(&mut p.q_star, BinExt::ZERO);
        }
    }
}

/// Convenience factory for a synchronized interactive `StreamingVoleSession` pair.
///
/// Note: `new_pair*` is an in-process synchronized setup helper that initializes both endpoints
/// from one RNG. Production two-party deployments should run an independent base-OT / Silent-PCG
/// setup over authenticated channels so neither endpoint ever observes the other's private base.
pub struct StreamingVoleSession;

impl StreamingVoleSession {
    /// Create a fresh synchronized `(StreamingVoleProver, StreamingVoleVerifier)` pair using OS
    /// `/dev/urandom` entropy.
    pub fn new_pair(
        session_id: [u8; 32],
        start_root: [u8; 32],
        cfg: SilentVoleConfig,
    ) -> Result<(StreamingVoleProver, StreamingVoleVerifier), StreamingVoleError> {
        cfg.validate()?;
        let mut rng = XofRng::from_os().map_err(|_| StreamingVoleError::OsEntropy)?;
        Self::new_pair_with_rng(session_id, start_root, cfg, &mut rng)
    }

    /// Create a synchronized `(StreamingVoleProver, StreamingVoleVerifier)` pair from an explicit
    /// [`XofRng`] (rekeyed on `session_id || start_root`), validating [`SilentVoleConfig`] first.
    pub fn new_pair_with_rng(
        session_id: [u8; 32],
        start_root: [u8; 32],
        cfg: SilentVoleConfig,
        rng: &mut XofRng,
    ) -> Result<(StreamingVoleProver, StreamingVoleVerifier), StreamingVoleError> {
        cfg.validate()?;
        rng.rebind(b"dsig-slab/streaming-vole/setup/v1", &[&session_id, &start_root], &[]);
        let delta = rng_ext(rng);
        let mut session_auth_key = [0u8; 32];
        rng.fill(&mut session_auth_key);
        let session_key_commit = compute_session_key_commit(&session_auth_key, &session_id);

        let (p_base_raw, v_base_raw) = setup_silent_pcg_pair(session_id, delta, rng);
        let p_base = Arc::new(p_base_raw);
        let v_base = Arc::new(v_base_raw);

        let p_base_bg = Arc::clone(&p_base);
        let p_ring = DoubleBufferedRing::new(
            Box::new(ProverVoleChunk::alloc(cfg)),
            Box::new(ProverVoleChunk::alloc(cfg)),
            move |ep, chunk| p_base_bg.expand_chunk_in_place(ep, chunk),
        );
        let v_base_bg = Arc::clone(&v_base);
        let v_ring = DoubleBufferedRing::new(
            Box::new(VerifierVoleChunk::alloc(cfg)),
            Box::new(VerifierVoleChunk::alloc(cfg)),
            move |ep, chunk| v_base_bg.expand_chunk_in_place(ep, chunk),
        );

        let win_cap = match cfg.verify_mode {
            VerifyMode::Immediate => 1,
            VerifyMode::Pipelined { window_k } => window_k,
        };

        let prover = StreamingVoleProver {
            session_id,
            start_root,
            verified_root: start_root,
            buffered_root: start_root,
            session_auth_key,
            session_key_commit,
            verify_mode: cfg.verify_mode,
            order_policy: cfg.order_policy,
            expected_next_seq: 0,
            verified_bitmap: SlidingReactionBitmap512::new(),
            buffered_bitmap: SlidingReactionBitmap512::new(),
            verified_ticks: 0,
            buffered_ticks: 0,
            ring: p_ring,
            pcg_base: p_base,
            window_id: 0,
            pending: Vec::with_capacity(win_cap),
            pending_coms: Vec::with_capacity(win_cap),
            flushed_opening: None,
            word_u_scratch: Vec::with_capacity(512),
            word_v_scratch: Vec::with_capacity(512 * 64),
            rmfe_vals: Vec::with_capacity(4096),
            rmfe_phis: Vec::with_capacity(4096),
            rmfe_macs: Vec::with_capacity(4096),
            bit_vals: Vec::with_capacity(2048),
            bit_macs: Vec::with_capacity(2048),
            qs_a0_scratch: Vec::with_capacity(2048),
            qs_a1_scratch: Vec::with_capacity(2048),
        };

        let verifier = StreamingVoleVerifier {
            session_id,
            start_root,
            verified_root: start_root,
            buffered_root: start_root,
            session_key_commit,
            delta,
            verify_mode: cfg.verify_mode,
            order_policy: cfg.order_policy,
            expected_next_seq: 0,
            verified_bitmap: SlidingReactionBitmap512::new(),
            buffered_bitmap: SlidingReactionBitmap512::new(),
            verified_ticks: 0,
            buffered_ticks: 0,
            ring: v_ring,
            pcg_base: v_base,
            window_id: 0,
            pending: Vec::with_capacity(win_cap),
            pending_coms: Vec::with_capacity(win_cap),
            word_q_scratch: Vec::with_capacity(512 * 64),
            rmfe_keys: Vec::with_capacity(4096),
            bit_keys: Vec::with_capacity(2048),
            qs_ab_scratch: Vec::with_capacity(2048),
            qs_lin_scratch: Vec::with_capacity(2048),
            qs_dr_scratch: Vec::with_capacity(2048),
        };

        Ok((prover, verifier))
    }
}

// ------------------------------------------------------------------------------------------------
// Word64 / WordSystem causal QuickSilver helpers
// ------------------------------------------------------------------------------------------------

fn eval_word_quicksilver_prover(
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    witness: &[u64],
    v_wires: &[BinExt],
    gamma: BinExt,
) -> (BinExt, BinExt) {
    let (chi64, chi_pow64) = chi_powers_64(gamma);
    let mut acc0 = BinExt::ZERO;
    let mut acc1 = BinExt::ZERO;

    let mut va = [BinExt::ZERO; 64];
    let mut vb = [BinExt::ZERO; 64];
    let mut vc = [BinExt::ZERO; 64];
    let mut prod = [BinExt::ZERO; 64];
    let mut a1_buf = [BinExt::ZERO; 64];

    let mut accum_row = |wa: u64, wb: u64, va: &[BinExt; 64], vb: &[BinExt; 64], vc: &[BinExt; 64]| {
        mul_slice(va, vb, &mut prod);
        let r0 = dot(&chi64, &prod);
        for b in 0..64 {
            // Constant-time branch-free witness bit selection (SEC-02).
            let a1 = ct_xor_binext_if(vc[b], vb[b], wa >> b);
            a1_buf[b] = ct_xor_binext_if(a1, va[b], wb >> b);
        }
        let r1 = dot(&chi64, &a1_buf);
        acc0 = acc0 * chi_pow64 ^ r0;
        acc1 = acc1 * chi_pow64 ^ r1;
    };

    for blk in &system.blocks {
        let t_rows = blk.template_rows();
        for inst in 0..blk.count {
            for t in 0..t_rows {
                let [wa, wb, _wc] = blk.eval_instance_row(inst, t, witness);
                va.fill(BinExt::ZERO);
                vb.fill(BinExt::ZERO);
                vc.fill(BinExt::ZERO);
                for (side, dst) in [(0usize, &mut va), (1, &mut vb), (2, &mut vc)] {
                    for &term in blk.row_terms(t, side) {
                        if let WordBlockRef::Affine { off, stride } = blk.refs[term.word_idx as usize] {
                            let w_idx = off + inst * stride;
                            apply_shift_xor_ext(term.shift_op(), &v_wires[w_idx * 64..(w_idx + 1) * 64], dst);
                        }
                    }
                }
                accum_row(wa, wb, &va, &vb, &vc);
            }
        }
    }

    for r in 0..system.flat_num_rows() {
        let [wa, wb, _wc] = system.eval_flat_row(r, witness);
        va.fill(BinExt::ZERO);
        vb.fill(BinExt::ZERO);
        vc.fill(BinExt::ZERO);
        for (side, dst) in [(0usize, &mut va), (1, &mut vb), (2, &mut vc)] {
            for &term in system.row_terms(r, side) {
                let w_idx = term.word_idx as usize;
                apply_shift_xor_ext(term.shift_op(), &v_wires[w_idx * 64..(w_idx + 1) * 64], dst);
            }
        }
        accum_row(wa, wb, &va, &vb, &vc);
    }

    for &(w_idx, _pub_val) in pub_io {
        let r1 = dot(&chi64, &v_wires[w_idx * 64..(w_idx + 1) * 64]);
        acc0 *= chi_pow64;
        acc1 = acc1 * chi_pow64 ^ r1;
    }

    (acc0, acc1)
}

fn eval_word_quicksilver_verifier(
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    q_wires: &[BinExt],
    delta: BinExt,
    gamma: BinExt,
) -> BinExt {
    let (chi64, chi_pow64) = chi_powers_64(gamma);
    let mut acc_b = BinExt::ZERO;

    let mut qa = [BinExt::ZERO; 64];
    let mut qb = [BinExt::ZERO; 64];
    let mut qc = [BinExt::ZERO; 64];
    let mut prod = [BinExt::ZERO; 64];

    let init_const = |c: u64, dst: &mut [BinExt; 64]| {
        for b in 0..64 {
            dst[b] = if ((c >> b) & 1) == 1 { delta } else { BinExt::ZERO };
        }
    };

    for blk in &system.blocks {
        let t_rows = blk.template_rows();
        for inst in 0..blk.count {
            let idx_val = (blk.idx_base as u64).wrapping_add(inst as u64);
            for t in 0..t_rows {
                let mut consts = blk.consts[t];
                for side in 0..3 {
                    for &term in blk.row_terms(t, side) {
                        if matches!(blk.refs[term.word_idx as usize], WordBlockRef::Index) {
                            consts[side] ^= term.shift_op().apply(idx_val);
                        }
                    }
                }
                init_const(consts[0], &mut qa);
                init_const(consts[1], &mut qb);
                init_const(consts[2], &mut qc);
                for (side, dst) in [(0usize, &mut qa), (1, &mut qb), (2, &mut qc)] {
                    for &term in blk.row_terms(t, side) {
                        if let WordBlockRef::Affine { off, stride } = blk.refs[term.word_idx as usize] {
                            let w_idx = off + inst * stride;
                            apply_shift_xor_ext(term.shift_op(), &q_wires[w_idx * 64..(w_idx + 1) * 64], dst);
                        }
                    }
                }
                mul_slice(&qa, &qb, &mut prod);
                mul_add_slice(delta, &qc, &mut prod);
                acc_b = acc_b * chi_pow64 ^ dot(&chi64, &prod);
            }
        }
    }

    for r in 0..system.flat_num_rows() {
        let consts = system.consts[r];
        init_const(consts[0], &mut qa);
        init_const(consts[1], &mut qb);
        init_const(consts[2], &mut qc);
        for (side, dst) in [(0usize, &mut qa), (1, &mut qb), (2, &mut qc)] {
            for &term in system.row_terms(r, side) {
                let w_idx = term.word_idx as usize;
                apply_shift_xor_ext(term.shift_op(), &q_wires[w_idx * 64..(w_idx + 1) * 64], dst);
            }
        }
        mul_slice(&qa, &qb, &mut prod);
        mul_add_slice(delta, &qc, &mut prod);
        acc_b = acc_b * chi_pow64 ^ dot(&chi64, &prod);
    }

    for &(w_idx, pub_val) in pub_io {
        let slice = &q_wires[w_idx * 64..(w_idx + 1) * 64];
        for b in 0..64 {
            qc[b] = if ((pub_val >> b) & 1) == 1 { slice[b] ^ delta } else { slice[b] };
        }
        scale_slice(delta, &qc, &mut prod);
        acc_b = acc_b * chi_pow64 ^ dot(&chi64, &prod);
    }

    acc_b
}

impl StreamingVoleProver {
    #[inline]
    pub fn session_id(&self) -> [u8; 32] {
        self.session_id
    }

    #[inline]
    pub fn session_key_commit(&self) -> [u8; 32] {
        self.session_key_commit
    }

    #[inline]
    pub fn start_root(&self) -> [u8; 32] {
        self.start_root
    }

    /// Strictly verified root (excludes any unacknowledged pipelined ticks, `SV-01`).
    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.verified_root
    }

    /// Strictly verified root (alias of [`Self::current_root`]).
    #[inline]
    pub fn verified_root(&self) -> [u8; 32] {
        self.verified_root
    }

    /// Speculative buffered root including in-flight pipelined ticks not yet acknowledged.
    #[inline]
    pub fn buffered_root(&self) -> [u8; 32] {
        self.buffered_root
    }

    /// Strictly verified tick count (`SV-01`).
    #[inline]
    pub fn accepted_ticks(&self) -> u64 {
        self.verified_ticks
    }

    /// Buffered tick count including in-flight pipelined ticks.
    #[inline]
    pub fn buffered_ticks(&self) -> u64 {
        self.buffered_ticks
    }

    #[inline]
    pub fn pending_len(&self) -> usize {
        self.pending.len()
    }

    #[inline]
    pub fn window_id(&self) -> u64 {
        self.window_id
    }

    #[inline]
    pub fn bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.verified_bitmap
    }

    #[inline]
    pub fn buffered_bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.buffered_bitmap
    }

    #[inline]
    pub fn ring_stats(&self) -> RingBufferStats {
        self.ring.stats
    }

    #[inline]
    pub fn verify_mode(&self) -> VerifyMode {
        self.verify_mode
    }

    #[inline]
    pub fn order_policy(&self) -> OrderPolicy {
        self.order_policy
    }

    /// Pre-check sequence order, bitmap freshness, and pipelined window bounds before consuming
    /// any VOLE correlations (`SV-03`, `SV-04`, `SV-06`, `SV-07`).
    fn precheck_prover_tick(&self, seq: u64) -> Result<SlidingReactionBitmap512, StreamingVoleError> {
        if let VerifyMode::Pipelined { window_k } = self.verify_mode {
            if self.flushed_opening.is_some() {
                return Err(StreamingVoleError::PipelineAwaitingAck);
            }
            if self.pending.len() >= window_k {
                return Err(StreamingVoleError::PipelineWindowFull { window_k });
            }
        }
        let mut next_bm = self.buffered_bitmap;
        next_bm.consume(seq)?;
        if self.order_policy == OrderPolicy::StrictSequential && seq != self.expected_next_seq {
            return Err(StreamingVoleError::OutOfOrder {
                expected: self.expected_next_seq,
                got: seq,
            });
        }
        Ok(next_bm)
    }

    /// Zero-allocation variant of [`Self::prove_tick_causal`] writing directly into a reusable
    /// [`WordTickPacket`] (`PERF-01`).
    pub fn prove_tick_causal_into(
        &mut self,
        seq: u64,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
        witness: &[u64],
        state_digest: [u8; 32],
        packet: &mut WordTickPacket,
    ) -> Result<(), StreamingVoleError> {
        system.validate().map_err(StreamingVoleError::InvalidSystem)?;
        let word_count = system.word_count;
        if witness.len() != word_count {
            return Err(StreamingVoleError::WitnessLength);
        }
        for (k, &(idx, val)) in pub_io.iter().enumerate() {
            if idx >= word_count {
                return Err(StreamingVoleError::PubIoOutOfRange);
            }
            if witness[idx] != val {
                return Err(StreamingVoleError::PubIoMismatch(k));
            }
        }
        let mut row_idx = 0usize;
        for blk in &system.blocks {
            let t_rows = blk.template_rows();
            for inst in 0..blk.count {
                for t in 0..t_rows {
                    let [a, b, c] = blk.eval_instance_row(inst, t, witness);
                    if (a & b) ^ c != 0 {
                        return Err(StreamingVoleError::UnsatisfiedRow(row_idx));
                    }
                    row_idx += 1;
                }
            }
        }
        for r in 0..system.flat_num_rows() {
            let [a, b, c] = system.eval_flat_row(r, witness);
            if (a & b) ^ c != 0 {
                return Err(StreamingVoleError::UnsatisfiedRow(row_idx + r));
            }
        }

        let next_bm = self.precheck_prover_tick(seq)?;
        let need_bits = word_count.checked_mul(64).ok_or(StreamingVoleError::ChunkCapacityExceeded)?;

        self.word_u_scratch.clear();
        self.word_v_scratch.clear();

        let (u_star, v_star, staged_commit) = match self.order_policy {
            OrderPolicy::StrictSequential => {
                let mut staged = self.ring.begin_staged();
                self.ring.staged_ensure_capacity(&mut staged, need_bits, 0, 0, 1)?;
                for _ in 0..word_count {
                    let mut uw = 0u64;
                    for b in 0..64 {
                        let (ub, mb) = self.ring.staged_take_bit(&mut staged)?;
                        uw |= (ub as u64) << b;
                        self.word_v_scratch.push(mb);
                    }
                    self.word_u_scratch.push(uw);
                }
                let (us, vs) = self.ring.staged_take_mask(&mut staged)?;
                (us, vs, Some(staged))
            }
            OrderPolicy::OutOfOrderWindow512 => {
                let mut prngs = SeqCorrPrngs::for_seq(self.pcg_base.session_seed, seq);
                for _ in 0..word_count {
                    let mut uw = 0u64;
                    for b in 0..64 {
                        let (ub, mb) = self.pcg_base.sample_bit(&mut prngs.bit);
                        uw |= (ub as u64) << b;
                        self.word_v_scratch.push(mb);
                    }
                    self.word_u_scratch.push(uw);
                }
                let (us, vs) = self.pcg_base.sample_mask(&mut prngs.mask);
                (us, vs, None)
            }
        };

        packet.seq = seq;
        packet.state_digest = state_digest;
        packet.d_words.clear();
        packet.d_words.extend(
            witness.iter().zip(&self.word_u_scratch).map(|(&w, &u)| w ^ u),
        );

        let anchor_root = match self.order_policy {
            OrderPolicy::StrictSequential => self.buffered_root,
            OrderPolicy::OutOfOrderWindow512 => self.start_root,
        };
        let gamma = derive_word_tick_gamma(
            &self.session_id,
            &anchor_root,
            seq,
            &state_digest,
            system,
            pub_io,
            &packet.d_words,
        );
        let (a0, a1) = eval_word_quicksilver_prover(system, pub_io, witness, &self.word_v_scratch, gamma);
        let a_tilde = a1 ^ u_star;
        let b_tilde = a0 ^ v_star;
        let tick_com = commit_tick_opening(&self.session_id, seq, a_tilde, b_tilde);

        if let Some(staged) = staged_commit {
            self.ring.commit_staged(staged);
        }

        let next_root = chain_state_root(
            self.order_policy,
            &self.session_id,
            &self.buffered_root,
            seq,
            &state_digest,
        );
        self.buffered_bitmap = next_bm;
        self.buffered_root = next_root;
        self.buffered_ticks += 1;
        if self.order_policy == OrderPolicy::StrictSequential {
            self.expected_next_seq = seq + 1;
        }

        packet.tick_com = tick_com;
        match self.verify_mode {
            VerifyMode::Immediate => {
                packet.immediate_opening = Some((a_tilde, b_tilde));
                self.verified_bitmap = next_bm;
                self.verified_root = next_root;
                self.verified_ticks = self.buffered_ticks;
            }
            VerifyMode::Pipelined { .. } => {
                packet.immediate_opening = None;
                self.pending.push(ProverPendingTick { seq, a0, a1, a_tilde, b_tilde });
                self.pending_coms.push(tick_com);
            }
        }
        Ok(())
    }

    /// Causally prove a `Word64` / [`WordSystem`] tick with `0` lookahead and `0` Merkle trees.
    pub fn prove_tick_causal(
        &mut self,
        seq: u64,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
        witness: &[u64],
        state_digest: [u8; 32],
    ) -> Result<WordTickPacket, StreamingVoleError> {
        let mut packet = WordTickPacket {
            seq: 0,
            state_digest: [0u8; 32],
            d_words: Vec::with_capacity(system.word_count),
            immediate_opening: None,
            tick_com: [0u8; 32],
        };
        self.prove_tick_causal_into(seq, system, pub_io, witness, state_digest, &mut packet)?;
        Ok(packet)
    }

    /// Flush the buffered `K`-frame pipelined window into ONE `80 B` rolling MAC opening.
    ///
    /// Idempotent until [`Self::ack_pipeline_window`] is called: repeated calls return the cached
    /// opening without consuming additional VOLE masks (`SV-07`).
    pub fn flush_pipeline(&mut self) -> Result<Option<PipelinedWindowOpening>, StreamingVoleError> {
        if self.pending.is_empty() {
            return Ok(None);
        }
        if let Some(ref existing) = self.flushed_opening {
            return Ok(Some(existing.clone()));
        }
        let beta = derive_window_beta(&self.session_id, self.window_id, &self.pending_coms);
        let mut win_a0 = BinExt::ZERO;
        let mut win_a1 = BinExt::ZERO;
        for pt in &self.pending {
            win_a0 = win_a0 * beta ^ pt.a0;
            win_a1 = win_a1 * beta ^ pt.a1;
        }
        let (u_win, v_win) = match self.order_policy {
            OrderPolicy::StrictSequential => {
                let mut staged = self.ring.begin_staged();
                let uv = self.ring.staged_take_mask(&mut staged)?;
                self.ring.commit_staged(staged);
                uv
            }
            OrderPolicy::OutOfOrderWindow512 => {
                let mut prng = SeqCorrPrngs::for_window(self.pcg_base.session_seed, self.window_id);
                self.pcg_base.sample_mask(&mut prng)
            }
        };
        let opening = PipelinedWindowOpening {
            window_id: self.window_id,
            first_seq: self.pending.first().unwrap().seq,
            last_seq: self.pending.last().unwrap().seq,
            window_len: self.pending.len(),
            win_a_tilde: win_a1 ^ u_win,
            win_b_tilde: win_a0 ^ v_win,
        };
        self.flushed_opening = Some(opening.clone());
        Ok(Some(opening))
    }

    /// Advance the prover's verified checkpoint boundary and clear the active pipelined window
    /// strictly upon receiving a matching verifier-issued [`PipelineWindowReceipt`] (`SV-01`, `SV-07`).
    pub fn ack_pipeline_window(
        &mut self,
        receipt: &PipelineWindowReceipt,
    ) -> Result<(), StreamingVoleError> {
        let Some(first) = self.pending.first() else {
            return Err(StreamingVoleError::PipelineDesync {
                expected_len: 0,
                got_len: receipt.window_len,
            });
        };
        let last = self.pending.last().unwrap();
        if receipt.session_id != self.session_id
            || receipt.window_id != self.window_id
            || receipt.window_len != self.pending.len()
            || receipt.first_seq != first.seq
            || receipt.last_seq != last.seq
            || receipt.verified_root != self.buffered_root
            || receipt.verified_ticks != self.buffered_ticks
        {
            return Err(StreamingVoleError::PipelineDesync {
                expected_len: self.pending.len(),
                got_len: receipt.window_len,
            });
        }
        self.verified_root = self.buffered_root;
        self.verified_ticks = self.buffered_ticks;
        self.verified_bitmap = self.buffered_bitmap;
        self.pending.clear();
        self.pending_coms.clear();
        self.flushed_opening = None;
        self.window_id += 1;
        Ok(())
    }

    /// Export per-tick dispute openings for deterministic cheat localization on a rejected window.
    pub fn export_dispute_openings(&self) -> Vec<TickDisputeOpening> {
        self.pending
            .iter()
            .map(|p| TickDisputeOpening { seq: p.seq, a_tilde: p.a_tilde, b_tilde: p.b_tilde })
            .collect()
    }

    /// Freeze the session's verified boundary state into a key-holder [`FrozenCheckpointProof`]
    /// over the Lean-emitted `SLBC` circuit (`Fast128` / `Compact128` / `Qrom128`).
    ///
    /// Refuses with [`StreamingVoleError::UnverifiedPendingWindow`] whenever unverified pipelined
    /// ticks are buffered (`SV-01`).
    pub fn freeze_checkpoint_to_micro_voleith(
        &self,
        profile: MicroVoleithProfile,
    ) -> Result<FrozenCheckpointProof, StreamingVoleError> {
        let mut rng = XofRng::from_os().map_err(|_| StreamingVoleError::OsEntropy)?;
        self.freeze_checkpoint_to_micro_voleith_with_rng(profile, &mut rng)
    }

    /// Deterministic-RNG variant of [`Self::freeze_checkpoint_to_micro_voleith`].
    pub fn freeze_checkpoint_to_micro_voleith_with_rng(
        &self,
        profile: MicroVoleithProfile,
        rng: &mut XofRng,
    ) -> Result<FrozenCheckpointProof, StreamingVoleError> {
        if !self.pending.is_empty() {
            return Err(StreamingVoleError::UnverifiedPendingWindow {
                pending_len: self.pending.len(),
            });
        }
        let has_seen = self.verified_bitmap.high_water_seq().is_some();
        let final_seq = self.verified_bitmap.high_water_seq().unwrap_or(0);
        let bitmap_tail = self.verified_bitmap.canonical_bitmap_tail();
        let summary_words = checkpoint_boundary_digest_words(
            &self.session_id,
            &self.start_root,
            &self.verified_root,
            final_seq,
            has_seen,
            self.window_id,
            self.verified_ticks,
            &bitmap_tail,
        );
        let (circ, witness, pub_io, checkpoint_anchor, checkpoint_digest) =
            build_checkpoint_slbc_witness(
                &self.session_auth_key,
                self.verified_ticks,
                &summary_words,
            );
        let stmt = encode_checkpoint_statement(
            &self.session_id,
            &self.start_root,
            &self.verified_root,
            final_seq,
            has_seen,
            self.window_id,
            self.verified_ticks,
            &bitmap_tail,
            &self.session_key_commit,
            &checkpoint_anchor,
        );
        let proof = MicroVoleithProver::prove_slab_circuit_with_rng(
            profile, circ, &pub_io, &witness, &stmt, rng,
        )?;
        Ok(FrozenCheckpointProof {
            profile,
            session_id: self.session_id,
            start_root: self.start_root,
            current_root: self.verified_root,
            final_seq,
            has_seen,
            window_id: self.window_id,
            accepted_ticks: self.verified_ticks,
            bitmap_tail,
            checkpoint_digest,
            checkpoint_anchor,
            session_key_commit: self.session_key_commit,
            proof,
        })
    }
}

impl StreamingVoleVerifier {
    #[inline]
    pub fn session_id(&self) -> [u8; 32] {
        self.session_id
    }

    #[inline]
    pub fn session_key_commit(&self) -> [u8; 32] {
        self.session_key_commit
    }

    #[inline]
    pub fn start_root(&self) -> [u8; 32] {
        self.start_root
    }

    /// Strictly verified root (excludes unverified pipelined buffered ticks, `SV-01`).
    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.verified_root
    }

    /// Strictly verified root (alias of [`Self::current_root`]).
    #[inline]
    pub fn verified_root(&self) -> [u8; 32] {
        self.verified_root
    }

    /// Speculative buffered root including in-flight pipelined ticks not yet verified.
    #[inline]
    pub fn buffered_root(&self) -> [u8; 32] {
        self.buffered_root
    }

    /// Strictly verified tick count (`SV-01`).
    #[inline]
    pub fn accepted_ticks(&self) -> u64 {
        self.verified_ticks
    }

    #[inline]
    pub fn buffered_ticks(&self) -> u64 {
        self.buffered_ticks
    }

    #[inline]
    pub fn pending_len(&self) -> usize {
        self.pending.len()
    }

    #[inline]
    pub fn window_id(&self) -> u64 {
        self.window_id
    }

    #[inline]
    pub fn bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.verified_bitmap
    }

    #[inline]
    pub fn buffered_bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.buffered_bitmap
    }

    #[inline]
    pub fn ring_stats(&self) -> RingBufferStats {
        self.ring.stats
    }

    #[inline]
    pub fn verify_mode(&self) -> VerifyMode {
        self.verify_mode
    }

    #[inline]
    pub fn order_policy(&self) -> OrderPolicy {
        self.order_policy
    }

    fn precheck_verifier_tick(&self, seq: u64) -> Result<SlidingReactionBitmap512, StreamingVoleError> {
        if let VerifyMode::Pipelined { window_k } = self.verify_mode {
            if self.pending.len() >= window_k {
                return Err(StreamingVoleError::PipelineWindowFull { window_k });
            }
        }
        let mut next_bm = self.buffered_bitmap;
        next_bm.consume(seq)?;
        if self.order_policy == OrderPolicy::StrictSequential && seq != self.expected_next_seq {
            return Err(StreamingVoleError::OutOfOrder {
                expected: self.expected_next_seq,
                got: seq,
            });
        }
        Ok(next_bm)
    }

    /// Verify a [`FrozenCheckpointProof`] against this verifier's strictly verified live session
    /// state, refusing whenever any pipelined window remains pending (`SV-01`, `SV-05`, `SV-07`).
    pub fn verify_matching_checkpoint(
        &self,
        checkpoint: &FrozenCheckpointProof,
    ) -> Result<(), StreamingVoleError> {
        if !self.pending.is_empty() {
            return Err(StreamingVoleError::UnverifiedPendingWindow {
                pending_len: self.pending.len(),
            });
        }
        let expected_has_seen = self.verified_bitmap.high_water_seq().is_some();
        let expected_final_seq = self.verified_bitmap.high_water_seq().unwrap_or(0);
        let expected_tail = self.verified_bitmap.canonical_bitmap_tail();
        if checkpoint.current_root != self.verified_root
            || checkpoint.accepted_ticks != self.verified_ticks
            || checkpoint.final_seq != expected_final_seq
            || checkpoint.has_seen != expected_has_seen
            || checkpoint.window_id != self.window_id
            || checkpoint.bitmap_tail != expected_tail
        {
            return Err(StreamingVoleError::CheckpointMismatch);
        }
        verify_frozen_checkpoint(
            checkpoint,
            &self.session_id,
            &self.start_root,
            &self.session_key_commit,
        )
    }

    /// Causally verify a `Word64` / [`WordSystem`] tick packet on arrival (`0` lookahead in
    /// [`VerifyMode::Immediate`], or bounded rolling `K`-frame buffer in [`VerifyMode::Pipelined`]).
    ///
    /// Uses transactional ring cursor staging (`SV-04`): any rejected packet leaves the verifier's
    /// bitmap, state root, and VOLE ring cursors completely untouched.
    pub fn verify_tick_causal(
        &mut self,
        packet: &WordTickPacket,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
    ) -> Result<TickVerifyOutcome, StreamingVoleError> {
        system.validate().map_err(StreamingVoleError::InvalidSystem)?;
        let word_count = system.word_count;
        if packet.d_words.len() != word_count {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        for &(idx, _) in pub_io {
            if idx >= word_count {
                return Err(StreamingVoleError::PubIoOutOfRange);
            }
        }
        match self.verify_mode {
            VerifyMode::Immediate if packet.immediate_opening.is_none() => {
                return Err(StreamingVoleError::BadPacketFormat);
            }
            VerifyMode::Pipelined { .. } if packet.immediate_opening.is_some() => {
                return Err(StreamingVoleError::BadPacketFormat);
            }
            _ => {}
        }

        let next_bitmap = self.precheck_verifier_tick(packet.seq)?;
        let need_bits = word_count.checked_mul(64).ok_or(StreamingVoleError::ChunkCapacityExceeded)?;

        self.word_q_scratch.clear();
        let delta = self.delta;
        let (q_star, staged_commit) = match self.order_policy {
            OrderPolicy::StrictSequential => {
                let mut staged = self.ring.begin_staged();
                self.ring.staged_ensure_capacity(&mut staged, need_bits, 0, 0, 1)?;
                for &dw in &packet.d_words {
                    for b in 0..64 {
                        let k = self.ring.staged_take_bit(&mut staged)?;
                        let q = ct_xor_binext_if(k, delta, dw >> b);
                        self.word_q_scratch.push(q);
                    }
                }
                let qs = self.ring.staged_take_mask(&mut staged)?;
                (qs, Some(staged))
            }
            OrderPolicy::OutOfOrderWindow512 => {
                let mut prngs = SeqCorrPrngs::for_seq(self.pcg_base.session_seed, packet.seq);
                for &dw in &packet.d_words {
                    for b in 0..64 {
                        let k = self.pcg_base.sample_bit(&mut prngs.bit);
                        let q = ct_xor_binext_if(k, delta, dw >> b);
                        self.word_q_scratch.push(q);
                    }
                }
                let qs = self.pcg_base.sample_mask(&mut prngs.mask);
                (qs, None)
            }
        };

        let anchor_root = match self.order_policy {
            OrderPolicy::StrictSequential => self.buffered_root,
            OrderPolicy::OutOfOrderWindow512 => self.start_root,
        };
        let gamma = derive_word_tick_gamma(
            &self.session_id,
            &anchor_root,
            packet.seq,
            &packet.state_digest,
            system,
            pub_io,
            &packet.d_words,
        );
        let b_gate = eval_word_quicksilver_verifier(system, pub_io, &self.word_q_scratch, delta, gamma);

        match self.verify_mode {
            VerifyMode::Immediate => {
                let Some((a_tilde, b_tilde)) = packet.immediate_opening else {
                    return Err(StreamingVoleError::BadPacketFormat);
                };
                if (b_gate ^ q_star) != (b_tilde ^ (a_tilde * delta)) {
                    // Transactionally aborted: staged ring cursors are dropped without committing!
                    return Err(StreamingVoleError::FaultyTick { seq: packet.seq });
                }
                if let Some(staged) = staged_commit {
                    self.ring.commit_staged(staged);
                }
                let next_root = chain_state_root(
                    self.order_policy,
                    &self.session_id,
                    &self.buffered_root,
                    packet.seq,
                    &packet.state_digest,
                );
                self.buffered_bitmap = next_bitmap;
                self.buffered_root = next_root;
                self.buffered_ticks += 1;
                self.verified_bitmap = next_bitmap;
                self.verified_root = next_root;
                self.verified_ticks = self.buffered_ticks;
                if self.order_policy == OrderPolicy::StrictSequential {
                    self.expected_next_seq = packet.seq + 1;
                }
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: packet.seq })
            }
            VerifyMode::Pipelined { .. } => {
                if let Some(staged) = staged_commit {
                    self.ring.commit_staged(staged);
                }
                let next_root = chain_state_root(
                    self.order_policy,
                    &self.session_id,
                    &self.buffered_root,
                    packet.seq,
                    &packet.state_digest,
                );
                self.buffered_bitmap = next_bitmap;
                self.buffered_root = next_root;
                self.buffered_ticks += 1;
                if self.order_policy == OrderPolicy::StrictSequential {
                    self.expected_next_seq = packet.seq + 1;
                }
                self.pending.push(VerifierPendingTick {
                    seq: packet.seq,
                    b_gate,
                    q_star,
                    tick_com: packet.tick_com,
                });
                self.pending_coms.push(packet.tick_com);
                Ok(TickVerifyOutcome::BufferedPipelined {
                    seq: packet.seq,
                    pending_in_window: self.pending.len(),
                })
            }
        }
    }

    /// Verify a batched `K`-frame pipelined rolling MAC opening in ONE `BinExt` multiply (`~20 ns`).
    ///
    /// Only advances `verified_root / verified_ticks / verified_bitmap` after the rolling MAC
    /// equation succeeds (`SV-01`), validating full window metadata (`window_id`, `window_len`,
    /// `first_seq`, `last_seq`, `SV-07`). On mismatch, preserves `pending` for
    /// [`Self::localize_faulty_tick`] without consuming the window mask cursor.
    pub fn verify_pipeline_window(
        &mut self,
        opening: &PipelinedWindowOpening,
    ) -> Result<PipelineWindowReceipt, StreamingVoleError> {
        if self.pending.is_empty() {
            return Err(StreamingVoleError::PipelineDesync {
                expected_len: 0,
                got_len: opening.window_len,
            });
        }
        let first_seq = self.pending.first().unwrap().seq;
        let last_seq = self.pending.last().unwrap().seq;
        if opening.window_id != self.window_id
            || opening.window_len != self.pending.len()
            || opening.first_seq != first_seq
            || opening.last_seq != last_seq
        {
            return Err(StreamingVoleError::PipelineDesync {
                expected_len: self.pending.len(),
                got_len: opening.window_len,
            });
        }
        let beta = derive_window_beta(&self.session_id, self.window_id, &self.pending_coms);
        let mut win_b = BinExt::ZERO;
        for vt in &self.pending {
            win_b = win_b * beta ^ vt.b_gate;
        }
        let (q_win, staged_commit) = match self.order_policy {
            OrderPolicy::StrictSequential => {
                let mut staged = self.ring.begin_staged();
                let qw = self.ring.staged_take_mask(&mut staged)?;
                (qw, Some(staged))
            }
            OrderPolicy::OutOfOrderWindow512 => {
                let mut prng = SeqCorrPrngs::for_window(self.pcg_base.session_seed, self.window_id);
                (self.pcg_base.sample_mask(&mut prng), None)
            }
        };
        let lhs = win_b ^ q_win;
        let rhs = opening.win_b_tilde ^ (opening.win_a_tilde * self.delta);
        if lhs != rhs {
            // Do not drain `pending` and do not commit `q_win`: caller runs `localize_faulty_tick`.
            return Err(StreamingVoleError::FaultyTick { seq: opening.first_seq });
        }
        if let Some(staged) = staged_commit {
            self.ring.commit_staged(staged);
        }
        let closed_window_id = self.window_id;
        let closed_len = self.pending.len();
        self.verified_root = self.buffered_root;
        self.verified_ticks = self.buffered_ticks;
        self.verified_bitmap = self.buffered_bitmap;
        self.pending.clear();
        self.pending_coms.clear();
        self.window_id += 1;
        Ok(PipelineWindowReceipt {
            session_id: self.session_id,
            window_id: closed_window_id,
            first_seq,
            last_seq,
            window_len: closed_len,
            verified_root: self.verified_root,
            verified_ticks: self.verified_ticks,
        })
    }

    /// Deterministic cheat localization over a failed pipelined window: verifies every pinned
    /// `tick_com` and checks each tick's individual QuickSilver identity, returning the exact
    /// earliest [`StreamingVoleError::FaultyTick`].
    pub fn localize_faulty_tick(&self, openings: &[TickDisputeOpening]) -> StreamingVoleError {
        if openings.len() != self.pending.len() {
            return StreamingVoleError::PipelineDesync {
                expected_len: self.pending.len(),
                got_len: openings.len(),
            };
        }
        for (vt, op) in self.pending.iter().zip(openings.iter()) {
            if op.seq != vt.seq {
                return StreamingVoleError::FaultyTick { seq: vt.seq };
            }
            let com = commit_tick_opening(&self.session_id, op.seq, op.a_tilde, op.b_tilde);
            if com != vt.tick_com {
                return StreamingVoleError::CommitmentMismatch { seq: vt.seq };
            }
            let lhs = vt.b_gate ^ vt.q_star;
            let rhs = op.b_tilde ^ (op.a_tilde * self.delta);
            if lhs != rhs {
                return StreamingVoleError::FaultyTick { seq: vt.seq };
            }
        }
        StreamingVoleError::FaultyTick {
            seq: self.pending.first().map_or(0, |v| v.seq),
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Cold Checkpoint Keccak-p[1600, 12] WordSystem Bridge (Offline Verifier ~1 ms)
// ------------------------------------------------------------------------------------------------

fn compute_session_key_commit(auth_key: &[u8; 32], session_id: &[u8; 32]) -> [u8; 32] {
    let mut st = [0u64; 25];
    for i in 0..4 {
        st[i] = load_le64(&auth_key[8 * i..8 * i + 8]);
        st[4 + i] = load_le64(&session_id[8 * i..8 * i + 8]);
    }
    st[8] = 0x5356_4B45_5943_4F4D; // "SVKEYCOM"
    st[9] = DOM_TS128 as u64;
    st[RATE128_LANES - 1] = 0x8000_0000_0000_0000;
    keccak_p12(&mut st);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn checkpoint_boundary_digest_words(
    session_id: &[u8; 32],
    start_root: &[u8; 32],
    current_root: &[u8; 32],
    final_seq: u64,
    has_seen: bool,
    window_id: u64,
    accepted_ticks: u64,
    bitmap_tail: &[u64; 8],
) -> [u64; 4] {
    let mut h = Ts128::new(b"dsig-slab/sv/checkpoint-boundary/v2");
    h.absorb(session_id);
    h.absorb(start_root);
    h.absorb(current_root);
    h.absorb_u64(final_seq);
    h.absorb(&[u8::from(has_seen)]);
    h.absorb_u64(window_id);
    h.absorb_u64(accepted_ticks);
    for &w in bitmap_tail {
        h.absorb_u64(w);
    }
    let d = h.squeeze_32();
    core::array::from_fn(|i| load_le64(&d[8 * i..8 * i + 8]))
}

#[allow(clippy::too_many_arguments)]
fn encode_checkpoint_statement(
    session_id: &[u8; 32],
    start_root: &[u8; 32],
    current_root: &[u8; 32],
    final_seq: u64,
    has_seen: bool,
    window_id: u64,
    accepted_ticks: u64,
    bitmap_tail: &[u64; 8],
    session_key_commit: &[u8; 32],
    checkpoint_anchor: &[u8; BLIND_PORT_ANCHOR_BYTES],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(24 + 32 * 4 + BLIND_PORT_ANCHOR_BYTES + 25 + 64);
    out.extend_from_slice(b"dsig-slab/sv/chk-stmt/v3");
    out.extend_from_slice(session_id);
    out.extend_from_slice(start_root);
    out.extend_from_slice(current_root);
    out.extend_from_slice(&final_seq.to_le_bytes());
    out.push(u8::from(has_seen));
    out.extend_from_slice(&window_id.to_le_bytes());
    out.extend_from_slice(&accepted_ticks.to_le_bytes());
    for &w in bitmap_tail {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(session_key_commit);
    out.extend_from_slice(checkpoint_anchor);
    out
}

/// Lean-emitted `SLBC` checkpoint commitment circuit (`Dsig.Category.BlindedPortSlabEmit`,
/// zero handwritten Rust constraints — 100% single-source Law #1 compliant!).
fn checkpoint_slbc_circuit() -> &'static LoadedSlabCircuit {
    static CIRC: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    CIRC.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(SELLER_LEG_SLBC)
            .expect("Lean-emitted SELLER_LEG_SLBC checkpoint circuit decodes cleanly")
    })
}

fn build_checkpoint_slbc_witness(
    auth_key: &[u8; 32],
    accepted_ticks: u64,
    boundary_words: &[u64; 4],
) -> (
    &'static LoadedSlabCircuit,
    Vec<u64>,
    [u64; 7],
    [u8; BLIND_PORT_ANCHOR_BYTES],
    [u8; 32],
) {
    let circ = checkpoint_slbc_circuit();
    // Bind session boundary digest into the Lean-authored `sellerLeg` (`BlindedPortSlabEmit`) port:
    // `(y_port[0] ^ 0xA55E_0000) & 0xFFFF_FFFF_FFFF_0000 == 0` and `init_bal + y_port[1] < 2^64`,
    // while all 256 bits of `boundary_words` are also bound into the Fiat-Shamir statement!
    let y_port = [
        0xA55E_0000 | (boundary_words[0] & 0xFFFF),
        boundary_words[1] & 0x7FFF_FFFF_FFFF_FFFF,
        boundary_words[2] ^ boundary_words[3],
    ];
    let anchor = compute_blinded_port_anchor(&y_port, auth_key);
    let pub_io = digest50_to_words(&anchor);
    let preimage = encode_blinded_port_preimage(&y_port, auth_key);
    let trace = turboshake12_commit_trace(&preimage, BLIND_PORT_DOMAIN_BYTE)
        .expect("3-word blinded-port preimage fits in one TurboShake12 block");
    let sw = salt_words(auth_key);
    let init_bal = accepted_ticks & 0x7FFF_FFFF_FFFF_FFFF;
    let inner = [y_port[0], y_port[1], y_port[2], init_bal, init_bal + y_port[1], 0];
    let mut witness = Vec::with_capacity(inner.len() + sw.len() + trace.len());
    witness.extend_from_slice(&inner);
    witness.extend_from_slice(&sw);
    witness.extend_from_slice(&trace);

    let mut checkpoint_digest = [0u8; 32];
    checkpoint_digest.copy_from_slice(&anchor[..32]);
    (circ, witness, pub_io, anchor, checkpoint_digest)
}

/// Offline third-party verifier for a key-holder [`FrozenCheckpointProof`]: enforces caller-supplied
/// expected `(expected_session_id, expected_start_root, expected_verifier_key_commit)` anchors
/// (`SV-05`) and verifies the Lean-emitted `SLBC` checkpoint attestation via
/// `MicroVoleithProver::verify_slab_circuit`.
pub fn verify_frozen_checkpoint(
    checkpoint: &FrozenCheckpointProof,
    expected_session_id: &[u8; 32],
    expected_start_root: &[u8; 32],
    expected_verifier_key_commit: &[u8; 32],
) -> Result<(), StreamingVoleError> {
    if &checkpoint.session_id != expected_session_id
        || &checkpoint.start_root != expected_start_root
        || &checkpoint.session_key_commit != expected_verifier_key_commit
        || checkpoint.checkpoint_digest != checkpoint.checkpoint_anchor[..32]
    {
        return Err(StreamingVoleError::CheckpointMismatch);
    }
    if !checkpoint.has_seen
        && (checkpoint.accepted_ticks != 0
            || checkpoint.final_seq != 0
            || checkpoint.bitmap_tail != [0u64; 8])
    {
        return Err(StreamingVoleError::CheckpointMismatch);
    }
    let circ = checkpoint_slbc_circuit();
    let pub_io = digest50_to_words(&checkpoint.checkpoint_anchor);
    let stmt = encode_checkpoint_statement(
        &checkpoint.session_id,
        &checkpoint.start_root,
        &checkpoint.current_root,
        checkpoint.final_seq,
        checkpoint.has_seen,
        checkpoint.window_id,
        checkpoint.accepted_ticks,
        &checkpoint.bitmap_tail,
        &checkpoint.session_key_commit,
        &checkpoint.checkpoint_anchor,
    );
    MicroVoleithProver::verify_slab_circuit(
        checkpoint.profile,
        circ,
        &pub_io,
        &stmt,
        &checkpoint.proof,
    )?;
    Ok(())
}

// ================================================================================================
// 4. Rmfe96_320 SIMD Bit-Sliced Causal QuickSilver Engine (96 parallel bit-ANDs per BinExt gate!)
// ================================================================================================

/// Handle to a 96-lane authenticated wire `phi(w) in Im(phi_{96,320}) subset BinExt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RmfeWireId(pub usize);

/// Handle to a scalar authenticated bit-VOLE wire (`x in {0, 1}`, `K = M ^ x * Delta`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitWireId(pub usize);

/// Unified trait for building bit-sliced 96-lane RMFE circuits ONCE and executing them identically
/// on both [`Rmfe96ProverFrame`] (Prover) and [`Rmfe96VerifierFrame`] (Verifier).
pub trait Rmfe96CircuitOps {
    /// Absorb public statement/context bytes into the tick's Fiat–Shamir challenge transcript
    /// *before* `gamma` is derived (`SV-02`).
    fn absorb_public_bytes(&mut self, data: &[u8]);
    fn const_wire(&mut self, lo: u64, hi: u32) -> RmfeWireId;
    fn const_zero(&mut self) -> RmfeWireId {
        self.const_wire(0, 0)
    }
    fn const_ones(&mut self) -> RmfeWireId {
        self.const_wire(u64::MAX, u32::MAX)
    }
    /// Commit a private scalar bit-VOLE (Prover supplies `bit`; Verifier ignores `bit` and reads
    /// from the incoming packet!).
    fn input_bit(&mut self, bit: u8) -> Result<BitWireId, StreamingVoleError>;
    /// Commit a private 96-lane RMFE wire (Prover supplies `(lo, hi)`; Verifier ignores them and
    /// reads from the incoming packet!).
    fn input_rmfe(&mut self, lo: u64, hi: u32) -> Result<RmfeWireId, StreamingVoleError>;
    /// Pack up to 96 scalar bit-VOLEs into specified lanes `(lane, BitWireId)` via exact `BinExt`-linear
    /// combination `sum phi(e_lane) * bit` (`0` gates, `0` wire bytes!).
    fn pack_bits_into_rmfe(&mut self, entries: &[(usize, BitWireId)]) -> Result<RmfeWireId, StreamingVoleError>;
    fn xor(&mut self, a: RmfeWireId, b: RmfeWireId) -> RmfeWireId;
    fn not(&mut self, a: RmfeWireId) -> RmfeWireId;
    fn and(&mut self, a: RmfeWireId, b: RmfeWireId) -> Result<RmfeWireId, StreamingVoleError>;
    /// Enforce `(a & b) == 0` across all 96 lanes in ONE RMFE QuickSilver gate (saves 1 wire!).
    fn and_assert_zero(&mut self, a: RmfeWireId, b: RmfeWireId) -> Result<(), StreamingVoleError>;
    /// Linear zero assertion `a == 0` across all 96 lanes (`0` degree-2 gates, `0` wire bytes!).
    fn assert_zero(&mut self, a: RmfeWireId);
    /// Linear equality assertion `a == b` across all 96 lanes (`0` degree-2 gates, `0` wire bytes!).
    fn assert_eq(&mut self, a: RmfeWireId, b: RmfeWireId) {
        let d = self.xor(a, b);
        self.assert_zero(d);
    }
    /// Lane-wise OR via De Morgan: `~((~a) & (~b))`.
    fn or(&mut self, a: RmfeWireId, b: RmfeWireId) -> Result<RmfeWireId, StreamingVoleError> {
        let na = self.not(a);
        let nb = self.not(b);
        let nab = self.and(na, nb)?;
        Ok(self.not(nab))
    }
}

const QS_CHUNK: usize = 64;

#[inline]
fn build_horner_chunk_tables(gamma: BinExt) -> ([BinExt; QS_CHUNK + 1], [BinExt; QS_CHUNK]) {
    let mut asc = [BinExt::ZERO; QS_CHUNK + 1];
    let mut cur = BinExt::ONE;
    for slot in &mut asc {
        *slot = cur;
        cur *= gamma;
    }
    let mut rev = [BinExt::ZERO; QS_CHUNK];
    for i in 0..QS_CHUNK {
        rev[i] = asc[QS_CHUNK - 1 - i];
    }
    (asc, rev)
}

/// SIMD-batched multi-lane `Keccak-p[1600, 12]` sponge compression over a contiguous slice of
/// `BinExt` values (4 elements = 20 `u64`s per `RATE128_LANES` block across `SIMD_BATCH` lanes in
/// parallel), folding into `transcript` with zero heap allocations and full cryptographic binding!
fn absorb_binext_slice_simd(transcript: &mut Ts128, elems: &[BinExt]) {
    transcript.absorb_u64(elems.len() as u64);
    if elems.len() < 8 {
        for &e in elems {
            transcript.absorb_ext(e);
        }
        return;
    }
    // 8-way striped sponge compression: each lane absorbs 4 `BinExt`s (20 u64s < 21 rate lanes)
    // per `keccak_p12_batch` call!
    let mut states = [[0u64; 25]; SIMD_BATCH];
    for lane in 0..SIMD_BATCH {
        states[lane][24] = 0x5356_4B45_5200_0000 ^ (lane as u64);
    }
    let mut i = 0usize;
    let n = elems.len();
    while i < n {
        let mut active = 0usize;
        for lane in 0..SIMD_BATCH {
            if i >= n {
                break;
            }
            let take = 4usize.min(n - i);
            for j in 0..take {
                let e = elems[i + j];
                let base = j * 5;
                states[lane][base] ^= e.0[0].0;
                states[lane][base + 1] ^= e.0[1].0;
                states[lane][base + 2] ^= e.0[2].0;
                states[lane][base + 3] ^= e.0[3].0;
                states[lane][base + 4] ^= e.0[4].0;
            }
            states[lane][20] ^= take as u64;
            i += take;
            active += 1;
        }
        keccak_p12_batch(&mut states[..active]);
    }
    // Absorb all 8 lane digests (4 words each = 256 B total) into the outer `Ts128` transcript.
    for lane in 0..SIMD_BATCH {
        for w in 0..4 {
            transcript.absorb_u64(states[lane][w]);
        }
    }
}

/// SIMD-batched multi-lane `Keccak-p[1600, 12]` compression over `(u64, u32)` RMFE wire payloads.
fn absorb_rmfe_wires_simd(transcript: &mut Ts128, wires: &[(u64, u32)]) {
    transcript.absorb_u64(wires.len() as u64);
    if wires.len() < 16 {
        for &(lo, hi) in wires {
            transcript.absorb_u64(lo);
            transcript.absorb(&hi.to_le_bytes());
        }
        return;
    }
    let mut states = [[0u64; 25]; SIMD_BATCH];
    for lane in 0..SIMD_BATCH {
        states[lane][24] = 0x5356_524D_4600_0000 ^ (lane as u64);
    }
    let mut i = 0usize;
    let n = wires.len();
    while i < n {
        let mut active = 0usize;
        for lane in 0..SIMD_BATCH {
            if i >= n {
                break;
            }
            // Pack 10 `(u64, u32)` pairs into 20 `u64` rate lanes!
            let take = 10usize.min(n - i);
            for j in 0..take {
                let (lo, hi) = wires[i + j];
                states[lane][2 * j] ^= lo;
                states[lane][2 * j + 1] ^= hi as u64;
            }
            states[lane][20] ^= take as u64;
            i += take;
            active += 1;
        }
        keccak_p12_batch(&mut states[..active]);
    }
    for lane in 0..SIMD_BATCH {
        for w in 0..4 {
            transcript.absorb_u64(states[lane][w]);
        }
    }
}

/// Absorb ALL masked wire payloads of an [`RmfeTickPacket`] into the frame's commit-before-challenge
/// transcript and squeeze `gamma` (`SV-02`), using multi-way SIMD `keccak_p12_batch` compression.
fn finalize_rmfe_tick_gamma(
    transcript: &mut Ts128,
    packet: &RmfeTickPacket,
    gate_count: usize,
) -> BinExt {
    transcript.absorb_u64(packet.masked_bits_len as u64);
    transcript.absorb_u64(packet.masked_bits_words.len() as u64);
    for &w in &packet.masked_bits_words {
        transcript.absorb_u64(w);
    }
    absorb_rmfe_wires_simd(transcript, &packet.masked_rmfe_wires);
    absorb_binext_slice_simd(transcript, &packet.masked_ker_rems);
    transcript.absorb_u64(gate_count as u64);
    transcript.squeeze_ext()
}

/// Fold buffered prover QuickSilver gate terms `(a0, a1)` in 64-gate SIMD chunks after `gamma` is
/// derived from the committed masked wires (`SV-02`, zero heap allocations).
fn fold_prover_qs_slices(a0s: &[BinExt], a1s: &[BinExt], gamma: BinExt) -> (BinExt, BinExt) {
    debug_assert_eq!(a0s.len(), a1s.len());
    let (gamma_asc, gamma_rev) = build_horner_chunk_tables(gamma);
    let mut acc0 = BinExt::ZERO;
    let mut acc1 = BinExt::ZERO;
    let mut off = 0usize;
    let n = a0s.len();
    while off + QS_CHUNK <= n {
        let [d0, d1] = dot2_shared_lhs(
            &gamma_rev,
            &a0s[off..off + QS_CHUNK],
            &a1s[off..off + QS_CHUNK],
        );
        let scale = gamma_asc[QS_CHUNK];
        acc0 = (acc0 * scale) ^ d0;
        acc1 = (acc1 * scale) ^ d1;
        off += QS_CHUNK;
    }
    let rem = n - off;
    if rem > 0 {
        let weights = &gamma_rev[QS_CHUNK - rem..];
        let [d0, d1] = dot2_shared_lhs(weights, &a0s[off..], &a1s[off..]);
        let scale = gamma_asc[rem];
        acc0 = (acc0 * scale) ^ d0;
        acc1 = (acc1 * scale) ^ d1;
    }
    (acc0, acc1)
}

/// Fold buffered verifier QuickSilver gate terms `(ab, lin, dr)` in 64-gate SIMD chunks after
/// `gamma` is derived from the committed masked wires (`SV-02`, zero heap allocations).
fn fold_verifier_qs_slices(
    abs: &[BinExt],
    lins: &[BinExt],
    drs: &[BinExt],
    gamma: BinExt,
    delta: BinExt,
) -> BinExt {
    debug_assert_eq!(abs.len(), lins.len());
    debug_assert_eq!(abs.len(), drs.len());
    let (gamma_asc, gamma_rev) = build_horner_chunk_tables(gamma);
    let mut acc_ab = BinExt::ZERO;
    let mut acc_lin = BinExt::ZERO;
    let mut acc_dr = BinExt::ZERO;
    let mut off = 0usize;
    let n = abs.len();
    while off + QS_CHUNK <= n {
        let [d_ab, d_lin, d_dr] = dot3_shared_lhs(
            &gamma_rev,
            &abs[off..off + QS_CHUNK],
            &lins[off..off + QS_CHUNK],
            &drs[off..off + QS_CHUNK],
        );
        let scale = gamma_asc[QS_CHUNK];
        acc_ab = (acc_ab * scale) ^ d_ab;
        acc_lin = (acc_lin * scale) ^ d_lin;
        acc_dr = (acc_dr * scale) ^ d_dr;
        off += QS_CHUNK;
    }
    let rem = n - off;
    if rem > 0 {
        let weights = &gamma_rev[QS_CHUNK - rem..];
        let [d_ab, d_lin, d_dr] = dot3_shared_lhs(weights, &abs[off..], &lins[off..], &drs[off..]);
        let scale = gamma_asc[rem];
        acc_ab = (acc_ab * scale) ^ d_ab;
        acc_lin = (acc_lin * scale) ^ d_lin;
        acc_dr = (acc_dr * scale) ^ d_dr;
    }
    let delta_sq = delta.square();
    acc_ab ^ (acc_lin * delta) ^ (acc_dr * delta_sq)
}

enum ProverCorrSource {
    Ring(StagedRingCursor),
    Seq(SeqCorrPrngs),
}

enum VerifierCorrSource {
    Ring(StagedRingCursor),
    Seq(SeqCorrPrngs),
}

/// Active zero-allocation prover frame over a [`StreamingVoleProver`] and [`RmfeTickPacket`].
pub struct Rmfe96ProverFrame<'a> {
    prover: &'a mut StreamingVoleProver,
    packet: &'a mut RmfeTickPacket,
    next_bitmap: SlidingReactionBitmap512,
    corr: ProverCorrSource,
    seq: u64,
    state_digest: [u8; 32],
    transcript: Ts128,
    const_zero_wire: RmfeWireId,
    const_ones_wire: RmfeWireId,
    gate_count: usize,
}

impl<'a> Rmfe96ProverFrame<'a> {
    pub fn begin(
        prover: &'a mut StreamingVoleProver,
        packet: &'a mut RmfeTickPacket,
        seq: u64,
        state_digest: [u8; 32],
    ) -> Result<Self, StreamingVoleError> {
        Self::begin_with_context(prover, packet, seq, state_digest, b"default", &[])
    }

    /// Begin a commit-before-challenge RMFE-96 prover frame bound to an explicit `circuit_id` and
    /// public `context` bytes (`SV-02`).
    pub fn begin_with_context(
        prover: &'a mut StreamingVoleProver,
        packet: &'a mut RmfeTickPacket,
        seq: u64,
        state_digest: [u8; 32],
        circuit_id: &[u8],
        context: &[u8],
    ) -> Result<Self, StreamingVoleError> {
        let next_bitmap = prover.precheck_prover_tick(seq)?;
        packet.clear();
        packet.seq = seq;
        packet.state_digest = state_digest;

        prover.rmfe_vals.clear();
        prover.rmfe_phis.clear();
        prover.rmfe_macs.clear();
        prover.bit_vals.clear();
        prover.bit_macs.clear();
        prover.qs_a0_scratch.clear();
        prover.qs_a1_scratch.clear();

        let anchor_root = match prover.order_policy {
            OrderPolicy::StrictSequential => prover.buffered_root,
            OrderPolicy::OutOfOrderWindow512 => prover.start_root,
        };
        let mut transcript = Ts128::new(b"dsig-slab/sv/rmfe-gamma/v2");
        transcript.absorb(&prover.session_id);
        transcript.absorb(&anchor_root);
        transcript.absorb_u64(seq);
        transcript.absorb(&state_digest);
        transcript.absorb_u64(circuit_id.len() as u64);
        transcript.absorb(circuit_id);
        transcript.absorb_u64(context.len() as u64);
        transcript.absorb(context);

        let corr = match prover.order_policy {
            OrderPolicy::StrictSequential => ProverCorrSource::Ring(prover.ring.begin_staged()),
            OrderPolicy::OutOfOrderWindow512 => {
                ProverCorrSource::Seq(SeqCorrPrngs::for_seq(prover.pcg_base.session_seed, seq))
            }
        };

        let e1 = rmfe96_all_ones();
        prover.rmfe_vals.push((u64::MAX, u32::MAX));
        prover.rmfe_phis.push(e1);
        prover.rmfe_macs.push(BinExt::ZERO);
        prover.rmfe_vals.push((0, 0));
        prover.rmfe_phis.push(BinExt::ZERO);
        prover.rmfe_macs.push(BinExt::ZERO);
        Ok(Self {
            prover,
            packet,
            next_bitmap,
            corr,
            seq,
            state_digest,
            transcript,
            const_ones_wire: RmfeWireId(0),
            const_zero_wire: RmfeWireId(1),
            gate_count: 0,
        })
    }

    #[inline]
    pub fn gate_count(&self) -> usize {
        self.gate_count
    }

    #[inline(always)]
    fn take_bit(&mut self) -> Result<(u8, BinExt), StreamingVoleError> {
        match &mut self.corr {
            ProverCorrSource::Ring(staged) => self.prover.ring.staged_take_bit(staged),
            ProverCorrSource::Seq(prngs) => Ok(self.prover.pcg_base.sample_bit(&mut prngs.bit)),
        }
    }

    #[inline(always)]
    fn take_rmfe_wire(&mut self) -> Result<(u64, u32, BinExt), StreamingVoleError> {
        match &mut self.corr {
            ProverCorrSource::Ring(staged) => self.prover.ring.staged_take_rmfe_wire(staged),
            ProverCorrSource::Seq(prngs) => {
                Ok(self.prover.pcg_base.sample_rmfe_wire(&mut prngs.rmfe))
            }
        }
    }

    #[inline(always)]
    fn take_rmfe_ker(&mut self) -> Result<(BinExt, BinExt), StreamingVoleError> {
        match &mut self.corr {
            ProverCorrSource::Ring(staged) => self.prover.ring.staged_take_rmfe_ker(staged),
            ProverCorrSource::Seq(prngs) => {
                Ok(self.prover.pcg_base.sample_rmfe_ker(&mut prngs.ker))
            }
        }
    }

    #[inline(always)]
    fn take_mask(&mut self) -> Result<(BinExt, BinExt), StreamingVoleError> {
        match &mut self.corr {
            ProverCorrSource::Ring(staged) => self.prover.ring.staged_take_mask(staged),
            ProverCorrSource::Seq(prngs) => Ok(self.prover.pcg_base.sample_mask(&mut prngs.mask)),
        }
    }

    #[inline(always)]
    fn push_qs(&mut self, a0: BinExt, a1: BinExt) {
        self.prover.qs_a0_scratch.push(a0);
        self.prover.qs_a1_scratch.push(a1);
    }

    /// Finalize the tick: derive `gamma` AFTER committing all masked wires (`SV-02`), SIMD-fold
    /// buffered QuickSilver terms, mask with one fresh 320-bit uniform VOLE pad, commit staged
    /// ring cursors, and advance `verified_*` (Immediate) or `buffered_*` (Pipelined).
    pub fn finish(mut self) -> Result<(), StreamingVoleError> {
        let gamma = finalize_rmfe_tick_gamma(&mut self.transcript, self.packet, self.gate_count);
        let (acc0, acc1) =
            fold_prover_qs_slices(&self.prover.qs_a0_scratch, &self.prover.qs_a1_scratch, gamma);
        let (u_star, v_star) = self.take_mask()?;
        let a_tilde = acc1 ^ u_star;
        let b_tilde = acc0 ^ v_star;
        let tick_com = commit_tick_opening(&self.prover.session_id, self.seq, a_tilde, b_tilde);
        self.packet.tick_com = tick_com;

        if let ProverCorrSource::Ring(staged) = self.corr {
            self.prover.ring.commit_staged(staged);
        }

        let next_root = chain_state_root(
            self.prover.order_policy,
            &self.prover.session_id,
            &self.prover.buffered_root,
            self.seq,
            &self.state_digest,
        );
        self.prover.buffered_bitmap = self.next_bitmap;
        self.prover.buffered_root = next_root;
        self.prover.buffered_ticks += 1;
        if self.prover.order_policy == OrderPolicy::StrictSequential {
            self.prover.expected_next_seq = self.seq + 1;
        }

        match self.prover.verify_mode {
            VerifyMode::Immediate => {
                self.packet.immediate_opening = Some((a_tilde, b_tilde));
                self.prover.verified_bitmap = self.next_bitmap;
                self.prover.verified_root = next_root;
                self.prover.verified_ticks = self.prover.buffered_ticks;
            }
            VerifyMode::Pipelined { .. } => {
                self.packet.immediate_opening = None;
                self.prover.pending.push(ProverPendingTick {
                    seq: self.seq,
                    a0: acc0,
                    a1: acc1,
                    a_tilde,
                    b_tilde,
                });
                self.prover.pending_coms.push(tick_com);
            }
        }
        Ok(())
    }
}

impl Rmfe96CircuitOps for Rmfe96ProverFrame<'_> {
    #[inline]
    fn absorb_public_bytes(&mut self, data: &[u8]) {
        self.transcript.absorb_u64(data.len() as u64);
        self.transcript.absorb(data);
    }

    #[inline]
    fn const_wire(&mut self, lo: u64, hi: u32) -> RmfeWireId {
        if lo == 0 && hi == 0 {
            return self.const_zero_wire;
        }
        if lo == u64::MAX && hi == u32::MAX {
            return self.const_ones_wire;
        }
        let mut buf = [0u8; 12];
        buf[0..8].copy_from_slice(&lo.to_le_bytes());
        buf[8..12].copy_from_slice(&hi.to_le_bytes());
        self.transcript.absorb(&buf);
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(BinExt::ZERO);
        RmfeWireId(id)
    }

    #[inline]
    fn const_zero(&mut self) -> RmfeWireId {
        self.const_zero_wire
    }

    #[inline]
    fn const_ones(&mut self) -> RmfeWireId {
        self.const_ones_wire
    }

    #[inline]
    fn input_bit(&mut self, bit: u8) -> Result<BitWireId, StreamingVoleError> {
        let b = bit & 1;
        let (u, mac) = self.take_bit()?;
        let d = (b ^ u) as u64;
        let bit_pos = self.packet.masked_bits_len;
        if (bit_pos & 63) == 0 {
            self.packet.masked_bits_words.push(0);
        }
        let w = bit_pos >> 6;
        self.packet.masked_bits_words[w] |= d << (bit_pos & 63);
        self.packet.masked_bits_len = bit_pos + 1;

        let id = self.prover.bit_vals.len();
        self.prover.bit_vals.push(b);
        self.prover.bit_macs.push(mac);
        Ok(BitWireId(id))
    }

    #[inline]
    fn input_rmfe(&mut self, lo: u64, hi: u32) -> Result<RmfeWireId, StreamingVoleError> {
        let (u_lo, u_hi, mac) = self.take_rmfe_wire()?;
        self.packet.masked_rmfe_wires.push((lo ^ u_lo, hi ^ u_hi));
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(mac);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn pack_bits_into_rmfe(
        &mut self,
        entries: &[(usize, BitWireId)],
    ) -> Result<RmfeWireId, StreamingVoleError> {
        let basis = Rmfe96_320::basis();
        let mut lo = 0u64;
        let mut hi = 0u32;
        let mut mac = BinExt::ZERO;
        let bit_len = self.prover.bit_vals.len();
        for &(lane, BitWireId(bid)) in entries {
            if lane >= 96 || bid >= bit_len {
                return Err(StreamingVoleError::InvalidCircuitParam);
            }
            // Branch-free on secret `bit_vals[bid]` (SEC-02).
            let b = (self.prover.bit_vals[bid] & 1) as u64;
            if lane < 64 {
                lo |= b << lane;
            } else {
                hi |= (b as u32) << (lane - 64);
            }
            mac ^= basis[lane] * self.prover.bit_macs[bid];
        }
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(mac);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn xor(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> RmfeWireId {
        let id = self.prover.rmfe_vals.len();
        let (al, ah) = self.prover.rmfe_vals[a];
        let (bl, bh) = self.prover.rmfe_vals[b];
        self.prover.rmfe_vals.push((al ^ bl, ah ^ bh));
        self.prover.rmfe_phis.push(self.prover.rmfe_phis[a] ^ self.prover.rmfe_phis[b]);
        self.prover.rmfe_macs.push(self.prover.rmfe_macs[a] ^ self.prover.rmfe_macs[b]);
        RmfeWireId(id)
    }

    #[inline]
    fn not(&mut self, a: RmfeWireId) -> RmfeWireId {
        self.xor(a, self.const_ones_wire)
    }

    #[inline]
    fn and(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> Result<RmfeWireId, StreamingVoleError> {
        let (al, ah) = self.prover.rmfe_vals[a];
        let (bl, bh) = self.prover.rmfe_vals[b];
        let (zl, zh) = (al & bl, ah & bh);

        let phi_a = self.prover.rmfe_phis[a];
        let phi_b = self.prover.rmfe_phis[b];
        let mac_a = self.prover.rmfe_macs[a];
        let mac_b = self.prover.rmfe_macs[b];

        // Commit `z = a & b` via RMFE-96 wire VOLE.
        let (uz_lo, uz_hi, mac_z) = self.take_rmfe_wire()?;
        self.packet.masked_rmfe_wires.push((zl ^ uz_lo, zh ^ uz_hi));
        let phi_z = Rmfe96_320::encode96(zl, zh);

        // Compute `r = phi(a) * phi(b) ^ e1 * phi(z) in ker(psi_{96,320})` (0-clmul `mul_by_e1`!).
        let r = (phi_a * phi_b) ^ mul_by_e1(phi_z);
        let (u_ker, mac_r) = self.take_rmfe_ker()?;
        self.packet.masked_ker_rems.push(r ^ u_ker);

        // QuickSilver gate: `phi_a * phi_b ^ (e1 * phi_z ^ r) == 0`.
        let mac_l = mul_by_e1(mac_z) ^ mac_r;
        let a0 = mac_a * mac_b;
        let a1 = (phi_a * mac_b) ^ (phi_b * mac_a) ^ mac_l;
        self.push_qs(a0, a1);
        self.gate_count += 1;

        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((zl, zh));
        self.prover.rmfe_phis.push(phi_z);
        self.prover.rmfe_macs.push(mac_z);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn and_assert_zero(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> Result<(), StreamingVoleError> {
        let phi_a = self.prover.rmfe_phis[a];
        let phi_b = self.prover.rmfe_phis[b];
        let mac_a = self.prover.rmfe_macs[a];
        let mac_b = self.prover.rmfe_macs[b];

        // When `(a & b) == 0`, `phi(a) * phi(b)` itself must lie in `ker(psi_{96,320})`!
        let r = phi_a * phi_b;
        let (u_ker, mac_r) = self.take_rmfe_ker()?;
        self.packet.masked_ker_rems.push(r ^ u_ker);

        let a0 = mac_a * mac_b;
        let a1 = (phi_a * mac_b) ^ (phi_b * mac_a) ^ mac_r;
        self.push_qs(a0, a1);
        self.gate_count += 1;
        Ok(())
    }

    #[inline]
    fn assert_zero(&mut self, RmfeWireId(a): RmfeWireId) {
        let mac_a = self.prover.rmfe_macs[a];
        self.push_qs(BinExt::ZERO, mac_a);
    }
}

/// Active zero-allocation verifier frame over a [`StreamingVoleVerifier`] and [`RmfeTickPacket`].
///
/// Pre-validates packet shape and all `ker(psi_{96,320})` remainders, uses transactional ring
/// cursor staging (`SV-04`), and derives `gamma` strictly after committing all masked wire
/// payloads (`SV-02`).
pub struct Rmfe96VerifierFrame<'a> {
    verifier: &'a mut StreamingVoleVerifier,
    packet: &'a RmfeTickPacket,
    next_bitmap: SlidingReactionBitmap512,
    corr: VerifierCorrSource,
    delta: BinExt,
    transcript: Ts128,
    const_zero_wire: RmfeWireId,
    const_ones_wire: RmfeWireId,
    bit_idx: usize,
    rmfe_idx: usize,
    ker_idx: usize,
    gate_count: usize,
}

impl<'a> Rmfe96VerifierFrame<'a> {
    pub fn begin(
        verifier: &'a mut StreamingVoleVerifier,
        packet: &'a RmfeTickPacket,
    ) -> Result<Self, StreamingVoleError> {
        Self::begin_with_context(verifier, packet, b"default", &[])
    }

    /// Begin a commit-before-challenge RMFE-96 verifier frame bound to an explicit `circuit_id` and
    /// public `context` bytes (`SV-02`, `SV-04`).
    pub fn begin_with_context(
        verifier: &'a mut StreamingVoleVerifier,
        packet: &'a RmfeTickPacket,
        circuit_id: &[u8],
        context: &[u8],
    ) -> Result<Self, StreamingVoleError> {
        // Pre-validate packet structure and ALL kernel remainders BEFORE touching VOLE correlations!
        match verifier.verify_mode {
            VerifyMode::Immediate if packet.immediate_opening.is_none() => {
                return Err(StreamingVoleError::BadPacketFormat);
            }
            VerifyMode::Pipelined { .. } if packet.immediate_opening.is_some() => {
                return Err(StreamingVoleError::BadPacketFormat);
            }
            _ => {}
        }
        if packet.masked_bits_words.len() != packet.masked_bits_len.div_ceil(64) {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let rem_bits = packet.masked_bits_len & 63;
        if rem_bits != 0 {
            let last_word = *packet.masked_bits_words.last().unwrap();
            if (last_word >> rem_bits) != 0 {
                return Err(StreamingVoleError::BadPacketFormat);
            }
        }
        for (g_idx, &d_r) in packet.masked_ker_rems.iter().enumerate() {
            if Rmfe96_320::decode96_product(d_r) != (0, 0) {
                return Err(StreamingVoleError::KernelViolation { seq: packet.seq, gate_idx: g_idx });
            }
        }

        let next_bitmap = verifier.precheck_verifier_tick(packet.seq)?;

        verifier.rmfe_keys.clear();
        verifier.bit_keys.clear();
        verifier.qs_ab_scratch.clear();
        verifier.qs_lin_scratch.clear();
        verifier.qs_dr_scratch.clear();

        let delta = verifier.delta;
        let anchor_root = match verifier.order_policy {
            OrderPolicy::StrictSequential => verifier.buffered_root,
            OrderPolicy::OutOfOrderWindow512 => verifier.start_root,
        };
        let mut transcript = Ts128::new(b"dsig-slab/sv/rmfe-gamma/v2");
        transcript.absorb(&verifier.session_id);
        transcript.absorb(&anchor_root);
        transcript.absorb_u64(packet.seq);
        transcript.absorb(&packet.state_digest);
        transcript.absorb_u64(circuit_id.len() as u64);
        transcript.absorb(circuit_id);
        transcript.absorb_u64(context.len() as u64);
        transcript.absorb(context);

        let corr = match verifier.order_policy {
            OrderPolicy::StrictSequential => VerifierCorrSource::Ring(verifier.ring.begin_staged()),
            OrderPolicy::OutOfOrderWindow512 => VerifierCorrSource::Seq(SeqCorrPrngs::for_seq(
                verifier.pcg_base.session_seed,
                packet.seq,
            )),
        };

        verifier.rmfe_keys.push(mul_by_e1(delta));
        verifier.rmfe_keys.push(BinExt::ZERO);

        Ok(Self {
            verifier,
            packet,
            next_bitmap,
            corr,
            delta,
            transcript,
            const_ones_wire: RmfeWireId(0),
            const_zero_wire: RmfeWireId(1),
            bit_idx: 0,
            rmfe_idx: 0,
            ker_idx: 0,
            gate_count: 0,
        })
    }

    #[inline]
    pub fn gate_count(&self) -> usize {
        self.gate_count
    }

    #[inline(always)]
    fn take_bit(&mut self) -> Result<BinExt, StreamingVoleError> {
        match &mut self.corr {
            VerifierCorrSource::Ring(staged) => self.verifier.ring.staged_take_bit(staged),
            VerifierCorrSource::Seq(prngs) => Ok(self.verifier.pcg_base.sample_bit(&mut prngs.bit)),
        }
    }

    #[inline(always)]
    fn take_rmfe_wire(&mut self) -> Result<BinExt, StreamingVoleError> {
        match &mut self.corr {
            VerifierCorrSource::Ring(staged) => self.verifier.ring.staged_take_rmfe_wire(staged),
            VerifierCorrSource::Seq(prngs) => {
                Ok(self.verifier.pcg_base.sample_rmfe_wire(&mut prngs.rmfe))
            }
        }
    }

    #[inline(always)]
    fn take_rmfe_ker(&mut self) -> Result<BinExt, StreamingVoleError> {
        match &mut self.corr {
            VerifierCorrSource::Ring(staged) => self.verifier.ring.staged_take_rmfe_ker(staged),
            VerifierCorrSource::Seq(prngs) => {
                Ok(self.verifier.pcg_base.sample_rmfe_ker(&mut prngs.ker))
            }
        }
    }

    #[inline(always)]
    fn take_mask(&mut self) -> Result<BinExt, StreamingVoleError> {
        match &mut self.corr {
            VerifierCorrSource::Ring(staged) => self.verifier.ring.staged_take_mask(staged),
            VerifierCorrSource::Seq(prngs) => {
                Ok(self.verifier.pcg_base.sample_mask(&mut prngs.mask))
            }
        }
    }

    #[inline(always)]
    fn push_qs(&mut self, ab: BinExt, lin: BinExt, dr: BinExt) {
        self.verifier.qs_ab_scratch.push(ab);
        self.verifier.qs_lin_scratch.push(lin);
        self.verifier.qs_dr_scratch.push(dr);
    }

    /// Finalize causal tick verification (immediate QuickSilver check or pipelined window absorb).
    ///
    /// Commits staged ring cursors and session state strictly on success (`SV-01`, `SV-04`).
    pub fn finish(mut self) -> Result<TickVerifyOutcome, StreamingVoleError> {
        if self.bit_idx != self.packet.masked_bits_len
            || self.rmfe_idx != self.packet.masked_rmfe_wires.len()
            || self.ker_idx != self.packet.masked_ker_rems.len()
        {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let gamma = finalize_rmfe_tick_gamma(&mut self.transcript, self.packet, self.gate_count);
        let acc_b = fold_verifier_qs_slices(
            &self.verifier.qs_ab_scratch,
            &self.verifier.qs_lin_scratch,
            &self.verifier.qs_dr_scratch,
            gamma,
            self.delta,
        );
        let q_star = self.take_mask()?;
        match self.verifier.verify_mode {
            VerifyMode::Immediate => {
                let Some((a_tilde, b_tilde)) = self.packet.immediate_opening else {
                    return Err(StreamingVoleError::BadPacketFormat);
                };
                if (acc_b ^ q_star) != (b_tilde ^ (a_tilde * self.delta)) {
                    // Transactionally aborted: staged ring cursors are dropped without committing!
                    return Err(StreamingVoleError::FaultyTick { seq: self.packet.seq });
                }
                if let VerifierCorrSource::Ring(staged) = self.corr {
                    self.verifier.ring.commit_staged(staged);
                }
                let next_root = chain_state_root(
                    self.verifier.order_policy,
                    &self.verifier.session_id,
                    &self.verifier.buffered_root,
                    self.packet.seq,
                    &self.packet.state_digest,
                );
                self.verifier.buffered_bitmap = self.next_bitmap;
                self.verifier.buffered_root = next_root;
                self.verifier.buffered_ticks += 1;
                self.verifier.verified_bitmap = self.next_bitmap;
                self.verifier.verified_root = next_root;
                self.verifier.verified_ticks = self.verifier.buffered_ticks;
                if self.verifier.order_policy == OrderPolicy::StrictSequential {
                    self.verifier.expected_next_seq = self.packet.seq + 1;
                }
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: self.packet.seq })
            }
            VerifyMode::Pipelined { .. } => {
                if let VerifierCorrSource::Ring(staged) = self.corr {
                    self.verifier.ring.commit_staged(staged);
                }
                let next_root = chain_state_root(
                    self.verifier.order_policy,
                    &self.verifier.session_id,
                    &self.verifier.buffered_root,
                    self.packet.seq,
                    &self.packet.state_digest,
                );
                self.verifier.buffered_bitmap = self.next_bitmap;
                self.verifier.buffered_root = next_root;
                self.verifier.buffered_ticks += 1;
                if self.verifier.order_policy == OrderPolicy::StrictSequential {
                    self.verifier.expected_next_seq = self.packet.seq + 1;
                }
                self.verifier.pending.push(VerifierPendingTick {
                    seq: self.packet.seq,
                    b_gate: acc_b,
                    q_star,
                    tick_com: self.packet.tick_com,
                });
                self.verifier.pending_coms.push(self.packet.tick_com);
                Ok(TickVerifyOutcome::BufferedPipelined {
                    seq: self.packet.seq,
                    pending_in_window: self.verifier.pending.len(),
                })
            }
        }
    }
}

impl Rmfe96CircuitOps for Rmfe96VerifierFrame<'_> {
    #[inline]
    fn absorb_public_bytes(&mut self, data: &[u8]) {
        self.transcript.absorb_u64(data.len() as u64);
        self.transcript.absorb(data);
    }

    #[inline]
    fn const_wire(&mut self, lo: u64, hi: u32) -> RmfeWireId {
        if lo == 0 && hi == 0 {
            return self.const_zero_wire;
        }
        if lo == u64::MAX && hi == u32::MAX {
            return self.const_ones_wire;
        }
        let mut buf = [0u8; 12];
        buf[0..8].copy_from_slice(&lo.to_le_bytes());
        buf[8..12].copy_from_slice(&hi.to_le_bytes());
        self.transcript.absorb(&buf);
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(Rmfe96_320::encode96(lo, hi) * self.delta);
        RmfeWireId(id)
    }

    #[inline]
    fn const_zero(&mut self) -> RmfeWireId {
        self.const_zero_wire
    }

    #[inline]
    fn const_ones(&mut self) -> RmfeWireId {
        self.const_ones_wire
    }

    #[inline]
    fn input_bit(&mut self, _bit: u8) -> Result<BitWireId, StreamingVoleError> {
        let pos = self.bit_idx;
        if pos >= self.packet.masked_bits_len {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let w = pos >> 6;
        if w >= self.packet.masked_bits_words.len() {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let d = (self.packet.masked_bits_words[w] >> (pos & 63)) & 1;
        self.bit_idx = pos + 1;
        let k = self.take_bit()?;
        let key = ct_xor_binext_if(k, self.delta, d);
        let id = self.verifier.bit_keys.len();
        self.verifier.bit_keys.push(key);
        Ok(BitWireId(id))
    }

    #[inline]
    fn input_rmfe(&mut self, _lo: u64, _hi: u32) -> Result<RmfeWireId, StreamingVoleError> {
        if self.rmfe_idx >= self.packet.masked_rmfe_wires.len() {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let (d_lo, d_hi) = self.packet.masked_rmfe_wires[self.rmfe_idx];
        self.rmfe_idx += 1;
        let k = self.take_rmfe_wire()?;
        let key = k ^ (Rmfe96_320::encode96(d_lo, d_hi) * self.delta);
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(key);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn pack_bits_into_rmfe(
        &mut self,
        entries: &[(usize, BitWireId)],
    ) -> Result<RmfeWireId, StreamingVoleError> {
        let basis = Rmfe96_320::basis();
        let mut key = BinExt::ZERO;
        let bit_len = self.verifier.bit_keys.len();
        for &(lane, BitWireId(bid)) in entries {
            if lane >= 96 || bid >= bit_len {
                return Err(StreamingVoleError::InvalidCircuitParam);
            }
            key ^= basis[lane] * self.verifier.bit_keys[bid];
        }
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(key);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn xor(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> RmfeWireId {
        let id = self.verifier.rmfe_keys.len();
        self.verifier
            .rmfe_keys
            .push(self.verifier.rmfe_keys[a] ^ self.verifier.rmfe_keys[b]);
        RmfeWireId(id)
    }

    #[inline]
    fn not(&mut self, a: RmfeWireId) -> RmfeWireId {
        self.xor(a, self.const_ones_wire)
    }

    #[inline]
    fn and(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> Result<RmfeWireId, StreamingVoleError> {
        if self.rmfe_idx >= self.packet.masked_rmfe_wires.len()
            || self.ker_idx >= self.packet.masked_ker_rems.len()
        {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let (dz_lo, dz_hi) = self.packet.masked_rmfe_wires[self.rmfe_idx];
        self.rmfe_idx += 1;
        let k_z = self.take_rmfe_wire()? ^ (Rmfe96_320::encode96(dz_lo, dz_hi) * self.delta);

        let d_r = self.packet.masked_ker_rems[self.ker_idx];
        self.ker_idx += 1;
        // `begin_with_context` already verified `decode96_product(d_r) == (0, 0)` for every `d_r`!
        let k_ker = self.take_rmfe_ker()?;

        let k_a = self.verifier.rmfe_keys[a];
        let k_b = self.verifier.rmfe_keys[b];
        self.push_qs(k_a * k_b, mul_by_e1(k_z) ^ k_ker, d_r);
        self.gate_count += 1;

        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(k_z);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn and_assert_zero(&mut self, RmfeWireId(a): RmfeWireId, RmfeWireId(b): RmfeWireId) -> Result<(), StreamingVoleError> {
        if self.ker_idx >= self.packet.masked_ker_rems.len() {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let d_r = self.packet.masked_ker_rems[self.ker_idx];
        self.ker_idx += 1;
        // `begin_with_context` already verified `decode96_product(d_r) == (0, 0)` for every `d_r`!
        let k_ker = self.take_rmfe_ker()?;
        let k_a = self.verifier.rmfe_keys[a];
        let k_b = self.verifier.rmfe_keys[b];
        self.push_qs(k_a * k_b, k_ker, d_r);
        self.gate_count += 1;
        Ok(())
    }

    #[inline]
    fn assert_zero(&mut self, RmfeWireId(a): RmfeWireId) {
        let k_a = self.verifier.rmfe_keys[a];
        self.push_qs(BinExt::ZERO, k_a, BinExt::ZERO);
    }
}

// ------------------------------------------------------------------------------------------------
// Bit-Sliced Integer Arithmetic Gadgets over `Rmfe96CircuitOps` (96 parallel integers at once!)
// ------------------------------------------------------------------------------------------------

/// Pack up to 96 signed/unsigned `i64` lane values into bit-plane `(lo64, hi32)` masks for bit `b`.
#[inline]
pub fn pack_lane_bit_plane(vals: &[i64], bit: usize) -> (u64, u32) {
    assert!(vals.len() <= 96 && bit < 64, "pack_lane_bit_plane: invalid lane count or bit index");
    let mut lo = 0u64;
    let mut hi = 0u32;
    for (lane, &v) in vals.iter().enumerate() {
        let bit_val = ((v as u64) >> bit) & 1;
        if lane < 64 {
            lo |= bit_val << lane;
        } else {
            hi |= (bit_val as u32) << (lane - 64);
        }
    }
    (lo, hi)
}

/// Validate that every `v` in `vals` fits losslessly in signed `bits`-bit two's complement
/// (`-(1 << (bits - 1)) <= v < (1 << (bits - 1))`) so no high bits are silently dropped (`KKT-01`).
#[inline]
pub fn check_signed_range(vals: &[i64], bits: usize) -> Result<(), StreamingVoleError> {
    if vals.len() > 96 || !(1..=63).contains(&bits) {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    let min_v = -(1i64 << (bits - 1));
    let max_v = (1i64 << (bits - 1)) - 1;
    for &v in vals {
        if v < min_v || v > max_v {
            return Err(StreamingVoleError::RangeOverflow);
        }
    }
    Ok(())
}

/// Construct a range-checked signed constant `W`-bit vector of up to 96 parallel integers (`KKT-01`).
pub fn checked_const_int_vec_signed<C: Rmfe96CircuitOps>(
    c: &mut C,
    vals: &[i64],
    bits: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    if out.len() < bits {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    check_signed_range(vals, bits)?;
    for (b, slot) in out.iter_mut().enumerate().take(bits) {
        let (lo, hi) = pack_lane_bit_plane(vals, b);
        *slot = c.const_wire(lo, hi);
    }
    Ok(())
}

/// Construct a constant `W`-bit vector of 96 parallel integers (`0` gates, `0` wire bytes).
pub fn const_int_vec<C: Rmfe96CircuitOps>(
    c: &mut C,
    vals: &[i64],
    bits: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    if vals.len() > 96 || bits > 64 || out.len() < bits {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    for (b, slot) in out.iter_mut().enumerate().take(bits) {
        let (lo, hi) = pack_lane_bit_plane(vals, b);
        *slot = c.const_wire(lo, hi);
    }
    Ok(())
}

/// Commit a private `W`-bit vector of 96 parallel integers.
pub fn input_int_vec<C: Rmfe96CircuitOps>(
    c: &mut C,
    vals: &[i64],
    bits: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    if vals.len() > 96 || bits > 64 || out.len() < bits {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    for (b, slot) in out.iter_mut().enumerate().take(bits) {
        let (lo, hi) = pack_lane_bit_plane(vals, b);
        *slot = c.input_rmfe(lo, hi)?;
    }
    Ok(())
}

/// Ripple-carry addition `a + b + cin` over `W` bits across 96 parallel lanes (`W - 1` or `W` ANDs).
pub fn add_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    a: &[RmfeWireId],
    b: &[RmfeWireId],
    cin: Option<RmfeWireId>,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let w = a.len();
    if b.len() != w || out.len() < w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    if w == 0 {
        return Ok(());
    }
    let mut carry = match cin {
        Some(ci) => {
            let x = c.xor(a[0], b[0]);
            out[0] = c.xor(x, ci);
            if w > 1 {
                let ac = c.xor(a[0], ci);
                let bc = c.xor(b[0], ci);
                let maj = c.and(ac, bc)?;
                Some(c.xor(maj, ci))
            } else {
                None
            }
        }
        None => {
            out[0] = c.xor(a[0], b[0]);
            if w > 1 { Some(c.and(a[0], b[0])?) } else { None }
        }
    };
    for k in 1..w {
        let ci = carry.unwrap();
        let x = c.xor(a[k], b[k]);
        out[k] = c.xor(x, ci);
        if k + 1 < w {
            let ac = c.xor(a[k], ci);
            let bc = c.xor(b[k], ci);
            let maj = c.and(ac, bc)?;
            carry = Some(c.xor(maj, ci));
        }
    }
    Ok(())
}

/// Exact two's-complement subtraction `a - b = a + (~b) + 1` over `W` bits across 96 lanes.
pub fn sub_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    a: &[RmfeWireId],
    b: &[RmfeWireId],
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let w = a.len();
    if b.len() != w || out.len() < w || w > 32 {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    let mut nb = [RmfeWireId(0); 32];
    for k in 0..w {
        nb[k] = c.not(b[k]);
    }
    let ones = c.const_ones();
    add_bits(c, a, &nb[..w], Some(ones), out)
}

/// Sign-extend `src` (`0 < src.len() <= w`) into `dst[..w]` (FREE: zero gates, wire reuse!).
#[inline]
pub fn sign_extend(
    src: &[RmfeWireId],
    w: usize,
    dst: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let s = src.len();
    if s == 0 || s > w || dst.len() < w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    dst[..s].copy_from_slice(src);
    let sign = src[s - 1];
    for slot in dst[s..w].iter_mut() {
        *slot = sign;
    }
    Ok(())
}

/// Zero-extend `src` (`src.len() <= w`) into `dst[..w]` using `zero_wire` (FREE: zero gates!).
#[inline]
pub fn zero_extend(
    src: &[RmfeWireId],
    w: usize,
    zero_wire: RmfeWireId,
    dst: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let s = src.len();
    if s > w || dst.len() < w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    dst[..s].copy_from_slice(src);
    for slot in dst[s..w].iter_mut() {
        *slot = zero_wire;
    }
    Ok(())
}

/// Exact two's-complement signed multiplication `a (W_a bits) * b (W_b bits) -> out (out_w bits)`
/// across 96 parallel lanes:
/// `a * b = sum_{k=0..W_a-2} 2^k (a_k * b_sext) - 2^{W_a-1} (a_{W_a-1} * b_sext)`.
pub fn mul_signed_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    a: &[RmfeWireId],
    b: &[RmfeWireId],
    out_w: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let wa = a.len();
    let wb = b.len();
    if wa < 2 || wb < 1 || out_w == 0 || out_w > 32 || out.len() < out_w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    let zero = c.const_zero();

    let fill_pp = |c: &mut C, ak: RmfeWireId, len: usize, dst: &mut [RmfeWireId]| -> Result<(), StreamingVoleError> {
        let uniq = wb.min(len);
        for m in 0..uniq {
            dst[m] = c.and(ak, b[m])?;
        }
        if len > uniq {
            let sign_pp = dst[uniq - 1];
            for slot in dst[uniq..len].iter_mut() {
                *slot = sign_pp;
            }
        }
        Ok(())
    };

    let mut acc = [zero; 32];
    fill_pp(c, a[0], out_w, &mut acc)?;

    let mut pp = [zero; 32];
    let mut next = [zero; 32];
    for (k, &ak) in a.iter().enumerate().take(wa - 1).skip(1) {
        if k >= out_w {
            break;
        }
        let rem = out_w - k;
        fill_pp(c, ak, rem, &mut pp)?;
        add_bits(c, &acc[k..out_w], &pp[..rem], None, &mut next[..rem])?;
        acc[k..out_w].copy_from_slice(&next[..rem]);
    }

    let ks = wa - 1;
    if ks < out_w {
        let rem = out_w - ks;
        fill_pp(c, a[ks], rem, &mut pp)?;
        sub_bits(c, &acc[ks..out_w], &pp[..rem], &mut next[..rem])?;
        acc[ks..out_w].copy_from_slice(&next[..rem]);
    }
    out[..out_w].copy_from_slice(&acc[..out_w]);
    Ok(())
}

/// Lossless unsigned squaring `u^2` for `W`-bit unsigned `u` (`out_w >= 2 * W`, `out_w <= 32`):
/// exploits `u^2 = sum_i 2^{2i} u_i + sum_{i < j} 2^{i+j+1} (u_i & u_j)`.
///
/// Enforces `out_w >= 2 * u.len()` so high diagonal bits (such as `32^2 = 2^10` for 6-bit input)
/// can NEVER be silently dropped (`KKT-02`).
pub fn square_unsigned_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    u: &[RmfeWireId],
    out_w: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let w = u.len();
    if w == 0 || out_w < 2 * w || out_w > 32 || out.len() < out_w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    let zero = c.const_zero();
    let mut acc = [zero; 32];
    for (i, &ui) in u.iter().enumerate() {
        acc[2 * i] = ui;
    }
    let mut row = [zero; 32];
    let mut next = [zero; 32];
    for i in 0..w {
        let base = 2 * i + 2;
        if base >= out_w {
            break;
        }
        let max_j = w.min(out_w.saturating_sub(i + 1));
        if max_j <= i + 1 {
            continue;
        }
        let rem = out_w - base;
        for r in row[..rem].iter_mut() {
            *r = zero;
        }
        for j in (i + 1)..max_j {
            let pos = (i + j + 1) - base;
            if pos < rem {
                row[pos] = c.and(u[i], u[j])?;
            }
        }
        add_bits(c, &acc[base..out_w], &row[..rem], None, &mut next[..rem])?;
        acc[base..out_w].copy_from_slice(&next[..rem]);
    }
    out[..out_w].copy_from_slice(&acc[..out_w]);
    Ok(())
}

/// Compute `|x|` (unsigned `W`-bit magnitude) from signed `W`-bit two's-complement `x`:
/// `abs(x) = (x ^ sign) + sign` (`W` ANDs!).
pub fn abs_signed_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    x: &[RmfeWireId],
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let w = x.len();
    if w < 2 || w > 32 || out.len() < w {
        return Err(StreamingVoleError::InvalidCircuitParam);
    }
    let sign = x[w - 1];
    let zero = c.const_zero();
    let mut flipped = [zero; 32];
    let zeros = [zero; 32];
    for k in 0..w {
        flipped[k] = c.xor(x[k], sign);
    }
    add_bits(c, &flipped[..w], &zeros[..w], Some(sign), out)
}

/// Tree OR-reduction of non-empty `bits` (`bits.len() - 1` AND gates) returning a 1-bit wire equal
/// to `1` iff any bit in `bits` is `1`.
pub fn or_reduce<C: Rmfe96CircuitOps>(
    c: &mut C,
    bits: &[RmfeWireId],
) -> Result<RmfeWireId, StreamingVoleError> {
    let Some((&first, rest)) = bits.split_first() else {
        return Err(StreamingVoleError::InvalidCircuitParam);
    };
    let mut cur = first;
    for &b in rest {
        cur = c.or(cur, b)?;
    }
    Ok(cur)
}

/// Enforce exact integer complementarity `a == 0 OR b == 0` across all 96 parallel lanes!
pub fn assert_complementarity<C: Rmfe96CircuitOps>(
    c: &mut C,
    a: &[RmfeWireId],
    b: &[RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let any_a = or_reduce(c, a)?;
    let any_b = or_reduce(c, b)?;
    c.and_assert_zero(any_a, any_b)
}

// ================================================================================================
// 5. Real Non-Toy > 2 kHz Multi-Body Rigid Contact KKT Complementarity Witness Engine
// ================================================================================================

/// Fixed-point multi-body rigid contact + restitution + Coulomb friction + separating-axis
/// KKT / LCP certificate witness engine running over [`StreamingVoleSession`].
pub mod kkt_physics {
    use super::*;

    /// Number of rigid bodies in the live multi-body scene (`16` bodies -> `120` pairs, `64` wall bounds).
    pub const N_BODIES: usize = 16;
    /// Total unordered body pairs `N * (N - 1) / 2 = 120`.
    pub const N_PAIRS: usize = N_BODIES * (N_BODIES - 1) / 2;
    /// Maximum active contacts witnessed in one substep (`<= 32`).
    pub const MAX_ACTIVE_CONTACTS: usize = 32;
    /// Arena dimensions `[0, BOX_SIZE]^2` (`2^17 = 131,072` fixed-point sub-units).
    pub const BOX_SIZE: i32 = 131_072;
    /// Quantized unit-normal scale `S_n = 16` (`6`-bit signed normals `[-16, +16]`, `||n||^2 <= 256`).
    pub const NORMAL_SCALE: i32 = 16;
    pub const NORMAL_SCALE_SQ: i32 = NORMAL_SCALE * NORMAL_SCALE;
    /// Base mass constant `M_0 = 4` (`m_i * inv_m_i = 4`, `inv_m_i in {1, 2, 4}` -> `m_i in {4, 2, 1}`).
    pub const MASS_BASE: i32 = 4;
    /// Per-tick downward gravitational acceleration (`-8` sub-units / tick^2).
    pub const GRAVITY_Y: i32 = -8;
    /// Coefficient of restitution `e = 3 / 4`.
    pub const RESTITUTION_NUM: i32 = 3;
    pub const RESTITUTION_DEN: i32 = 4;
    /// Coulomb friction coefficient `mu = 1 / 4` (`lambda_n` quantized in multiples of `4`).
    pub const FRICTION_DEN: i32 = 4;
    /// Maximum contacts aggregated per body per tick in the momentum-conservation sum.
    pub const MAX_CONTACTS_PER_BODY: usize = 6;
    /// Maximum allowed velocity magnitude per axis (`2^14 = 16,384` sub-units/tick) ensuring
    /// overflow-free exact integer arithmetic across all KKT bit-vectors (`KKT-01`).
    pub const MAX_VEL: i32 = 16_384;
    /// Maximum allowed disk radius (`BOX_SIZE / 4 = 32,768`).
    pub const MAX_RADIUS: i32 = BOX_SIZE / 4;

    /// One 2D rigid disk body in exact integer fixed-point coordinates.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct RigidBody {
        pub px: i32,
        pub py: i32,
        pub vx: i32,
        pub vy: i32,
        pub radius: i32,
        /// Inverse mass `in {1, 2, 4}` (`mass = MASS_BASE / inv_mass in {4, 2, 1}`).
        pub inv_mass: i32,
    }

    impl RigidBody {
        /// Checked integer mass (`inv_mass in {1, 2, 4}` -> `mass in {4, 2, 1}`), never dividing by zero.
        #[inline]
        pub const fn checked_mass(&self) -> Option<i32> {
            match self.inv_mass {
                1 => Some(4),
                2 => Some(2),
                4 => Some(1),
                _ => None,
            }
        }

        #[inline]
        pub const fn mass(&self) -> i32 {
            match self.checked_mass() {
                Some(m) => m,
                None => 0,
            }
        }
    }

    /// Complete 16-body rigid scene snapshot (`Copy` -> zero heap allocations!).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct SceneState {
        pub bodies: [RigidBody; N_BODIES],
    }

    impl SceneState {
        /// Deterministic 16-body bouncing/colliding scene with diverse masses (`1, 2, 4`), diverse
        /// radii (`3,600..4,800`), and energetic multi-directional velocities inside `[0, 131072]^2`.
        pub fn default_16_body_scene() -> Self {
            let mut bodies = [RigidBody {
                px: 0,
                py: 0,
                vx: 0,
                vy: 0,
                radius: 4000,
                inv_mass: 2,
            }; N_BODIES];
            let inv_masses = [1, 2, 4, 2, 1, 4, 2, 1, 4, 2, 1, 2, 4, 1, 2, 4];
            let radii = [
                4600, 4000, 3600, 4200, 4800, 3700, 4100, 4500,
                3650, 4300, 4700, 3900, 3800, 4400, 4050, 3750,
            ];
            let mut rng = SplitMix64::new(0x4B4B_545F_3136_424F);
            // Place on a 4x4 grid with jitter so all 16 bodies start strictly separated.
            for idx in 0..N_BODIES {
                let gx = (idx % 4) as i32;
                let gy = (idx / 4) as i32;
                let jx = ((rng.next_u64() % 4001) as i32) - 2000;
                let jy = ((rng.next_u64() % 4001) as i32) - 2000;
                let vx = ((rng.next_u64() % 1101) as i32) - 550;
                let vy = ((rng.next_u64() % 901) as i32) - 350;
                bodies[idx] = RigidBody {
                    px: 18_000 + gx * 31_000 + jx,
                    py: 18_000 + gy * 31_000 + jy,
                    vx,
                    vy,
                    radius: radii[idx],
                    inv_mass: inv_masses[idx],
                };
            }
            Self { bodies }
        }

        /// Canonical `TurboSHAKE128` 32-byte commitment to the 16-body scene state.
        pub fn digest(&self) -> [u8; 32] {
            let mut h = Ts128::new(b"dsig-slab/kkt/scene-state/v1");
            for b in &self.bodies {
                h.absorb(&b.px.to_le_bytes());
                h.absorb(&b.py.to_le_bytes());
                h.absorb(&b.vx.to_le_bytes());
                h.absorb(&b.vy.to_le_bytes());
                h.absorb(&b.radius.to_le_bytes());
                h.absorb(&b.inv_mass.to_le_bytes());
            }
            h.squeeze_32()
        }
    }

    /// Derive canonical `(q_step, v_target)` for a validated contact topology directly from `prev`
    /// using widened `i64` arithmetic so untrusted headers can NEVER forge restitution targets or
    /// quantization bands (`KKT-03`, `KKT-04`).
    pub fn derive_contact_params(
        prev: &SceneState,
        body_a: Option<u8>,
        body_b: u8,
        nx: i8,
        ny: i8,
    ) -> Result<(i32, i32), StreamingVoleError> {
        let b_idx = body_b as usize;
        if b_idx >= N_BODIES {
            return Err(StreamingVoleError::InvalidHeader("contact body_b out of range"));
        }
        let nxi = nx as i64;
        let nyi = ny as i64;
        let n_sq = nxi * nxi + nyi * nyi;
        if n_sq == 0 || n_sq > NORMAL_SCALE_SQ as i64 {
            return Err(StreamingVoleError::InvalidHeader("contact normal zero or exceeds unit scale"));
        }
        let pb = prev.bodies[b_idx];
        if pb.checked_mass().is_none() {
            return Err(StreamingVoleError::InvalidHeader("invalid body_b inv_mass"));
        }
        let vfb_x = pb.vx as i64;
        let vfb_y = pb.vy as i64 + GRAVITY_Y as i64;

        match body_a {
            None => {
                // Canonical axis-aligned wall normal check.
                let curr_gap: i64 = match (nx as i32, ny as i32) {
                    (NORMAL_SCALE, 0) => pb.px as i64 - pb.radius as i64,
                    (n, 0) if n == -NORMAL_SCALE => (BOX_SIZE as i64 - pb.radius as i64) - pb.px as i64,
                    (0, NORMAL_SCALE) => pb.py as i64 - pb.radius as i64,
                    (0, n) if n == -NORMAL_SCALE => (BOX_SIZE as i64 - pb.radius as i64) - pb.py as i64,
                    _ => return Err(StreamingVoleError::InvalidHeader("non-canonical wall contact normal")),
                };
                let wall_q = (FRICTION_DEN as i64) * (pb.inv_mass as i64) * (NORMAL_SCALE_SQ as i64);
                let vn_free = nxi * vfb_x + nyi * vfb_y;
                let v_rebound = if vn_free < -wall_q {
                    (-vn_free * (RESTITUTION_NUM as i64)) / (RESTITUTION_DEN as i64)
                } else {
                    0
                };
                let v_sep = (-(NORMAL_SCALE as i64) * curr_gap).max(0);
                let v_target = v_rebound.max(v_sep);
                if !(0..=(1i64 << 19)).contains(&v_target) {
                    return Err(StreamingVoleError::RangeOverflow);
                }
                Ok((wall_q as i32, v_target as i32))
            }
            Some(a_u8) => {
                let a_idx = a_u8 as usize;
                if a_idx >= N_BODIES || a_idx == b_idx {
                    return Err(StreamingVoleError::InvalidHeader("invalid or self body_a index"));
                }
                let pa = prev.bodies[a_idx];
                if pa.checked_mass().is_none() {
                    return Err(StreamingVoleError::InvalidHeader("invalid body_a inv_mass"));
                }
                let inv_sum = pa.inv_mass as i64 + pb.inv_mass as i64;
                let q_step = (FRICTION_DEN as i64) * inv_sum * n_sq;
                let vfa_x = pa.vx as i64;
                let vfa_y = pa.vy as i64 + GRAVITY_Y as i64;
                let vn_free = nxi * (vfb_x - vfa_x) + nyi * (vfb_y - vfa_y);
                let v_rebound = if vn_free < -q_step {
                    (-vn_free * (RESTITUTION_NUM as i64)) / (RESTITUTION_DEN as i64)
                } else {
                    0
                };
                let dx_curr = pb.px as i64 - pa.px as i64;
                let dy_curr = pb.py as i64 - pa.py as i64;
                let r_sum = pa.radius as i64 + pb.radius as i64;
                let r_shell = (r_sum * 17) / 16 + 192;
                let curr_proj = nxi * dx_curr + nyi * dy_curr;
                let req_proj = (NORMAL_SCALE as i64) * r_shell;
                let v_sep = (req_proj - curr_proj).max(0);
                let v_target = v_rebound.max(v_sep);
                if !(0..=(1i64 << 19)).contains(&v_target) {
                    return Err(StreamingVoleError::RangeOverflow);
                }
                Ok((q_step as i32, v_target as i32))
            }
        }
    }

    /// Total, panic-free validation of `(prev, pub_hdr)` before any indexing, arithmetic, or
    /// circuit evaluation (`KKT-01`, `KKT-03`, `KKT-04`).
    pub fn validate_public_header(
        prev: &SceneState,
        pub_hdr: &KktPublicHeader,
    ) -> Result<(), StreamingVoleError> {
        let next = &pub_hdr.next;
        for i in 0..N_BODIES {
            let pb = prev.bodies[i];
            let nb = next.bodies[i];
            if pb.checked_mass().is_none() || nb.checked_mass().is_none() {
                return Err(StreamingVoleError::InvalidHeader("body inv_mass must be in {1, 2, 4}"));
            }
            if nb.inv_mass != pb.inv_mass {
                return Err(StreamingVoleError::InvalidHeader("body inv_mass mutated across substep"));
            }
            if pb.radius < 1 || pb.radius > MAX_RADIUS || nb.radius != pb.radius {
                return Err(StreamingVoleError::InvalidHeader("body radius out of range or mutated"));
            }
            if pb.px < 0 || pb.px > BOX_SIZE || pb.py < 0 || pb.py > BOX_SIZE {
                return Err(StreamingVoleError::InvalidHeader("prev position outside [0, BOX_SIZE]"));
            }
            if nb.px < 0 || nb.px > BOX_SIZE || nb.py < 0 || nb.py > BOX_SIZE {
                return Err(StreamingVoleError::InvalidHeader("next position outside [0, BOX_SIZE]"));
            }
            if pb.vx.unsigned_abs() > MAX_VEL as u32
                || pb.vy.unsigned_abs() > MAX_VEL as u32
                || nb.vx.unsigned_abs() > MAX_VEL as u32
                || nb.vy.unsigned_abs() > MAX_VEL as u32
            {
                return Err(StreamingVoleError::InvalidHeader("body velocity exceeds MAX_VEL"));
            }
        }
        let contacts = &pub_hdr.contacts;
        if contacts.len() > MAX_ACTIVE_CONTACTS {
            return Err(StreamingVoleError::InvalidHeader("too many active contacts"));
        }
        let mut per_body_deg = [0usize; N_BODIES];
        let mut seen_pairs = [false; N_PAIRS];
        let mut seen_walls = [[false; 4]; N_BODIES];

        for ct in contacts {
            let (exp_q, exp_v) = derive_contact_params(prev, ct.body_a, ct.body_b, ct.nx, ct.ny)?;
            if ct.q_step != exp_q {
                return Err(StreamingVoleError::InvalidHeader("contact q_step mismatch"));
            }
            if ct.v_target != exp_v {
                return Err(StreamingVoleError::InvalidHeader("contact v_target mismatch"));
            }
            let b = ct.body_b as usize;
            per_body_deg[b] += 1;
            if per_body_deg[b] > MAX_CONTACTS_PER_BODY {
                return Err(StreamingVoleError::InvalidHeader("body contact degree exceeds limit"));
            }
            match ct.body_a {
                None => {
                    let wall_id = match (ct.nx as i32, ct.ny as i32) {
                        (NORMAL_SCALE, 0) => 0,
                        (n, 0) if n == -NORMAL_SCALE => 1,
                        (0, NORMAL_SCALE) => 2,
                        (0, n) if n == -NORMAL_SCALE => 3,
                        _ => return Err(StreamingVoleError::InvalidHeader("non-canonical wall normal")),
                    };
                    if seen_walls[b][wall_id] {
                        return Err(StreamingVoleError::InvalidHeader("duplicate wall contact"));
                    }
                    seen_walls[b][wall_id] = true;
                }
                Some(a_u8) => {
                    let a = a_u8 as usize;
                    per_body_deg[a] += 1;
                    if per_body_deg[a] > MAX_CONTACTS_PER_BODY {
                        return Err(StreamingVoleError::InvalidHeader("body contact degree exceeds limit"));
                    }
                    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                    let pidx = pair_index(lo, hi);
                    if seen_pairs[pidx] {
                        return Err(StreamingVoleError::InvalidHeader("duplicate body-body contact"));
                    }
                    seen_pairs[pidx] = true;
                }
            }
        }
        Ok(())
    }

    /// Public contact topology entry (identifying the two bodies, or wall + body `b`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct ContactTopology {
        /// `Some(i)` for body-body contact `(i, body_b)`; `None` for wall-body contact `(wall, body_b)`.
        pub body_a: Option<u8>,
        pub body_b: u8,
        /// Contact normal `(nx, ny)` pointing from A (or wall) into B, `nx^2 + ny^2 <= NORMAL_SCALE^2`.
        pub nx: i8,
        pub ny: i8,
        /// Restitution + Baumgarte target velocity bound `v_target >= 0`.
        pub v_target: i32,
        /// Exact 1-quantum impulse velocity step `4 * (inv_m_a + inv_m_b) * (nx^2 + ny^2)`.
        pub q_step: i32,
    }

    /// Private KKT impulse & friction witness for one active contact.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct ContactWitness {
        /// Non-negative normal impulse `lambda_n >= 0`, multiple of `FRICTION_DEN = 4`.
        pub lambda_n: i32,
        /// Signed tangential friction impulse `|4 * lambda_t| <= lambda_n`.
        pub lambda_t: i32,
        /// Exact post-impact normal bias `b_c` satisfying `0 <= (-b_c) - v_target <= q_step`
        /// and exact complementarity `lambda_n * (n . (v'_b - v'_a) + b_c) == 0`.
        pub bias: i32,
        /// Quantized tangential sticking deadzone `|delta_t| <= q_step`.
        pub delta_t: i32,
        /// Non-negative positive tangential slip `sigma_pos >= 0`.
        pub sigma_pos: i32,
        /// Non-negative negative tangential slip `sigma_neg >= 0`.
        pub sigma_neg: i32,
    }

    /// Complete 1-pass KKT certificate computed by the native fixed-point contact solver.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct KktSubstepCertificate {
        pub prev: SceneState,
        pub next: SceneState,
        pub contacts: Vec<ContactTopology>,
        pub contact_witnesses: Vec<ContactWitness>,
        /// Separating-axis unit normals `(nx, ny)` for all 120 unordered pairs `0 <= i < j < 16`,
        /// each satisfying `nx^2 + ny^2 <= NORMAL_SCALE^2` and `n . (p'_j - p'_i) >= NORMAL_SCALE * (r_i + r_j)`.
        pub sep_normals: [(i8, i8); N_PAIRS],
    }

    #[inline]
    pub fn pair_index(i: usize, j: usize) -> usize {
        debug_assert!(i < j && j < N_BODIES);
        i * N_BODIES - i * (i + 1) / 2 + (j - i - 1)
    }

    /// Quantize a nonzero direction `(dx, dy)` to the best integer normal `(nx, ny)` with
    /// `nx^2 + ny^2 <= NORMAL_SCALE^2` maximizing `nx * dx + ny * dy`.
    #[inline]
    pub fn best_unit_normal(dx: i64, dy: i64) -> (i8, i8) {
        if dx == 0 && dy == 0 {
            return (NORMAL_SCALE as i8, 0);
        }
        let dist = ((dx as f64).hypot(dy as f64)).max(1.0);
        let fx = (dx as f64) * (NORMAL_SCALE as f64) / dist;
        let fy = (dy as f64) * (NORMAL_SCALE as f64) / dist;
        let bx = fx.round() as i32;
        let by = fy.round() as i32;
        let mut best = (NORMAL_SCALE, 0);
        let mut best_dot = i64::MIN;
        for ox in -2..=2 {
            for oy in -2..=2 {
                let nx = bx + ox;
                let ny = by + oy;
                if nx * nx + ny * ny <= NORMAL_SCALE_SQ && (nx != 0 || ny != 0) {
                    let d = (nx as i64) * dx + (ny as i64) * dy;
                    if d > best_dot {
                        best_dot = d;
                        best = (nx, ny);
                    }
                }
            }
        }
        (best.0 as i8, best.1 as i8)
    }

    /// Native fixed-point PGS/LCP contact + restitution + Coulomb friction solver (runs outside ZK
    /// in microseconds and produces an exact integer [`KktSubstepCertificate`]).
    pub fn solve_kkt_substep(prev: &SceneState) -> KktSubstepCertificate {
        let mut v_free_x = [0i32; N_BODIES];
        let mut v_free_y = [0i32; N_BODIES];
        for i in 0..N_BODIES {
            v_free_x[i] = prev.bodies[i].vx;
            v_free_y[i] = prev.bodies[i].vy + GRAVITY_Y;
        }

        let mut contacts: Vec<ContactTopology> = Vec::with_capacity(MAX_ACTIVE_CONTACTS);
        let mut lam_n: Vec<i32> = Vec::with_capacity(MAX_ACTIVE_CONTACTS);
        let mut lam_t: Vec<i32> = Vec::with_capacity(MAX_ACTIVE_CONTACTS);
        let mut per_body_cnt = [0usize; N_BODIES];
        let mut vx = v_free_x;
        let mut vy = v_free_y;

        let apply_delta = |c: &ContactTopology, dln: i32, dlt: i32, vx: &mut [i32; N_BODIES], vy: &mut [i32; N_BODIES]| {
            let nx = c.nx as i32;
            let ny = c.ny as i32;
            let tx = -ny;
            let ty = nx;
            let fx = nx * dln + tx * dlt;
            let fy = ny * dln + ty * dlt;
            let b = c.body_b as usize;
            vx[b] += prev.bodies[b].inv_mass * fx;
            vy[b] += prev.bodies[b].inv_mass * fy;
            if let Some(a_u8) = c.body_a {
                let a = a_u8 as usize;
                vx[a] -= prev.bodies[a].inv_mass * fx;
                vy[a] -= prev.bodies[a].inv_mass * fy;
            }
        };

        // Active-set outer loop: detects wall & body-body contacts (including secondary contacts
        // triggered by multi-body pinching or corner friction) and solves exact integer PGS/LCP.
        for _outer in 0..4 {
            let mut added = false;

            // 1. Wall contacts (4 walls: left x=0, right x=BOX_SIZE, floor y=0, ceiling y=BOX_SIZE).
            for i in 0..N_BODIES {
                let r = prev.bodies[i].radius;
                let inv_m = prev.bodies[i].inv_mass;
                let wall_q = FRICTION_DEN * inv_m * NORMAL_SCALE_SQ;
                let px_next = prev.bodies[i].px + vx[i];
                let py_next = prev.bodies[i].py + vy[i];
                let wall_specs: [(i8, i8, i32, i32); 4] = [
                    (NORMAL_SCALE as i8, 0, px_next - r, prev.bodies[i].px - r),
                    (-(NORMAL_SCALE as i8), 0, (BOX_SIZE - r) - px_next, (BOX_SIZE - r) - prev.bodies[i].px),
                    (0, NORMAL_SCALE as i8, py_next - r, prev.bodies[i].py - r),
                    (0, -(NORMAL_SCALE as i8), (BOX_SIZE - r) - py_next, (BOX_SIZE - r) - prev.bodies[i].py),
                ];
                for (nx, ny, pred_gap, curr_gap) in wall_specs {
                    let already = contacts
                        .iter()
                        .any(|c| c.body_a.is_none() && c.body_b == i as u8 && c.nx == nx && c.ny == ny);
                    if !already
                        && pred_gap < 0
                        && contacts.len() < MAX_ACTIVE_CONTACTS
                        && per_body_cnt[i] < MAX_CONTACTS_PER_BODY
                    {
                        let vn_free = (nx as i32) * v_free_x[i] + (ny as i32) * v_free_y[i];
                        let v_rebound = if vn_free < -wall_q {
                            (-vn_free * RESTITUTION_NUM) / RESTITUTION_DEN
                        } else {
                            0
                        };
                        let v_sep = (-NORMAL_SCALE * curr_gap).max(0);
                        let v_target = v_rebound.max(v_sep);
                        contacts.push(ContactTopology {
                            body_a: None,
                            body_b: i as u8,
                            nx,
                            ny,
                            v_target,
                            q_step: wall_q,
                        });
                        lam_n.push(0);
                        lam_t.push(0);
                        per_body_cnt[i] += 1;
                        added = true;
                    }
                }
            }

            // 2. Body-body contacts (trigger shell `17/16 * (r_i + r_j) + 64` guarantees strict
            //    Cauchy-Schwarz integer separating-axis existence for every pair at `S_n = 16`!).
            for i in 0..N_BODIES {
                for j in (i + 1)..N_BODIES {
                    if contacts.len() >= MAX_ACTIVE_CONTACTS
                        || per_body_cnt[i] >= MAX_CONTACTS_PER_BODY
                        || per_body_cnt[j] >= MAX_CONTACTS_PER_BODY
                    {
                        continue;
                    }
                    let already = contacts
                        .iter()
                        .any(|c| c.body_a == Some(i as u8) && c.body_b == j as u8);
                    if already {
                        continue;
                    }
                    let r_sum = (prev.bodies[i].radius + prev.bodies[j].radius) as i64;
                    let r_shell = (r_sum * 17) / 16 + 192;
                    let dx_pred = ((prev.bodies[j].px + vx[j]) - (prev.bodies[i].px + vx[i])) as i64;
                    let dy_pred = ((prev.bodies[j].py + vy[j]) - (prev.bodies[i].py + vy[i])) as i64;
                    if dx_pred * dx_pred + dy_pred * dy_pred < r_shell * r_shell {
                        let dx_curr = (prev.bodies[j].px - prev.bodies[i].px) as i64;
                        let dy_curr = (prev.bodies[j].py - prev.bodies[i].py) as i64;
                        let (nx, ny) = best_unit_normal(dx_curr, dy_curr);
                        let n_sq = (nx as i32) * (nx as i32) + (ny as i32) * (ny as i32);
                        let inv_sum = prev.bodies[i].inv_mass + prev.bodies[j].inv_mass;
                        let q_step = FRICTION_DEN * inv_sum * n_sq;

                        let vn_free = (nx as i32) * (v_free_x[j] - v_free_x[i])
                            + (ny as i32) * (v_free_y[j] - v_free_y[i]);
                        let v_rebound = if vn_free < -q_step {
                            (-vn_free * RESTITUTION_NUM) / RESTITUTION_DEN
                        } else {
                            0
                        };
                        let curr_proj = (nx as i64) * dx_curr + (ny as i64) * dy_curr;
                        let req_proj = (NORMAL_SCALE as i64) * r_shell;
                        let v_sep = (req_proj - curr_proj).max(0) as i32;
                        let v_target = v_rebound.max(v_sep);
                        contacts.push(ContactTopology {
                            body_a: Some(i as u8),
                            body_b: j as u8,
                            nx,
                            ny,
                            v_target,
                            q_step,
                        });
                        lam_n.push(0);
                        lam_t.push(0);
                        per_body_cnt[i] += 1;
                        per_body_cnt[j] += 1;
                        added = true;
                    }
                }
            }

            if !added {
                break;
            }

            // 3. Projected Gauss-Seidel (PGS) integer LCP impulse solver (`lambda_n` multiple of 4,
            //    Coulomb friction `|4 * lambda_t| <= lambda_n`).
            for _iter in 0..48 {
                let mut changed = false;
                for (ci, c) in contacts.iter().enumerate() {
                    let nx = c.nx as i32;
                    let ny = c.ny as i32;
                    let tx = -ny;
                    let ty = nx;
                    let b = c.body_b as usize;
                    let (rvx, rvy) = match c.body_a {
                        Some(a_u8) => (vx[b] - vx[a_u8 as usize], vy[b] - vy[a_u8 as usize]),
                        None => (vx[b], vy[b]),
                    };
                    let vn = nx * rvx + ny * rvy;
                    let denom = c.q_step;
                    let deficit = c.v_target - vn;
                    let delta_steps = if deficit > 0 {
                        (deficit + denom - 1) / denom
                    } else if deficit <= -denom && lam_n[ci] > 0 {
                        -(((-deficit) / denom).min(lam_n[ci] / FRICTION_DEN))
                    } else {
                        0
                    };
                    let new_ln = (lam_n[ci] + delta_steps * FRICTION_DEN).max(0);
                    let dln = new_ln - lam_n[ci];
                    if dln != 0 {
                        apply_delta(c, dln, 0, &mut vx, &mut vy);
                        lam_n[ci] = new_ln;
                        changed = true;
                    }

                    let (rvx2, rvy2) = match c.body_a {
                        Some(a_u8) => (vx[b] - vx[a_u8 as usize], vy[b] - vy[a_u8 as usize]),
                        None => (vx[b], vy[b]),
                    };
                    let vt = tx * rvx2 + ty * rvy2;
                    let t_denom = denom / FRICTION_DEN;
                    let max_lt = lam_n[ci] / FRICTION_DEN;
                    let desired_dlt = if vt > 0 {
                        -(vt / t_denom)
                    } else if vt < 0 {
                        (-vt) / t_denom
                    } else {
                        0
                    };
                    let new_lt = (lam_t[ci] + desired_dlt).clamp(-max_lt, max_lt);
                    let dlt = new_lt - lam_t[ci];
                    if dlt != 0 {
                        apply_delta(c, 0, dlt, &mut vx, &mut vy);
                        lam_t[ci] = new_lt;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let nc = contacts.len();

        // 4. Construct exact integer KKT witnesses `(bias, delta_t, sigma_pos, sigma_neg)`.
        let mut contact_witnesses = Vec::with_capacity(nc);
        for (ci, c) in contacts.iter().enumerate() {
            let nx = c.nx as i32;
            let ny = c.ny as i32;
            let tx = -ny;
            let ty = nx;
            let b = c.body_b as usize;
            let (rvx, rvy) = match c.body_a {
                Some(a_u8) => (vx[b] - vx[a_u8 as usize], vy[b] - vy[a_u8 as usize]),
                None => (vx[b], vy[b]),
            };
            let vn = nx * rvx + ny * rvy;
            let vt = tx * rvx + ty * rvy;
            let ln = lam_n[ci];
            let lt = lam_t[ci];
            let max_lt = ln / FRICTION_DEN;

            let bias = if ln > 0 { -vn } else { -c.v_target };
            // Tangential slip decomposition with exact complementarity:
            // - if `|lt| < max_lt` (sticking): `|vt| <= q_step`, set `delta_t = -vt`, `sigma = (0, 0)`.
            // - if `lt == -max_lt` and `vt > 0` (sliding +): `delta_t = 0`, `sigma_pos = vt, sigma_neg = 0`.
            // - if `lt == +max_lt` and `vt < 0` (sliding -): `delta_t = 0`, `sigma_pos = 0, sigma_neg = -vt`.
            let (delta_t, sigma_pos, sigma_neg) = if ln == 0 {
                (0, 0, 0)
            } else if lt == -max_lt && vt > 0 {
                (0, vt, 0)
            } else if lt == max_lt && vt < 0 {
                (0, 0, -vt)
            } else {
                (-vt, 0, 0)
            };

            contact_witnesses.push(ContactWitness {
                lambda_n: ln,
                lambda_t: lt,
                bias,
                delta_t,
                sigma_pos,
                sigma_neg,
            });
        }

        // 5. Semi-implicit Euler position update `p' = p + v'` and compute all 120 separating normals.
        let mut next = prev.clone();
        for i in 0..N_BODIES {
            next.bodies[i].vx = vx[i];
            next.bodies[i].vy = vy[i];
            next.bodies[i].px = prev.bodies[i].px + vx[i];
            next.bodies[i].py = prev.bodies[i].py + vy[i];
        }

        let mut sep_normals = [(NORMAL_SCALE as i8, 0i8); N_PAIRS];
        let mut p_idx = 0usize;
        for i in 0..N_BODIES {
            for j in (i + 1)..N_BODIES {
                let dx = (next.bodies[j].px - next.bodies[i].px) as i64;
                let dy = (next.bodies[j].py - next.bodies[i].py) as i64;
                sep_normals[p_idx] = best_unit_normal(dx, dy);
                p_idx += 1;
            }
        }

        KktSubstepCertificate {
            prev: prev.clone(),
            next,
            contacts,
            contact_witnesses,
            sep_normals,
        }
    }

    /// Plain-Rust direct KKT certificate checker (used for fast sanity checks & negative tests).
    /// Performs total checked header validation and widened `i64` arithmetic (zero panics, `KKT-04`).
    pub fn check_kkt_certificate_plain(cert: &KktSubstepCertificate) -> Result<(), &'static str> {
        if cert.contacts.len() != cert.contact_witnesses.len() || cert.contacts.len() > MAX_ACTIVE_CONTACTS {
            return Err("contact count mismatch");
        }
        let hdr = KktPublicHeader { next: cert.next, contacts: cert.contacts.clone() };
        validate_public_header(&cert.prev, &hdr).map_err(|e| match e {
            StreamingVoleError::InvalidHeader(msg) => msg,
            StreamingVoleError::RangeOverflow => "header parameter range overflow",
            _ => "invalid public KKT header",
        })?;
        // 1. Euler integration + wall non-penetration (widened `i64`, zero overflow!)
        let mut net_fx = [0i64; N_BODIES];
        let mut net_fy = [0i64; N_BODIES];
        for i in 0..N_BODIES {
            let prev = cert.prev.bodies[i];
            let next = cert.next.bodies[i];
            if next.px as i64 != prev.px as i64 + next.vx as i64
                || next.py as i64 != prev.py as i64 + next.vy as i64
            {
                return Err("euler teleport mismatch");
            }
            if next.px < next.radius
                || next.px > BOX_SIZE - next.radius
                || next.py < next.radius
                || next.py > BOX_SIZE - next.radius
            {
                return Err("wall penetration");
            }
        }
        // 2. Contact KKT complementarity, non-negativity, friction cone, and force accumulation
        for (c, w) in cert.contacts.iter().zip(&cert.contact_witnesses) {
            let nx = c.nx as i64;
            let ny = c.ny as i64;
            if nx * nx + ny * ny > NORMAL_SCALE_SQ as i64 || (nx == 0 && ny == 0) {
                return Err("contact normal zero or exceeds unit scale");
            }
            if w.lambda_n < 0 || w.lambda_n >= 8192 || (w.lambda_n % FRICTION_DEN) != 0 {
                return Err("negative, oversized, or unquantized normal impulse");
            }
            let b = c.body_b as usize;
            let (rvx, rvy) = match c.body_a {
                Some(a_u8) => {
                    let a = a_u8 as usize;
                    (
                        cert.next.bodies[b].vx as i64 - cert.next.bodies[a].vx as i64,
                        cert.next.bodies[b].vy as i64 - cert.next.bodies[a].vy as i64,
                    )
                }
                None => (cert.next.bodies[b].vx as i64, cert.next.bodies[b].vy as i64),
            };
            let vn = nx * rvx + ny * rvy;
            let s = vn + w.bias as i64;
            if s < 0 {
                return Err("normal non-penetration velocity violated");
            }
            if (w.lambda_n as i64) * s != 0 {
                return Err("normal complementarity violated");
            }
            let bias_slack = -(w.bias as i64) - (c.v_target as i64);
            if bias_slack < 0 || bias_slack > c.q_step as i64 {
                return Err("restitution bias out of physical quantization band");
            }
            let cone_pos = (w.lambda_n as i64) + (FRICTION_DEN as i64) * (w.lambda_t as i64);
            let cone_neg = (w.lambda_n as i64) - (FRICTION_DEN as i64) * (w.lambda_t as i64);
            if cone_pos < 0 || cone_neg < 0 {
                return Err("friction cone violated");
            }
            let vt = (-ny) * rvx + nx * rvy;
            if w.lambda_n > 0 {
                if (w.delta_t as i64).abs() > c.q_step as i64 {
                    return Err("friction deadzone out of range");
                }
                if w.sigma_pos < 0 || w.sigma_neg < 0 {
                    return Err("negative friction slip");
                }
                if vt + (w.delta_t as i64) != (w.sigma_pos as i64) - (w.sigma_neg as i64) {
                    return Err("friction slip decomposition mismatch");
                }
                if cone_pos * (w.sigma_pos as i64) != 0 || cone_neg * (w.sigma_neg as i64) != 0 {
                    return Err("friction complementarity violated");
                }
            }
            let fx = nx * (w.lambda_n as i64) + (-ny) * (w.lambda_t as i64);
            let fy = ny * (w.lambda_n as i64) + nx * (w.lambda_t as i64);
            net_fx[b] += fx;
            net_fy[b] += fy;
            if let Some(a_u8) = c.body_a {
                let a = a_u8 as usize;
                net_fx[a] -= fx;
                net_fy[a] -= fy;
            }
        }
        // 3. Discrete momentum conservation `m_i (v'_i - v_i) == M_0 * net_f_i + m_i * g`
        for i in 0..N_BODIES {
            let prev = cert.prev.bodies[i];
            let next = cert.next.bodies[i];
            let m = prev.checked_mass().ok_or("invalid inv_mass")? as i64;
            let lhs_x = m * (next.vx as i64 - prev.vx as i64);
            let lhs_y = m * (next.vy as i64 - prev.vy as i64 - GRAVITY_Y as i64);
            if lhs_x != (MASS_BASE as i64) * net_fx[i] || lhs_y != (MASS_BASE as i64) * net_fy[i] {
                return Err("momentum conservation violated");
            }
        }
        // 4. Separating-axis planes for all 120 body pairs
        let mut p_idx = 0usize;
        for i in 0..N_BODIES {
            for j in (i + 1)..N_BODIES {
                let (nx, ny) = cert.sep_normals[p_idx];
                let nxi = nx as i64;
                let nyi = ny as i64;
                let nsq = nxi * nxi + nyi * nyi;
                if nsq == 0 || nsq > NORMAL_SCALE_SQ as i64 {
                    return Err("separating normal zero or exceeds unit scale");
                }
                let dx = cert.next.bodies[j].px as i64 - cert.next.bodies[i].px as i64;
                let dy = cert.next.bodies[j].py as i64 - cert.next.bodies[i].py as i64;
                let r_sum = cert.next.bodies[i].radius as i64 + cert.next.bodies[j].radius as i64;
                if nxi * dx + nyi * dy < (NORMAL_SCALE as i64) * r_sum {
                    return Err("body-body penetration (no separating plane)");
                }
                p_idx += 1;
            }
        }
        Ok(())
    }

    /// Public substep header transmitted alongside [`RmfeTickPacket`] so both Prover and Verifier
    /// execute the exact same canonical KKT circuit over `(prev, next, contacts)` while keeping all
    /// contact impulses `lambda_n, lambda_t`, friction slips `sigma^+, sigma^-`, biases, and
    /// separating-axis normals `sep_normals` **private inside VOLE**.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct KktPublicHeader {
        pub next: SceneState,
        pub contacts: Vec<ContactTopology>,
    }

    impl KktPublicHeader {
        /// Pre-allocate reusable contact capacity for zero-allocation steady-state proving (`PERF-01`).
        pub fn with_capacity(next: SceneState) -> Self {
            Self { next, contacts: Vec::with_capacity(MAX_ACTIVE_CONTACTS) }
        }

        /// Canonical 32-byte digest of `(prev, next, contacts)` absorbed into the RMFE tick transcript.
        pub fn statement_digest(&self, prev: &SceneState) -> [u8; 32] {
            let mut h = Ts128::new(b"dsig-slab/kkt/pub-header/v2");
            h.absorb(&prev.digest());
            h.absorb(&self.next.digest());
            h.absorb_u64(self.contacts.len() as u64);
            for ct in &self.contacts {
                match ct.body_a {
                    Some(a) => {
                        h.absorb(&[1, a]);
                    }
                    None => {
                        h.absorb(&[0, 0]);
                    }
                }
                h.absorb(&[ct.body_b, ct.nx as u8, ct.ny as u8]);
                h.absorb(&ct.v_target.to_le_bytes());
                h.absorb(&ct.q_step.to_le_bytes());
            }
            h.squeeze_32()
        }
    }

    /// Unified bit-sliced `Rmfe96_320` KKT circuit executed identically on both
    /// [`Rmfe96ProverFrame`] and [`Rmfe96VerifierFrame`] with **zero heap allocations** (`PERF-01`)
    /// and **overflow-free checked widths** (`KKT-01..04`).
    pub fn run_kkt_rmfe_circuit<C: Rmfe96CircuitOps>(
        c: &mut C,
        prev: &SceneState,
        pub_hdr: &KktPublicHeader,
        priv_witness: Option<(&[ContactWitness], &[(i8, i8); N_PAIRS])>,
    ) -> Result<(), StreamingVoleError> {
        validate_public_header(prev, pub_hdr)?;
        let next = &pub_hdr.next;
        let contacts = &pub_hdr.contacts;
        if let Some((wits, _)) = priv_witness {
            if wits.len() != contacts.len() {
                return Err(StreamingVoleError::BadPacketFormat);
            }
        }
        // Commit full public KKT header into the tick challenge transcript before `gamma`!
        let hdr_digest = pub_hdr.statement_digest(prev);
        c.absorb_public_bytes(&hdr_digest);

        let zero = c.const_zero();

        // ----------------------------------------------------------------------------------------
        // Batch 1: Semi-implicit Euler `p' = p + v'` (32 lanes) + 64 wall non-penetration bounds
        //          packed into ONE 96-lane RMFE-96 batch (`20`-bit signed arithmetic, zero wrap!)
        // ----------------------------------------------------------------------------------------
        const W_POS: usize = 20;
        let mut lhs1 = [0i64; 96];
        let mut rhs1 = [0i64; 96];
        let mut exp1 = [0i64; 96];
        for i in 0..N_BODIES {
            let pb = prev.bodies[i];
            let nb = next.bodies[i];
            lhs1[2 * i] = pb.px as i64;
            rhs1[2 * i] = nb.vx as i64;
            exp1[2 * i] = nb.px as i64;
            lhs1[2 * i + 1] = pb.py as i64;
            rhs1[2 * i + 1] = nb.vy as i64;
            exp1[2 * i + 1] = nb.py as i64;
            let base = 32 + 4 * i;
            lhs1[base] = nb.px as i64;
            rhs1[base] = -(nb.radius as i64);
            lhs1[base + 1] = (BOX_SIZE - nb.radius) as i64;
            rhs1[base + 1] = -(nb.px as i64);
            lhs1[base + 2] = nb.py as i64;
            rhs1[base + 2] = -(nb.radius as i64);
            lhs1[base + 3] = (BOX_SIZE - nb.radius) as i64;
            rhs1[base + 3] = -(nb.py as i64);
        }
        let mut w_lhs1 = [zero; W_POS];
        let mut w_rhs1 = [zero; W_POS];
        let mut w_sum1 = [zero; W_POS];
        let mut w_exp1 = [zero; W_POS];
        checked_const_int_vec_signed(c, &lhs1, W_POS, &mut w_lhs1)?;
        checked_const_int_vec_signed(c, &rhs1, W_POS, &mut w_rhs1)?;
        add_bits(c, &w_lhs1, &w_rhs1, None, &mut w_sum1)?;
        checked_const_int_vec_signed(c, &exp1, W_POS, &mut w_exp1)?;
        let euler_mask = c.const_wire(0x0000_0000_FFFF_FFFF, 0);
        for k in 0..W_POS {
            let diff = c.xor(w_sum1[k], w_exp1[k]);
            c.and_assert_zero(diff, euler_mask)?;
        }
        let wall_mask = c.const_wire(0xFFFF_FFFF_0000_0000, u32::MAX);
        c.and_assert_zero(w_sum1[W_POS - 1], wall_mask)?;

        // ----------------------------------------------------------------------------------------
        // Batch 2 & 3: Active Contacts KKT Complementarity, Friction Cone, Force Products, and
        //              Discrete Momentum Conservation (`m_i (v'_i - v_i) = M_0 * J^T lam + m_i g`)
        //              Zero per-tick heap allocations (fixed stack arrays, `PERF-01`)!
        // ----------------------------------------------------------------------------------------
        let nc = contacts.len();
        const W_FORCE: usize = 21; // signed sum of up to 6 max-impulse contacts fits strictly in 21-bit signed!
        let mut contact_fx_bits = [[BitWireId(0); W_FORCE]; MAX_ACTIVE_CONTACTS];
        let mut contact_fy_bits = [[BitWireId(0); W_FORCE]; MAX_ACTIVE_CONTACTS];

        if nc > 0 {
            const W_LAM: usize = 14; // unsigned `lam_n in [0, 8191]` (multiple of 4, MSB == 0!)
            const W_LT: usize = 13; // signed `lam_t in [-4096, 4095]`
            const W_VEL: usize = 22; // signed 22-bit (`[-2^21, 2^21 - 1]`): ZERO overflow for any valid velocity/bias/slip!
            const W_NORM: usize = 6; // signed normal component `[-16, +16]`

            let mut ln_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut lt_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut bias_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut dt_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut sp_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut sn_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut nx_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut ny_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut tx_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut ty_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut vn_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut vt_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut vtarg_vals = [0i64; MAX_ACTIVE_CONTACTS];
            let mut qstep_vals = [0i64; MAX_ACTIVE_CONTACTS];

            let mut fx_plain = [0i64; MAX_ACTIVE_CONTACTS];
            let mut fy_plain = [0i64; MAX_ACTIVE_CONTACTS];

            for (ci, ct) in contacts.iter().enumerate() {
                let nx = ct.nx as i64;
                let ny = ct.ny as i64;
                let b = ct.body_b as usize;
                let (rvx, rvy) = match ct.body_a {
                    Some(a_u8) => {
                        let a = a_u8 as usize;
                        (
                            next.bodies[b].vx as i64 - next.bodies[a].vx as i64,
                            next.bodies[b].vy as i64 - next.bodies[a].vy as i64,
                        )
                    }
                    None => (next.bodies[b].vx as i64, next.bodies[b].vy as i64),
                };
                nx_vals[ci] = nx;
                ny_vals[ci] = ny;
                tx_vals[ci] = -ny;
                ty_vals[ci] = nx;
                vn_vals[ci] = nx * rvx + ny * rvy;
                vt_vals[ci] = (-ny) * rvx + nx * rvy;
                vtarg_vals[ci] = ct.v_target as i64;
                qstep_vals[ci] = ct.q_step as i64;

                if let Some((wits, _)) = priv_witness {
                    let w = wits[ci];
                    ln_vals[ci] = w.lambda_n as i64;
                    lt_vals[ci] = w.lambda_t as i64;
                    bias_vals[ci] = w.bias as i64;
                    dt_vals[ci] = w.delta_t as i64;
                    sp_vals[ci] = w.sigma_pos as i64;
                    sn_vals[ci] = w.sigma_neg as i64;
                    fx_plain[ci] = nx * (w.lambda_n as i64) + (-ny) * (w.lambda_t as i64);
                    fy_plain[ci] = ny * (w.lambda_n as i64) + nx * (w.lambda_t as i64);
                }
            }

            let active_lo: u64 = if nc == 64 { u64::MAX } else { (1u64 << nc) - 1 };

            let mut w_ln = [zero; W_LAM];
            let mut w_lt = [zero; W_LT];
            let mut w_bias = [zero; W_VEL];
            let mut w_dt = [zero; W_VEL];
            let mut w_sp = [zero; W_VEL];
            let mut w_sn = [zero; W_VEL];
            input_int_vec(c, &ln_vals[..nc], W_LAM, &mut w_ln)?;
            input_int_vec(c, &lt_vals[..nc], W_LT, &mut w_lt)?;
            input_int_vec(c, &bias_vals[..nc], W_VEL, &mut w_bias)?;
            input_int_vec(c, &dt_vals[..nc], W_VEL, &mut w_dt)?;
            input_int_vec(c, &sp_vals[..nc], W_VEL, &mut w_sp)?;
            input_int_vec(c, &sn_vals[..nc], W_VEL, &mut w_sn)?;

            // Enforce `lam_n >= 0` (`< 8192`) and multiple of 4 (`0` AND gates!).
            c.assert_zero(w_ln[0]);
            c.assert_zero(w_ln[1]);
            c.assert_zero(w_ln[W_LAM - 1]);

            // Enforce strict half-width sign-extension on private `bias, delta_t, sigma_pos, sigma_neg`
            // (`[-2^20, 2^20 - 1]` for signed `bias`/`delta_t`, `[0, 2^20 - 1]` for unsigned `sigma_*`)
            // in ZERO AND gates, guaranteeing ZERO modular overflow in every 22-bit signed sum/diff!
            c.assert_eq(w_bias[W_VEL - 1], w_bias[W_VEL - 2]);
            c.assert_eq(w_dt[W_VEL - 1], w_dt[W_VEL - 2]);
            c.assert_zero(w_sp[W_VEL - 1]);
            c.assert_zero(w_sp[W_VEL - 2]);
            c.assert_zero(w_sn[W_VEL - 1]);
            c.assert_zero(w_sn[W_VEL - 2]);

            // Public velocity/bias constants (checked to fit strictly inside signed 21-bit!).
            let mut w_vn = [zero; W_VEL];
            let mut w_vt = [zero; W_VEL];
            let mut w_vtarg = [zero; W_VEL];
            let mut w_qstep = [zero; W_VEL];
            check_signed_range(&vn_vals[..nc], W_VEL - 1)?;
            check_signed_range(&vt_vals[..nc], W_VEL - 1)?;
            check_signed_range(&vtarg_vals[..nc], W_VEL - 1)?;
            check_signed_range(&qstep_vals[..nc], W_VEL - 1)?;
            checked_const_int_vec_signed(c, &vn_vals[..nc], W_VEL, &mut w_vn)?;
            checked_const_int_vec_signed(c, &vt_vals[..nc], W_VEL, &mut w_vt)?;
            checked_const_int_vec_signed(c, &vtarg_vals[..nc], W_VEL, &mut w_vtarg)?;
            checked_const_int_vec_signed(c, &qstep_vals[..nc], W_VEL, &mut w_qstep)?;

            let active_mask = c.const_wire(active_lo, 0);

            // (a) Non-penetration velocity constraint `s_c = vn + bias >= 0`
            let mut w_s = [zero; W_VEL];
            add_bits(c, &w_vn, &w_bias, None, &mut w_s)?;
            c.and_assert_zero(w_s[W_VEL - 1], active_mask)?;

            // (b) Exact normal KKT complementarity `lambda_n == 0 OR s_c == 0`!
            assert_complementarity(c, &w_ln, &w_s)?;

            // (c) Restitution bias physical band: `0 <= (-bias) - v_target <= q_step`
            let w_zero_vel = [zero; W_VEL];
            let mut w_neg_bias = [zero; W_VEL];
            sub_bits(c, &w_zero_vel, &w_bias, &mut w_neg_bias)?;
            let mut w_bslack = [zero; W_VEL];
            sub_bits(c, &w_neg_bias, &w_vtarg, &mut w_bslack)?;
            c.and_assert_zero(w_bslack[W_VEL - 1], active_mask)?;
            let mut w_brem = [zero; W_VEL];
            sub_bits(c, &w_qstep, &w_bslack, &mut w_brem)?;
            c.and_assert_zero(w_brem[W_VEL - 1], active_mask)?;

            // (d) Coulomb friction cone `lam_n + 4*lam_t >= 0` and `lam_n - 4*lam_t >= 0`
            const W_CONE: usize = 16;
            let mut w_ln16 = [zero; W_CONE];
            zero_extend(&w_ln, W_CONE, zero, &mut w_ln16)?;
            let mut w_4lt = [zero; W_CONE];
            w_4lt[0] = zero;
            w_4lt[1] = zero;
            for k in 0..(W_CONE - 2) {
                w_4lt[k + 2] = w_lt[k.min(W_LT - 1)];
            }
            let mut w_cone_pos = [zero; W_CONE];
            let mut w_cone_neg = [zero; W_CONE];
            add_bits(c, &w_ln16, &w_4lt, None, &mut w_cone_pos)?;
            sub_bits(c, &w_ln16, &w_4lt, &mut w_cone_neg)?;
            c.and_assert_zero(w_cone_pos[W_CONE - 1], active_mask)?;
            c.and_assert_zero(w_cone_neg[W_CONE - 1], active_mask)?;

            // (e) Friction slip decomposition & complementarity (gated on `lam_n != 0`)
            let mut w_dt_lo = [zero; W_VEL];
            let mut w_dt_hi = [zero; W_VEL];
            add_bits(c, &w_dt, &w_qstep, None, &mut w_dt_lo)?;
            sub_bits(c, &w_qstep, &w_dt, &mut w_dt_hi)?;
            c.and_assert_zero(w_dt_lo[W_VEL - 1], active_mask)?;
            c.and_assert_zero(w_dt_hi[W_VEL - 1], active_mask)?;
            let mut w_vt_dt = [zero; W_VEL];
            let mut w_sp_sn = [zero; W_VEL];
            add_bits(c, &w_vt, &w_dt, None, &mut w_vt_dt)?;
            sub_bits(c, &w_sp, &w_sn, &mut w_sp_sn)?;
            let any_ln = or_reduce(c, &w_ln)?;
            for k in 0..W_VEL {
                let diff = c.xor(w_vt_dt[k], w_sp_sn[k]);
                c.and_assert_zero(diff, any_ln)?;
            }
            assert_complementarity(c, &w_cone_pos, &w_sp)?;
            assert_complementarity(c, &w_cone_neg, &w_sn)?;

            // (f) Contact forces `Fx_c = nx * lam_n + tx * lam_t`, `Fy_c = ny * lam_n + ty * lam_t`
            let mut w_nx = [zero; W_NORM];
            let mut w_ny = [zero; W_NORM];
            let mut w_tx = [zero; W_NORM];
            let mut w_ty = [zero; W_NORM];
            checked_const_int_vec_signed(c, &nx_vals[..nc], W_NORM, &mut w_nx)?;
            checked_const_int_vec_signed(c, &ny_vals[..nc], W_NORM, &mut w_ny)?;
            checked_const_int_vec_signed(c, &tx_vals[..nc], W_NORM, &mut w_tx)?;
            checked_const_int_vec_signed(c, &ty_vals[..nc], W_NORM, &mut w_ty)?;

            let mut w_nx_ln = [zero; W_FORCE];
            let mut w_tx_lt = [zero; W_FORCE];
            let mut w_ny_ln = [zero; W_FORCE];
            let mut w_ty_lt = [zero; W_FORCE];
            mul_signed_bits(c, &w_nx, &w_ln, W_FORCE, &mut w_nx_ln)?;
            mul_signed_bits(c, &w_tx, &w_lt, W_FORCE, &mut w_tx_lt)?;
            mul_signed_bits(c, &w_ny, &w_ln, W_FORCE, &mut w_ny_ln)?;
            mul_signed_bits(c, &w_ty, &w_lt, W_FORCE, &mut w_ty_lt)?;

            let mut w_fx = [zero; W_FORCE];
            let mut w_fy = [zero; W_FORCE];
            add_bits(c, &w_nx_ln, &w_tx_lt, None, &mut w_fx)?;
            add_bits(c, &w_ny_ln, &w_ty_lt, None, &mut w_fy)?;

            // (g) Bridge `Fx_c, Fy_c` into scalar Bit-VOLEs using fixed stack arrays (`0` allocs!)
            for ci in 0..nc {
                for k in 0..W_FORCE {
                    let bx = ((fx_plain[ci] as u64) >> k) as u8 & 1;
                    let by = ((fy_plain[ci] as u64) >> k) as u8 & 1;
                    contact_fx_bits[ci][k] = c.input_bit(bx)?;
                    contact_fy_bits[ci][k] = c.input_bit(by)?;
                }
            }
            let mut entries_x = [(0usize, BitWireId(0)); MAX_ACTIVE_CONTACTS];
            let mut entries_y = [(0usize, BitWireId(0)); MAX_ACTIVE_CONTACTS];
            for k in 0..W_FORCE {
                for ci in 0..nc {
                    entries_x[ci] = (ci, contact_fx_bits[ci][k]);
                    entries_y[ci] = (ci, contact_fy_bits[ci][k]);
                }
                let pack_x = c.pack_bits_into_rmfe(&entries_x[..nc])?;
                let pack_y = c.pack_bits_into_rmfe(&entries_y[..nc])?;
                let dx = c.xor(w_fx[k], pack_x);
                let dy = c.xor(w_fy[k], pack_y);
                c.and_assert_zero(dx, active_mask)?;
                c.and_assert_zero(dy, active_mask)?;
            }
        }

        // Batch 3: Discrete Momentum Conservation across all 16 bodies (`23`-bit signed, `0` allocs!)
        {
            let mut body_slots = [[(0usize, false); MAX_CONTACTS_PER_BODY]; N_BODIES];
            let mut body_slot_lens = [0usize; N_BODIES];
            let mut max_deg = 0usize;
            for (ci, ct) in contacts.iter().enumerate() {
                let b = ct.body_b as usize;
                let lb = body_slot_lens[b];
                body_slots[b][lb] = (ci, true);
                body_slot_lens[b] = lb + 1;
                max_deg = max_deg.max(lb + 1);
                if let Some(a_u8) = ct.body_a {
                    let a = a_u8 as usize;
                    let la = body_slot_lens[a];
                    body_slots[a][la] = (ci, false);
                    body_slot_lens[a] = la + 1;
                    max_deg = max_deg.max(la + 1);
                }
            }
            const W_MOM: usize = 23;
            let mut mom_lhs = [0i64; 32];
            for i in 0..N_BODIES {
                let pb = prev.bodies[i];
                let nb = next.bodies[i];
                let m = pb.checked_mass().ok_or(StreamingVoleError::InvalidHeader("invalid inv_mass"))? as i64;
                mom_lhs[2 * i] = m * (nb.vx as i64 - pb.vx as i64);
                mom_lhs[2 * i + 1] = m * (nb.vy as i64 - pb.vy as i64 - GRAVITY_Y as i64);
            }
            let mut w_mom_lhs = [zero; W_MOM];
            checked_const_int_vec_signed(c, &mom_lhs, W_MOM, &mut w_mom_lhs)?;

            let mut w_net = [zero; W_FORCE];
            let mut entries = [(0usize, BitWireId(0)); 2 * N_BODIES];
            for slot in 0..max_deg {
                let mut w_term = [zero; W_FORCE];
                let mut neg_mask_lo = 0u64;
                for i in 0..N_BODIES {
                    if slot < body_slot_lens[i] && !body_slots[i][slot].1 {
                        neg_mask_lo |= (1u64 << (2 * i)) | (1u64 << (2 * i + 1));
                    }
                }
                let neg_mask = c.const_wire(neg_mask_lo, 0);
                for k in 0..W_FORCE {
                    let mut n_ent = 0usize;
                    for i in 0..N_BODIES {
                        if slot < body_slot_lens[i] {
                            let ci = body_slots[i][slot].0;
                            entries[n_ent] = (2 * i, contact_fx_bits[ci][k]);
                            entries[n_ent + 1] = (2 * i + 1, contact_fy_bits[ci][k]);
                            n_ent += 2;
                        }
                    }
                    let raw = c.pack_bits_into_rmfe(&entries[..n_ent])?;
                    w_term[k] = c.xor(raw, neg_mask);
                }
                let mut w_next = [zero; W_FORCE];
                add_bits(c, &w_net, &w_term, Some(neg_mask), &mut w_next)?;
                w_net = w_next;
            }

            let mut w_rhs = [zero; W_MOM];
            w_rhs[0] = zero;
            w_rhs[1] = zero;
            w_rhs[2..W_MOM].copy_from_slice(&w_net[..W_FORCE]);
            for k in 0..W_MOM {
                c.assert_eq(w_mom_lhs[k], w_rhs[k]);
            }
        }

        // ----------------------------------------------------------------------------------------
        // Batch 4: Separating-Axis Planes for ALL 120 Unordered Body Pairs (2 batches: 96 + 24)
        //   Lossless 12-bit squaring -> 13-bit signed norm sum (`KKT-02`: `(-32)^2 = 1024` NEVER
        //   wraps to 0!) + overflow-free 12-bit `dx_c` (`px in [1, 131071] => px>>6 in [0, 2047]`)
        //   and 18-bit dot (`|nx*dx_c + ny*dy_c - req_c| <= 81910 < 2^17`, which also strictly
        //   forbids `(0, 0)` since `req_c >= 23 > 0`)!
        // ----------------------------------------------------------------------------------------
        {
            const W_N: usize = 6; // signed `[-32, +31]`
            const W_SQ: usize = 12; // exact lossless unsigned `|n|^2 in [0, 1024]` (`2 * W_N = 12`!)
            const W_NSQ: usize = 13; // signed `[-4096, +4095]`: `32^2 + 32^2 = 2048 < 4096` -> ZERO wrap!
            const W_DP: usize = 12; // signed coarse `(p'_j >> 6) - (p'_i >> 6) in [-2047, +2047]`
            const W_DOT: usize = 18; // signed `nx * dx_c + ny * dy_c - req_c` fits strictly in 18-bit signed!

            let mut all_dx = [0i64; N_PAIRS];
            let mut all_dy = [0i64; N_PAIRS];
            let mut all_req = [0i64; N_PAIRS];
            let mut all_nx = [0i64; N_PAIRS];
            let mut all_ny = [0i64; N_PAIRS];

            let mut p_idx = 0usize;
            for i in 0..N_BODIES {
                for j in (i + 1)..N_BODIES {
                    let dx_c = ((next.bodies[j].px >> 6) as i64) - ((next.bodies[i].px >> 6) as i64);
                    let dy_c = ((next.bodies[j].py >> 6) as i64) - ((next.bodies[i].py >> 6) as i64);
                    let r_sum = next.bodies[i].radius as i64 + next.bodies[j].radius as i64;
                    let req_c = ((NORMAL_SCALE as i64) * r_sum + 1386 + 63) / 64;
                    all_dx[p_idx] = dx_c;
                    all_dy[p_idx] = dy_c;
                    all_req[p_idx] = req_c;
                    if let Some((_, seps)) = priv_witness {
                        all_nx[p_idx] = seps[p_idx].0 as i64;
                        all_ny[p_idx] = seps[p_idx].1 as i64;
                    }
                    p_idx += 1;
                }
            }

            let sq_limit = [NORMAL_SCALE_SQ as i64; 96];
            let mut w_sq_limit = [zero; W_NSQ];
            checked_const_int_vec_signed(c, &sq_limit, W_NSQ, &mut w_sq_limit)?;

            for chunk_start in [0usize, 96usize] {
                let len = (N_PAIRS - chunk_start).min(96);
                let (mask_lo, mask_hi) = if len == 96 {
                    (u64::MAX, u32::MAX)
                } else if len <= 64 {
                    ((1u64 << len) - 1, 0u32)
                } else {
                    (u64::MAX, (1u32 << (len - 64)) - 1)
                };
                let lane_mask = c.const_wire(mask_lo, mask_hi);

                let mut w_nx = [zero; W_N];
                let mut w_ny = [zero; W_N];
                input_int_vec(c, &all_nx[chunk_start..chunk_start + len], W_N, &mut w_nx)?;
                input_int_vec(c, &all_ny[chunk_start..chunk_start + len], W_N, &mut w_ny)?;

                // (1) Lossless Cauchy-Schwarz unit-norm check: `|nx|^2 + |ny|^2 <= 256`
                //     (`W_SQ = 12 = 2 * W_N` retains `32^2 = 1024`; zero-extended to 13-bit signed,
                //      so `(-32, 0)` yields `256 - 1024 = -768 < 0` and ALWAYS traps, `KKT-02`!)
                let mut w_abs_nx = [zero; W_N];
                let mut w_abs_ny = [zero; W_N];
                abs_signed_bits(c, &w_nx, &mut w_abs_nx)?;
                abs_signed_bits(c, &w_ny, &mut w_abs_ny)?;
                let mut w_nx_sq12 = [zero; W_SQ];
                let mut w_ny_sq12 = [zero; W_SQ];
                square_unsigned_bits(c, &w_abs_nx[..W_N], W_SQ, &mut w_nx_sq12)?;
                square_unsigned_bits(c, &w_abs_ny[..W_N], W_SQ, &mut w_ny_sq12)?;
                let mut w_nx_sq = [zero; W_NSQ];
                let mut w_ny_sq = [zero; W_NSQ];
                zero_extend(&w_nx_sq12, W_NSQ, zero, &mut w_nx_sq)?;
                zero_extend(&w_ny_sq12, W_NSQ, zero, &mut w_ny_sq)?;
                let mut w_norm_sq = [zero; W_NSQ];
                add_bits(c, &w_nx_sq, &w_ny_sq, None, &mut w_norm_sq)?;
                let mut w_norm_slack = [zero; W_NSQ];
                sub_bits(c, &w_sq_limit, &w_norm_sq, &mut w_norm_slack)?;
                c.and_assert_zero(w_norm_slack[W_NSQ - 1], lane_mask)?;

                // (2) Separating half-space check: `nx * dx_c + ny * dy_c - req_c >= 0`
                //     (since `req_c >= 23 > 0`, `(nx, ny) = (0, 0)` also unconditionally fails!).
                let mut w_dx = [zero; W_DP];
                let mut w_dy = [zero; W_DP];
                let mut w_req = [zero; W_DOT];
                checked_const_int_vec_signed(c, &all_dx[chunk_start..chunk_start + len], W_DP, &mut w_dx)?;
                checked_const_int_vec_signed(c, &all_dy[chunk_start..chunk_start + len], W_DP, &mut w_dy)?;
                checked_const_int_vec_signed(c, &all_req[chunk_start..chunk_start + len], W_DOT, &mut w_req)?;

                let mut w_px = [zero; W_DOT];
                let mut w_py = [zero; W_DOT];
                mul_signed_bits(c, &w_nx, &w_dx, W_DOT, &mut w_px)?;
                mul_signed_bits(c, &w_ny, &w_dy, W_DOT, &mut w_py)?;

                let mut w_dot = [zero; W_DOT];
                add_bits(c, &w_px, &w_py, None, &mut w_dot)?;
                let mut w_gap = [zero; W_DOT];
                sub_bits(c, &w_dot, &w_req, &mut w_gap)?;
                c.and_assert_zero(w_gap[W_DOT - 1], lane_mask)?;
            }
        }

        Ok(())
    }

    /// Zero-allocation causal KKT prover writing into pre-allocated `packet` and `pub_hdr` (`PERF-01`).
    pub fn prove_kkt_tick_causal_into_header(
        prover: &mut StreamingVoleProver,
        seq: u64,
        cert: &KktSubstepCertificate,
        packet: &mut RmfeTickPacket,
        pub_hdr: &mut KktPublicHeader,
    ) -> Result<usize, StreamingVoleError> {
        let state_digest = cert.next.digest();
        pub_hdr.next = cert.next;
        pub_hdr.contacts.clear();
        pub_hdr.contacts.extend_from_slice(&cert.contacts);
        validate_public_header(&cert.prev, pub_hdr)?;
        let mut frame = Rmfe96ProverFrame::begin_with_context(
            prover,
            packet,
            seq,
            state_digest,
            b"dsig-slab/kkt-16b/v2",
            &[],
        )?;
        run_kkt_rmfe_circuit(
            &mut frame,
            &cert.prev,
            pub_hdr,
            Some((&cert.contact_witnesses, &cert.sep_normals)),
        )?;
        let gates = frame.gate_count();
        frame.finish()?;
        Ok(gates)
    }

    /// Causally prove one 16-body rigid contact KKT substep into a reusable [`RmfeTickPacket`].
    pub fn prove_kkt_tick_causal_into(
        prover: &mut StreamingVoleProver,
        seq: u64,
        cert: &KktSubstepCertificate,
        packet: &mut RmfeTickPacket,
    ) -> Result<(KktPublicHeader, usize), StreamingVoleError> {
        let mut pub_hdr = KktPublicHeader::with_capacity(cert.next);
        let gates = prove_kkt_tick_causal_into_header(prover, seq, cert, packet, &mut pub_hdr)?;
        Ok((pub_hdr, gates))
    }

    /// Causally verify one 16-body rigid contact KKT substep on packet arrival (`0` hot-path heap
    /// allocations, `0` Merkle trees!).
    pub fn verify_kkt_tick_causal(
        verifier: &mut StreamingVoleVerifier,
        prev: &SceneState,
        pub_hdr: &KktPublicHeader,
        packet: &RmfeTickPacket,
    ) -> Result<TickVerifyOutcome, StreamingVoleError> {
        validate_public_header(prev, pub_hdr)?;
        if packet.state_digest != pub_hdr.next.digest() {
            return Err(StreamingVoleError::FaultyTick { seq: packet.seq });
        }
        let mut frame = Rmfe96VerifierFrame::begin_with_context(
            verifier,
            packet,
            b"dsig-slab/kkt-16b/v2",
            &[],
        )?;
        run_kkt_rmfe_circuit(&mut frame, prev, pub_hdr, None)?;
        frame.finish()
    }
}

// ================================================================================================
// 6. Comprehensive Tests, Cheat Rejection Probes, & Live 4,000-Substep > 2 kHz Physics Benchmark
// ================================================================================================

#[cfg(test)]
mod tests {
    use super::kkt_physics::*;
    use super::*;
    use crate::word_ops::{ShiftOp, WordLin};
    use crate::zk::assert_hiding;
    use std::time::Instant;

    const _: () = assert_hiding::<MicroVoleithProof>();

    #[test]
    fn sliding_reaction_bitmap_at_most_once_out_of_order_and_latency() {
        let mut bm = SlidingReactionBitmap512::new();
        assert_eq!(bm.high_water_seq(), None);

        // First packet at seq = 0, then out-of-order jump to 10, fill 1..=9 in reverse.
        bm.consume(0).unwrap();
        assert_eq!(bm.consume(0), Err(BitmapError::Replay { seq: 0 }));
        bm.consume(10).unwrap();
        assert_eq!(bm.high_water_seq(), Some(10));
        for s in (1..=9).rev() {
            bm.consume(s).unwrap();
        }
        for s in 0..=10 {
            assert_eq!(bm.consume(s), Err(BitmapError::Replay { seq: s }));
        }

        // Jump by 300 (partial ring clear) and verify skipped slots stay fresh while older in-window remain consumed.
        bm.consume(310).unwrap();
        assert_eq!(bm.consume(10), Err(BitmapError::Replay { seq: 10 }));
        bm.consume(100).unwrap();
        assert_eq!(bm.consume(100), Err(BitmapError::Replay { seq: 100 }));

        // Jump past 512 so seq 0 expires (`window_end = 601`, oldest active = `89`).
        bm.consume(600).unwrap();
        assert_eq!(bm.consume(0), Err(BitmapError::Expired { seq: 0, high_water: 600 }));
        assert_eq!(bm.consume(88), Err(BitmapError::Expired { seq: 88, high_water: 600 }));
        // `89` was never consumed and is still at the exact edge of the 512-bit window!
        bm.consume(89).unwrap();
        assert_eq!(bm.consume(89), Err(BitmapError::Replay { seq: 89 }));
        // `100` was already consumed and is still inside `[89, 600]`.
        assert_eq!(bm.consume(100), Err(BitmapError::Replay { seq: 100 }));

        // Full reset jump (`gap >= 512`).
        bm.consume(2000).unwrap();
        assert_eq!(bm.consume(600), Err(BitmapError::Expired { seq: 600, high_water: 2000 }));
        bm.consume(1489).unwrap(); // 2000 - 511 = 1489
        assert_eq!(bm.consume(1488), Err(BitmapError::Expired { seq: 1488, high_water: 2000 }));

        // Checkpoint collapse preserves exact canonical tail bits.
        let sid = [0x42u8; 32];
        let chk = bm.checkpoint_summary(sid);
        assert_eq!(chk.session_id, sid);
        assert_eq!(chk.high_water_seq, 2000);
        assert!(chk.has_seen);
        // Bit 0 corresponds to `2000`, bit 511 corresponds to `1489` -> both must be 1!
        assert_eq!(chk.bitmap_tail[0] & 1, 1);
        assert_eq!((chk.bitmap_tail[7] >> 63) & 1, 1);
        // Bit 1 corresponds to `1999` (unseen) -> must be 0!
        assert_eq!((chk.bitmap_tail[0] >> 1) & 1, 0);

        // Microbenchmark in-order consumption latency (target ~0.3 ns/op in --release).
        let mut bench_bm = SlidingReactionBitmap512::new();
        let iters = 10_000_000u64;
        let t0 = Instant::now();
        for s in 0..iters {
            bench_bm.consume(s).unwrap();
        }
        let dt = t0.elapsed();
        let ns_per_op = dt.as_secs_f64() * 1e9 / (iters as f64);
        assert_eq!(bench_bm.high_water_seq(), Some(iters - 1));
        eprintln!(
            "[bench] SlidingReactionBitmap512 ({} B stack state): {:.3} ns/op ({:.1} M ops/s)",
            core::mem::size_of::<SlidingReactionBitmap512>(),
            ns_per_op,
            1e3 / ns_per_op,
        );
    }

    #[test]
    fn streaming_vole_word64_immediate_pipelined_cheat_localization_and_micro_voleith_freeze() {
        // 4-row 64-bit word system (256 parallel bit-ANDs per tick).
        let mut sys = WordSystem::new(8);
        for r in 0..4usize {
            let la = WordLin::shifted(r, ShiftOp::Rotr64(7));
            let lb = WordLin::shifted(r + 1, ShiftOp::Srl(3));
            let lc = WordLin { terms: vec![(r + 2, ShiftOp::Id)], constant: 0xA5A5_1234_5678_9ABC ^ (r as u64) };
            sys.push_lin(&la, &lb, &lc);
        }
        let make_wit = |seq: u64| -> (Vec<u64>, Vec<(usize, u64)>, [u8; 32]) {
            let mut w = vec![0u64; 8];
            w[0] = 0xCAFE_BABE_0000_0001u64.wrapping_add(seq.wrapping_mul(17));
            w[1] = 0x0F0F_F0F0_1234_5678u64 ^ seq;
            for r in 0..4usize {
                let c_const = 0xA5A5_1234_5678_9ABC ^ (r as u64);
                w[r + 2] = (ShiftOp::Rotr64(7).apply(w[r]) & ShiftOp::Srl(3).apply(w[r + 1])) ^ c_const;
            }
            let pub_io = vec![(0, w[0]), (5, w[5])];
            let mut sd = [0u8; 32];
            sd[..8].copy_from_slice(&seq.to_le_bytes());
            sd[8..16].copy_from_slice(&w[5].to_le_bytes());
            (w, pub_io, sd)
        };

        // 1. Immediate mode: verify < 20 us/tick (in --release), reject tampered opening, reject replayed seq.
        let session_id = [0x11u8; 32];
        let start_root = [0x22u8; 32];
        let mut rng = XofRng::from_seed([0x33u8; 32]);
        let (mut prover, mut verifier) = StreamingVoleSession::new_pair_with_rng(
            session_id,
            start_root,
            SilentVoleConfig { verify_mode: VerifyMode::Immediate, ..SilentVoleConfig::default() },
            &mut rng,
        )
        .unwrap();

        let n_ticks = 256u64;
        let mut prove_ns = 0u128;
        let mut verify_ns = 0u128;
        let mut first_pkt = None;
        let mut first_pub = None;
        for seq in 0..n_ticks {
            let (wit, pub_io, sd) = make_wit(seq);
            let t0 = Instant::now();
            let pkt = prover.prove_tick_causal(seq, &sys, &pub_io, &wit, sd).unwrap();
            prove_ns += t0.elapsed().as_nanos();
            let t1 = Instant::now();
            let out = verifier.verify_tick_causal(&pkt, &sys, &pub_io).unwrap();
            verify_ns += t1.elapsed().as_nanos();
            assert_eq!(out, TickVerifyOutcome::VerifiedImmediate { seq });
            if seq == 0 {
                first_pkt = Some(pkt);
                first_pub = Some(pub_io);
            }
        }
        assert_eq!(prover.current_root(), verifier.current_root());
        eprintln!(
            "[bench] StreamingVole Word64 (4 rows = 256 ANDs/tick, Immediate): prove={:.2}us verify={:.2}us",
            (prove_ns as f64) / (n_ticks as f64) / 1e3,
            (verify_ns as f64) / (n_ticks as f64) / 1e3,
        );

        // Replay rejection on seq 0!
        assert_eq!(
            verifier.verify_tick_causal(first_pkt.as_ref().unwrap(), &sys, first_pub.as_ref().unwrap()),
            Err(StreamingVoleError::Bitmap(BitmapError::Replay { seq: 0 }))
        );

        // Tampered witness packet immediately pinpoints FaultyTick { seq: 256 }!
        let (wit_bad, pub_bad, sd_bad) = make_wit(256);
        let mut pkt_bad = prover.prove_tick_causal(256, &sys, &pub_bad, &wit_bad, sd_bad).unwrap();
        pkt_bad.d_words[2] ^= 1;
        assert_eq!(
            verifier.verify_tick_causal(&pkt_bad, &sys, &pub_bad),
            Err(StreamingVoleError::FaultyTick { seq: 256 })
        );

        // 2. Cold Checkpoint Bridge -> MicroVoleithProof (`Fast128` + `Qrom128`), offline ~1 ms verify!
        let exp_key_commit = prover.session_key_commit();
        for profile in [MicroVoleithProfile::Fast128, MicroVoleithProfile::Qrom128] {
            let t0 = Instant::now();
            let chk = prover.freeze_checkpoint_to_micro_voleith(profile).unwrap();
            let dt_freeze = t0.elapsed();
            let t1 = Instant::now();
            verify_frozen_checkpoint(&chk, &session_id, &start_root, &exp_key_commit).unwrap();
            let dt_ver = t1.elapsed();
            eprintln!(
                "[bench] Cold Checkpoint -> MicroVoleith ({profile:?}) | freeze={:.2}ms offline_verify={:.2}ms proof={} B",
                dt_freeze.as_secs_f64() * 1e3,
                dt_ver.as_secs_f64() * 1e3,
                chk.proof.byte_len(),
            );
            // SV-05: wrong caller-expected anchors MUST fail offline verify!
            assert!(verify_frozen_checkpoint(&chk, &[0xFF; 32], &start_root, &exp_key_commit).is_err());
            assert!(verify_frozen_checkpoint(&chk, &session_id, &[0xFF; 32], &exp_key_commit).is_err());
            assert!(verify_frozen_checkpoint(&chk, &session_id, &start_root, &[0xFF; 32]).is_err());
            // Tampering `current_root`, `final_seq`, or `bitmap_tail` MUST fail offline verify!
            let mut bad_root = chk.clone();
            bad_root.current_root[0] ^= 1;
            assert!(verify_frozen_checkpoint(&bad_root, &session_id, &start_root, &exp_key_commit).is_err());
            let mut bad_seq = chk.clone();
            bad_seq.final_seq += 1;
            assert!(verify_frozen_checkpoint(&bad_seq, &session_id, &start_root, &exp_key_commit).is_err());
            let mut bad_bm = chk.clone();
            bad_bm.bitmap_tail[0] ^= 1;
            assert!(verify_frozen_checkpoint(&bad_bm, &session_id, &start_root, &exp_key_commit).is_err());
            // FUNGUS-01: bounded wire codec roundtrip + truncation check!
            let chk_bytes = chk.to_bytes();
            let chk_rt = FrozenCheckpointProof::from_bytes(&chk_bytes).unwrap();
            assert_eq!(chk_rt, chk);
            assert!(FrozenCheckpointProof::from_bytes(&chk_bytes[..chk_bytes.len() - 1]).is_none());
        }

        // 3. Pipelined K-frame rolling MAC opening + deterministic cheat localization!
        let mut rng_p = XofRng::from_seed([0x77u8; 32]);
        let (mut p_pipe, mut v_pipe) = StreamingVoleSession::new_pair_with_rng(
            [0xAAu8; 32],
            [0xBBu8; 32],
            SilentVoleConfig { verify_mode: VerifyMode::Pipelined { window_k: 8 }, ..SilentVoleConfig::default() },
            &mut rng_p,
        )
        .unwrap();
        // Honest 8-frame window passes in 1 rolling opening!
        for seq in 0..8u64 {
            let (wit, pub_io, sd) = make_wit(seq);
            let pkt = p_pipe.prove_tick_causal(seq, &sys, &pub_io, &wit, sd).unwrap();
            let out = v_pipe.verify_tick_causal(&pkt, &sys, &pub_io).unwrap();
            assert_eq!(out, TickVerifyOutcome::BufferedPipelined { seq, pending_in_window: (seq + 1) as usize });
            // SV-01: verified_ticks & verified_root MUST NOT advance while pending!
            assert_eq!(v_pipe.accepted_ticks(), 0);
            assert_eq!(v_pipe.current_root(), [0xBBu8; 32]);
        }
        // SV-06: 9th tick exceeding `window_k = 8` without flushing MUST be rejected!
        {
            let (wit8, pub8, sd8) = make_wit(8);
            assert_eq!(
                p_pipe.prove_tick_causal(8, &sys, &pub8, &wit8, sd8),
                Err(StreamingVoleError::PipelineWindowFull { window_k: 8 })
            );
        }
        // SV-01: freezing checkpoint while pending is non-empty MUST be rejected!
        assert_eq!(
            p_pipe.freeze_checkpoint_to_micro_voleith(MicroVoleithProfile::Fast128),
            Err(StreamingVoleError::UnverifiedPendingWindow { pending_len: 8 })
        );
        // SV-07: repeated `flush_pipeline()` is idempotent and consumes only ONE mask!
        let masks_before_flush = p_pipe.ring_stats().mask_consumed;
        let win_open = p_pipe.flush_pipeline().unwrap().unwrap();
        let win_open_again = p_pipe.flush_pipeline().unwrap().unwrap();
        assert_eq!(win_open, win_open_again);
        assert_eq!(p_pipe.ring_stats().mask_consumed, masks_before_flush + 1);
        // SV-07: mismatched first_seq/last_seq MUST fail verify_pipeline_window!
        let mut bad_meta = win_open.clone();
        bad_meta.last_seq += 1;
        assert!(v_pipe.verify_pipeline_window(&bad_meta).is_err());

        let receipt = v_pipe.verify_pipeline_window(&win_open).unwrap();
        assert_eq!(v_pipe.accepted_ticks(), 8);
        assert_eq!(v_pipe.pending_len(), 0);
        p_pipe.ack_pipeline_window(&receipt).unwrap();
        assert_eq!(p_pipe.accepted_ticks(), 8);
        assert_eq!(p_pipe.current_root(), v_pipe.current_root());

        // Plant a fault specifically at seq = 13 inside window [8..16) and localize deterministically!
        let pre_fault_chk = p_pipe.freeze_checkpoint_to_micro_voleith(MicroVoleithProfile::Fast128).unwrap();
        v_pipe.verify_matching_checkpoint(&pre_fault_chk).unwrap();
        for seq in 8..16u64 {
            let (wit, pub_io, sd) = make_wit(seq);
            let mut pkt = p_pipe.prove_tick_causal(seq, &sys, &pub_io, &wit, sd).unwrap();
            if seq == 13 {
                pkt.d_words[3] ^= 0x10;
            }
            v_pipe.verify_tick_causal(&pkt, &sys, &pub_io).unwrap();
        }
        // SV-01 CRITICAL REGRESSION: attempt to freeze or match a checkpoint with tampered buffered window!
        assert_eq!(
            p_pipe.freeze_checkpoint_to_micro_voleith(MicroVoleithProfile::Fast128),
            Err(StreamingVoleError::UnverifiedPendingWindow { pending_len: 8 })
        );
        assert_eq!(
            v_pipe.verify_matching_checkpoint(&pre_fault_chk),
            Err(StreamingVoleError::UnverifiedPendingWindow { pending_len: 8 })
        );
        assert_eq!(v_pipe.accepted_ticks(), 8);
        let bad_win = p_pipe.flush_pipeline().unwrap().unwrap();
        assert!(v_pipe.verify_pipeline_window(&bad_win).is_err());
        let dispute_openings = p_pipe.export_dispute_openings();
        assert_eq!(
            v_pipe.localize_faulty_tick(&dispute_openings),
            StreamingVoleError::FaultyTick { seq: 13 }
        );
    }

    #[test]
    fn kkt_16_body_live_4000_substep_2khz_benchmark_and_cheat_rejections() {
        let mut state = SceneState::default_16_body_scene();
        let start_root = state.digest();
        let session_id = [0x99u8; 32];
        let mut rng = XofRng::from_seed([0x55u8; 32]);
        let (mut prover, mut verifier) = StreamingVoleSession::new_pair_with_rng(
            session_id,
            start_root,
            SilentVoleConfig {
                chunk_bits: 32_768,
                chunk_rmfe_wires: 32_768,
                chunk_rmfe_kers: 32_768,
                chunk_masks: 1024,
                verify_mode: VerifyMode::Immediate,
                order_policy: OrderPolicy::StrictSequential,
            },
            &mut rng,
        )
        .unwrap();

        let mut packet = RmfeTickPacket::with_capacity(64, 4096, 4096);
        let mut pub_hdr = KktPublicHeader::with_capacity(state);
        let total_steps = 4_000u64;
        let mut total_contacts = 0usize;
        let mut active_impulse_contacts = 0usize;
        let mut total_gates = 0usize;
        let mut sample_cert = None;
        let mut sample_pkt = None;
        let mut sample_hdr = None;
        let mut sample_prev = None;

        let t_total = Instant::now();
        let mut solve_ns = 0u128;
        let mut prove_ns = 0u128;
        let mut verify_ns = 0u128;

        for seq in 0..total_steps {
            let t0 = Instant::now();
            let cert = solve_kkt_substep(&state);
            solve_ns += t0.elapsed().as_nanos();

            if seq % 250 == 0 || !cert.contacts.is_empty() {
                check_kkt_certificate_plain(&cert).unwrap_or_else(|e| {
                    panic!("plain KKT check failed at seq={seq}: {e}");
                });
            }
            total_contacts += cert.contacts.len();
            active_impulse_contacts += cert.contact_witnesses.iter().filter(|w| w.lambda_n > 0).count();

            let t1 = Instant::now();
            let gates = prove_kkt_tick_causal_into_header(
                &mut prover,
                seq,
                &cert,
                &mut packet,
                &mut pub_hdr,
            )
            .unwrap();
            prove_ns += t1.elapsed().as_nanos();
            total_gates += gates;

            let t2 = Instant::now();
            let out = verify_kkt_tick_causal(&mut verifier, &state, &pub_hdr, &packet).unwrap();
            verify_ns += t2.elapsed().as_nanos();
            assert_eq!(out, TickVerifyOutcome::VerifiedImmediate { seq });

            if sample_cert.is_none() && cert.contact_witnesses.iter().any(|w| w.lambda_n > 0) {
                sample_prev = Some(state);
                sample_cert = Some(cert.clone());
                sample_pkt = Some(packet.clone());
                sample_hdr = Some(pub_hdr.clone());
            }

            state = cert.next;
        }
        let elapsed = t_total.elapsed();
        let hz = (total_steps as f64) / elapsed.as_secs_f64();
        let us_total = elapsed.as_secs_f64() * 1e6 / (total_steps as f64);
        let us_solve = (solve_ns as f64) / (total_steps as f64) / 1e3;
        let us_prove = (prove_ns as f64) / (total_steps as f64) / 1e3;
        let us_verify = (verify_ns as f64) / (total_steps as f64) / 1e3;
        let p_stats = prover.ring_stats();
        let v_stats = verifier.ring_stats();
        assert_eq!(prover.current_root(), verifier.current_root());
        assert_eq!(prover.accepted_ticks(), total_steps);
        assert_eq!(verifier.accepted_ticks(), total_steps);
        assert!(active_impulse_contacts > 50, "scene must exercise real collisions (got {active_impulse_contacts})");

        eprintln!(
            "[bench] 16-body KKT Rigid Contact (4,000 substeps, {total_contacts} contacts, {active_impulse_contacts} impulse bounces, avg {} RMFE-96 gates/tick) | {:.1} Hz ({:.1} us/tick: solve={:.1}us prove={:.1}us verify={:.1}us) | ring_swaps={}/{}",
            total_gates / (total_steps as usize),
            hz,
            us_total,
            us_solve,
            us_prove,
            us_verify,
            p_stats.buffer_swaps,
            v_stats.buffer_swaps,
        );

        // Assert > 2,000 Hz in optimized (--release) builds!
        #[cfg(not(debug_assertions))]
        assert!(
            hz > 2_000.0,
            "expected > 2,000 Hz combined native solve + causal VOLE prove + verify, got {hz:.1} Hz ({us_total:.1} us/tick)"
        );

        // Cold checkpoint freeze at frame 3999 -> standard non-interactive MicroVoleithProof!
        let t_f = Instant::now();
        let frozen = prover.freeze_checkpoint_to_micro_voleith(MicroVoleithProfile::Fast128).unwrap();
        let dt_f = t_f.elapsed();
        let t_v = Instant::now();
        let v_key_commit = verifier.session_key_commit();
        verify_frozen_checkpoint(&frozen, &session_id, &start_root, &v_key_commit).unwrap();
        let dt_v = t_v.elapsed();
        verifier.verify_matching_checkpoint(&frozen).unwrap();
        assert_eq!(frozen.final_seq, total_steps - 1);
        assert_eq!(frozen.accepted_ticks, total_steps);
        assert_eq!(frozen.current_root, verifier.current_root());
        eprintln!(
            "[bench] 4,000-tick KKT Session Frozen -> MicroVoleithProof (Fast128): freeze={:.2}ms offline_verify={:.2}ms size={} B",
            dt_f.as_secs_f64() * 1e3,
            dt_v.as_secs_f64() * 1e3,
            frozen.proof.byte_len(),
        );

        // ----------------------------------------------------------------------------------------
        // Planted Cheat Rejection Suite (Teleport, Impulse Forgery, Penetration, Replayed `seq`!)
        // ----------------------------------------------------------------------------------------
        // 1. Replayed-`seq` cheat on the live session verifier:
        let replay_pkt = sample_pkt.expect("captured active collision packet");
        let replay_hdr = sample_hdr.unwrap();
        let replay_prev = sample_prev.unwrap();
        // Note: if `replay_pkt.seq` fell behind the 512-frame window it returns Expired, otherwise Replay;
        // test BOTH an in-window replay (`seq = total_steps`) AND an older replay!
        assert!(matches!(
            verify_kkt_tick_causal(&mut verifier, &replay_prev, &replay_hdr, &replay_pkt),
            Err(StreamingVoleError::Bitmap(BitmapError::Replay { .. } | BitmapError::Expired { .. }))
        ));
        // Fresh in-window replay check:
        let fresh_cert = solve_kkt_substep(&state);
        let (fresh_hdr, _) = prove_kkt_tick_causal_into(&mut prover, total_steps, &fresh_cert, &mut packet).unwrap();
        verify_kkt_tick_causal(&mut verifier, &state, &fresh_hdr, &packet).unwrap();
        assert_eq!(
            verify_kkt_tick_causal(&mut verifier, &state, &fresh_hdr, &packet),
            Err(StreamingVoleError::Bitmap(BitmapError::Replay { seq: total_steps }))
        );

        // Helper: run a planted cheat certificate through a fresh synchronized VOLE pair and assert:
        // (1) the raw cheat packet is immediately rejected (`KernelViolation` or `FaultyTick`), AND
        // (2) even a strategic adversary who projects every `d_r` into `ker(psi_{96,320})` to pass
        //     all kernel checks is STILL deterministically caught by QuickSilver (`FaultyTick { seq: 0 }`)!
        let assert_cheat_rejected = |label: &str, bad_cert: &KktSubstepCertificate| {
            assert!(
                check_kkt_certificate_plain(bad_cert).is_err(),
                "cheat '{label}' should violate plain KKT invariants too"
            );
            // (a) Direct causal verification rejects immediately:
            let mut crng = XofRng::from_seed([0xC1u8; 32]);
            let (mut cp, mut cv) = StreamingVoleSession::new_pair_with_rng(
                [0xC2u8; 32],
                bad_cert.prev.digest(),
                SilentVoleConfig::default(),
                &mut crng,
            )
            .unwrap();
            let mut pkt = RmfeTickPacket::with_capacity(64, 4096, 4096);
            let (hdr, _) = prove_kkt_tick_causal_into(&mut cp, 0, bad_cert, &mut pkt).unwrap();
            let res = verify_kkt_tick_causal(&mut cv, &bad_cert.prev, &hdr, &pkt);
            assert!(
                matches!(
                    res,
                    Err(StreamingVoleError::FaultyTick { seq: 0 } | StreamingVoleError::KernelViolation { seq: 0, .. })
                ),
                "causal VOLE verifier MUST reject planted cheat '{label}', got {res:?}"
            );
            // (b) Strategic adversary projects every `d_r` onto `ker(psi)` to evade `KernelViolation`:
            //     QuickSilver catches the forged degree-2 residual as `FaultyTick { seq: 0 }`!
            let mut crng2 = XofRng::from_seed([0xC1u8; 32]);
            let (_cp2, mut cv2) = StreamingVoleSession::new_pair_with_rng(
                [0xC2u8; 32],
                bad_cert.prev.digest(),
                SilentVoleConfig::default(),
                &mut crng2,
            )
            .unwrap();
            for dr in &mut pkt.masked_ker_rems {
                *dr = project_rmfe96_kernel(*dr);
            }
            let res2 = verify_kkt_tick_causal(&mut cv2, &bad_cert.prev, &hdr, &pkt);
            assert_eq!(
                res2,
                Err(StreamingVoleError::FaultyTick { seq: 0 }),
                "QuickSilver MUST catch strategic kernel-projected cheat '{label}' as FaultyTick, got {res2:?}"
            );
        };

        // Also verify zero-clmul `mul_by_e1` matches `rmfe96_all_ones() * x` bit-for-bit!
        let mut e1_rng = XofRng::from_seed([0xE1u8; 32]);
        let e1 = rmfe96_all_ones();
        for _ in 0..32 {
            let x = rng_ext(&mut e1_rng);
            assert_eq!(mul_by_e1(x), e1 * x);
        }

        let base_cert = sample_cert.unwrap();

        // 2. Planted TELEPORT cheat: shift body 0's `px` by +500 without matching velocity!
        {
            let mut cheat = base_cert.clone();
            cheat.next.bodies[0].px += 500;
            assert_cheat_rejected("teleport_position_jump", &cheat);
        }

        // 3. Planted IMPULSE-FORGERY cheat (a): phantom velocity kick violating momentum conservation!
        {
            let mut cheat = base_cert.clone();
            cheat.next.bodies[0].vx += 120;
            cheat.next.bodies[0].px = cheat.prev.bodies[0].px + cheat.next.bodies[0].vx;
            assert_cheat_rejected("impulse_forgery_phantom_kick", &cheat);
        }

        // 4. Planted IMPULSE-FORGERY cheat (b): friction cone violation (`|4*lam_t| > lam_n`)!
        {
            let mut cheat = base_cert.clone();
            let ci = cheat.contact_witnesses.iter().position(|w| w.lambda_n > 0).unwrap();
            cheat.contact_witnesses[ci].lambda_t = cheat.contact_witnesses[ci].lambda_n / FRICTION_DEN + 5;
            assert_cheat_rejected("impulse_forgery_friction_cone", &cheat);
        }

        // 5. Planted IMPULSE-FORGERY cheat (c): exact complementarity violation (`lam_n > 0` with `s > 0`)!
        {
            let mut cheat = base_cert.clone();
            let ci = cheat.contact_witnesses.iter().position(|w| w.lambda_n > 0).unwrap();
            cheat.contact_witnesses[ci].bias += 8;
            assert_cheat_rejected("impulse_forgery_complementarity", &cheat);
        }

        // 6. Planted PENETRATION cheat (a): two bodies moved into overlapping positions with consistent Euler velocity!
        {
            let mut cheat = solve_kkt_substep(&state);
            // Force body 1 right on top of body 0 (distance 100 << r0 + r1 ~ 8600), keeping Euler consistent!
            let b0 = cheat.next.bodies[0];
            cheat.next.bodies[1].px = b0.px + 100;
            cheat.next.bodies[1].py = b0.py;
            cheat.prev.bodies[1].px = cheat.next.bodies[1].px - cheat.next.bodies[1].vx;
            cheat.prev.bodies[1].py = cheat.next.bodies[1].py - cheat.next.bodies[1].vy;
            // Even with the optimal separating normal, Cauchy-Schwarz forbids any valid plane!
            cheat.sep_normals[pair_index(0, 1)] = (NORMAL_SCALE as i8, 0);
            assert_cheat_rejected("body_body_penetration", &cheat);
        }

        // 7. Planted PENETRATION cheat (b): body pushed outside left wall (`px < radius`)!
        {
            let mut cheat = solve_kkt_substep(&state);
            cheat.next.bodies[0].px = cheat.next.bodies[0].radius - 50;
            cheat.prev.bodies[0].px = cheat.next.bodies[0].px - cheat.next.bodies[0].vx;
            assert_cheat_rejected("wall_penetration", &cheat);
        }

        // 8. Planted RMFE KERNEL-PROJECTION forgery (`d_r` outside `ker(psi_{96,320})`):
        {
            let mut crng = XofRng::from_seed([0xD1u8; 32]);
            let (mut cp, mut cv) = StreamingVoleSession::new_pair_with_rng(
                [0xD2u8; 32],
                base_cert.prev.digest(),
                SilentVoleConfig::default(),
                &mut crng,
            )
            .unwrap();
            let mut pkt = RmfeTickPacket::with_capacity(64, 4096, 4096);
            let (hdr, _) = prove_kkt_tick_causal_into(&mut cp, 0, &base_cert, &mut pkt).unwrap();
            // Inject a nonzero `Im(phi)` component into `d_r[0]` -> caught immediately by `KernelViolation`!
            pkt.masked_ker_rems[0] ^= rmfe96_all_ones() * Rmfe96_320::encode96(1, 0);
            assert_eq!(
                verify_kkt_tick_causal(&mut cv, &base_cert.prev, &hdr, &pkt),
                Err(StreamingVoleError::KernelViolation { seq: 0, gate_idx: 0 })
            );
        }
    }

    #[test]
    fn audit_w5_03_adversarial_regressions_sv_and_kkt() {
        // --- SV-08: Zero-capacity config & gadget boundary errors ---
        let bad_cfg = SilentVoleConfig { chunk_bits: 0, ..SilentVoleConfig::default() };
        let mut rng0 = XofRng::from_seed([0x01; 32]);
        assert_eq!(
            StreamingVoleSession::new_pair_with_rng([1; 32], [2; 32], bad_cfg, &mut rng0).err(),
            Some(StreamingVoleError::InvalidConfig)
        );
        let bad_win_cfg = SilentVoleConfig {
            verify_mode: VerifyMode::Pipelined { window_k: 0 },
            ..SilentVoleConfig::default()
        };
        assert_eq!(
            StreamingVoleSession::new_pair_with_rng([1; 32], [2; 32], bad_win_cfg, &mut rng0).err(),
            Some(StreamingVoleError::InvalidConfig)
        );

        // --- SV-03 (a) StrictSequential rejects out-of-order BEFORE consuming keys, then accepts in-order ---
        let mut sys = WordSystem::new(4);
        sys.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
        let mk = |seq: u64| -> (Vec<u64>, Vec<(usize, u64)>, [u8; 32]) {
            let a = 0x1234_5678u64.wrapping_add(seq);
            let b = 0xF0F0_0F0Fu64 ^ seq;
            let c = a & b;
            let mut sd = [0u8; 32];
            sd[..8].copy_from_slice(&seq.to_le_bytes());
            (vec![a, b, c, 0], vec![(0, a), (2, c)], sd)
        };
        {
            let mut r = XofRng::from_seed([0x21; 32]);
            let (mut p, mut v) = StreamingVoleSession::new_pair_with_rng(
                [0x22; 32],
                [0x23; 32],
                SilentVoleConfig::default(),
                &mut r,
            )
            .unwrap();
            let (w0, io0, sd0) = mk(0);
            let (w1, io1, sd1) = mk(1);
            let pkt0 = p.prove_tick_causal(0, &sys, &io0, &w0, sd0).unwrap();
            let pkt1 = p.prove_tick_causal(1, &sys, &io1, &w1, sd1).unwrap();
            // Deliver seq=1 before seq=0 -> MUST reject with OutOfOrder without consuming ring correlations!
            let consumed_before = v.ring_stats().bit_consumed;
            assert_eq!(
                v.verify_tick_causal(&pkt1, &sys, &io1),
                Err(StreamingVoleError::OutOfOrder { expected: 0, got: 1 })
            );
            assert_eq!(v.ring_stats().bit_consumed, consumed_before);
            // Now deliver seq=0 then seq=1 -> BOTH verify cleanly!
            assert_eq!(v.verify_tick_causal(&pkt0, &sys, &io0), Ok(TickVerifyOutcome::VerifiedImmediate { seq: 0 }));
            assert_eq!(v.verify_tick_causal(&pkt1, &sys, &io1), Ok(TickVerifyOutcome::VerifiedImmediate { seq: 1 }));
            assert_eq!(p.current_root(), v.current_root());
        }

        // --- SV-03 (b) OutOfOrderWindow512 delivers reversed packets and converges to identical root ---
        {
            let mut r = XofRng::from_seed([0x31; 32]);
            let cfg_ooo = SilentVoleConfig {
                order_policy: OrderPolicy::OutOfOrderWindow512,
                ..SilentVoleConfig::default()
            };
            let (mut p, mut v) = StreamingVoleSession::new_pair_with_rng([0x32; 32], [0x33; 32], cfg_ooo, &mut r).unwrap();
            let mut pkts = Vec::new();
            for seq in 0..5u64 {
                let (w, io, sd) = mk(seq);
                let pkt = p.prove_tick_causal(seq, &sys, &io, &w, sd).unwrap();
                // Wire codec roundtrip check (FUNGUS-01)
                let enc = pkt.to_bytes();
                assert_eq!(WordTickPacket::from_bytes(&enc).unwrap(), pkt);
                pkts.push((pkt, io));
            }
            // Deliver in scrambled order: 4, 1, 3, 0, 2!
            for idx in [4usize, 1, 3, 0, 2] {
                let (ref pkt, ref io) = pkts[idx];
                assert_eq!(
                    v.verify_tick_causal(pkt, &sys, io),
                    Ok(TickVerifyOutcome::VerifiedImmediate { seq: idx as u64 })
                );
            }
            assert_eq!(p.current_root(), v.current_root());
            assert_eq!(p.accepted_ticks(), v.accepted_ticks());
            assert_eq!(p.bitmap().canonical_bitmap_tail(), v.bitmap().canonical_bitmap_tail());
        }

        // --- SV-04: Forged fresh packet does NOT consume correlations or desync the following honest packet ---
        {
            let mut r = XofRng::from_seed([0x41; 32]);
            let (mut p, mut v) = StreamingVoleSession::new_pair_with_rng(
                [0x42; 32],
                [0x43; 32],
                SilentVoleConfig::default(),
                &mut r,
            )
            .unwrap();
            let (w0, io0, sd0) = mk(0);
            let honest0 = p.prove_tick_causal(0, &sys, &io0, &w0, sd0).unwrap();
            let mut forged0 = honest0.clone();
            forged0.d_words[2] ^= 1;
            let stats_before = v.ring_stats();
            assert_eq!(
                v.verify_tick_causal(&forged0, &sys, &io0),
                Err(StreamingVoleError::FaultyTick { seq: 0 })
            );
            // Zero correlations consumed by rejected forged packet!
            assert_eq!(v.ring_stats(), stats_before);
            // Next honest packet at seq=0 verifies cleanly!
            assert_eq!(
                v.verify_tick_causal(&honest0, &sys, &io0),
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: 0 })
            );
            let (w1, io1, sd1) = mk(1);
            let honest1 = p.prove_tick_causal(1, &sys, &io1, &w1, sd1).unwrap();
            assert_eq!(
                v.verify_tick_causal(&honest1, &sys, &io1),
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: 1 })
            );
        }

        // --- SV-02: Word & RMFE challenge `gamma` commits to masked witness words ---
        {
            let g1 = derive_word_tick_gamma(&[1; 32], &[2; 32], 7, &[3; 32], &sys, &[(0, 9)], &[10, 20, 30, 40]);
            let g2 = derive_word_tick_gamma(&[1; 32], &[2; 32], 7, &[3; 32], &sys, &[(0, 9)], &[10, 20, 31, 40]);
            assert_ne!(g1, g2, "changing any masked wire MUST change tick challenge gamma");
            let g3 = derive_word_tick_gamma(&[1; 32], &[2; 32], 7, &[3; 32], &sys, &[(0, 10)], &[10, 20, 30, 40]);
            assert_ne!(g1, g3, "changing pub_io MUST change tick challenge gamma");
        }

        // --- KKT-01 [CRITICAL]: +2^22 whole-scene modular translation cheat MUST be rejected! ---
        {
            let scene = SceneState::default_16_body_scene();
            let mut cheat = solve_kkt_substep(&scene);
            cheat.contacts.clear();
            cheat.contact_witnesses.clear();
            let shift = 1i32 << 22;
            for i in 0..N_BODIES {
                cheat.next.bodies[i].px = cheat.prev.bodies[i].px.wrapping_add(shift);
                cheat.next.bodies[i].vx = cheat.prev.bodies[i].vx.wrapping_add(shift);
            }
            assert!(check_kkt_certificate_plain(&cheat).is_err());
            let hdr = KktPublicHeader { next: cheat.next, contacts: Vec::new() };
            assert!(validate_public_header(&cheat.prev, &hdr).is_err());
            let mut r = XofRng::from_seed([0x51; 32]);
            let (mut cp, mut cv) = StreamingVoleSession::new_pair_with_rng(
                [0x52; 32],
                cheat.prev.digest(),
                SilentVoleConfig::default(),
                &mut r,
            )
            .unwrap();
            let mut pkt = RmfeTickPacket::with_capacity(64, 4096, 4096);
            assert!(prove_kkt_tick_causal_into(&mut cp, 0, &cheat, &mut pkt).is_err());
            assert!(verify_kkt_tick_causal(&mut cv, &cheat.prev, &hdr, &pkt).is_err());
        }

        // --- KKT-02 [CRITICAL]: (-32, 0) separating-normal wrap cheat MUST be rejected in-circuit! ---
        {
            let mut scene = SceneState::default_16_body_scene();
            // Place bodies 0 and 1 overlapping heavily: r0=r1=4000 (r_sum=8000), dx=-4096 (dx_c=-64)!
            scene.bodies[0].radius = 4000;
            scene.bodies[1].radius = 4000;
            scene.bodies[0].vx = 0;
            scene.bodies[0].vy = 0;
            scene.bodies[1].vx = 0;
            scene.bodies[1].vy = 0;
            scene.bodies[0].px = 40_000;
            scene.bodies[0].py = 40_000;
            scene.bodies[1].px = 40_000 - 4096;
            scene.bodies[1].py = 40_000;

            let mut next = scene;
            for i in 0..N_BODIES {
                next.bodies[i].vy += GRAVITY_Y;
                next.bodies[i].px += next.bodies[i].vx;
                next.bodies[i].py += next.bodies[i].vy;
            }
            let mut seps = [(NORMAL_SCALE as i8, 0i8); N_PAIRS];
            let mut p_idx = 0usize;
            for i in 0..N_BODIES {
                for j in (i + 1)..N_BODIES {
                    let dx = (next.bodies[j].px - next.bodies[i].px) as i64;
                    let dy = (next.bodies[j].py - next.bodies[i].py) as i64;
                    seps[p_idx] = best_unit_normal(dx, dy);
                    p_idx += 1;
                }
            }
            // Plant the exact KKT-02 exploit: private normal `(-32, 0)`!
            seps[pair_index(0, 1)] = (-32i8, 0i8);
            let cheat = KktSubstepCertificate {
                prev: scene,
                next,
                contacts: Vec::new(),
                contact_witnesses: Vec::new(),
                sep_normals: seps,
            };
            assert!(check_kkt_certificate_plain(&cheat).is_err());
            let mut r = XofRng::from_seed([0x61; 32]);
            let (mut cp, mut cv) = StreamingVoleSession::new_pair_with_rng(
                [0x62; 32],
                cheat.prev.digest(),
                SilentVoleConfig::default(),
                &mut r,
            )
            .unwrap();
            let mut pkt = RmfeTickPacket::with_capacity(64, 4096, 4096);
            let (hdr, _) = prove_kkt_tick_causal_into(&mut cp, 0, &cheat, &mut pkt).unwrap();
            // Even with strategic kernel projection, 13-bit norm check MUST reject `(-32, 0)`!
            for dr in &mut pkt.masked_ker_rems {
                *dr = project_rmfe96_kernel(*dr);
            }
            assert_eq!(
                verify_kkt_tick_causal(&mut cv, &cheat.prev, &hdr, &pkt),
                Err(StreamingVoleError::FaultyTick { seq: 0 })
            );
        }

        // --- KKT-03 & KKT-04: Untrusted headers (bad indices, inv_mass=0, zero normal, forged q_step/v_target, self/dup) ---
        {
            let scene = SceneState::default_16_body_scene();
            let good = solve_kkt_substep(&scene);
            // inv_mass = 0 must NOT divide by zero!
            let mut bad_mass = scene;
            bad_mass.bodies[0].inv_mass = 0;
            let hdr_ok = KktPublicHeader { next: good.next, contacts: Vec::new() };
            assert!(matches!(
                validate_public_header(&bad_mass, &hdr_ok),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            // body_b = 200 out of bounds must NOT panic!
            let hdr_oob = KktPublicHeader {
                next: good.next,
                contacts: vec![ContactTopology {
                    body_a: None,
                    body_b: 200,
                    nx: 16,
                    ny: 0,
                    v_target: 0,
                    q_step: 1024,
                }],
            };
            assert!(matches!(
                validate_public_header(&scene, &hdr_oob),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            // Self-contact body_a == Some(body_b) rejected!
            let hdr_self = KktPublicHeader {
                next: good.next,
                contacts: vec![ContactTopology {
                    body_a: Some(3),
                    body_b: 3,
                    nx: 16,
                    ny: 0,
                    v_target: 0,
                    q_step: 2048,
                }],
            };
            assert!(matches!(
                validate_public_header(&scene, &hdr_self),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            // Zero normal (0, 0) rejected!
            let hdr_zero_n = KktPublicHeader {
                next: good.next,
                contacts: vec![ContactTopology {
                    body_a: Some(0),
                    body_b: 1,
                    nx: 0,
                    ny: 0,
                    v_target: 0,
                    q_step: 0,
                }],
            };
            assert!(matches!(
                validate_public_header(&scene, &hdr_zero_n),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            // Forged q_step / v_target rejected!
            let (exp_q, exp_v) = derive_contact_params(&scene, Some(0), 1, 16, 0).unwrap();
            let hdr_bad_q = KktPublicHeader {
                next: good.next,
                contacts: vec![ContactTopology {
                    body_a: Some(0),
                    body_b: 1,
                    nx: 16,
                    ny: 0,
                    v_target: exp_v,
                    q_step: exp_q + 4,
                }],
            };
            assert!(matches!(
                validate_public_header(&scene, &hdr_bad_q),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            let hdr_bad_v = KktPublicHeader {
                next: good.next,
                contacts: vec![ContactTopology {
                    body_a: Some(0),
                    body_b: 1,
                    nx: 16,
                    ny: 0,
                    v_target: exp_v + 1,
                    q_step: exp_q,
                }],
            };
            assert!(matches!(
                validate_public_header(&scene, &hdr_bad_v),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
            // Duplicate contact rejected!
            let ct_valid = ContactTopology {
                body_a: Some(0),
                body_b: 1,
                nx: 16,
                ny: 0,
                v_target: exp_v,
                q_step: exp_q,
            };
            let hdr_dup = KktPublicHeader { next: good.next, contacts: vec![ct_valid, ct_valid] };
            assert!(matches!(
                validate_public_header(&scene, &hdr_dup),
                Err(StreamingVoleError::InvalidHeader(_))
            ));
        }
    }
}
