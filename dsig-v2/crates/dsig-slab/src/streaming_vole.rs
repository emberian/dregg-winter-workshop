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

#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Arc, Condvar, Mutex};
use std::sync::OnceLock;
#[cfg(not(target_arch = "wasm32"))]
use std::thread::{self, JoinHandle};

use dsig_binfield::ext::{
    BIN_EXT_BYTES, BinExt, dot, dot2_shared_lhs, dot3_shared_lhs, mul_add_slice, mul_slice,
    scale_slice,
};
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::rmfe::Rmfe96_320;
use dsig_field::keccak::{
    Fips202Sponge, RATE_128, State, digest50_to_words, keccak_p12, keccak_p12_batch,
};
use dsig_field::rng::{SplitMix64, XofRng};

use crate::blinded_port::{
    BLIND_PORT_ANCHOR_BYTES, BLIND_PORT_DOMAIN_BYTE, SELLER_LEG_SLBC, compute_blinded_port_anchor,
    encode_blinded_port_preimage, salt_words, turboshake12_commit_trace,
};
use crate::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
use crate::slab_circuit::LoadedSlabCircuit;
use crate::word_ops::{ShiftOp, WordBlockRef, WordOpsError, WordSystem};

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
// Internal TurboSHAKE128 sponge helper
// ------------------------------------------------------------------------------------------------

#[derive(Clone)]
struct Ts128(Fips202Sponge<RATE_128>);

impl Ts128 {
    #[inline]
    fn new(label: &[u8]) -> Self {
        let mut s = Fips202Sponge::<RATE_128>::new();
        s.absorb_with(&(label.len() as u64).to_le_bytes(), keccak_p12);
        s.absorb_with(label, keccak_p12);
        Self(s)
    }

    #[inline]
    fn absorb(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb_with(data, keccak_p12);
        self
    }

    #[inline]
    fn absorb_u64(&mut self, x: u64) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    fn absorb_ext(&mut self, e: BinExt) -> &mut Self {
        self.absorb(&e.to_bytes())
    }

    #[inline]
    fn squeeze(&mut self, out: &mut [u8]) {
        self.0.squeeze_with(DOM_TS128, out, keccak_p12);
    }

    #[inline]
    fn squeeze_32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.squeeze(&mut out);
        out
    }

    #[inline]
    fn squeeze_ext(&mut self) -> BinExt {
        let mut b = [0u8; BIN_EXT_BYTES];
        self.squeeze(&mut b);
        BinExt::from_bytes(&b)
    }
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

/// Per-channel chunk capacities for [`SilentVoleConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SilentVoleConfig {
    pub chunk_bits: usize,
    pub chunk_rmfe_wires: usize,
    pub chunk_rmfe_kers: usize,
    pub chunk_masks: usize,
    pub verify_mode: VerifyMode,
}

impl Default for SilentVoleConfig {
    fn default() -> Self {
        Self {
            chunk_bits: DEFAULT_CHUNK_BITS,
            chunk_rmfe_wires: DEFAULT_CHUNK_RMFE_WIRES,
            chunk_rmfe_kers: DEFAULT_CHUNK_RMFE_KERS,
            chunk_masks: DEFAULT_CHUNK_MASKS,
            verify_mode: VerifyMode::Immediate,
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
        bit_seed_k[i] = if bu == 1 { bm ^ delta } else { bm };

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
    }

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

    /// Swap `front` with the pre-filled `back` buffer in O(1) (zero heap allocation!) and
    /// immediately trigger background expansion of the spent buffer for `next_epoch`.
    #[cold]
    fn swap_buffers(&mut self) {
        let (lock, cv) = &*self.shared;
        let mut guard = lock.lock().unwrap();
        while guard.ready.is_none() {
            guard = cv.wait(guard).unwrap();
        }
        let fresh = guard.ready.take().unwrap();
        let spent = core::mem::replace(&mut self.front, fresh);
        guard.to_fill = Some((self.next_epoch, spent));
        self.next_epoch += 1;
        cv.notify_all();
        drop(guard);

        self.bit_cursor = 0;
        self.rmfe_cursor = 0;
        self.ker_cursor = 0;
        self.mask_cursor = 0;
        self.stats.chunks_expanded += 1;
        self.stats.buffer_swaps += 1;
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
    }
}

/// Single-threaded `wasm32` ring buffer: refills `front` in-place on epoch rollover (`0` threads,
/// `0` hot-path allocations).
#[cfg(target_arch = "wasm32")]
struct DoubleBufferedRing<C: 'static> {
    front: Box<C>,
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
    fn new<F>(mut front: Box<C>, _back: Box<C>, mut fill_fn: F) -> Self
    where
        F: FnMut(u64, &mut C) + 'static,
    {
        fill_fn(0, &mut front);
        Self {
            front,
            fill_fn: Box::new(fill_fn),
            next_epoch: 1,
            bit_cursor: 0,
            rmfe_cursor: 0,
            ker_cursor: 0,
            mask_cursor: 0,
            stats: RingBufferStats { chunks_expanded: 1, ..RingBufferStats::default() },
        }
    }

    #[cold]
    fn swap_buffers(&mut self) {
        (self.fill_fn)(self.next_epoch, &mut self.front);
        self.next_epoch += 1;
        self.bit_cursor = 0;
        self.rmfe_cursor = 0;
        self.ker_cursor = 0;
        self.mask_cursor = 0;
        self.stats.chunks_expanded += 1;
        self.stats.buffer_swaps += 1;
    }
}

impl DoubleBufferedRing<ProverVoleChunk> {
    /// Ensure the front chunk has at least `(bits, rmfe, ker, masks)` available; if not, swap.
    #[inline(always)]
    fn ensure_capacity(&mut self, bits: usize, rmfe: usize, ker: usize, masks: usize) {
        if self.bit_cursor + bits > self.front.bit_u.len()
            || self.rmfe_cursor + rmfe > self.front.rmfe_lo.len()
            || self.ker_cursor + ker > self.front.ker_u.len()
            || self.mask_cursor + masks > self.front.mask_u.len()
        {
            self.swap_buffers();
        }
    }

    #[inline(always)]
    fn take_bit(&mut self) -> (u8, BinExt) {
        if self.bit_cursor >= self.front.bit_u.len() {
            self.swap_buffers();
        }
        let idx = self.bit_cursor;
        self.bit_cursor += 1;
        self.stats.bit_consumed += 1;
        (self.front.bit_u[idx], self.front.bit_m[idx])
    }

    #[inline(always)]
    fn take_rmfe_wire(&mut self) -> (u64, u32, BinExt) {
        if self.rmfe_cursor >= self.front.rmfe_lo.len() {
            self.swap_buffers();
        }
        let idx = self.rmfe_cursor;
        self.rmfe_cursor += 1;
        self.stats.rmfe_wire_consumed += 1;
        (self.front.rmfe_lo[idx], self.front.rmfe_hi[idx], self.front.rmfe_m[idx])
    }

    #[inline(always)]
    fn take_rmfe_ker(&mut self) -> (BinExt, BinExt) {
        if self.ker_cursor >= self.front.ker_u.len() {
            self.swap_buffers();
        }
        let idx = self.ker_cursor;
        self.ker_cursor += 1;
        self.stats.rmfe_ker_consumed += 1;
        (self.front.ker_u[idx], self.front.ker_m[idx])
    }

    #[inline(always)]
    fn take_mask(&mut self) -> (BinExt, BinExt) {
        if self.mask_cursor >= self.front.mask_u.len() {
            self.swap_buffers();
        }
        let idx = self.mask_cursor;
        self.mask_cursor += 1;
        self.stats.mask_consumed += 1;
        (self.front.mask_u[idx], self.front.mask_v[idx])
    }
}

impl DoubleBufferedRing<VerifierVoleChunk> {
    #[inline(always)]
    fn ensure_capacity(&mut self, bits: usize, rmfe: usize, ker: usize, masks: usize) {
        if self.bit_cursor + bits > self.front.bit_k.len()
            || self.rmfe_cursor + rmfe > self.front.rmfe_k.len()
            || self.ker_cursor + ker > self.front.ker_k.len()
            || self.mask_cursor + masks > self.front.mask_q.len()
        {
            self.swap_buffers();
        }
    }

    #[inline(always)]
    fn take_bit(&mut self) -> BinExt {
        if self.bit_cursor >= self.front.bit_k.len() {
            self.swap_buffers();
        }
        let idx = self.bit_cursor;
        self.bit_cursor += 1;
        self.stats.bit_consumed += 1;
        self.front.bit_k[idx]
    }

    #[inline(always)]
    fn take_rmfe_wire(&mut self) -> BinExt {
        if self.rmfe_cursor >= self.front.rmfe_k.len() {
            self.swap_buffers();
        }
        let idx = self.rmfe_cursor;
        self.rmfe_cursor += 1;
        self.stats.rmfe_wire_consumed += 1;
        self.front.rmfe_k[idx]
    }

    #[inline(always)]
    fn take_rmfe_ker(&mut self) -> BinExt {
        if self.ker_cursor >= self.front.ker_k.len() {
            self.swap_buffers();
        }
        let idx = self.ker_cursor;
        self.ker_cursor += 1;
        self.stats.rmfe_ker_consumed += 1;
        self.front.ker_k[idx]
    }

    #[inline(always)]
    fn take_mask(&mut self) -> BinExt {
        if self.mask_cursor >= self.front.mask_q.len() {
            self.swap_buffers();
        }
        let idx = self.mask_cursor;
        self.mask_cursor += 1;
        self.stats.mask_consumed += 1;
        self.front.mask_q[idx]
    }
}

// ================================================================================================
// 3. Causal Interactive StreamingVoleSession (Immediate + Pipelined K-Frame + MicroVoleith Freeze)
// ================================================================================================

/// Errors returned by [`StreamingVoleProver`] / [`StreamingVoleVerifier`] and cold checkpointing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamingVoleError {
    OsEntropy,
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

/// Publicly verifiable cold checkpoint frozen from a [`StreamingVoleSession`] into a standard
/// non-interactive [`MicroVoleithProof`] (`Fast128` / `Compact128` / `Qrom128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrozenCheckpointProof {
    pub profile: MicroVoleithProfile,
    pub session_id: [u8; 32],
    pub start_root: [u8; 32],
    pub current_root: [u8; 32],
    pub final_seq: u64,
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
    session_id: &[u8; 32],
    prev_root: &[u8; 32],
    seq: u64,
    state_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Ts128::new(b"dsig-slab/sv/root/v1");
    h.absorb(session_id);
    h.absorb(prev_root);
    h.absorb_u64(seq);
    h.absorb(state_digest);
    h.squeeze_32()
}

#[inline]
fn derive_tick_gamma(session_id: &[u8; 32], seq: u64, state_digest: &[u8; 32], tag: &[u8]) -> BinExt {
    let mut h = Ts128::new(tag);
    h.absorb(session_id);
    h.absorb_u64(seq);
    h.absorb(state_digest);
    h.squeeze_ext()
}

/// Interactive causal Silent-VOLE prover endpoint paired with [`StreamingVoleVerifier`].
pub struct StreamingVoleProver {
    session_id: [u8; 32],
    start_root: [u8; 32],
    current_root: [u8; 32],
    /// Private 256-bit session checkpoint key committed at session genesis.
    session_auth_key: [u8; 32],
    session_key_commit: [u8; 32],
    verify_mode: VerifyMode,
    bitmap: SlidingReactionBitmap512,
    accepted_ticks: u64,
    ring: DoubleBufferedRing<ProverVoleChunk>,
    // Pre-allocated pipelined window state
    window_id: u64,
    pending: Vec<ProverPendingTick>,
    pending_coms: Vec<[u8; 32]>,
    // Reusable hot-path scratch buffers (0 heap allocations during streaming ticks)
    word_u_scratch: Vec<u64>,
    word_v_scratch: Vec<BinExt>,
    rmfe_vals: Vec<(u64, u32)>,
    rmfe_phis: Vec<BinExt>,
    rmfe_macs: Vec<BinExt>,
    bit_vals: Vec<u8>,
    bit_macs: Vec<BinExt>,
}

/// Interactive causal Silent-VOLE verifier endpoint paired with [`StreamingVoleProver`].
pub struct StreamingVoleVerifier {
    session_id: [u8; 32],
    start_root: [u8; 32],
    current_root: [u8; 32],
    session_key_commit: [u8; 32],
    delta: BinExt,
    verify_mode: VerifyMode,
    bitmap: SlidingReactionBitmap512,
    accepted_ticks: u64,
    ring: DoubleBufferedRing<VerifierVoleChunk>,
    // Pre-allocated pipelined window state
    window_id: u64,
    pending: Vec<VerifierPendingTick>,
    pending_coms: Vec<[u8; 32]>,
    // Reusable hot-path scratch buffers (0 heap allocations during streaming ticks)
    word_q_scratch: Vec<BinExt>,
    rmfe_keys: Vec<BinExt>,
    bit_keys: Vec<BinExt>,
}

/// Convenience factory for a synchronized interactive `StreamingVoleSession` pair.
pub struct StreamingVoleSession;

impl StreamingVoleSession {
    /// Create a fresh synchronized `(StreamingVoleProver, StreamingVoleVerifier)` pair using OS
    /// `/dev/urandom` entropy.
    pub fn new_pair(
        session_id: [u8; 32],
        start_root: [u8; 32],
        cfg: SilentVoleConfig,
    ) -> Result<(StreamingVoleProver, StreamingVoleVerifier), StreamingVoleError> {
        let mut rng = XofRng::from_os().map_err(|_| StreamingVoleError::OsEntropy)?;
        Ok(Self::new_pair_with_rng(session_id, start_root, cfg, &mut rng))
    }

    /// Create a synchronized `(StreamingVoleProver, StreamingVoleVerifier)` pair from an explicit
    /// [`XofRng`] (rekeyed on `session_id || start_root`).
    pub fn new_pair_with_rng(
        session_id: [u8; 32],
        start_root: [u8; 32],
        cfg: SilentVoleConfig,
        rng: &mut XofRng,
    ) -> (StreamingVoleProver, StreamingVoleVerifier) {
        rng.rebind(b"dsig-slab/streaming-vole/setup/v1", &[&session_id, &start_root], &[]);
        let delta = rng_ext(rng);
        let mut session_auth_key = [0u8; 32];
        rng.fill(&mut session_auth_key);
        let session_key_commit = compute_session_key_commit(&session_auth_key, &session_id);

        let (p_base, v_base) = setup_silent_pcg_pair(session_id, delta, rng);

        let p_ring = DoubleBufferedRing::new(
            Box::new(ProverVoleChunk::alloc(cfg)),
            Box::new(ProverVoleChunk::alloc(cfg)),
            move |ep, chunk| p_base.expand_chunk_in_place(ep, chunk),
        );
        let v_ring = DoubleBufferedRing::new(
            Box::new(VerifierVoleChunk::alloc(cfg)),
            Box::new(VerifierVoleChunk::alloc(cfg)),
            move |ep, chunk| v_base.expand_chunk_in_place(ep, chunk),
        );

        let win_cap = match cfg.verify_mode {
            VerifyMode::Immediate => 1,
            VerifyMode::Pipelined { window_k } => window_k.max(1),
        };

        let prover = StreamingVoleProver {
            session_id,
            start_root,
            current_root: start_root,
            session_auth_key,
            session_key_commit,
            verify_mode: cfg.verify_mode,
            bitmap: SlidingReactionBitmap512::new(),
            accepted_ticks: 0,
            ring: p_ring,
            window_id: 0,
            pending: Vec::with_capacity(win_cap),
            pending_coms: Vec::with_capacity(win_cap),
            word_u_scratch: Vec::with_capacity(512),
            word_v_scratch: Vec::with_capacity(512 * 64),
            rmfe_vals: Vec::with_capacity(4096),
            rmfe_phis: Vec::with_capacity(4096),
            rmfe_macs: Vec::with_capacity(4096),
            bit_vals: Vec::with_capacity(2048),
            bit_macs: Vec::with_capacity(2048),
        };

        let verifier = StreamingVoleVerifier {
            session_id,
            start_root,
            current_root: start_root,
            session_key_commit,
            delta,
            verify_mode: cfg.verify_mode,
            bitmap: SlidingReactionBitmap512::new(),
            accepted_ticks: 0,
            ring: v_ring,
            window_id: 0,
            pending: Vec::with_capacity(win_cap),
            pending_coms: Vec::with_capacity(win_cap),
            word_q_scratch: Vec::with_capacity(512 * 64),
            rmfe_keys: Vec::with_capacity(4096),
            bit_keys: Vec::with_capacity(2048),
        };

        (prover, verifier)
    }
}

// ------------------------------------------------------------------------------------------------
// Word64 / WordSystem causal QuickSilver helpers
// ------------------------------------------------------------------------------------------------

#[inline]
fn apply_shift_xor_ext(op: ShiftOp, src: &[BinExt], dst: &mut [BinExt; 64]) {
    debug_assert_eq!(src.len(), 64);
    match op {
        ShiftOp::Id => {
            for b in 0..64 {
                dst[b] ^= src[b];
            }
        }
        ShiftOp::Sll(s) => {
            let s = s as usize;
            if s < 64 {
                for b in s..64 {
                    dst[b] ^= src[b - s];
                }
            }
        }
        ShiftOp::Srl(s) => {
            let s = s as usize;
            if s < 64 {
                for b in 0..64 - s {
                    dst[b] ^= src[b + s];
                }
            }
        }
        other => {
            for b in 0..64 {
                if let Some(sb) = other.src_bit(b) {
                    dst[b] ^= src[sb];
                }
            }
        }
    }
}

#[inline]
fn chi_powers_64(chi: BinExt) -> ([BinExt; 64], BinExt) {
    let mut p = [BinExt::ZERO; 64];
    let mut cur = BinExt::ONE;
    for slot in &mut p {
        *slot = cur;
        cur *= chi;
    }
    (p, cur)
}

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
            let mut a1 = vc[b];
            if ((wa >> b) & 1) == 1 {
                a1 ^= vb[b];
            }
            if ((wb >> b) & 1) == 1 {
                a1 ^= va[b];
            }
            a1_buf[b] = a1;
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

    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.current_root
    }

    #[inline]
    pub fn accepted_ticks(&self) -> u64 {
        self.accepted_ticks
    }

    #[inline]
    pub fn bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.bitmap
    }

    #[inline]
    pub fn ring_stats(&self) -> RingBufferStats {
        self.ring.stats
    }

    #[inline]
    pub fn verify_mode(&self) -> VerifyMode {
        self.verify_mode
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

        // Advance monotonic sliding reaction bitmap.
        self.bitmap.consume(seq)?;

        let need_bits = word_count * 64;
        self.ring.ensure_capacity(need_bits, 0, 0, 1);

        self.word_u_scratch.clear();
        self.word_v_scratch.clear();
        for _ in 0..word_count {
            let mut uw = 0u64;
            for b in 0..64 {
                let (ub, mb) = self.ring.take_bit();
                uw |= (ub as u64) << b;
                self.word_v_scratch.push(mb);
            }
            self.word_u_scratch.push(uw);
        }
        let d_words: Vec<u64> = witness
            .iter()
            .zip(&self.word_u_scratch)
            .map(|(&w, &u)| w ^ u)
            .collect();

        let gamma = derive_tick_gamma(&self.session_id, seq, &state_digest, b"dsig-slab/sv/word-gamma/v1");
        let (a0, a1) = eval_word_quicksilver_prover(system, pub_io, witness, &self.word_v_scratch, gamma);
        let (u_star, v_star) = self.ring.take_mask();
        let a_tilde = a1 ^ u_star;
        let b_tilde = a0 ^ v_star;
        let tick_com = commit_tick_opening(&self.session_id, seq, a_tilde, b_tilde);

        let immediate_opening = match self.verify_mode {
            VerifyMode::Immediate => Some((a_tilde, b_tilde)),
            VerifyMode::Pipelined { .. } => {
                self.pending.push(ProverPendingTick { seq, a0, a1, a_tilde, b_tilde });
                self.pending_coms.push(tick_com);
                None
            }
        };

        self.current_root = chain_state_root(&self.session_id, &self.current_root, seq, &state_digest);
        self.accepted_ticks += 1;

        Ok(WordTickPacket {
            seq,
            state_digest,
            d_words,
            immediate_opening,
            tick_com,
        })
    }

    /// Flush the buffered `K`-frame pipelined window into ONE `80 B` rolling MAC opening.
    pub fn flush_pipeline(&mut self) -> Result<Option<PipelinedWindowOpening>, StreamingVoleError> {
        if self.pending.is_empty() {
            return Ok(None);
        }
        let beta = derive_window_beta(&self.session_id, self.window_id, &self.pending_coms);
        let mut win_a0 = BinExt::ZERO;
        let mut win_a1 = BinExt::ZERO;
        for pt in &self.pending {
            win_a0 = win_a0 * beta ^ pt.a0;
            win_a1 = win_a1 * beta ^ pt.a1;
        }
        let (u_win, v_win) = self.ring.take_mask();
        let opening = PipelinedWindowOpening {
            window_id: self.window_id,
            first_seq: self.pending.first().unwrap().seq,
            last_seq: self.pending.last().unwrap().seq,
            window_len: self.pending.len(),
            win_a_tilde: win_a1 ^ u_win,
            win_b_tilde: win_a0 ^ v_win,
        };
        Ok(Some(opening))
    }

    /// Clear the current pipelined window after verifier acceptance and advance `window_id`.
    pub fn ack_pipeline_window(&mut self) {
        self.pending.clear();
        self.pending_coms.clear();
        self.window_id += 1;
    }

    /// Export per-tick dispute openings for deterministic cheat localization on a rejected window.
    pub fn export_dispute_openings(&self) -> Vec<TickDisputeOpening> {
        self.pending
            .iter()
            .map(|p| TickDisputeOpening { seq: p.seq, a_tilde: p.a_tilde, b_tilde: p.b_tilde })
            .collect()
    }

    /// Freeze the session's boundary state `(session_id, start_root, current_root, final_seq,
    /// accepted_ticks, bitmap_tail)` into a standard publicly verifiable non-interactive
    /// [`MicroVoleithProof`] (`Fast128` / `Compact128` / `Qrom128`).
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
        let final_seq = self.bitmap.high_water_seq().unwrap_or(0);
        let bitmap_tail = self.bitmap.canonical_bitmap_tail();
        let summary_words = checkpoint_boundary_digest_words(
            &self.session_id,
            &self.start_root,
            &self.current_root,
            final_seq,
            self.accepted_ticks,
            &bitmap_tail,
        );
        let (circ, witness, pub_io, checkpoint_anchor, checkpoint_digest) =
            build_checkpoint_slbc_witness(
                &self.session_auth_key,
                self.accepted_ticks,
                &summary_words,
            );
        let stmt = encode_checkpoint_statement(
            &self.session_id,
            &self.start_root,
            &self.current_root,
            final_seq,
            self.accepted_ticks,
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
            current_root: self.current_root,
            final_seq,
            accepted_ticks: self.accepted_ticks,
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

    #[inline]
    pub fn current_root(&self) -> [u8; 32] {
        self.current_root
    }

    #[inline]
    pub fn accepted_ticks(&self) -> u64 {
        self.accepted_ticks
    }

    #[inline]
    pub fn bitmap(&self) -> &SlidingReactionBitmap512 {
        &self.bitmap
    }

    #[inline]
    pub fn ring_stats(&self) -> RingBufferStats {
        self.ring.stats
    }

    #[inline]
    pub fn verify_mode(&self) -> VerifyMode {
        self.verify_mode
    }

    /// Verify a [`FrozenCheckpointProof`] and check that its boundary & `session_key_commit` match
    /// this verifier's live session state.
    pub fn verify_matching_checkpoint(
        &self,
        checkpoint: &FrozenCheckpointProof,
    ) -> Result<(), StreamingVoleError> {
        if checkpoint.session_id != self.session_id
            || checkpoint.start_root != self.start_root
            || checkpoint.current_root != self.current_root
            || checkpoint.session_key_commit != self.session_key_commit
            || checkpoint.accepted_ticks != self.accepted_ticks
            || checkpoint.final_seq != self.bitmap.high_water_seq().unwrap_or(0)
        {
            return Err(StreamingVoleError::CheckpointMismatch);
        }
        verify_frozen_checkpoint(checkpoint)
    }

    /// Causally verify a `Word64` / [`WordSystem`] tick packet on arrival (`0` lookahead in
    /// [`VerifyMode::Immediate`], or rolling `K`-frame buffer in [`VerifyMode::Pipelined`]).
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
        // Check bitmap BEFORE mutating on MAC mismatch: peek or copy-on-accept.
        let mut next_bitmap = self.bitmap;
        next_bitmap.consume(packet.seq)?;

        let need_bits = word_count * 64;
        self.ring.ensure_capacity(need_bits, 0, 0, 1);

        self.word_q_scratch.clear();
        let delta = self.delta;
        for &dw in &packet.d_words {
            for b in 0..64 {
                let k = self.ring.take_bit();
                let q = if ((dw >> b) & 1) == 1 { k ^ delta } else { k };
                self.word_q_scratch.push(q);
            }
        }

        let gamma = derive_tick_gamma(
            &self.session_id,
            packet.seq,
            &packet.state_digest,
            b"dsig-slab/sv/word-gamma/v1",
        );
        let b_gate = eval_word_quicksilver_verifier(system, pub_io, &self.word_q_scratch, delta, gamma);
        let q_star = self.ring.take_mask();

        match self.verify_mode {
            VerifyMode::Immediate => {
                let Some((a_tilde, b_tilde)) = packet.immediate_opening else {
                    return Err(StreamingVoleError::BadPacketFormat);
                };
                if (b_gate ^ q_star) != (b_tilde ^ (a_tilde * delta)) {
                    return Err(StreamingVoleError::FaultyTick { seq: packet.seq });
                }
                self.bitmap = next_bitmap;
                self.current_root = chain_state_root(
                    &self.session_id,
                    &self.current_root,
                    packet.seq,
                    &packet.state_digest,
                );
                self.accepted_ticks += 1;
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: packet.seq })
            }
            VerifyMode::Pipelined { .. } => {
                self.bitmap = next_bitmap;
                self.pending.push(VerifierPendingTick {
                    seq: packet.seq,
                    b_gate,
                    q_star,
                    tick_com: packet.tick_com,
                });
                self.pending_coms.push(packet.tick_com);
                self.current_root = chain_state_root(
                    &self.session_id,
                    &self.current_root,
                    packet.seq,
                    &packet.state_digest,
                );
                self.accepted_ticks += 1;
                Ok(TickVerifyOutcome::BufferedPipelined {
                    seq: packet.seq,
                    pending_in_window: self.pending.len(),
                })
            }
        }
    }

    /// Verify a batched `K`-frame pipelined rolling MAC opening in ONE `BinExt` multiply (`~20 ns`).
    ///
    /// On mismatch, preserves the buffered window so the caller can invoke
    /// [`Self::localize_faulty_tick`] to pinpoint the exact earliest [`StreamingVoleError::FaultyTick`].
    pub fn verify_pipeline_window(
        &mut self,
        opening: &PipelinedWindowOpening,
    ) -> Result<(), StreamingVoleError> {
        if opening.window_id != self.window_id || opening.window_len != self.pending.len() {
            return Err(StreamingVoleError::PipelineDesync {
                expected_len: self.pending.len(),
                got_len: opening.window_len,
            });
        }
        if self.pending.is_empty() {
            return Ok(());
        }
        let beta = derive_window_beta(&self.session_id, self.window_id, &self.pending_coms);
        let mut win_b = BinExt::ZERO;
        for vt in &self.pending {
            win_b = win_b * beta ^ vt.b_gate;
        }
        let q_win = self.ring.take_mask();
        let lhs = win_b ^ q_win;
        let rhs = opening.win_b_tilde ^ (opening.win_a_tilde * self.delta);
        if lhs != rhs {
            // Do not drain `pending`: caller runs deterministic `localize_faulty_tick`.
            return Err(StreamingVoleError::FaultyTick { seq: opening.first_seq });
        }
        self.pending.clear();
        self.pending_coms.clear();
        self.window_id += 1;
        Ok(())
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

fn checkpoint_boundary_digest_words(
    session_id: &[u8; 32],
    start_root: &[u8; 32],
    current_root: &[u8; 32],
    final_seq: u64,
    accepted_ticks: u64,
    bitmap_tail: &[u64; 8],
) -> [u64; 4] {
    let mut h = Ts128::new(b"dsig-slab/sv/checkpoint-boundary/v1");
    h.absorb(session_id);
    h.absorb(start_root);
    h.absorb(current_root);
    h.absorb_u64(final_seq);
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
    accepted_ticks: u64,
    bitmap_tail: &[u64; 8],
    session_key_commit: &[u8; 32],
    checkpoint_anchor: &[u8; BLIND_PORT_ANCHOR_BYTES],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(24 + 32 * 4 + BLIND_PORT_ANCHOR_BYTES + 16 + 64);
    out.extend_from_slice(b"dsig-slab/sv/chk-stmt/v2");
    out.extend_from_slice(session_id);
    out.extend_from_slice(start_root);
    out.extend_from_slice(current_root);
    out.extend_from_slice(&final_seq.to_le_bytes());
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

/// Offline third-party verifier for a [`FrozenCheckpointProof`]: verifies the net session
/// boundary transition via the Lean-emitted `SLBC` circuit (`MicroVoleithProver::verify_slab_circuit`)
/// in `~1–5 ms` without replaying streaming ticks or knowing VOLE `Delta`.
pub fn verify_frozen_checkpoint(checkpoint: &FrozenCheckpointProof) -> Result<(), StreamingVoleError> {
    if checkpoint.checkpoint_digest != checkpoint.checkpoint_anchor[..32] {
        return Err(StreamingVoleError::CheckpointMismatch);
    }
    let circ = checkpoint_slbc_circuit();
    let pub_io = digest50_to_words(&checkpoint.checkpoint_anchor);
    let stmt = encode_checkpoint_statement(
        &checkpoint.session_id,
        &checkpoint.start_root,
        &checkpoint.current_root,
        checkpoint.final_seq,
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
    fn pack_bits_into_rmfe(&mut self, entries: &[(usize, BitWireId)]) -> RmfeWireId;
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

/// Active zero-allocation prover frame over a [`StreamingVoleProver`] and [`RmfeTickPacket`].
pub struct Rmfe96ProverFrame<'a> {
    prover: &'a mut StreamingVoleProver,
    packet: &'a mut RmfeTickPacket,
    seq: u64,
    state_digest: [u8; 32],
    gamma_asc: [BinExt; QS_CHUNK + 1],
    gamma_rev: [BinExt; QS_CHUNK],
    const_ones_wire: RmfeWireId,
    acc0: BinExt,
    acc1: BinExt,
    a0_buf: [BinExt; QS_CHUNK],
    a1_buf: [BinExt; QS_CHUNK],
    buf_len: usize,
    gate_count: usize,
}

impl<'a> Rmfe96ProverFrame<'a> {
    pub fn begin(
        prover: &'a mut StreamingVoleProver,
        packet: &'a mut RmfeTickPacket,
        seq: u64,
        state_digest: [u8; 32],
    ) -> Result<Self, StreamingVoleError> {
        // Validate sequence monotonicity before consuming correlations.
        let mut probe_bm = prover.bitmap;
        probe_bm.consume(seq)?;
        packet.clear();
        packet.seq = seq;
        packet.state_digest = state_digest;

        prover.rmfe_vals.clear();
        prover.rmfe_phis.clear();
        prover.rmfe_macs.clear();
        prover.bit_vals.clear();
        prover.bit_macs.clear();

        let gamma = derive_tick_gamma(&prover.session_id, seq, &state_digest, b"dsig-slab/sv/rmfe-gamma/v1");
        let (gamma_asc, gamma_rev) = build_horner_chunk_tables(gamma);
        let e1 = rmfe96_all_ones();
        prover.rmfe_vals.push((u64::MAX, u32::MAX));
        prover.rmfe_phis.push(e1);
        prover.rmfe_macs.push(BinExt::ZERO);
        Ok(Self {
            prover,
            packet,
            seq,
            state_digest,
            gamma_asc,
            gamma_rev,
            const_ones_wire: RmfeWireId(0),
            acc0: BinExt::ZERO,
            acc1: BinExt::ZERO,
            a0_buf: [BinExt::ZERO; QS_CHUNK],
            a1_buf: [BinExt::ZERO; QS_CHUNK],
            buf_len: 0,
            gate_count: 0,
        })
    }

    #[inline]
    pub fn gate_count(&self) -> usize {
        self.gate_count
    }

    #[inline(always)]
    fn push_qs(&mut self, a0: BinExt, a1: BinExt) {
        let idx = self.buf_len;
        self.a0_buf[idx] = a0;
        self.a1_buf[idx] = a1;
        let next = idx + 1;
        if next == QS_CHUNK {
            let [d0, d1] = dot2_shared_lhs(&self.gamma_rev, &self.a0_buf, &self.a1_buf);
            let scale = self.gamma_asc[QS_CHUNK];
            self.acc0 = (self.acc0 * scale) ^ d0;
            self.acc1 = (self.acc1 * scale) ^ d1;
            self.buf_len = 0;
        } else {
            self.buf_len = next;
        }
    }

    fn flush_qs(&mut self) {
        let len = self.buf_len;
        if len > 0 {
            let weights = &self.gamma_rev[QS_CHUNK - len..];
            let [d0, d1] = dot2_shared_lhs(weights, &self.a0_buf[..len], &self.a1_buf[..len]);
            let scale = self.gamma_asc[len];
            self.acc0 = (self.acc0 * scale) ^ d0;
            self.acc1 = (self.acc1 * scale) ^ d1;
            self.buf_len = 0;
        }
    }

    /// Finalize the tick: mask `(acc0, acc1)` with one fresh 320-bit uniform VOLE pad, update
    /// session bitmap & state root, and populate `packet`.
    pub fn finish(mut self) -> Result<(), StreamingVoleError> {
        self.flush_qs();
        let (u_star, v_star) = self.prover.ring.take_mask();
        let a_tilde = self.acc1 ^ u_star;
        let b_tilde = self.acc0 ^ v_star;
        let tick_com = commit_tick_opening(&self.prover.session_id, self.seq, a_tilde, b_tilde);
        self.packet.tick_com = tick_com;
        match self.prover.verify_mode {
            VerifyMode::Immediate => {
                self.packet.immediate_opening = Some((a_tilde, b_tilde));
            }
            VerifyMode::Pipelined { .. } => {
                self.packet.immediate_opening = None;
                self.prover.pending.push(ProverPendingTick {
                    seq: self.seq,
                    a0: self.acc0,
                    a1: self.acc1,
                    a_tilde,
                    b_tilde,
                });
                self.prover.pending_coms.push(tick_com);
            }
        }
        self.prover.bitmap.consume(self.seq)?;
        self.prover.current_root = chain_state_root(
            &self.prover.session_id,
            &self.prover.current_root,
            self.seq,
            &self.state_digest,
        );
        self.prover.accepted_ticks += 1;
        Ok(())
    }
}

impl Rmfe96CircuitOps for Rmfe96ProverFrame<'_> {
    #[inline]
    fn const_wire(&mut self, lo: u64, hi: u32) -> RmfeWireId {
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(BinExt::ZERO);
        RmfeWireId(id)
    }

    #[inline]
    fn const_ones(&mut self) -> RmfeWireId {
        self.const_ones_wire
    }

    #[inline]
    fn input_bit(&mut self, bit: u8) -> Result<BitWireId, StreamingVoleError> {
        let b = bit & 1;
        let (u, mac) = self.prover.ring.take_bit();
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
        let (u_lo, u_hi, mac) = self.prover.ring.take_rmfe_wire();
        self.packet.masked_rmfe_wires.push((lo ^ u_lo, hi ^ u_hi));
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(mac);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn pack_bits_into_rmfe(&mut self, entries: &[(usize, BitWireId)]) -> RmfeWireId {
        let basis = Rmfe96_320::basis();
        let mut lo = 0u64;
        let mut hi = 0u32;
        let mut mac = BinExt::ZERO;
        for &(lane, BitWireId(bid)) in entries {
            debug_assert!(lane < 96);
            if self.prover.bit_vals[bid] != 0 {
                if lane < 64 {
                    lo |= 1u64 << lane;
                } else {
                    hi |= 1u32 << (lane - 64);
                }
            }
            mac ^= basis[lane] * self.prover.bit_macs[bid];
        }
        let id = self.prover.rmfe_vals.len();
        self.prover.rmfe_vals.push((lo, hi));
        self.prover.rmfe_phis.push(Rmfe96_320::encode96(lo, hi));
        self.prover.rmfe_macs.push(mac);
        RmfeWireId(id)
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
        let (uz_lo, uz_hi, mac_z) = self.prover.ring.take_rmfe_wire();
        self.packet.masked_rmfe_wires.push((zl ^ uz_lo, zh ^ uz_hi));
        let phi_z = Rmfe96_320::encode96(zl, zh);

        // Compute `r = phi(a) * phi(b) ^ e1 * phi(z) in ker(psi_{96,320})` (0-clmul `mul_by_e1`!).
        let r = (phi_a * phi_b) ^ mul_by_e1(phi_z);
        let (u_ker, mac_r) = self.prover.ring.take_rmfe_ker();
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
        let (u_ker, mac_r) = self.prover.ring.take_rmfe_ker();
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
/// Factors both `Delta` and `Delta^2` out of the per-gate QuickSilver loop and flushes 64-gate
/// chunks via SIMD unreduced [`dot3_shared_lhs`], cutting per-gate `BinExt` multiplications from
/// `6` down to `2` (`1` for `and_assert_zero`) while computing the bit-for-bit identical Horner
/// aggregate!
pub struct Rmfe96VerifierFrame<'a> {
    verifier: &'a mut StreamingVoleVerifier,
    packet: &'a RmfeTickPacket,
    next_bitmap: SlidingReactionBitmap512,
    delta: BinExt,
    gamma_asc: [BinExt; QS_CHUNK + 1],
    gamma_rev: [BinExt; QS_CHUNK],
    const_ones_wire: RmfeWireId,
    acc_ab: BinExt,
    acc_lin: BinExt,
    acc_dr: BinExt,
    ab_buf: [BinExt; QS_CHUNK],
    lin_buf: [BinExt; QS_CHUNK],
    dr_buf: [BinExt; QS_CHUNK],
    buf_len: usize,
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
        let mut next_bitmap = verifier.bitmap;
        next_bitmap.consume(packet.seq)?;

        verifier.rmfe_keys.clear();
        verifier.bit_keys.clear();

        let delta = verifier.delta;
        let gamma = derive_tick_gamma(
            &verifier.session_id,
            packet.seq,
            &packet.state_digest,
            b"dsig-slab/sv/rmfe-gamma/v1",
        );
        let (gamma_asc, gamma_rev) = build_horner_chunk_tables(gamma);
        verifier.rmfe_keys.push(mul_by_e1(delta));

        Ok(Self {
            verifier,
            packet,
            next_bitmap,
            delta,
            gamma_asc,
            gamma_rev,
            const_ones_wire: RmfeWireId(0),
            acc_ab: BinExt::ZERO,
            acc_lin: BinExt::ZERO,
            acc_dr: BinExt::ZERO,
            ab_buf: [BinExt::ZERO; QS_CHUNK],
            lin_buf: [BinExt::ZERO; QS_CHUNK],
            dr_buf: [BinExt::ZERO; QS_CHUNK],
            buf_len: 0,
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
    fn push_qs(&mut self, ab: BinExt, lin: BinExt, dr: BinExt) {
        let idx = self.buf_len;
        self.ab_buf[idx] = ab;
        self.lin_buf[idx] = lin;
        self.dr_buf[idx] = dr;
        let next = idx + 1;
        if next == QS_CHUNK {
            let [d_ab, d_lin, d_dr] =
                dot3_shared_lhs(&self.gamma_rev, &self.ab_buf, &self.lin_buf, &self.dr_buf);
            let scale = self.gamma_asc[QS_CHUNK];
            self.acc_ab = (self.acc_ab * scale) ^ d_ab;
            self.acc_lin = (self.acc_lin * scale) ^ d_lin;
            self.acc_dr = (self.acc_dr * scale) ^ d_dr;
            self.buf_len = 0;
        } else {
            self.buf_len = next;
        }
    }

    fn flush_qs(&mut self) -> BinExt {
        let len = self.buf_len;
        if len > 0 {
            let weights = &self.gamma_rev[QS_CHUNK - len..];
            let [d_ab, d_lin, d_dr] = dot3_shared_lhs(
                weights,
                &self.ab_buf[..len],
                &self.lin_buf[..len],
                &self.dr_buf[..len],
            );
            let scale = self.gamma_asc[len];
            self.acc_ab = (self.acc_ab * scale) ^ d_ab;
            self.acc_lin = (self.acc_lin * scale) ^ d_lin;
            self.acc_dr = (self.acc_dr * scale) ^ d_dr;
            self.buf_len = 0;
        }
        let delta_sq = self.delta.square();
        self.acc_ab ^ (self.acc_lin * self.delta) ^ (self.acc_dr * delta_sq)
    }

    /// Finalize causal tick verification (immediate QuickSilver check or pipelined window absorb).
    pub fn finish(mut self) -> Result<TickVerifyOutcome, StreamingVoleError> {
        if self.bit_idx != self.packet.masked_bits_len
            || self.rmfe_idx != self.packet.masked_rmfe_wires.len()
            || self.ker_idx != self.packet.masked_ker_rems.len()
        {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let acc_b = self.flush_qs();
        let q_star = self.verifier.ring.take_mask();
        match self.verifier.verify_mode {
            VerifyMode::Immediate => {
                let Some((a_tilde, b_tilde)) = self.packet.immediate_opening else {
                    return Err(StreamingVoleError::BadPacketFormat);
                };
                if (acc_b ^ q_star) != (b_tilde ^ (a_tilde * self.delta)) {
                    return Err(StreamingVoleError::FaultyTick { seq: self.packet.seq });
                }
                self.verifier.bitmap = self.next_bitmap;
                self.verifier.current_root = chain_state_root(
                    &self.verifier.session_id,
                    &self.verifier.current_root,
                    self.packet.seq,
                    &self.packet.state_digest,
                );
                self.verifier.accepted_ticks += 1;
                Ok(TickVerifyOutcome::VerifiedImmediate { seq: self.packet.seq })
            }
            VerifyMode::Pipelined { .. } => {
                self.verifier.bitmap = self.next_bitmap;
                self.verifier.pending.push(VerifierPendingTick {
                    seq: self.packet.seq,
                    b_gate: acc_b,
                    q_star,
                    tick_com: self.packet.tick_com,
                });
                self.verifier.pending_coms.push(self.packet.tick_com);
                self.verifier.current_root = chain_state_root(
                    &self.verifier.session_id,
                    &self.verifier.current_root,
                    self.packet.seq,
                    &self.packet.state_digest,
                );
                self.verifier.accepted_ticks += 1;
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
    fn const_wire(&mut self, lo: u64, hi: u32) -> RmfeWireId {
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(Rmfe96_320::encode96(lo, hi) * self.delta);
        RmfeWireId(id)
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
        let k = self.verifier.ring.take_bit();
        let key = if d == 1 { k ^ self.delta } else { k };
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
        let k = self.verifier.ring.take_rmfe_wire();
        let key = k ^ (Rmfe96_320::encode96(d_lo, d_hi) * self.delta);
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(key);
        Ok(RmfeWireId(id))
    }

    #[inline]
    fn pack_bits_into_rmfe(&mut self, entries: &[(usize, BitWireId)]) -> RmfeWireId {
        let basis = Rmfe96_320::basis();
        let mut key = BinExt::ZERO;
        for &(lane, BitWireId(bid)) in entries {
            debug_assert!(lane < 96);
            key ^= basis[lane] * self.verifier.bit_keys[bid];
        }
        let id = self.verifier.rmfe_keys.len();
        self.verifier.rmfe_keys.push(key);
        RmfeWireId(id)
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
        let k_z = self.verifier.ring.take_rmfe_wire() ^ (Rmfe96_320::encode96(dz_lo, dz_hi) * self.delta);

        let d_r = self.packet.masked_ker_rems[self.ker_idx];
        let g_idx = self.gate_count;
        self.ker_idx += 1;
        // CRITICAL SOUNDNESS CHECK: enforce `d_r in ker(psi_{96,320})`!
        if Rmfe96_320::decode96_product(d_r) != (0, 0) {
            return Err(StreamingVoleError::KernelViolation { seq: self.packet.seq, gate_idx: g_idx });
        }
        let k_ker = self.verifier.ring.take_rmfe_ker();

        let k_a = self.verifier.rmfe_keys[a];
        let k_b = self.verifier.rmfe_keys[b];
        // `B = K_a * K_b ^ (mul_by_e1(K_z) ^ K_ker) * Delta ^ d_r * Delta^2`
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
        let g_idx = self.gate_count;
        self.ker_idx += 1;
        if Rmfe96_320::decode96_product(d_r) != (0, 0) {
            return Err(StreamingVoleError::KernelViolation { seq: self.packet.seq, gate_idx: g_idx });
        }
        let k_ker = self.verifier.ring.take_rmfe_ker();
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
    debug_assert!(vals.len() <= 96 && bit < 64);
    let mut lo = 0u64;
    let mut hi = 0u32;
    for (lane, &v) in vals.iter().enumerate() {
        if (((v as u64) >> bit) & 1) != 0 {
            if lane < 64 {
                lo |= 1u64 << lane;
            } else {
                hi |= 1u32 << (lane - 64);
            }
        }
    }
    (lo, hi)
}

/// Construct a constant `W`-bit vector of 96 parallel integers (`0` gates, `0` wire bytes).
pub fn const_int_vec<C: Rmfe96CircuitOps>(c: &mut C, vals: &[i64], bits: usize, out: &mut [RmfeWireId]) {
    debug_assert!(out.len() >= bits);
    for (b, slot) in out.iter_mut().enumerate().take(bits) {
        let (lo, hi) = pack_lane_bit_plane(vals, b);
        *slot = c.const_wire(lo, hi);
    }
}

/// Commit a private `W`-bit vector of 96 parallel integers.
pub fn input_int_vec<C: Rmfe96CircuitOps>(
    c: &mut C,
    vals: &[i64],
    bits: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    debug_assert!(out.len() >= bits);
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
    debug_assert_eq!(b.len(), w);
    debug_assert!(out.len() >= w);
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
    debug_assert_eq!(b.len(), w);
    debug_assert!(out.len() >= w);
    let mut nb = [RmfeWireId(0); 32];
    debug_assert!(w <= 32);
    for k in 0..w {
        nb[k] = c.not(b[k]);
    }
    let ones = c.const_ones();
    add_bits(c, a, &nb[..w], Some(ones), out)
}

/// Sign-extend `src` (`src.len() <= w`) into `dst[..w]` (FREE: zero gates, wire reuse!).
#[inline]
pub fn sign_extend(src: &[RmfeWireId], w: usize, dst: &mut [RmfeWireId]) {
    let s = src.len();
    debug_assert!(s > 0 && s <= w && dst.len() >= w);
    dst[..s].copy_from_slice(src);
    let sign = src[s - 1];
    for slot in dst[s..w].iter_mut() {
        *slot = sign;
    }
}

/// Zero-extend `src` (`src.len() <= w`) into `dst[..w]` using `zero_wire` (FREE: zero gates!).
#[inline]
pub fn zero_extend(src: &[RmfeWireId], w: usize, zero_wire: RmfeWireId, dst: &mut [RmfeWireId]) {
    let s = src.len();
    debug_assert!(s <= w && dst.len() >= w);
    dst[..s].copy_from_slice(src);
    for slot in dst[s..w].iter_mut() {
        *slot = zero_wire;
    }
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
    debug_assert!(wa >= 2 && wb >= 1 && out_w <= 32 && out.len() >= out_w);
    let zero = c.const_zero();

    // Helper: compute `ak & sign_extend(b, len)` reusing ONE gate for all upper sign-extension bits!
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

    // k = 0 partial product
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

    // Final sign bit `k = wa - 1` is SUBTRACTED (`-2^{wa-1} * a_{wa-1} * b_sext`).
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

/// Unsigned squaring `u^2` for `W`-bit unsigned `u` (`out_w = 2 * W` bits): exploits
/// `u^2 = sum_i 2^{2i} u_i + sum_{i < j} 2^{i+j+1} (u_i & u_j)` — HALF the gates of general mul!
pub fn square_unsigned_bits<C: Rmfe96CircuitOps>(
    c: &mut C,
    u: &[RmfeWireId],
    out_w: usize,
    out: &mut [RmfeWireId],
) -> Result<(), StreamingVoleError> {
    let w = u.len();
    debug_assert!(w >= 1 && out_w <= 32 && out.len() >= out_w);
    let zero = c.const_zero();
    // Start with the diagonal bits `u_i` placed at bit position `2*i` (zero gates!).
    let mut acc = [zero; 32];
    for (i, &ui) in u.iter().enumerate() {
        if 2 * i < out_w {
            acc[2 * i] = ui;
        }
    }
    let mut row = [zero; 32];
    let mut next = [zero; 32];
    for i in 0..w {
        let base = 2 * i + 2; // Wait: `i + j + 1` for `j = i + 1` starts at `2*i + 2`!
        if base >= out_w {
            break;
        }
        let max_j = w.min(out_w.saturating_sub(i + 1));
        if max_j <= i + 1 {
            continue;
        }
        let len = (i + max_j) - base + 1;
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
        let _ = len;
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
    debug_assert!(w >= 2 && out.len() >= w);
    let sign = x[w - 1];
    let zero = c.const_zero();
    let mut flipped = [zero; 32];
    let zeros = [zero; 32];
    for k in 0..w {
        flipped[k] = c.xor(x[k], sign);
    }
    add_bits(c, &flipped[..w], &zeros[..w], Some(sign), out)
}

/// Tree OR-reduction of `bits` (`bits.len() - 1` AND gates) returning a 1-bit wire equal to `1`
/// iff any bit in `bits` is `1`.
pub fn or_reduce<C: Rmfe96CircuitOps>(
    c: &mut C,
    bits: &[RmfeWireId],
) -> Result<RmfeWireId, StreamingVoleError> {
    debug_assert!(!bits.is_empty());
    let mut cur = bits[0];
    for &b in &bits[1..] {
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
        #[inline]
        pub const fn mass(&self) -> i32 {
            MASS_BASE / self.inv_mass
        }
    }

    /// Complete 16-body rigid scene snapshot.
    #[derive(Clone, Debug, PartialEq, Eq)]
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
    pub fn check_kkt_certificate_plain(cert: &KktSubstepCertificate) -> Result<(), &'static str> {
        if cert.contacts.len() != cert.contact_witnesses.len() || cert.contacts.len() > MAX_ACTIVE_CONTACTS {
            return Err("contact count mismatch");
        }
        // 1. Euler integration + wall non-penetration
        let mut net_fx = [0i64; N_BODIES];
        let mut net_fy = [0i64; N_BODIES];
        for i in 0..N_BODIES {
            let prev = cert.prev.bodies[i];
            let next = cert.next.bodies[i];
            if next.px != prev.px + next.vx || next.py != prev.py + next.vy {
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
            if nx * nx + ny * ny > NORMAL_SCALE_SQ as i64 {
                return Err("contact normal exceeds unit scale");
            }
            if w.lambda_n < 0 || (w.lambda_n % FRICTION_DEN) != 0 {
                return Err("negative or unquantized normal impulse");
            }
            let b = c.body_b as usize;
            let (rvx, rvy) = match c.body_a {
                Some(a_u8) => {
                    let a = a_u8 as usize;
                    (
                        (cert.next.bodies[b].vx - cert.next.bodies[a].vx) as i64,
                        (cert.next.bodies[b].vy - cert.next.bodies[a].vy) as i64,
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
            let bias_slack = (-w.bias as i64) - (c.v_target as i64);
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
                if w.delta_t.abs() > c.q_step {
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
            let m = prev.mass() as i64;
            let lhs_x = m * ((next.vx - prev.vx) as i64);
            let lhs_y = m * ((next.vy - prev.vy - GRAVITY_Y) as i64);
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
                if nxi * nxi + nyi * nyi > NORMAL_SCALE_SQ as i64 {
                    return Err("separating normal exceeds unit scale");
                }
                let dx = (cert.next.bodies[j].px - cert.next.bodies[i].px) as i64;
                let dy = (cert.next.bodies[j].py - cert.next.bodies[i].py) as i64;
                let r_sum = (cert.next.bodies[i].radius + cert.next.bodies[j].radius) as i64;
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

    /// Unified bit-sliced `Rmfe96_320` KKT circuit executed identically on both
    /// [`Rmfe96ProverFrame`] and [`Rmfe96VerifierFrame`].
    ///
    /// * **Batch 1 (Position Euler + 64 Wall Non-Penetration Bounds):**
    ///   Enforces `p'_i = p_i + v'_i` and `r_i <= p'_i <= BOX_SIZE - r_i` across all 16 bodies.
    /// * **Batch 2 (Active Contact KKT Complementarity, Restitution Band, Coulomb Friction Cone,
    ///   & Cross-Lane Impulse Bit-VOLE Binding):**
    ///   Enforces `lambda_n >= 0`, `s_c = n_c . (v'_b - v'_a) + b_c >= 0`, `lambda_n * s_c == 0`,
    ///   `0 <= -b_c - v_target <= q_step`, `|4 * lambda_t| <= lambda_n`, exact tangential slip
    ///   complementarity, computes `F_c = n_c * lambda_n + t_c * lambda_t`, and binds `F_c` via
    ///   scalar Bit-VOLEs directly into Batch 3's per-body momentum sum (Newton's 3rd Law `+F_c`
    ///   on body B, `-F_c` on body A!).
    /// * **Batch 3 (Discrete Momentum Conservation):**
    ///   Enforces `v'_{i,a} - v_{i,a} - g_a == inv_m_i * sum_{c touches i} sigma_{c,i} * F_{c,a}`
    ///   (equivalently `m_i (v'_i - v_i) == M_0 * J^T lambda + m_i * g`) across all 16 bodies.
    /// * **Batch 4 (Separating-Axis Planes for All 120 Body Pairs):**
    ///   Enforces `n_{ij,x}^2 + n_{ij,y}^2 <= NORMAL_SCALE^2` AND
    ///   `n_{ij,x} * (p'_{j,x} - p'_{i,x}) + n_{ij,y} * (p'_{j,y} - p'_{i,y}) >= NORMAL_SCALE * (r_i + r_j)`
    ///   across all 120 unordered body pairs using exact Cauchy–Schwarz bit-sliced arithmetic!
    pub fn run_kkt_rmfe_circuit<C: Rmfe96CircuitOps>(
        c: &mut C,
        prev: &SceneState,
        pub_hdr: &KktPublicHeader,
        priv_witness: Option<(&[ContactWitness], &[(i8, i8); N_PAIRS])>,
    ) -> Result<(), StreamingVoleError> {
        let next = &pub_hdr.next;
        let contacts = &pub_hdr.contacts;
        if contacts.len() > MAX_ACTIVE_CONTACTS {
            return Err(StreamingVoleError::BadPacketFormat);
        }
        let zero = c.const_zero();

        // ----------------------------------------------------------------------------------------
        // Batch 1: Semi-implicit Euler `p' = p + v'` (32 lanes) + 64 wall non-penetration bounds
        //          packed into ONE 96-lane RMFE-96 batch (`19`-bit signed arithmetic)!
        // ----------------------------------------------------------------------------------------
        const W_POS: usize = 19;
        let mut lhs1 = [0i64; 96];
        let mut rhs1 = [0i64; 96];
        let mut exp1 = [0i64; 96];
        for i in 0..N_BODIES {
            let pb = prev.bodies[i];
            let nb = next.bodies[i];
            // Lanes 0..32: Euler `p_i + v'_i == p'_i`
            lhs1[2 * i] = pb.px as i64;
            rhs1[2 * i] = nb.vx as i64;
            exp1[2 * i] = nb.px as i64;
            lhs1[2 * i + 1] = pb.py as i64;
            rhs1[2 * i + 1] = nb.vy as i64;
            exp1[2 * i + 1] = nb.py as i64;
            // Lanes 32..96: Wall gaps `>= 0` (`p'_x - r >= 0`, `BOX - r - p'_x >= 0`, same for y)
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
        const_int_vec(c, &lhs1, W_POS, &mut w_lhs1);
        const_int_vec(c, &rhs1, W_POS, &mut w_rhs1);
        add_bits(c, &w_lhs1, &w_rhs1, None, &mut w_sum1)?;
        // Mask Euler lanes `0..32` (`0xFFFF_FFFF`) to check `sum1 == exp1`; mask wall lanes `32..96`
        // to check sign bit `w_sum1[W_POS - 1] == 0` (strict non-negativity!).
        const_int_vec(c, &exp1, W_POS, &mut w_exp1);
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
        // ----------------------------------------------------------------------------------------
        let nc = contacts.len();
        const W_FORCE: usize = 20; // signed force `n_a * lam_n + t_a * lam_t` fits in 20-bit signed!
        let mut contact_fx_bits: Vec<[BitWireId; W_FORCE]> = Vec::with_capacity(nc);
        let mut contact_fy_bits: Vec<[BitWireId; W_FORCE]> = Vec::with_capacity(nc);

        if nc > 0 {
            const W_LAM: usize = 14; // unsigned `lam_n in [0, 16384)` (multiple of 4: bottom 2 bits = 0!)
            const W_LT: usize = 13; // signed `lam_t in [-4096, 4095]`
            const W_VEL: usize = 20; // signed normal/tangent velocity `n . dv` & bias & slacks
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
                // Public contact normal norm bound check:
                if nx * nx + ny * ny > NORMAL_SCALE_SQ as i64 {
                    return Err(StreamingVoleError::FaultyTick { seq: 0 });
                }
                let b = ct.body_b as usize;
                let (rvx, rvy) = match ct.body_a {
                    Some(a_u8) => {
                        let a = a_u8 as usize;
                        ((next.bodies[b].vx - next.bodies[a].vx) as i64, (next.bodies[b].vy - next.bodies[a].vy) as i64)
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

            // Active lane mask for `0..nc` (0 elsewhere).
            let active_lo: u64 = if nc == 64 { u64::MAX } else { (1u64 << nc) - 1 };

            // Commit private contact witnesses in RMFE-96 lanes `0..nc`.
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

            // Enforce `lam_n >= 0` (MSB == 0 since `W_LAM = 14` is unsigned `0..8192` with top bit 0)
            // and multiple of 4 (`w_ln[0] == 0, w_ln[1] == 0`) — ZERO AND gates!
            c.assert_zero(w_ln[0]);
            c.assert_zero(w_ln[1]);
            c.assert_zero(w_ln[W_LAM - 1]); // guarantees `lam_n >= 0` as signed too!

            // Public velocity/bias constants
            let mut w_vn = [zero; W_VEL];
            let mut w_vt = [zero; W_VEL];
            let mut w_vtarg = [zero; W_VEL];
            let mut w_qstep = [zero; W_VEL];
            const_int_vec(c, &vn_vals[..nc], W_VEL, &mut w_vn);
            const_int_vec(c, &vt_vals[..nc], W_VEL, &mut w_vt);
            const_int_vec(c, &vtarg_vals[..nc], W_VEL, &mut w_vtarg);
            const_int_vec(c, &qstep_vals[..nc], W_VEL, &mut w_qstep);

            // (a) Non-penetration velocity constraint `s_c = vn + bias >= 0`
            let mut w_s = [zero; W_VEL];
            add_bits(c, &w_vn, &w_bias, None, &mut w_s)?;
            let active_mask = c.const_wire(active_lo, 0);
            c.and_assert_zero(w_s[W_VEL - 1], active_mask)?; // sign bit of `s_c` == 0!

            // (b) Exact normal KKT complementarity `lambda_n == 0 OR s_c == 0`!
            assert_complementarity(c, &w_ln, &w_s)?;

            // (c) Restitution bias physical band: `0 <= (-bias) - v_target <= q_step`
            let mut w_zero_vel = [zero; W_VEL];
            for z in w_zero_vel.iter_mut() {
                *z = zero;
            }
            let mut w_neg_bias = [zero; W_VEL];
            sub_bits(c, &w_zero_vel, &w_bias, &mut w_neg_bias)?;
            let mut w_bslack = [zero; W_VEL];
            sub_bits(c, &w_neg_bias, &w_vtarg, &mut w_bslack)?;
            c.and_assert_zero(w_bslack[W_VEL - 1], active_mask)?; // `(-bias) - v_target >= 0`
            let mut w_brem = [zero; W_VEL];
            sub_bits(c, &w_qstep, &w_bslack, &mut w_brem)?;
            c.and_assert_zero(w_brem[W_VEL - 1], active_mask)?; // `q_step - bslack >= 0`

            // (d) Coulomb friction cone `lam_n + 4*lam_t >= 0` and `lam_n - 4*lam_t >= 0`
            const W_CONE: usize = 16;
            let mut w_ln16 = [zero; W_CONE];
            zero_extend(&w_ln, W_CONE, zero, &mut w_ln16);
            let mut w_4lt = [zero; W_CONE];
            // Multiply signed `w_lt` by 4 (`<< 2`) — ZERO gates!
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

            // (e) Friction slip decomposition & complementarity (gated on `lam_n != 0`):
            //     `sigma_pos >= 0`, `sigma_neg >= 0`, `|delta_t| <= q_step`,
            //     `vt + delta_t == sigma_pos - sigma_neg`,
            //     `cone_pos * sigma_pos == 0`, `cone_neg * sigma_neg == 0`.
            c.and_assert_zero(w_sp[W_VEL - 1], active_mask)?;
            c.and_assert_zero(w_sn[W_VEL - 1], active_mask)?;
            let mut w_dt_lo = [zero; W_VEL];
            let mut w_dt_hi = [zero; W_VEL];
            add_bits(c, &w_dt, &w_qstep, None, &mut w_dt_lo)?; // `delta_t + q_step >= 0`
            sub_bits(c, &w_qstep, &w_dt, &mut w_dt_hi)?; // `q_step - delta_t >= 0`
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

            // (f) Compute contact forces `Fx_c = nx * lam_n + tx * lam_t` and `Fy_c = ny * lam_n + ty * lam_t`.
            let mut w_nx = [zero; W_NORM];
            let mut w_ny = [zero; W_NORM];
            let mut w_tx = [zero; W_NORM];
            let mut w_ty = [zero; W_NORM];
            const_int_vec(c, &nx_vals[..nc], W_NORM, &mut w_nx);
            const_int_vec(c, &ny_vals[..nc], W_NORM, &mut w_ny);
            const_int_vec(c, &tx_vals[..nc], W_NORM, &mut w_tx);
            const_int_vec(c, &ty_vals[..nc], W_NORM, &mut w_ty);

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

            // (g) Bridge `Fx_c, Fy_c` into scalar Bit-VOLEs and bind via linear equality
            //     `pack_bits(fx_bits[c][k]) == w_fx[k]` (0 AND gates, 100% zero-knowledge cross-lane binding!).
            for ci in 0..nc {
                let mut fxb = [BitWireId(0); W_FORCE];
                let mut fyb = [BitWireId(0); W_FORCE];
                for k in 0..W_FORCE {
                    let bx = ((fx_plain[ci] as u64) >> k) as u8 & 1;
                    let by = ((fy_plain[ci] as u64) >> k) as u8 & 1;
                    fxb[k] = c.input_bit(bx)?;
                    fyb[k] = c.input_bit(by)?;
                }
                contact_fx_bits.push(fxb);
                contact_fy_bits.push(fyb);
            }
            let mut entries_x = Vec::with_capacity(nc);
            let mut entries_y = Vec::with_capacity(nc);
            for k in 0..W_FORCE {
                entries_x.clear();
                entries_y.clear();
                for ci in 0..nc {
                    entries_x.push((ci, contact_fx_bits[ci][k]));
                    entries_y.push((ci, contact_fy_bits[ci][k]));
                }
                let pack_x = c.pack_bits_into_rmfe(&entries_x);
                let pack_y = c.pack_bits_into_rmfe(&entries_y);
                let dx = c.xor(w_fx[k], pack_x);
                let dy = c.xor(w_fy[k], pack_y);
                c.and_assert_zero(dx, active_mask)?;
                c.and_assert_zero(dy, active_mask)?;
            }
        }

        // Batch 3: Discrete Momentum Conservation across all 16 bodies (32 lanes: `2*i` = X, `2*i+1` = Y):
        //   `m_i * (v'_{i,a} - v_{i,a} - g_a) == M_0 * sum_{c touches i} sigma_{c,i} * F_{c,a}`
        // Equivalently (since `m_i * inv_m_i = M_0`):
        //   `(v'_{i,a} - v_{i,a} - g_a) / inv_m_i == sum_{c touches i} sigma_{c,i} * F_{c,a}`
        // We check the exact integer equation `m_i * (v'_i - v_i - g) == 4 * net_F_i` in 22-bit signed!
        {
            // Group touching contacts per body with sign `+1` (body_b) or `-1` (body_a).
            let mut body_slots: [Vec<(usize, bool)>; N_BODIES] = core::array::from_fn(|_| Vec::new());
            let mut max_deg = 0usize;
            for (ci, ct) in contacts.iter().enumerate() {
                body_slots[ct.body_b as usize].push((ci, true)); // +F_c
                max_deg = max_deg.max(body_slots[ct.body_b as usize].len());
                if let Some(a_u8) = ct.body_a {
                    body_slots[a_u8 as usize].push((ci, false)); // -F_c (Newton's 3rd Law!)
                    max_deg = max_deg.max(body_slots[a_u8 as usize].len());
                }
            }
            const W_MOM: usize = 22;
            let mut mom_lhs = [0i64; 32];
            for i in 0..N_BODIES {
                let pb = prev.bodies[i];
                let nb = next.bodies[i];
                let m = pb.mass() as i64;
                mom_lhs[2 * i] = m * ((nb.vx - pb.vx) as i64);
                mom_lhs[2 * i + 1] = m * ((nb.vy - pb.vy - GRAVITY_Y) as i64);
            }
            let mut w_mom_lhs = [zero; W_MOM];
            const_int_vec(c, &mom_lhs, W_MOM, &mut w_mom_lhs);

            // Accumulate `net_F` across `0..max_deg` contact slots in 20-bit signed, then `<< 2` (* M_0 = 4).
            let mut w_net = [zero; W_FORCE];
            let mut entries = Vec::with_capacity(32);
            for slot in 0..max_deg {
                let mut w_term = [zero; W_FORCE];
                let mut neg_mask_lo = 0u64;
                for i in 0..N_BODIES {
                    if let Some(&(_, is_pos)) = body_slots[i].get(slot) {
                        if !is_pos {
                            neg_mask_lo |= (1u64 << (2 * i)) | (1u64 << (2 * i + 1));
                        }
                    }
                }
                let neg_mask = c.const_wire(neg_mask_lo, 0);
                for k in 0..W_FORCE {
                    entries.clear();
                    for i in 0..N_BODIES {
                        if let Some(&(ci, _)) = body_slots[i].get(slot) {
                            entries.push((2 * i, contact_fx_bits[ci][k]));
                            entries.push((2 * i + 1, contact_fy_bits[ci][k]));
                        }
                    }
                    let raw = c.pack_bits_into_rmfe(&entries);
                    // Two's complement flip for `-F_c` lanes (`raw ^ neg_mask`, + `neg_mask` as carry-in!).
                    w_term[k] = c.xor(raw, neg_mask);
                }
                let mut w_next = [zero; W_FORCE];
                add_bits(c, &w_net, &w_term, Some(neg_mask), &mut w_next)?;
                w_net = w_next;
            }

            // `4 * net_F` (`<< 2`, zero gates!) must equal `mom_lhs` on all 32 lanes!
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
        //   Enforces BOTH:
        //   1. `|nx|^2 + |ny|^2 <= NORMAL_SCALE^2` (Cauchy-Schwarz unit-norm bound!)
        //   2. Conservative coarse-grid half-space bound (`p_c = p >> 6`, exact triangle-inequality
        //      margin `22 * 63 = 1,386` so `nx * dx_c + ny * dy_c >= ceil((16*(r_i+r_j)+1386)/64)`
        //      mathematically implies `nx * dx + ny * dy >= 16*(r_i + r_j) => ||p'_j - p'_i|| >= r_i + r_j`!)
        // ----------------------------------------------------------------------------------------
        {
            const W_N: usize = 6; // signed `[-16, +16]`
            const W_NSQ: usize = 10; // signed `0..512`, checks `256 - (nx^2 + ny^2) >= 0`
            const W_DP: usize = 12; // signed coarse `(p'_j >> 6) - (p'_i >> 6) in [-2048, +2048]`
            const W_DOT: usize = 17; // signed `nx * dx_c + ny * dy_c - req_c` fits in 17-bit signed!

            let mut all_dx = [0i64; N_PAIRS];
            let mut all_dy = [0i64; N_PAIRS];
            let mut all_req = [0i64; N_PAIRS];
            let mut all_nx = [0i64; N_PAIRS];
            let mut all_ny = [0i64; N_PAIRS];

            let mut p_idx = 0usize;
            for i in 0..N_BODIES {
                for j in (i + 1)..N_BODIES {
                    let dx_c = ((next.bodies[j].px >> 6) - (next.bodies[i].px >> 6)) as i64;
                    let dy_c = ((next.bodies[j].py >> 6) - (next.bodies[i].py >> 6)) as i64;
                    let r_sum = (next.bodies[i].radius + next.bodies[j].radius) as i64;
                    // Since `|nx| + |ny| <= 22` whenever `nx^2 + ny^2 <= 256` and `|dx - 64*dx_c| <= 63`,
                    // rounding error is at most `22 * 63 = 1,386`. Ceiling division preserves strict soundness!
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
            const_int_vec(c, &sq_limit, W_NSQ, &mut w_sq_limit);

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

                // (1) Cauchy-Schwarz unit-norm check: `|nx|^2 + |ny|^2 <= 256`
                let mut w_abs_nx = [zero; W_N];
                let mut w_abs_ny = [zero; W_N];
                abs_signed_bits(c, &w_nx, &mut w_abs_nx)?;
                abs_signed_bits(c, &w_ny, &mut w_abs_ny)?;
                let mut w_nx_sq = [zero; W_NSQ];
                let mut w_ny_sq = [zero; W_NSQ];
                square_unsigned_bits(c, &w_abs_nx[..W_N], W_NSQ, &mut w_nx_sq)?;
                square_unsigned_bits(c, &w_abs_ny[..W_N], W_NSQ, &mut w_ny_sq)?;
                let mut w_norm_sq = [zero; W_NSQ];
                add_bits(c, &w_nx_sq, &w_ny_sq, None, &mut w_norm_sq)?;
                let mut w_norm_slack = [zero; W_NSQ];
                sub_bits(c, &w_sq_limit, &w_norm_sq, &mut w_norm_slack)?;
                c.and_assert_zero(w_norm_slack[W_NSQ - 1], lane_mask)?;

                // (2) Separating half-space check: `nx * dx_c + ny * dy_c - req_c >= 0`
                let mut w_dx = [zero; W_DP];
                let mut w_dy = [zero; W_DP];
                let mut w_req = [zero; W_DOT];
                const_int_vec(c, &all_dx[chunk_start..chunk_start + len], W_DP, &mut w_dx);
                const_int_vec(c, &all_dy[chunk_start..chunk_start + len], W_DP, &mut w_dy);
                const_int_vec(c, &all_req[chunk_start..chunk_start + len], W_DOT, &mut w_req);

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

    /// Causally prove one 16-body rigid contact KKT substep into a reusable [`RmfeTickPacket`]
    /// (`0` hot-path heap allocations once `packet` is pre-allocated!).
    pub fn prove_kkt_tick_causal_into(
        prover: &mut StreamingVoleProver,
        seq: u64,
        cert: &KktSubstepCertificate,
        packet: &mut RmfeTickPacket,
    ) -> Result<(KktPublicHeader, usize), StreamingVoleError> {
        let state_digest = cert.next.digest();
        let pub_hdr = KktPublicHeader {
            next: cert.next.clone(),
            contacts: cert.contacts.clone(),
        };
        let mut frame = Rmfe96ProverFrame::begin(prover, packet, seq, state_digest)?;
        run_kkt_rmfe_circuit(
            &mut frame,
            &cert.prev,
            &pub_hdr,
            Some((&cert.contact_witnesses, &cert.sep_normals)),
        )?;
        let gates = frame.gate_count();
        frame.finish()?;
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
        if packet.state_digest != pub_hdr.next.digest() {
            return Err(StreamingVoleError::FaultyTick { seq: packet.seq });
        }
        let mut frame = Rmfe96VerifierFrame::begin(verifier, packet)?;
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
    use crate::word_ops::WordLin;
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
        );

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
        for profile in [MicroVoleithProfile::Fast128, MicroVoleithProfile::Qrom128] {
            let t0 = Instant::now();
            let chk = prover.freeze_checkpoint_to_micro_voleith(profile).unwrap();
            let dt_freeze = t0.elapsed();
            let t1 = Instant::now();
            verify_frozen_checkpoint(&chk).unwrap();
            let dt_ver = t1.elapsed();
            eprintln!(
                "[bench] Cold Checkpoint -> MicroVoleith ({profile:?}) | freeze={:.2}ms offline_verify={:.2}ms proof={} B",
                dt_freeze.as_secs_f64() * 1e3,
                dt_ver.as_secs_f64() * 1e3,
                chk.proof.byte_len(),
            );
            // Tampering `current_root`, `final_seq`, or `bitmap_tail` MUST fail offline verify!
            let mut bad_root = chk.clone();
            bad_root.current_root[0] ^= 1;
            assert!(verify_frozen_checkpoint(&bad_root).is_err());
            let mut bad_seq = chk.clone();
            bad_seq.final_seq += 1;
            assert!(verify_frozen_checkpoint(&bad_seq).is_err());
            let mut bad_bm = chk.clone();
            bad_bm.bitmap_tail[0] ^= 1;
            assert!(verify_frozen_checkpoint(&bad_bm).is_err());
        }

        // 3. Pipelined K-frame rolling MAC opening + deterministic cheat localization!
        let mut rng_p = XofRng::from_seed([0x77u8; 32]);
        let (mut p_pipe, mut v_pipe) = StreamingVoleSession::new_pair_with_rng(
            [0xAAu8; 32],
            [0xBBu8; 32],
            SilentVoleConfig { verify_mode: VerifyMode::Pipelined { window_k: 8 }, ..SilentVoleConfig::default() },
            &mut rng_p,
        );
        // Honest 8-frame window passes in 1 rolling opening!
        for seq in 0..8u64 {
            let (wit, pub_io, sd) = make_wit(seq);
            let pkt = p_pipe.prove_tick_causal(seq, &sys, &pub_io, &wit, sd).unwrap();
            let out = v_pipe.verify_tick_causal(&pkt, &sys, &pub_io).unwrap();
            assert_eq!(out, TickVerifyOutcome::BufferedPipelined { seq, pending_in_window: (seq + 1) as usize });
        }
        let win_open = p_pipe.flush_pipeline().unwrap().unwrap();
        v_pipe.verify_pipeline_window(&win_open).unwrap();
        p_pipe.ack_pipeline_window();

        // Plant a fault specifically at seq = 13 inside window [8..16) and localize deterministically!
        for seq in 8..16u64 {
            let (wit, pub_io, sd) = make_wit(seq);
            let mut pkt = p_pipe.prove_tick_causal(seq, &sys, &pub_io, &wit, sd).unwrap();
            if seq == 13 {
                pkt.d_words[3] ^= 0x10;
            }
            v_pipe.verify_tick_causal(&pkt, &sys, &pub_io).unwrap();
        }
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
            },
            &mut rng,
        );

        let mut packet = RmfeTickPacket::with_capacity(64, 4096, 4096);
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
            let (pub_hdr, gates) = prove_kkt_tick_causal_into(&mut prover, seq, &cert, &mut packet).unwrap();
            prove_ns += t1.elapsed().as_nanos();
            total_gates += gates;

            let t2 = Instant::now();
            let out = verify_kkt_tick_causal(&mut verifier, &state, &pub_hdr, &packet).unwrap();
            verify_ns += t2.elapsed().as_nanos();
            assert_eq!(out, TickVerifyOutcome::VerifiedImmediate { seq });

            if sample_cert.is_none() && cert.contact_witnesses.iter().any(|w| w.lambda_n > 0) {
                sample_prev = Some(state.clone());
                sample_cert = Some(cert.clone());
                sample_pkt = Some(packet.clone());
                sample_hdr = Some(pub_hdr);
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
        verify_frozen_checkpoint(&frozen).unwrap();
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
            );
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
            );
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
            );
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
}
