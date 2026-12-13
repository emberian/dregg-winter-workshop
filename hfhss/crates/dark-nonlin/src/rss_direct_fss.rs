//! Single-traversal 3PC direct-to-RSS GGM DPF/DCF (`arXiv:2612.16294` + `Z_3`-control zero-sum
//! replicated leaves), stitched 7-round dealer-free DPF keygen (`ePrint 2026/3170`), and `VeriFSS`
//! constant-size linear-sketch batch verification (`ePrint 2026/1697`) with binary multilinear
//! degree-2 ZK-sumcheck and distributed 3PC RSS accumulation (`< 2^-120` soundness).
//!
//! ## 1. Single-Traversal Direct-to-RSS 3PC DPF & DCF
//! Rather than evaluating a 2-party FSS and running an interactive reshare round (`Freshare`) to
//! obtain `(2, 3)` replicated secret shares `(y_i, y_{i+1})`, all three parties traverse a single
//! `TurboSHAKE128` GGM tree maintaining a role-invariant `Z_3` control state `c_b in {0, 1, 2}`:
//! - Off-path (`x != alpha` / after first divergence): all three parties converge to the identical
//!   seed and identical control ID `(s, c)`.
//! - On-path (`x == alpha` / along `alpha`): the three parties hold independent pseudorandom seeds
//!   and a permutation of `{0, 1, 2}` as their control IDs.
//! - At each leaf (and at each DCF level), seeds expand into zero-sum triples `(g_0, g_1, -(g_0+g_1))`
//!   in `R^3` (`R in {M61 = 2^61 - 1, Z_{2^64}}`), corrected by three zero-sum correction words
//!   indexed by `c_b in {0, 1, 2}`.
//!   - Off-path: identical `(s, c)` produces identical zero-sum triples, so every party outputs
//!     mutually consistent `(2, 3)` RSS shares `(v_b, v_{b+1})` summing to `0`.
//!   - On-path: the distinct IDs `(c_0, c_1, c_2)` independently snap each party's `(y_b, y_{b+1})`
//!     to a fresh random `(2, 3)` RSS sharing `(y^*_0, y^*_1, y^*_2)` of the payload `beta`, with
//!     zero division-by-2 bias, zero `Q = 2M` ring extension, and **0 post-eval reshare bytes**.
//!   - Because `Z_3` control trits are uniform in `{0, 1, 2}` and every level/leaf correction word
//!     is masked by unknown uniform outputs of the other two parties (and by a fresh random RSS
//!     splitting of the payload), any single party's complete view is independent of `(alpha, beta)`.
//!
//! ## 2. Stitched 7-Round Dealer-Free DPF Keygen (`ePrint 2026/3170`, §4.2 & App. A)
//! Splits a depth-`n` GGM tree at `nu = 2` over full 128-bit seeds plus separate 1-bit active tags:
//! Online Round 0 executes real Beaver `F_BitMul` openings for `[alpha_l] * Delta_l`,
//! `[alpha_{nu+k}] * (u0_k, rho_{k+1})`, and `[r_n] * Delta_{n-1}`; the top `nu` levels expand
//! locally while all `n - nu` bottom on-path pairs expand in one parallel 2-round batch via Dinur's
//! 128-to-258-bit LPN-PRG (`G(x) = B * ((A x mod 2) xor ((A x mod 3) mod 2))`), stitched at level
//! `nu` by `Pi_Glue` and per-level public shifts `M_l`. Total latency is **7 rounds**
//! (2 preprocessing + 5 online) for any domain depth `n <= 64`.
//!
//! ## 3. VeriFSS (`ePrint 2026/1697`) Linear-Sketch Verification + ZK-Blinded Multilinear FLIOP
//! Carries a two-plane authenticated payload `(f(x), Lambda * f(x))` (`Lambda in Ext2(M61)`,
//! `|E_mac| = M61^2 > 2^121.99`) inside the single GGM traversal and checks arbitrarily many DPF,
//! DCF (via invertible discrete derivative `D`), and spline keys using succinct moments over
//! `Ext3(M61) = GF(M61)[X]/(X^3 - 5)` (`|E| = M61^3 > 2^182.99`), verified either via standalone
//! Fiat-Shamir ZK-sumcheck proofs or distributed 3-party `(2, 3)` RSS `VeriFssPartyAccumulator`
//! state machines with zero-sum degree-2 blinding polynomials `b_r(X)`.

use crate::dpf_dkg3::{Chan3, ROLE_A, ROLE_B, ROLE_H};
use crate::rns_trunc::{m61_add, m61_mul, m61_neg, m61_pow, m61_reduce128, m61_sub, M61};
use crate::turboshake::{keccak_p1600_12, turboshake256};

// =================================================================================================
// Ring Arithmetic (`M61 = 2^61 - 1` and `Z_{2^64}`) & Replicated Secret Sharing `(2, 3)`
// =================================================================================================

/// Output ring for direct-to-RSS 3PC FSS keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FssRing {
    /// Mersenne prime field `M61 = 2^61 - 1`.
    M61,
    /// Native 64-bit modular ring `Z_{2^64}`.
    Z2_64,
}

impl FssRing {
    /// Alias for `FssRing::Z2_64` (`Z_{2^64}`).
    #[allow(non_upper_case_globals)]
    pub const Mod2Pow64: Self = Self::Z2_64;

    #[inline(always)]
    pub fn reduce(self, x: u64) -> u64 {
        match self {
            FssRing::M61 => {
                let t = (x & M61) + (x >> 61);
                if t >= M61 { t - M61 } else { t }
            }
            FssRing::Z2_64 => x,
        }
    }

    #[inline(always)]
    pub fn reduce128(self, x: u128) -> u64 {
        match self {
            FssRing::M61 => m61_reduce128(x),
            FssRing::Z2_64 => x as u64,
        }
    }

    #[inline(always)]
    pub fn add(self, a: u64, b: u64) -> u64 {
        match self {
            FssRing::M61 => m61_add(a, b),
            FssRing::Z2_64 => a.wrapping_add(b),
        }
    }

    #[inline(always)]
    pub fn sub(self, a: u64, b: u64) -> u64 {
        match self {
            FssRing::M61 => m61_sub(a, b),
            FssRing::Z2_64 => a.wrapping_sub(b),
        }
    }

    #[inline(always)]
    pub fn neg(self, a: u64) -> u64 {
        match self {
            FssRing::M61 => m61_neg(a),
            FssRing::Z2_64 => a.wrapping_neg(),
        }
    }

    #[inline(always)]
    pub fn mul(self, a: u64, b: u64) -> u64 {
        match self {
            FssRing::M61 => m61_mul(a, b),
            FssRing::Z2_64 => a.wrapping_mul(b),
        }
    }

    #[inline(always)]
    pub fn third_zero_sum(self, v0: u64, v1: u64) -> u64 {
        self.neg(self.add(v0, v1))
    }

    /// Reconstruct the 3rd component of a zero-sum triple stored as `[v0, v1]`.
    #[inline(always)]
    pub fn expand_zero_sum(self, pair: [u64; 2]) -> [u64; 3] {
        [pair[0], pair[1], self.third_zero_sum(pair[0], pair[1])]
    }
}

/// One party's `(2, 3)` replicated secret share `(y_i, y_{(i+1) mod 3})`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RssShare {
    /// Component `y_i` (shared with party `(i + 2) mod 3`).
    pub s0: u64,
    /// Component `y_{(i+1) mod 3}` (shared with party `(i + 1) mod 3`).
    pub s1: u64,
}

/// Error returned when three claimed `(2, 3)` RSS shares disagree on an overlapping component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RssError {
    InconsistentEdge { edge: usize, left: u64, right: u64 },
}

impl RssShare {
    #[inline(always)]
    pub fn add(self, rhs: Self, ring: FssRing) -> Self {
        Self { s0: ring.add(self.s0, rhs.s0), s1: ring.add(self.s1, rhs.s1) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self, ring: FssRing) -> Self {
        Self { s0: ring.sub(self.s0, rhs.s0), s1: ring.sub(self.s1, rhs.s1) }
    }

    #[inline(always)]
    pub fn scale(self, c: u64, ring: FssRing) -> Self {
        Self { s0: ring.mul(self.s0, c), s1: ring.mul(self.s1, c) }
    }

    /// Verify pairwise RSS consistency across all three parties and reconstruct `y_0 + y_1 + y_2`.
    pub fn reconstruct(shares: &[Self; 3], ring: FssRing) -> Result<u64, RssError> {
        for i in 0..3 {
            let nx = (i + 1) % 3;
            if shares[i].s1 != shares[nx].s0 {
                return Err(RssError::InconsistentEdge {
                    edge: nx,
                    left: shares[i].s1,
                    right: shares[nx].s0,
                });
            }
        }
        Ok(ring.add(ring.add(shares[0].s0, shares[1].s0), shares[2].s0))
    }
}

/// Pairwise-correlated root seeds `(k_{01}, k_{12}, k_{20})` held by the 3 custodian pairs,
/// plus private per-party root derivation for independent 3-party GGM tree leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairwiseSeedBundle {
    /// `pair_seeds[0]` = `k_{01}` (`{P0, P1}`), `[1]` = `k_{12}` (`{P1, P2}`), `[2]` = `k_{20}` (`{P2, P0}`).
    pub pair_seeds: [[u8; 32]; 3],
}

impl PairwiseSeedBundle {
    /// Derive party `p`'s deterministic 16-byte GGM root seed from its two held pair seeds
    /// `(k_{p-1,p}, k_{p,p+1})` and a fresh own entropy salt `own_salt`.
    pub fn derive_party_root(&self, party: usize, own_salt: &[u8; 16], gate_id: u64) -> [u8; 16] {
        assert!(party < 3);
        let prev = (party + 2) % 3;
        let mut inp = Vec::with_capacity(112);
        inp.extend_from_slice(b"dark-nonlin/rss-direct-fss/root/v1");
        inp.push(party as u8);
        inp.extend_from_slice(&self.pair_seeds[prev]);
        inp.extend_from_slice(&self.pair_seeds[party]);
        inp.extend_from_slice(own_salt);
        inp.extend_from_slice(&gate_id.to_le_bytes());
        let mut out = [0u8; 16];
        turboshake256(&inp, 0x1F, &mut out);
        out
    }

    /// Derive a zero-communication `(2, 3)` RSS pseudorandom zero-sharing `(z_0, z_1, z_2)` (`sum = 0`)
    /// for party `p` from `pair_seeds` (`k_{p-1,p}, k_{p,p+1}`) — useful for re-randomizing RSS outputs
    /// without any communication. Note: for RSS, each component `z_j` is derived from a distinct tag;
    /// for standard additive zero-sharing `(F(k_{p,p+1}) - F(k_{p-1,p}))` sums to `0`.
    pub fn additive_przs(&self, party: usize, label: u64, ring: FssRing) -> u64 {
        assert!(party < 3);
        let prev = (party + 2) % 3;
        let sample_edge = |seed: &[u8; 32]| -> u64 {
            let mut inp = [0u8; 48];
            inp[..8].copy_from_slice(b"rss/przs");
            inp[8..40].copy_from_slice(seed);
            inp[40..48].copy_from_slice(&label.to_le_bytes());
            let mut raw = [0u8; 16];
            turboshake256(&inp, 0x1F, &mut raw);
            ring.reduce128(u128::from_le_bytes(raw))
        };
        ring.sub(sample_edge(&self.pair_seeds[party]), sample_edge(&self.pair_seeds[prev]))
    }
}

// =================================================================================================
// Pure-PQ `TurboSHAKE128` (`keccak_p1600_12`) GGM PRGs & Uniform `Z_3` Control Trit Derivation
// =================================================================================================

const DOM_RSS_DPF_NODE: u8 = 0x51;
const DOM_RSS_DPF_LEAF: u8 = 0x52;
const DOM_RSS_DCF_NODE: u8 = 0x53;
const DOM_RSS_DCF_LEAF: u8 = 0x54;

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

#[inline(always)]
fn z3_add(a: u8, b: u8) -> u8 {
    let s = a + b;
    if s >= 3 { s - 3 } else { s }
}

#[inline(always)]
fn z3_sub(a: u8, b: u8) -> u8 {
    if a >= b { a - b } else { a + 3 - b }
}

/// Extract an unbiased uniform trit in `{0, 1, 2}` from a Keccak lane (falling back to a second
/// permutation only with probability `1 / 2^64`).
#[inline]
fn uniform_trit_from_state(st: &mut [u64; 25], lane: usize) -> u8 {
    const LIMIT: u64 = (u64::MAX / 3) * 3;
    let mut v = st[lane];
    while v >= LIMIT {
        keccak_p1600_12(st);
        v = st[lane];
    }
    (v % 3) as u8
}

/// Expand a 128-bit GGM node seed into left/right `(child_seed, uniform_Z3_control_id)` via
/// single-permutation `Keccak-p[1600, 12]` (`TurboSHAKE128`).
#[inline]
fn prg_rss_tree_children(seed: &[u8; 16], domain_tag: u8) -> ([u8; 16], u8, [u8; 16], u8) {
    let mut st = [0u64; 25];
    st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
    st[2] = domain_tag as u64;
    st[20] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    let mut sl = [0u8; 16];
    let mut sr = [0u8; 16];
    sl[0..8].copy_from_slice(&st[0].to_le_bytes());
    sl[8..16].copy_from_slice(&st[1].to_le_bytes());
    sr[0..8].copy_from_slice(&st[2].to_le_bytes());
    sr[8..16].copy_from_slice(&st[3].to_le_bytes());
    let cl = uniform_trit_from_state(&mut st, 4);
    let cr = uniform_trit_from_state(&mut st, 5);
    (sl, cl, sr, cr)
}

/// Expand a 128-bit DCF node seed into left/right `(child_seed, Z3_id, zero_sum_value_triple)`.
#[inline]
fn prg_rss_dcf_children(
    seed: &[u8; 16],
    ring: FssRing,
) -> (([u8; 16], u8, [u64; 3]), ([u8; 16], u8, [u64; 3])) {
    let mut st = [0u64; 25];
    st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
    st[2] = DOM_RSS_DCF_NODE as u64;
    st[20] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    let mut sl = [0u8; 16];
    let mut sr = [0u8; 16];
    sl[0..8].copy_from_slice(&st[0].to_le_bytes());
    sl[8..16].copy_from_slice(&st[1].to_le_bytes());
    sr[0..8].copy_from_slice(&st[2].to_le_bytes());
    sr[8..16].copy_from_slice(&st[3].to_le_bytes());
    let cl = uniform_trit_from_state(&mut st, 4);
    let cr = uniform_trit_from_state(&mut st, 5);
    let wl0 = ring.reduce128((st[6] as u128) | ((st[7] as u128) << 64));
    let wl1 = ring.reduce128((st[8] as u128) | ((st[9] as u128) << 64));
    let wr0 = ring.reduce128((st[10] as u128) | ((st[11] as u128) << 64));
    let wr1 = ring.reduce128((st[12] as u128) | ((st[13] as u128) << 64));
    let vl = ring.expand_zero_sum([wl0, wl1]);
    let vr = ring.expand_zero_sum([wr0, wr1]);
    ((sl, cl, vl), (sr, cr, vr))
}

/// Expand a leaf seed into `count` zero-sum triples `[g_0, g_1, -(g_0 + g_1)]` over `ring`.
fn prg_rss_leaf_triples(seed: &[u8; 16], domain_tag: u8, count: usize, ring: FssRing) -> Vec<[u64; 3]> {
    let mut out = Vec::with_capacity(count);
    let mut blk_idx = 0u64;
    while out.len() < count {
        let mut st = [0u64; 25];
        st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
        st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
        st[2] = domain_tag as u64;
        st[3] = blk_idx;
        st[20] = 0x8000_0000_0000_0000;
        keccak_p1600_12(&mut st);
        blk_idx += 1;
        // 16 rate lanes = 4 pairs of 128-bit words = 4 zero-sum triples per Keccak-p12 call.
        for j in 0..4 {
            if out.len() == count {
                break;
            }
            let w0 = ring.reduce128((st[4 * j] as u128) | ((st[4 * j + 1] as u128) << 64));
            let w1 = ring.reduce128((st[4 * j + 2] as u128) | ((st[4 * j + 3] as u128) << 64));
            out.push(ring.expand_zero_sum([w0, w1]));
        }
    }
    out
}

/// Lightweight deterministic `TurboSHAKE256` randomness stream for keygen mask coins.
struct KeygenRng {
    seed: [u8; 32],
    ctr: u64,
    buf: [u8; 136],
    pos: usize,
}

impl KeygenRng {
    fn new(seed: [u8; 32]) -> Self {
        Self { seed, ctr: 0, buf: [0u8; 136], pos: 136 }
    }

    fn refill(&mut self) {
        let mut inp = [0u8; 48];
        inp[..8].copy_from_slice(b"rss-kgen");
        inp[8..40].copy_from_slice(&self.seed);
        inp[40..48].copy_from_slice(&self.ctr.to_le_bytes());
        self.ctr += 1;
        turboshake256(&inp, 0x1F, &mut self.buf);
        self.pos = 0;
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for b in &mut out {
            if self.pos == self.buf.len() {
                self.refill();
            }
            *b = self.buf[self.pos];
            self.pos += 1;
        }
        out
    }

    fn bit(&mut self) -> bool {
        (self.bytes::<1>()[0] & 1) == 1
    }

    fn ring_elem(&mut self, ring: FssRing) -> u64 {
        ring.reduce128(u128::from_le_bytes(self.bytes::<16>()))
    }

    /// Sample a fresh uniform `(2, 3)` RSS splitting `(y_0, y_1, y_2)` with `y_0 + y_1 + y_2 = val`.
    fn rss_split(&mut self, val: u64, ring: FssRing) -> [u64; 3] {
        let y0 = self.ring_elem(ring);
        let y1 = self.ring_elem(ring);
        let y2 = ring.sub(ring.sub(ring.reduce(val), y0), y1);
        [y0, y1, y2]
    }
}

// =================================================================================================
// 1A. Direct-to-RSS Single-Traversal 3PC DPF (`RssDirectDpfKey`)
// =================================================================================================

/// Early termination leaf block size (`2^3 = 8` domain points per GGM leaf for `domain_bits >= 3`).
pub const RSS_DPF_LEAF_BITS: usize = 3;
pub const RSS_DPF_LEAF_SLOTS: usize = 1 << RSS_DPF_LEAF_BITS;

/// Per-level correction word of the 3-party `Z_3`-control GGM tree (`33` bytes packed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RssTreeLevelCw {
    /// Seed correction applied by the party holding control ID `1`.
    pub s_cw1: [u8; 16],
    /// Seed correction applied by the party holding control ID `2`.
    pub s_cw2: [u8; 16],
    /// Control-ID corrections in `Z_3` (`0, 1, 2`) for ID `1` on Left/Right and ID `2` on Left/Right.
    pub c_cw1_l: u8,
    pub c_cw1_r: u8,
    pub c_cw2_l: u8,
    pub c_cw2_r: u8,
}

impl RssTreeLevelCw {
    /// Pack the 4 `Z_3` trits into 1 byte (`3^4 = 81 < 256`): total `33` wire bytes per level.
    pub fn packed_trits(&self) -> u8 {
        self.c_cw1_l + 3 * (self.c_cw1_r + 3 * (self.c_cw2_l + 3 * self.c_cw2_r))
    }

    pub fn unpack_trits(byte: u8) -> Option<(u8, u8, u8, u8)> {
        if byte >= 81 {
            return None;
        }
        let c1l = byte % 3;
        let q1 = byte / 3;
        let c1r = q1 % 3;
        let q2 = q1 / 3;
        let c2l = q2 % 3;
        let c2r = q2 / 3;
        Some((c1l, c1r, c2l, c2r))
    }

    pub const WIRE_BYTES: usize = 33;
}

/// Single-traversal 3PC direct-to-RSS DPF key (`M61` or `Z_{2^64}`, arbitrary vector payload).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssDirectDpfKey {
    pub domain_bits: usize,
    pub leaf_bits: usize,
    pub payload_len: usize,
    /// Party index in `{0, 1, 2}`; initial control ID is `party as u8`.
    pub party: u8,
    pub ring: FssRing,
    pub root_seed: [u8; 16],
    pub levels: Vec<RssTreeLevelCw>,
    /// Three zero-sum leaf correction tables `leaf_cw[id][slot * payload_len + m] = [L_0, L_1]`
    /// (third coordinate `L_2 = -(L_0 + L_1)` is implied so off-path leaves always sum to `0`).
    pub leaf_cw: [Vec<[u64; 2]>; 3],
}

impl RssDirectDpfKey {
    /// Exact compact wire key size in bytes (root seed + level CWs + 3 zero-sum leaf tables).
    pub fn wire_bytes(&self) -> usize {
        let leaf_entries = (1usize << self.leaf_bits) * self.payload_len;
        // 16 B root_seed + 33 B/level + 3 * 16 B per leaf entry (2 u64s per zero-sum triple)
        16 + self.levels.len() * RssTreeLevelCw::WIRE_BYTES + 3 * leaf_entries * 16
    }

    /// Correction-word bytes only (shared across all three parties; root seed excluded).
    pub fn cw_bytes(&self) -> Vec<u8> {
        let leaf_entries = (1usize << self.leaf_bits) * self.payload_len;
        let mut out = Vec::with_capacity(self.levels.len() * 33 + 3 * leaf_entries * 16);
        for lv in &self.levels {
            out.extend_from_slice(&lv.s_cw1);
            out.extend_from_slice(&lv.s_cw2);
            out.push(lv.packed_trits());
        }
        for id in 0..3 {
            for &[a, b] in &self.leaf_cw[id] {
                out.extend_from_slice(&a.to_le_bytes());
                out.extend_from_slice(&b.to_le_bytes());
            }
        }
        out
    }
}

/// Advance the 3-party `Z_3`-control state by one level, emitting `RssTreeLevelCw`.
/// Guarantees:
/// - Off-path (`Lose` child): all 3 parties converge to `(s_ZId^Lose, c_ZId^Lose)`.
/// - On-path (`Keep` child): the 3 parties hold a uniform random permutation of `{0, 1, 2}`
///   with `c_ZId^Keep` unchanged and the other two set to `{c_ZId^Keep + 1, c_ZId^Keep + 2} mod 3`.
/// - Every component of `RssTreeLevelCw` is uniform and independent of `alpha_bit` given any single party.
fn rss_tree_step_gen(
    seeds: &mut [[u8; 16]; 3],
    ids: &mut [u8; 3],
    alpha_bit: bool,
    children: &[([u8; 16], u8, [u8; 16], u8); 3],
    rng: &mut KeygenRng,
) -> RssTreeLevelCw {
    let zid = ids.iter().position(|&c| c == 0).expect("unique ZId (0)");
    let oid = ids.iter().position(|&c| c == 1).expect("unique OId (1)");
    let bid = ids.iter().position(|&c| c == 2).expect("unique BId (2)");

    let (sz_l, cz_l, sz_r, cz_r) = children[zid];
    let (so_l, co_l, so_r, co_r) = children[oid];
    let (sb_l, cb_l, sb_r, cb_r) = children[bid];

    // Seed CWs align Lose children to ZId's Lose child.
    let s_cw1 = if alpha_bit { xor16(&sz_l, &so_l) } else { xor16(&sz_r, &so_r) };
    let s_cw2 = if alpha_bit { xor16(&sz_l, &sb_l) } else { xor16(&sz_r, &sb_r) };

    // Control-ID CWs: on Lose, match ZId; on Keep, assign {cz_keep + 1, cz_keep + 2} mod 3 with fresh coin.
    let flip = rng.bit();
    let (off_o, off_b) = if flip { (2u8, 1u8) } else { (1u8, 2u8) };
    let (c_cw1_l, c_cw1_r, c_cw2_l, c_cw2_r) = if !alpha_bit {
        // Keep = L, Lose = R
        (
            z3_sub(z3_add(cz_l, off_o), co_l),
            z3_sub(cz_r, co_r),
            z3_sub(z3_add(cz_l, off_b), cb_l),
            z3_sub(cz_r, cb_r),
        )
    } else {
        // Lose = L, Keep = R
        (
            z3_sub(cz_l, co_l),
            z3_sub(z3_add(cz_r, off_o), co_r),
            z3_sub(cz_l, cb_l),
            z3_sub(z3_add(cz_r, off_b), cb_r),
        )
    };

    let cw = RssTreeLevelCw { s_cw1, s_cw2, c_cw1_l, c_cw1_r, c_cw2_l, c_cw2_r };

    // Advance on-path state along `alpha_bit` for all 3 parties.
    for p in 0..3 {
        let (sl, cl, sr, cr) = children[p];
        let (mut ns, mut nc) = if alpha_bit { (sr, cr) } else { (sl, cl) };
        match ids[p] {
            0 => {}
            1 => {
                ns = xor16(&ns, &cw.s_cw1);
                nc = z3_add(nc, if alpha_bit { cw.c_cw1_r } else { cw.c_cw1_l });
            }
            2 => {
                ns = xor16(&ns, &cw.s_cw2);
                nc = z3_add(nc, if alpha_bit { cw.c_cw2_r } else { cw.c_cw2_l });
            }
            _ => unreachable!(),
        }
        seeds[p] = ns;
        ids[p] = nc;
    }
    cw
}

/// Apply one level of `RssTreeLevelCw` during evaluation.
#[inline(always)]
fn rss_tree_step_eval(
    id: u8,
    bit: bool,
    children: ([u8; 16], u8, [u8; 16], u8),
    cw: &RssTreeLevelCw,
) -> ([u8; 16], u8) {
    let (mut ns, mut nc) = if bit { (children.2, children.3) } else { (children.0, children.1) };
    match id {
        0 => {}
        1 => {
            ns = xor16(&ns, &cw.s_cw1);
            nc = z3_add(nc, if bit { cw.c_cw1_r } else { cw.c_cw1_l });
        }
        2 => {
            ns = xor16(&ns, &cw.s_cw2);
            nc = z3_add(nc, if bit { cw.c_cw2_r } else { cw.c_cw2_l });
        }
        _ => unreachable!("invalid Z_3 control ID"),
    }
    (ns, nc)
}

/// Build the 3 zero-sum correction triples `cw[0..3]` (stored as `[L_0, L_1]`) from the 3 parties'
/// on-path raw triples `g[p]` and desired fresh RSS target `(w_0, w_1, w_2)`:
/// - Party `p` (owning unique ID `ids[p]`) needs `(g[p][p] + L[ids[p]][p], g[p][p+1] + L[ids[p]][p+1]) = (w[p], w[p+1])`.
/// - The third coordinate `L[ids[p]][p+2]` is fixed to `-(L_p + L_{p+1})` so off-path sums to `0`.
#[inline]
fn build_zero_sum_cw_for_target(
    ids: &[u8; 3],
    g: &[[u64; 3]; 3],
    target_rss: [u64; 3],
    ring: FssRing,
) -> [[u64; 2]; 3] {
    let mut out = [[0u64; 2]; 3];
    for p in 0..3 {
        let nx = (p + 1) % 3;
        let pv = (p + 2) % 3;
        let lp = ring.sub(target_rss[p], g[p][p]);
        let lnx = ring.sub(target_rss[nx], g[p][nx]);
        let lpv = ring.third_zero_sum(lp, lnx);
        let mut full = [0u64; 3];
        full[p] = lp;
        full[nx] = lnx;
        full[pv] = lpv;
        out[ids[p] as usize] = [full[0], full[1]];
    }
    out
}

/// Generate three direct-to-RSS DPF keys `[k0, k1, k2]` for `f(x) = beta * 1[x == alpha]`
/// over `ring` (`M61` or `Z_{2^64}`).
///
/// Uses early termination (`leaf_bits = 3`, 8 slots/leaf) when `domain_bits >= 3` and
/// `use_early_termination = true`; set `use_early_termination = false` for exact single-slot
/// point lookups up to `domain_bits = 64`.
pub fn rss_direct_dpf_gen(
    domain_bits: usize,
    alpha: u64,
    beta: &[u64],
    ring: FssRing,
    root_seeds: [[u8; 16]; 3],
    rng_seed: [u8; 32],
    use_early_termination: bool,
) -> [RssDirectDpfKey; 3] {
    assert!((1..=64).contains(&domain_bits));
    if domain_bits < 64 {
        assert!(alpha < (1u64 << domain_bits));
    }
    assert!(!beta.is_empty());
    let leaf_bits = if use_early_termination && domain_bits >= RSS_DPF_LEAF_BITS {
        RSS_DPF_LEAF_BITS
    } else {
        0
    };
    let depth = domain_bits - leaf_bits;
    let slots = 1usize << leaf_bits;
    let payload_len = beta.len();
    let mut rng = KeygenRng::new(rng_seed);

    let mut seeds = root_seeds;
    let mut ids = [0u8, 1u8, 2u8];
    let mut levels = Vec::with_capacity(depth);

    for lvl in 0..depth {
        let shift = domain_bits - 1 - lvl;
        let alpha_bit = ((alpha >> shift) & 1) == 1;
        let children: [([u8; 16], u8, [u8; 16], u8); 3] =
            std::array::from_fn(|p| prg_rss_tree_children(&seeds[p], DOM_RSS_DPF_NODE));
        let cw = rss_tree_step_gen(&mut seeds, &mut ids, alpha_bit, &children, &mut rng);
        levels.push(cw);
    }

    let n_entries = slots * payload_len;
    let g_leaves: [Vec<[u64; 3]>; 3] =
        std::array::from_fn(|p| prg_rss_leaf_triples(&seeds[p], DOM_RSS_DPF_LEAF, n_entries, ring));

    let low = if leaf_bits == 0 { 0usize } else { (alpha as usize) & (slots - 1) };
    let mut leaf_cw: [Vec<[u64; 2]>; 3] =
        std::array::from_fn(|_| Vec::with_capacity(n_entries));

    for slot in 0..slots {
        for m in 0..payload_len {
            let idx = slot * payload_len + m;
            let val = if slot == low { ring.reduce(beta[m]) } else { 0 };
            let target_rss = rng.rss_split(val, ring);
            let g_at = [g_leaves[0][idx], g_leaves[1][idx], g_leaves[2][idx]];
            let cws = build_zero_sum_cw_for_target(&ids, &g_at, target_rss, ring);
            for id in 0..3 {
                leaf_cw[id].push(cws[id]);
            }
        }
    }

    std::array::from_fn(|p| RssDirectDpfKey {
        domain_bits,
        leaf_bits,
        payload_len,
        party: p as u8,
        ring,
        root_seed: root_seeds[p],
        levels: levels.clone(),
        leaf_cw: leaf_cw.clone(),
    })
}

/// Single-traversal point evaluation outputting `key.payload_len` valid `(2, 3)` RSS shares directly
/// with **0 post-eval reshare communication**.
pub fn rss_direct_dpf_eval_point(key: &RssDirectDpfKey, x: u64) -> Vec<RssShare> {
    let depth = key.levels.len();
    let mut s = key.root_seed;
    let mut id = key.party;
    for lvl in 0..depth {
        let bit = ((x >> (key.domain_bits - 1 - lvl)) & 1) == 1;
        let ch = prg_rss_tree_children(&s, DOM_RSS_DPF_NODE);
        (s, id) = rss_tree_step_eval(id, bit, ch, &key.levels[lvl]);
    }
    let slots = 1usize << key.leaf_bits;
    let low = if key.leaf_bits == 0 { 0usize } else { (x as usize) & (slots - 1) };
    let n_entries = slots * key.payload_len;
    let g_leaf = prg_rss_leaf_triples(&s, DOM_RSS_DPF_LEAF, n_entries, key.ring);
    let p = key.party as usize;
    let nx = (p + 1) % 3;
    let mut out = Vec::with_capacity(key.payload_len);
    for m in 0..key.payload_len {
        let idx = low * key.payload_len + m;
        let cw = key.ring.expand_zero_sum(key.leaf_cw[id as usize][idx]);
        let s0 = key.ring.add(g_leaf[idx][p], cw[p]);
        let s1 = key.ring.add(g_leaf[idx][nx], cw[nx]);
        out.push(RssShare { s0, s1 });
    }
    out
}

/// Full-domain single-traversal evaluation outputting component-major `(2, 3)` RSS shares:
/// `out[m * 2^domain_bits + x]` is party `key.party`'s `(2, 3)` RSS share of `f_m(x)`.
pub fn rss_direct_dpf_eval_full(key: &RssDirectDpfKey) -> Vec<RssShare> {
    assert!(key.domain_bits <= 22, "full-domain eval limited to 2^22 entries");
    let dom = 1usize << key.domain_bits;
    let mut out = vec![RssShare::default(); dom * key.payload_len];
    rss_direct_dpf_eval_full_into(key, &mut out);
    out
}

/// In-place full-domain direct-to-RSS DPF evaluation.
pub fn rss_direct_dpf_eval_full_into(key: &RssDirectDpfKey, out: &mut [RssShare]) {
    let depth = key.levels.len();
    let leaves = 1usize << depth;
    let slots = 1usize << key.leaf_bits;
    let dom = leaves * slots;
    let l = key.payload_len;
    assert_eq!(out.len(), dom * l);

    let mut cur = Vec::with_capacity(leaves);
    let mut next = Vec::with_capacity(leaves);
    cur.push((key.root_seed, key.party));

    for lvl in 0..depth {
        let cw = &key.levels[lvl];
        next.clear();
        for &(s, id) in &cur {
            let ch = prg_rss_tree_children(&s, DOM_RSS_DPF_NODE);
            next.push(rss_tree_step_eval(id, false, ch, cw));
            next.push(rss_tree_step_eval(id, true, ch, cw));
        }
        std::mem::swap(&mut cur, &mut next);
    }

    let n_entries = slots * l;
    let p = key.party as usize;
    let nx = (p + 1) % 3;
    for (leaf_idx, &(s, id)) in cur.iter().enumerate() {
        let g_leaf = prg_rss_leaf_triples(&s, DOM_RSS_DPF_LEAF, n_entries, key.ring);
        let cw_tbl = &key.leaf_cw[id as usize];
        for slot in 0..slots {
            let x = leaf_idx * slots + slot;
            for m in 0..l {
                let idx = slot * l + m;
                let cw = key.ring.expand_zero_sum(cw_tbl[idx]);
                out[m * dom + x] = RssShare {
                    s0: key.ring.add(g_leaf[idx][p], cw[p]),
                    s1: key.ring.add(g_leaf[idx][nx], cw[nx]),
                };
            }
        }
    }
}

/// Evaluate a public lookup table `table[0..2^domain_bits]` directly on an RSS-direct DPF key
/// shifted by public masked input `hat_x = x + r mod 2^domain_bits` (`alpha = -r`), returning a
/// valid `(2, 3)` RSS share of `table[x]` with **0 post-eval reshare communication**.
pub fn rss_direct_lut_eval(key: &RssDirectDpfKey, table: &[u64], hat_x: usize) -> RssShare {
    assert_eq!(key.payload_len, 1);
    let dom = 1usize << key.domain_bits;
    assert_eq!(table.len(), dom);
    let full = rss_direct_dpf_eval_full(key);
    let rot = hat_x & (dom - 1);
    let mut acc = RssShare::default();
    for i in 0..dom {
        let t = key.ring.reduce(table[(i + rot) & (dom - 1)]);
        acc = acc.add(full[i].scale(t, key.ring), key.ring);
    }
    acc
}

// =================================================================================================
// 1B. Direct-to-RSS Single-Traversal 3PC DCF (`RssDirectDcfKey`) & Batched Interval Splines
// =================================================================================================

/// Per-level correction word of the direct-to-RSS 3PC DCF (`33 + 48 = 81` bytes per level).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RssDcfLevelCw {
    pub tree: RssTreeLevelCw,
    /// Three zero-sum value correction triples `v_cw[id] = [v0, v1]` (`v2 = -(v0 + v1)`).
    pub v_cw: [[u64; 2]; 3],
}

impl RssDcfLevelCw {
    pub const WIRE_BYTES: usize = RssTreeLevelCw::WIRE_BYTES + 3 * 16;
}

/// Single-traversal 3PC direct-to-RSS DCF key for `f^<_{alpha, beta}(x) = beta * 1[x < alpha]`
/// (or `1[x <= alpha]` when `inclusive == true`) over `M61` or `Z_{2^64}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssDirectDcfKey {
    pub domain_bits: usize,
    pub party: u8,
    pub ring: FssRing,
    pub inclusive: bool,
    pub root_seed: [u8; 16],
    pub levels: Vec<RssDcfLevelCw>,
    /// Three zero-sum leaf correction triples snapping the terminal on-path accumulators
    /// `(x == alpha)` to a fresh RSS sharing of `0` (`inclusive = false`) or `beta` (`inclusive = true`).
    pub leaf_cw: [[u64; 2]; 3],
}

impl RssDirectDcfKey {
    pub fn wire_bytes(&self) -> usize {
        16 + self.levels.len() * RssDcfLevelCw::WIRE_BYTES + 3 * 16
    }
}

/// Generate three direct-to-RSS DCF keys `[k0, k1, k2]` for `f_{alpha, beta}(x)` over `ring`.
/// Every input `x in [0, 2^domain_bits)` evaluates in ONE GGM traversal (`domain_bits` PRG calls)
/// directly to mutually consistent `(2, 3)` RSS shares with **0 post-eval reshare communication**.
pub fn rss_direct_dcf_gen(
    domain_bits: usize,
    alpha: u64,
    beta: u64,
    inclusive: bool,
    ring: FssRing,
    root_seeds: [[u8; 16]; 3],
    rng_seed: [u8; 32],
) -> [RssDirectDcfKey; 3] {
    assert!((1..=64).contains(&domain_bits));
    if domain_bits < 64 {
        assert!(alpha < (1u64 << domain_bits));
    }
    let beta_red = ring.reduce(beta);
    let mut rng = KeygenRng::new(rng_seed);
    let mut seeds = root_seeds;
    let mut ids = [0u8, 1u8, 2u8];
    // Per-party running RSS accumulators `(acc[p][0], acc[p][1])` along the target path `alpha`.
    let mut acc = [[0u64; 2]; 3];
    let mut levels = Vec::with_capacity(domain_bits);

    for lvl in 0..domain_bits {
        let shift = domain_bits - 1 - lvl;
        let alpha_bit = ((alpha >> shift) & 1) == 1;
        let dcf_ch: [(([u8; 16], u8, [u64; 3]), ([u8; 16], u8, [u64; 3])); 3] =
            std::array::from_fn(|p| prg_rss_dcf_children(&seeds[p], ring));
        let tree_ch: [([u8; 16], u8, [u8; 16], u8); 3] =
            std::array::from_fn(|p| (dcf_ch[p].0.0, dcf_ch[p].0.1, dcf_ch[p].1.0, dcf_ch[p].1.1));

        // On divergence (`x[lvl] != alpha[lvl]`), `x < alpha` iff `alpha_bit == true` (Lose = L).
        let target_lose = if alpha_bit { beta_red } else { 0 };
        let w_lose = rng.rss_split(target_lose, ring);

        // Compute the 3 zero-sum VCW triples so every party's Lose accumulator snaps to `(w_lose[p], w_lose[p+1])`.
        let mut v_cw = [[0u64; 2]; 3];
        for p in 0..3 {
            let nx = (p + 1) % 3;
            let pv = (p + 2) % 3;
            let v_lose = if alpha_bit { dcf_ch[p].0.2 } else { dcf_ch[p].1.2 };
            let lp = ring.sub(ring.sub(w_lose[p], acc[p][0]), v_lose[p]);
            let lnx = ring.sub(ring.sub(w_lose[nx], acc[p][1]), v_lose[nx]);
            let lpv = ring.third_zero_sum(lp, lnx);
            let mut full = [0u64; 3];
            full[p] = lp;
            full[nx] = lnx;
            full[pv] = lpv;
            v_cw[ids[p] as usize] = [full[0], full[1]];
        }

        // Update each party's running accumulator along Keep before updating `ids`.
        for p in 0..3 {
            let nx = (p + 1) % 3;
            let v_keep = if alpha_bit { dcf_ch[p].1.2 } else { dcf_ch[p].0.2 };
            let vc = ring.expand_zero_sum(v_cw[ids[p] as usize]);
            acc[p][0] = ring.add(acc[p][0], ring.add(v_keep[p], vc[p]));
            acc[p][1] = ring.add(acc[p][1], ring.add(v_keep[nx], vc[nx]));
        }

        let tree = rss_tree_step_gen(&mut seeds, &mut ids, alpha_bit, &tree_ch, &mut rng);
        levels.push(RssDcfLevelCw { tree, v_cw });
    }

    // Terminal leaf snaps `x == alpha` to a fresh RSS sharing of `beta` (if inclusive) or `0`.
    let g_leaves: [[u64; 3]; 3] =
        std::array::from_fn(|p| prg_rss_leaf_triples(&seeds[p], DOM_RSS_DCF_LEAF, 1, ring)[0]);
    let w_leaf = rng.rss_split(if inclusive { beta_red } else { 0 }, ring);
    let mut leaf_cw = [[0u64; 2]; 3];
    for p in 0..3 {
        let nx = (p + 1) % 3;
        let pv = (p + 2) % 3;
        let lp = ring.sub(ring.sub(w_leaf[p], acc[p][0]), g_leaves[p][p]);
        let lnx = ring.sub(ring.sub(w_leaf[nx], acc[p][1]), g_leaves[p][nx]);
        let lpv = ring.third_zero_sum(lp, lnx);
        let mut full = [0u64; 3];
        full[p] = lp;
        full[nx] = lnx;
        full[pv] = lpv;
        leaf_cw[ids[p] as usize] = [full[0], full[1]];
    }

    std::array::from_fn(|p| RssDirectDcfKey {
        domain_bits,
        party: p as u8,
        ring,
        inclusive,
        root_seed: root_seeds[p],
        levels: levels.clone(),
        leaf_cw,
    })
}

/// Single-traversal direct-to-RSS DCF evaluation (`0` post-eval reshare communication).
pub fn rss_direct_dcf_eval(key: &RssDirectDcfKey, x: u64) -> RssShare {
    let mut s = key.root_seed;
    let mut id = key.party;
    let p = key.party as usize;
    let nx = (p + 1) % 3;
    let mut acc0 = 0u64;
    let mut acc1 = 0u64;

    for lvl in 0..key.domain_bits {
        let bit = ((x >> (key.domain_bits - 1 - lvl)) & 1) == 1;
        let (l, r) = prg_rss_dcf_children(&s, key.ring);
        let v_branch = if bit { r.2 } else { l.2 };
        let vc = key.ring.expand_zero_sum(key.levels[lvl].v_cw[id as usize]);
        acc0 = key.ring.add(acc0, key.ring.add(v_branch[p], vc[p]));
        acc1 = key.ring.add(acc1, key.ring.add(v_branch[nx], vc[nx]));
        (s, id) = rss_tree_step_eval(id, bit, (l.0, l.1, r.0, r.1), &key.levels[lvl].tree);
    }

    let g_leaf = prg_rss_leaf_triples(&s, DOM_RSS_DCF_LEAF, 1, key.ring)[0];
    let lcw = key.ring.expand_zero_sum(key.leaf_cw[id as usize]);
    acc0 = key.ring.add(acc0, key.ring.add(g_leaf[p], lcw[p]));
    acc1 = key.ring.add(acc1, key.ring.add(g_leaf[nx], lcw[nx]));
    RssShare { s0: acc0, s1: acc1 }
}

#[inline(always)]
pub fn mask_domain_u64(x: u64, domain_bits: usize) -> u64 {
    assert!((1..=64).contains(&domain_bits));
    if domain_bits == 64 {
        x
    } else {
        x & ((1u64 << domain_bits) - 1)
    }
}

/// Single party's isolated share of an origin-cut masked direct-to-RSS step spline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssDirectStepSplinePartyKey {
    pub domain_bits: usize,
    pub party: u8,
    pub ring: FssRing,
    pub base_rss: RssShare,
    pub steps: Vec<RssDirectDcfKey>,
    pub origin_cut: Option<RssDirectDcfKey>,
}

impl RssDirectStepSplinePartyKey {
    /// Evaluate this party's `(2, 3)` RSS share on masked input `hat_x = (x + r) mod 2^domain_bits`.
    pub fn eval(&self, hat_x: u64) -> RssShare {
        let xm = mask_domain_u64(hat_x, self.domain_bits);
        let mut acc = self.base_rss;
        for step in &self.steps {
            acc = acc.add(rss_direct_dcf_eval(step, xm), self.ring);
        }
        if let Some(ref cut) = self.origin_cut {
            acc = acc.add(rss_direct_dcf_eval(cut, xm), self.ring);
        }
        acc
    }
}

/// Direct-to-RSS interval spline step function `base_val + sum_{k} delta_k * 1[x < knot_k]`
/// supporting full-domain masked inputs `hat_x = (x + r) mod 2^n` via the exact origin-cut identity:
/// `1[((hat_x - r) mod 2^n) < K_k] = 1[hat_x < (r + K_k) mod 2^n] - 1[hat_x < r] + 1[((r + K_k) mod 2^n) < r]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssDirectStepSpline {
    pub domain_bits: usize,
    pub ring: FssRing,
    pub base_rss: [RssShare; 3],
    /// Shifted DCF keys `[k0, k1, k2]` for `delta_k * 1[hat_x < (r + knot_k) mod 2^n]`.
    pub steps: Vec<[RssDirectDcfKey; 3]>,
    /// Shared origin-cut DCF key at `alpha = r` with payload `-sum_k delta_k mod ring`
    /// (`None` when `r == 0` or `knots.is_empty()`).
    pub origin_cut: Option<[RssDirectDcfKey; 3]>,
}

impl RssDirectStepSpline {
    /// Construct an origin-cut masked direct-to-RSS piecewise-constant step spline over `Z_{2^domain_bits}`
    /// evaluated on public masked input `hat_x = (x + mask_r) mod 2^domain_bits`.
    pub fn generate_masked(
        domain_bits: usize,
        mask_r: u64,
        base_val: u64,
        knots: &[u64],
        step_deltas: &[u64],
        ring: FssRing,
        seed: [u8; 32],
    ) -> Self {
        assert!((1..=64).contains(&domain_bits));
        assert_eq!(knots.len(), step_deltas.len());
        let r = mask_domain_u64(mask_r, domain_bits);
        if domain_bits < 64 {
            for &knot in knots {
                assert!(knot < (1u64 << domain_bits), "knot exceeds 2^domain_bits");
            }
        }

        let mut wrapped_base = ring.reduce(base_val);
        let mut total_delta = 0u64;
        for (&knot, &delta) in knots.iter().zip(step_deltas) {
            let d_red = ring.reduce(delta);
            total_delta = ring.add(total_delta, d_red);
            let u_k = mask_domain_u64(r.wrapping_add(knot), domain_bits);
            if u_k < r {
                wrapped_base = ring.add(wrapped_base, d_red);
            }
        }

        let mut rng = KeygenRng::new(seed);
        let b = rng.rss_split(wrapped_base, ring);
        let base_rss = [
            RssShare { s0: b[0], s1: b[1] },
            RssShare { s0: b[1], s1: b[2] },
            RssShare { s0: b[2], s1: b[0] },
        ];
        let mut steps = Vec::with_capacity(knots.len());
        for (&knot, &delta) in knots.iter().zip(step_deltas) {
            let u_k = mask_domain_u64(r.wrapping_add(knot), domain_bits);
            let roots: [[u8; 16]; 3] = std::array::from_fn(|_| rng.bytes::<16>());
            let sub_seed = rng.bytes::<32>();
            steps.push(rss_direct_dcf_gen(domain_bits, u_k, delta, false, ring, roots, sub_seed));
        }
        let origin_cut = if r != 0 && !knots.is_empty() {
            let roots: [[u8; 16]; 3] = std::array::from_fn(|_| rng.bytes::<16>());
            let sub_seed = rng.bytes::<32>();
            Some(rss_direct_dcf_gen(
                domain_bits,
                r,
                ring.neg(total_delta),
                false,
                ring,
                roots,
                sub_seed,
            ))
        } else {
            None
        };
        Self { domain_bits, ring, base_rss, steps, origin_cut }
    }

    /// Construct an unmasked (`mask_r = 0`) direct-to-RSS step spline over `knots`.
    pub fn generate(
        domain_bits: usize,
        base_val: u64,
        knots: &[u64],
        step_deltas: &[u64],
        ring: FssRing,
        seed: [u8; 32],
    ) -> Self {
        Self::generate_masked(domain_bits, 0, base_val, knots, step_deltas, ring, seed)
    }

    /// Extract party `party`'s isolated spline key share.
    pub fn party_key(&self, party: usize) -> RssDirectStepSplinePartyKey {
        assert!(party < 3);
        RssDirectStepSplinePartyKey {
            domain_bits: self.domain_bits,
            party: party as u8,
            ring: self.ring,
            base_rss: self.base_rss[party],
            steps: self.steps.iter().map(|s| s[party].clone()).collect(),
            origin_cut: self.origin_cut.as_ref().map(|c| c[party].clone()),
        }
    }

    /// Party `party` evaluates all interval steps (plus origin cut when `mask_r != 0`) locally
    /// on masked input `hat_x = (x + mask_r) mod 2^domain_bits` into one `(2, 3)` RSS share.
    pub fn eval_party(&self, party: usize, hat_x: u64) -> RssShare {
        let xm = mask_domain_u64(hat_x, self.domain_bits);
        let mut acc = self.base_rss[party];
        for step in &self.steps {
            acc = acc.add(rss_direct_dcf_eval(&step[party], xm), self.ring);
        }
        if let Some(ref cut) = self.origin_cut {
            acc = acc.add(rss_direct_dcf_eval(&cut[party], xm), self.ring);
        }
        acc
    }
}

// =================================================================================================
// 1C. Distributed 3PC Message-Passing Keygen for `RssDirectDpfKey`, `RssDirectDcfKey`, & Step Splines
// =================================================================================================

/// One party's `(2, 3)` binary replicated secret share `(b0, b1)` over `F_2` (`b = y_0 ^ y_1 ^ y_2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RssBitShare {
    pub b0: bool,
    pub b1: bool,
}

impl RssBitShare {
    #[inline(always)]
    pub fn public_const(party: usize, bit: bool) -> Self {
        if !bit {
            Self { b0: false, b1: false }
        } else {
            Self { b0: party == 0, b1: party == 2 }
        }
    }

    #[inline(always)]
    pub fn xor(self, rhs: Self) -> Self {
        Self { b0: self.b0 ^ rhs.b0, b1: self.b1 ^ rhs.b1 }
    }

    #[inline(always)]
    pub fn not(self, party: usize) -> Self {
        match party {
            0 => Self { b0: !self.b0, b1: self.b1 },
            1 => self,
            2 => Self { b0: self.b0, b1: !self.b1 },
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    pub fn local_and_additive(self, rhs: Self) -> bool {
        (self.b0 & rhs.b0) ^ (self.b0 & rhs.b1) ^ (self.b1 & rhs.b0)
    }

    /// Split an `n_bits`-bit `u64` into LSB-first `(2, 3)` `RssBitShare` vectors for the 3 parties.
    pub fn share_u64_bits(val: u64, n_bits: usize, seed: [u8; 32]) -> [Vec<Self>; 3] {
        assert!((1..=64).contains(&n_bits));
        let mut rng = KeygenRng::new(seed);
        let mut out: [Vec<Self>; 3] = std::array::from_fn(|_| Vec::with_capacity(n_bits));
        for i in 0..n_bits {
            let bit = ((val >> i) & 1) == 1;
            let y0 = rng.bit();
            let y1 = rng.bit();
            let y2 = bit ^ y0 ^ y1;
            out[0].push(Self { b0: y0, b1: y1 });
            out[1].push(Self { b0: y1, b1: y2 });
            out[2].push(Self { b0: y2, b1: y0 });
        }
        out
    }

    /// Verify edge consistency and reconstruct an `n_bits`-bit `u64` from LSB-first `RssBitShare`s.
    pub fn reconstruct_u64_bits(shares: &[Vec<Self>; 3]) -> Result<u64, RssError> {
        let n = shares[0].len();
        assert_eq!(shares[1].len(), n);
        assert_eq!(shares[2].len(), n);
        let mut acc = 0u64;
        for i in 0..n {
            for p in 0..3 {
                let nx = (p + 1) % 3;
                if shares[p][i].b1 != shares[nx][i].b0 {
                    return Err(RssError::InconsistentEdge {
                        edge: nx,
                        left: shares[p][i].b1 as u64,
                        right: shares[nx][i].b0 as u64,
                    });
                }
            }
            if shares[0][i].b0 ^ shares[1][i].b0 ^ shares[2][i].b0 {
                acc |= 1u64 << i;
            }
        }
        Ok(acc)
    }
}

/// Split a ring element into `(2, 3)` `RssShare`s for the 3 parties.
pub fn rss_share_value(val: u64, ring: FssRing, seed: [u8; 32]) -> [RssShare; 3] {
    let mut rng = KeygenRng::new(seed);
    let y = rng.rss_split(val, ring);
    [
        RssShare { s0: y[0], s1: y[1] },
        RssShare { s0: y[1], s1: y[2] },
        RssShare { s0: y[2], s1: y[0] },
    ]
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RssZ3Share {
    s0: u8,
    s1: u8,
}

impl RssZ3Share {
    #[inline(always)]
    fn public_const(party: usize, v: u8) -> Self {
        let vr = v % 3;
        match party {
            0 => Self { s0: vr, s1: 0 },
            1 => Self { s0: 0, s1: 0 },
            2 => Self { s0: 0, s1: vr },
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { s0: z3_add(self.s0, rhs.s0), s1: z3_add(self.s1, rhs.s1) }
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { s0: z3_sub(self.s0, rhs.s0), s1: z3_sub(self.s1, rhs.s1) }
    }

    #[inline(always)]
    fn local_mul_additive(self, rhs: Self) -> u8 {
        ((self.s0 as u16 * rhs.s0 as u16
            + self.s0 as u16 * rhs.s1 as u16
            + self.s1 as u16 * rhs.s0 as u16)
            % 3) as u8
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RssU128Share {
    s0: u128,
    s1: u128,
}

impl RssU128Share {
    #[inline(always)]
    fn xor(self, rhs: Self) -> Self {
        Self { s0: self.s0 ^ rhs.s0, s1: self.s1 ^ rhs.s1 }
    }

    #[inline(always)]
    fn local_bit_mul_additive(bit: RssBitShare, vec: Self) -> u128 {
        let m00 = if bit.b0 { vec.s0 } else { 0 };
        let m01 = if bit.b0 { vec.s1 } else { 0 };
        let m10 = if bit.b1 { vec.s0 } else { 0 };
        m00 ^ m01 ^ m10
    }
}

/// Wire and round statistics for 3PC distributed direct-to-RSS FSS key generation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rss3PcKeygenStats {
    pub domain_bits: usize,
    pub rounds_per_party: [usize; 3],
    pub bytes_sent_per_party: [usize; 3],
}

/// Isolated single-party `(2, 3)` RSS MPC state machine holding ONLY party `party`'s two
/// pairwise PRZS seeds `(pair_prev, pair_next)` and point-to-point channels to its two neighbors.
pub struct Rss3PcKeygenParty {
    pub party: usize,
    pub pair_prev: [u8; 32],
    pub pair_next: [u8; 32],
    tx_prev: std::sync::mpsc::Sender<Vec<u8>>,
    rx_prev: std::sync::mpsc::Receiver<Vec<u8>>,
    tx_next: std::sync::mpsc::Sender<Vec<u8>>,
    rx_next: std::sync::mpsc::Receiver<Vec<u8>>,
    prss_ctr: u64,
    pub rounds: usize,
    pub bytes_sent: usize,
}

impl Rss3PcKeygenParty {
    pub fn spawn_connected_triple(pair_seeds: [[u8; 32]; 3]) -> [Self; 3] {
        let (tx01, rx01) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx10, rx10) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx12, rx12) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx21, rx21) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx20, rx20) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx02, rx02) = std::sync::mpsc::channel::<Vec<u8>>();

        [
            Self {
                party: 0,
                pair_prev: pair_seeds[2],
                pair_next: pair_seeds[0],
                tx_prev: tx02,
                rx_prev: rx20,
                tx_next: tx01,
                rx_next: rx10,
                prss_ctr: 0,
                rounds: 0,
                bytes_sent: 0,
            },
            Self {
                party: 1,
                pair_prev: pair_seeds[0],
                pair_next: pair_seeds[1],
                tx_prev: tx10,
                rx_prev: rx01,
                tx_next: tx12,
                rx_next: rx21,
                prss_ctr: 0,
                rounds: 0,
                bytes_sent: 0,
            },
            Self {
                party: 2,
                pair_prev: pair_seeds[1],
                pair_next: pair_seeds[2],
                tx_prev: tx21,
                rx_prev: rx12,
                tx_next: tx20,
                rx_next: rx02,
                prss_ctr: 0,
                rounds: 0,
                bytes_sent: 0,
            },
        ]
    }

    #[inline]
    fn next_call(&mut self) -> u64 {
        let c = self.prss_ctr;
        self.prss_ctr += 1;
        c
    }

    fn edge_bytes(&self, seed: &[u8; 32], tag: &[u8], call: u64, out: &mut [u8]) {
        let mut inp = Vec::with_capacity(52 + tag.len());
        inp.extend_from_slice(b"dark-nonlin/rss3pc-dkg/v1/");
        inp.extend_from_slice(tag);
        inp.extend_from_slice(seed);
        inp.extend_from_slice(&call.to_le_bytes());
        turboshake256(&inp, 0x1F, out);
    }

    fn edge_trits(&self, seed: &[u8; 32], tag: &[u8], call: u64, n: usize) -> Vec<u8> {
        let mut raw = vec![0u8; n * 2 + 8];
        self.edge_bytes(seed, tag, call, &mut raw);
        let mut out = Vec::with_capacity(n);
        for &b in &raw {
            if b < 252 {
                out.push(b % 3);
                if out.len() == n {
                    return out;
                }
            }
        }
        while out.len() < n {
            out.push(raw[out.len() % raw.len()] % 3);
        }
        out
    }

    fn send_prev_recv_next(&mut self, msg: Vec<u8>) -> Vec<u8> {
        self.rounds += 1;
        self.bytes_sent += msg.len();
        self.tx_prev.send(msg).unwrap();
        self.rx_next.recv().unwrap()
    }

    fn broadcast_both(&mut self, msg: Vec<u8>) -> (Vec<u8>, Vec<u8>) {
        self.rounds += 1;
        self.bytes_sent += 2 * msg.len();
        self.tx_prev.send(msg.clone()).unwrap();
        self.tx_next.send(msg).unwrap();
        let from_prev = self.rx_prev.recv().unwrap();
        let from_next = self.rx_next.recv().unwrap();
        (from_prev, from_next)
    }

    fn and_bits_batch(&mut self, xs: &[RssBitShare], ys: &[RssBitShare]) -> Vec<RssBitShare> {
        assert_eq!(xs.len(), ys.len());
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.next_call();
        let nbytes = n.div_ceil(8);
        let mut r_prev = vec![0u8; nbytes];
        let mut r_next = vec![0u8; nbytes];
        self.edge_bytes(&self.pair_prev, b"and-przs", call, &mut r_prev);
        self.edge_bytes(&self.pair_next, b"and-przs", call, &mut r_next);
        let mut z_me = Vec::with_capacity(n);
        for i in 0..n {
            let przs = (((r_next[i >> 3] ^ r_prev[i >> 3]) >> (i & 7)) & 1) == 1;
            z_me.push(xs[i].local_and_additive(ys[i]) ^ przs);
        }
        let mut msg = Vec::with_capacity(nbytes);
        enc_bits(&mut msg, &z_me);
        let peer = self.send_prev_recv_next(msg);
        let mut off = 0;
        let z_next = dec_bits(&peer, &mut off, n);
        (0..n).map(|i| RssBitShare { b0: z_me[i], b1: z_next[i] }).collect()
    }

    fn mul_z3_batch(&mut self, xs: &[RssZ3Share], ys: &[RssZ3Share]) -> Vec<RssZ3Share> {
        assert_eq!(xs.len(), ys.len());
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.next_call();
        let rp = self.edge_trits(&self.pair_prev, b"z3-mul", call, n);
        let rn = self.edge_trits(&self.pair_next, b"z3-mul", call, n);
        let z_me: Vec<u8> = (0..n)
            .map(|i| z3_add(xs[i].local_mul_additive(ys[i]), z3_sub(rn[i], rp[i])))
            .collect();
        let z_next = self.send_prev_recv_next(z_me.clone());
        (0..n).map(|i| RssZ3Share { s0: z_me[i], s1: z_next[i] }).collect()
    }

    pub fn mul_ring_batch(&mut self, xs: &[RssShare], ys: &[RssShare], ring: FssRing) -> Vec<RssShare> {
        assert_eq!(xs.len(), ys.len());
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.next_call();
        let mut rp = vec![0u8; n * 16];
        let mut rn = vec![0u8; n * 16];
        self.edge_bytes(&self.pair_prev, b"ring-mul", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"ring-mul", call, &mut rn);
        let mut z_me = Vec::with_capacity(n);
        let mut msg = Vec::with_capacity(n * 8);
        for i in 0..n {
            let up = ring.reduce128(u128::from_le_bytes(rp[16 * i..16 * i + 16].try_into().unwrap()));
            let un = ring.reduce128(u128::from_le_bytes(rn[16 * i..16 * i + 16].try_into().unwrap()));
            let cross = ring.add(
                ring.mul(xs[i].s0, ys[i].s0),
                ring.add(ring.mul(xs[i].s0, ys[i].s1), ring.mul(xs[i].s1, ys[i].s0)),
            );
            let t = ring.add(cross, ring.sub(un, up));
            z_me.push(t);
            msg.extend_from_slice(&t.to_le_bytes());
        }
        let peer = self.send_prev_recv_next(msg);
        (0..n)
            .map(|i| {
                let s1 = u64::from_le_bytes(peer[8 * i..8 * i + 8].try_into().unwrap());
                RssShare { s0: z_me[i], s1 }
            })
            .collect()
    }

    fn mul_bit_u128_batch(&mut self, bits: &[RssBitShare], vecs: &[RssU128Share]) -> Vec<RssU128Share> {
        assert_eq!(bits.len(), vecs.len());
        let n = bits.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.next_call();
        let mut rp = vec![0u8; n * 16];
        let mut rn = vec![0u8; n * 16];
        self.edge_bytes(&self.pair_prev, b"u128-bm", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"u128-bm", call, &mut rn);
        let mut z_me = Vec::with_capacity(n);
        let mut msg = Vec::with_capacity(n * 16);
        for i in 0..n {
            let up = u128::from_le_bytes(rp[16 * i..16 * i + 16].try_into().unwrap());
            let un = u128::from_le_bytes(rn[16 * i..16 * i + 16].try_into().unwrap());
            let t = RssU128Share::local_bit_mul_additive(bits[i], vecs[i]) ^ un ^ up;
            z_me.push(t);
            msg.extend_from_slice(&t.to_le_bytes());
        }
        let peer = self.send_prev_recv_next(msg);
        (0..n)
            .map(|i| {
                let s1 = u128::from_le_bytes(peer[16 * i..16 * i + 16].try_into().unwrap());
                RssU128Share { s0: z_me[i], s1 }
            })
            .collect()
    }

    /// Simultaneously secret-share each party `q`'s private bits `my_bits` into `[shares_from_0, shares_from_1, shares_from_2]`.
    fn input_bits_all(&mut self, my_bits: &[bool]) -> [Vec<RssBitShare>; 3] {
        let m = my_bits.len();
        let nbytes = m.div_ceil(8);
        let call = self.next_call();
        let me = self.party;
        let prev = (me + 2) % 3;
        let next = (me + 1) % 3;

        let edge_bits = |seed: &[u8; 32], dealer: usize| -> Vec<bool> {
            let mut raw = vec![0u8; nbytes];
            let mut tag = *b"in-bit-0";
            tag[7] = b'0' + (dealer as u8);
            self.edge_bytes(seed, &tag, call, &mut raw);
            let mut off = 0;
            dec_bits(&raw, &mut off, m)
        };

        let u_me_prev = edge_bits(&self.pair_prev, me);
        let u_me_next = edge_bits(&self.pair_next, me);
        let u_prev_shared = edge_bits(&self.pair_prev, prev);
        let u_next_shared = edge_bits(&self.pair_next, next);
        let y_opp_me: Vec<bool> = (0..m).map(|i| my_bits[i] ^ u_me_prev[i] ^ u_me_next[i]).collect();
        let mut msg = Vec::with_capacity(nbytes);
        enc_bits(&mut msg, &y_opp_me);
        let (from_prev_raw, from_next_raw) = self.broadcast_both(msg);
        let (mut o1, mut o2) = (0, 0);
        let y_from_prev = dec_bits(&from_prev_raw, &mut o1, m);
        let y_from_next = dec_bits(&from_next_raw, &mut o2, m);

        let mut out: [Vec<RssBitShare>; 3] = Default::default();
        out[me] = (0..m).map(|i| RssBitShare { b0: u_me_prev[i], b1: u_me_next[i] }).collect();
        out[prev] = (0..m).map(|i| RssBitShare { b0: u_prev_shared[i], b1: y_from_prev[i] }).collect();
        out[next] = (0..m).map(|i| RssBitShare { b0: y_from_next[i], b1: u_next_shared[i] }).collect();
        out
    }

    fn input_u128_all(&mut self, my_vals: &[u128]) -> [Vec<RssU128Share>; 3] {
        let m = my_vals.len();
        let call = self.next_call();
        let me = self.party;
        let prev = (me + 2) % 3;
        let next = (me + 1) % 3;

        let edge_u128 = |seed: &[u8; 32], dealer: usize| -> Vec<u128> {
            let mut raw = vec![0u8; m * 16];
            let mut tag = *b"in-128-0";
            tag[7] = b'0' + (dealer as u8);
            self.edge_bytes(seed, &tag, call, &mut raw);
            (0..m)
                .map(|i| u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap()))
                .collect()
        };

        let u_me_prev = edge_u128(&self.pair_prev, me);
        let u_me_next = edge_u128(&self.pair_next, me);
        let u_prev_sh = edge_u128(&self.pair_prev, prev);
        let u_next_sh = edge_u128(&self.pair_next, next);
        let mut msg = Vec::with_capacity(m * 16);
        for i in 0..m {
            msg.extend_from_slice(&(my_vals[i] ^ u_me_prev[i] ^ u_me_next[i]).to_le_bytes());
        }
        let (fp, fnx) = self.broadcast_both(msg);
        let dec = |b: &[u8]| -> Vec<u128> {
            (0..m)
                .map(|i| u128::from_le_bytes(b[16 * i..16 * i + 16].try_into().unwrap()))
                .collect()
        };
        let y_from_prev = dec(&fp);
        let y_from_next = dec(&fnx);

        let mut out: [Vec<RssU128Share>; 3] = Default::default();
        out[me] = (0..m).map(|i| RssU128Share { s0: u_me_prev[i], s1: u_me_next[i] }).collect();
        out[prev] = (0..m).map(|i| RssU128Share { s0: u_prev_sh[i], s1: y_from_prev[i] }).collect();
        out[next] = (0..m).map(|i| RssU128Share { s0: y_from_next[i], s1: u_next_sh[i] }).collect();
        out
    }

    fn input_z3_all(&mut self, my_trits: &[u8]) -> [Vec<RssZ3Share>; 3] {
        let m = my_trits.len();
        let call = self.next_call();
        let me = self.party;
        let prev = (me + 2) % 3;
        let next = (me + 1) % 3;

        let edge_z3 = |seed: &[u8; 32], dealer: usize| -> Vec<u8> {
            let mut tag = *b"in-z3--0";
            tag[7] = b'0' + (dealer as u8);
            self.edge_trits(seed, &tag, call, m)
        };

        let u_me_prev = edge_z3(&self.pair_prev, me);
        let u_me_next = edge_z3(&self.pair_next, me);
        let u_prev_sh = edge_z3(&self.pair_prev, prev);
        let u_next_sh = edge_z3(&self.pair_next, next);
        let y_opp: Vec<u8> = (0..m)
            .map(|i| z3_sub(z3_sub(my_trits[i] % 3, u_me_prev[i]), u_me_next[i]))
            .collect();
        let (y_from_prev, y_from_next) = self.broadcast_both(y_opp);

        let mut out: [Vec<RssZ3Share>; 3] = Default::default();
        out[me] = (0..m).map(|i| RssZ3Share { s0: u_me_prev[i], s1: u_me_next[i] }).collect();
        out[prev] = (0..m).map(|i| RssZ3Share { s0: u_prev_sh[i], s1: y_from_prev[i] }).collect();
        out[next] = (0..m).map(|i| RssZ3Share { s0: y_from_next[i], s1: u_next_sh[i] }).collect();
        out
    }

    fn input_ring_all(&mut self, my_vals: &[u64], ring: FssRing) -> [Vec<RssShare>; 3] {
        let m = my_vals.len();
        let call = self.next_call();
        let me = self.party;
        let prev = (me + 2) % 3;
        let next = (me + 1) % 3;

        let edge_ring = |seed: &[u8; 32], dealer: usize| -> Vec<u64> {
            let mut raw = vec![0u8; m * 16];
            let mut tag = *b"in-rng-0";
            tag[7] = b'0' + (dealer as u8);
            self.edge_bytes(seed, &tag, call, &mut raw);
            (0..m)
                .map(|i| ring.reduce128(u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap())))
                .collect()
        };

        let u_me_prev = edge_ring(&self.pair_prev, me);
        let u_me_next = edge_ring(&self.pair_next, me);
        let u_prev_sh = edge_ring(&self.pair_prev, prev);
        let u_next_sh = edge_ring(&self.pair_next, next);
        let mut msg = Vec::with_capacity(m * 8);
        for i in 0..m {
            let y = ring.sub(ring.sub(ring.reduce(my_vals[i]), u_me_prev[i]), u_me_next[i]);
            msg.extend_from_slice(&y.to_le_bytes());
        }
        let (fp, fnx) = self.broadcast_both(msg);
        let dec = |b: &[u8]| -> Vec<u64> {
            (0..m).map(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())).collect()
        };
        let y_from_prev = dec(&fp);
        let y_from_next = dec(&fnx);

        let mut out: [Vec<RssShare>; 3] = Default::default();
        out[me] = (0..m).map(|i| RssShare { s0: u_me_prev[i], s1: u_me_next[i] }).collect();
        out[prev] = (0..m).map(|i| RssShare { s0: u_prev_sh[i], s1: y_from_prev[i] }).collect();
        out[next] = (0..m).map(|i| RssShare { s0: y_from_next[i], s1: u_next_sh[i] }).collect();
        out
    }

    fn prss_ring_batch(&mut self, n: usize, ring: FssRing) -> Vec<RssShare> {
        let call = self.next_call();
        let mut rp = vec![0u8; n * 16];
        let mut rn = vec![0u8; n * 16];
        self.edge_bytes(&self.pair_prev, b"prss-rng", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"prss-rng", call, &mut rn);
        (0..n)
            .map(|i| RssShare {
                s0: ring.reduce128(u128::from_le_bytes(rp[16 * i..16 * i + 16].try_into().unwrap())),
                s1: ring.reduce128(u128::from_le_bytes(rn[16 * i..16 * i + 16].try_into().unwrap())),
            })
            .collect()
    }

    fn prss_bits_batch(&mut self, n: usize) -> Vec<RssBitShare> {
        let call = self.next_call();
        let nb = n.div_ceil(8);
        let mut rp = vec![0u8; nb];
        let mut rn = vec![0u8; nb];
        self.edge_bytes(&self.pair_prev, b"prss-bit", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"prss-bit", call, &mut rn);
        let (mut o1, mut o2) = (0, 0);
        let bp = dec_bits(&rp, &mut o1, n);
        let bn = dec_bits(&rn, &mut o2, n);
        (0..n).map(|i| RssBitShare { b0: bp[i], b1: bn[i] }).collect()
    }

    fn b2a_z3_batch(&mut self, bits: &[RssBitShare]) -> Vec<RssZ3Share> {
        let n = bits.len();
        if n == 0 {
            return Vec::new();
        }
        let me = self.party;
        let mut y0 = Vec::with_capacity(n);
        let mut y1 = Vec::with_capacity(n);
        let mut y2 = Vec::with_capacity(n);
        for &b in bits {
            y0.push(match me {
                0 => RssZ3Share { s0: b.b0 as u8, s1: 0 },
                1 => RssZ3Share { s0: 0, s1: 0 },
                2 => RssZ3Share { s0: 0, s1: b.b1 as u8 },
                _ => unreachable!(),
            });
            y1.push(match me {
                0 => RssZ3Share { s0: 0, s1: b.b1 as u8 },
                1 => RssZ3Share { s0: b.b0 as u8, s1: 0 },
                2 => RssZ3Share { s0: 0, s1: 0 },
                _ => unreachable!(),
            });
            y2.push(match me {
                0 => RssZ3Share { s0: 0, s1: 0 },
                1 => RssZ3Share { s0: 0, s1: b.b1 as u8 },
                2 => RssZ3Share { s0: b.b0 as u8, s1: 0 },
                _ => unreachable!(),
            });
        }
        // In Z_3, `a xor b = a + b - 2*a*b = a + b + a*b (mod 3)`.
        let p01 = self.mul_z3_batch(&y0, &y1);
        let y01: Vec<RssZ3Share> = (0..n).map(|i| y0[i].add(y1[i]).add(p01[i])).collect();
        let p012 = self.mul_z3_batch(&y01, &y2);
        (0..n).map(|i| y01[i].add(y2[i]).add(p012[i])).collect()
    }

    pub fn b2a_ring_batch(&mut self, bits: &[RssBitShare], ring: FssRing) -> Vec<RssShare> {
        let n = bits.len();
        if n == 0 {
            return Vec::new();
        }
        let me = self.party;
        let mut y0 = Vec::with_capacity(n);
        let mut y1 = Vec::with_capacity(n);
        let mut y2 = Vec::with_capacity(n);
        for &b in bits {
            y0.push(match me {
                0 => RssShare { s0: b.b0 as u64, s1: 0 },
                1 => RssShare { s0: 0, s1: 0 },
                2 => RssShare { s0: 0, s1: b.b1 as u64 },
                _ => unreachable!(),
            });
            y1.push(match me {
                0 => RssShare { s0: 0, s1: b.b1 as u64 },
                1 => RssShare { s0: b.b0 as u64, s1: 0 },
                2 => RssShare { s0: 0, s1: 0 },
                _ => unreachable!(),
            });
            y2.push(match me {
                0 => RssShare { s0: 0, s1: 0 },
                1 => RssShare { s0: 0, s1: b.b1 as u64 },
                2 => RssShare { s0: b.b0 as u64, s1: 0 },
                _ => unreachable!(),
            });
        }
        let p01 = self.mul_ring_batch(&y0, &y1, ring);
        let y01: Vec<RssShare> = (0..n)
            .map(|i| y0[i].add(y1[i], ring).sub(p01[i].add(p01[i], ring), ring))
            .collect();
        let p012 = self.mul_ring_batch(&y01, &y2, ring);
        (0..n)
            .map(|i| y01[i].add(y2[i], ring).sub(p012[i].add(p012[i], ring), ring))
            .collect()
    }

    fn open_u128_and_z3(&mut self, u128s: &[RssU128Share], z3s: &[RssZ3Share]) -> (Vec<u128>, Vec<u8>) {
        let call = self.next_call();
        let nu = u128s.len();
        let nz = z3s.len();
        let mut rp = vec![0u8; nu * 16];
        let mut rn = vec![0u8; nu * 16];
        self.edge_bytes(&self.pair_prev, b"op-u128", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"op-u128", call, &mut rn);
        let tp = self.edge_trits(&self.pair_prev, b"op-z3", call, nz);
        let tn = self.edge_trits(&self.pair_next, b"op-z3", call, nz);

        let mut my_u = Vec::with_capacity(nu);
        let mut msg = Vec::with_capacity(nu * 16 + nz);
        for i in 0..nu {
            let up = u128::from_le_bytes(rp[16 * i..16 * i + 16].try_into().unwrap());
            let un = u128::from_le_bytes(rn[16 * i..16 * i + 16].try_into().unwrap());
            let a = u128s[i].s0 ^ un ^ up;
            my_u.push(a);
            msg.extend_from_slice(&a.to_le_bytes());
        }
        let mut my_z = Vec::with_capacity(nz);
        for i in 0..nz {
            let a = z3_add(z3s[i].s0, z3_sub(tn[i], tp[i]));
            my_z.push(a);
            msg.push(a);
        }
        let (fp, fnx) = self.broadcast_both(msg);
        let out_u = (0..nu)
            .map(|i| {
                let vp = u128::from_le_bytes(fp[16 * i..16 * i + 16].try_into().unwrap());
                let vn = u128::from_le_bytes(fnx[16 * i..16 * i + 16].try_into().unwrap());
                my_u[i] ^ vp ^ vn
            })
            .collect();
        let base = nu * 16;
        let out_z = (0..nz)
            .map(|i| z3_add(z3_add(my_z[i], fp[base + i]), fnx[base + i]))
            .collect();
        (out_u, out_z)
    }

    fn open_ring_batch(&mut self, xs: &[RssShare], ring: FssRing) -> Vec<u64> {
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.next_call();
        let mut rp = vec![0u8; n * 16];
        let mut rn = vec![0u8; n * 16];
        self.edge_bytes(&self.pair_prev, b"op-ring", call, &mut rp);
        self.edge_bytes(&self.pair_next, b"op-ring", call, &mut rn);
        let mut my_a = Vec::with_capacity(n);
        let mut msg = Vec::with_capacity(n * 8);
        for i in 0..n {
            let up = ring.reduce128(u128::from_le_bytes(rp[16 * i..16 * i + 16].try_into().unwrap()));
            let un = ring.reduce128(u128::from_le_bytes(rn[16 * i..16 * i + 16].try_into().unwrap()));
            let a = ring.add(xs[i].s0, ring.sub(un, up));
            my_a.push(a);
            msg.extend_from_slice(&a.to_le_bytes());
        }
        let (fp, fnx) = self.broadcast_both(msg);
        (0..n)
            .map(|i| {
                let vp = u64::from_le_bytes(fp[8 * i..8 * i + 8].try_into().unwrap());
                let vn = u64::from_le_bytes(fnx[8 * i..8 * i + 8].try_into().unwrap());
                ring.add(ring.add(my_a[i], vp), vn)
            })
            .collect()
    }

    /// Unsigned `n`-bit ripple-carry addition of secret LSB-first `a_bits` and public `k_pub`,
    /// returning `(sum_bits_lsb, carry_out_bit)` where `carry_out_bit == 1[a + k_pub >= 2^n]`.
    pub fn binary_add_public(
        &mut self,
        a_bits: &[RssBitShare],
        k_pub: u64,
    ) -> (Vec<RssBitShare>, RssBitShare) {
        let n = a_bits.len();
        let me = self.party;
        let mut sum_bits = Vec::with_capacity(n);
        let mut carry = RssBitShare::public_const(me, false);
        for (i, &ai) in a_bits.iter().enumerate() {
            let ki = ((k_pub >> i) & 1) == 1;
            let s_no_k = ai.xor(carry);
            sum_bits.push(if ki { s_no_k.not(me) } else { s_no_k });
            let ac = self.and_bits_batch(&[ai], &[carry])[0];
            carry = if ki { ai.xor(carry).xor(ac) } else { ac };
        }
        (sum_bits, carry)
    }

    /// Unsigned two's-complement negation `(-a) mod 2^n` on LSB-first binary RSS bit shares.
    pub fn binary_neg_mod2n(&mut self, a_bits: &[RssBitShare]) -> Vec<RssBitShare> {
        let me = self.party;
        let inv: Vec<RssBitShare> = a_bits.iter().map(|&b| b.not(me)).collect();
        self.binary_add_public(&inv, 1).0
    }

    /// Compute `e_bin[p][c] = (b_p ^ b_{p+1}) & (b_p ^ b_{p+2})` (`p in 0..3`, `c in 0..3`) from each
    /// party's local bucket count parity `my_parity[c]`, identifying `pi(c)` obliviously.
    fn bucket_owner_indicators_bin(&mut self, my_parity: [bool; 3]) -> [[RssBitShare; 3]; 3] {
        let b_sh = self.input_bits_all(&my_parity);
        let mut lhs = Vec::with_capacity(9);
        let mut rhs = Vec::with_capacity(9);
        for p in 0..3 {
            let p1 = (p + 1) % 3;
            let p2 = (p + 2) % 3;
            for c in 0..3 {
                lhs.push(b_sh[p][c].xor(b_sh[p1][c]));
                rhs.push(b_sh[p][c].xor(b_sh[p2][c]));
            }
        }
        let prods = self.and_bits_batch(&lhs, &rhs);
        let mut e = [[RssBitShare::default(); 3]; 3];
        for p in 0..3 {
            for c in 0..3 {
                e[p][c] = prods[3 * p + c];
            }
        }
        e
    }

    /// Compute one `RssTreeLevelCw` collaboratively from the 3 parties' local bucket aggregates
    /// `(sl_agg, sr_agg, cl_agg, cr_agg)` and already-computed owner indicators `e_bin[p][c]`,
    /// without revealing `alpha_bit`, `ids`, or any party's seeds.
    fn compute_tree_level_cw(
        &mut self,
        alpha_bit: RssBitShare,
        alpha_z3: RssZ3Share,
        e_bin: &[[RssBitShare; 3]; 3],
        sl_agg: [u128; 3],
        sr_agg: [u128; 3],
        cl_agg: [u8; 3],
        cr_agg: [u8; 3],
    ) -> RssTreeLevelCw {
        let me = self.party;
        // Convert `e_bin[p][c]` to Z_3 shares `e_z3[p][c]`.
        let flat_ebin: Vec<RssBitShare> = (0..3).flat_map(|p| (0..3).map(move |c| e_bin[p][c])).collect();
        let flat_ez3 = self.b2a_z3_batch(&flat_ebin);
        let mut e_z3 = [[RssZ3Share::default(); 3]; 3];
        for p in 0..3 {
            for c in 0..3 {
                e_z3[p][c] = flat_ez3[3 * p + c];
            }
        }

        // Share local `sl_agg, sr_agg` (6 u128s) and `cl_agg, cr_agg` (6 trits).
        let u_in = self.input_u128_all(&[sl_agg[0], sl_agg[1], sl_agg[2], sr_agg[0], sr_agg[1], sr_agg[2]]);
        let z_in = self.input_z3_all(&[cl_agg[0], cl_agg[1], cl_agg[2], cr_agg[0], cr_agg[1], cr_agg[2]]);

        // Extract on-path `(sl_on[c], sr_on[c])` via `(e_bin[p][c] ^ e_bin[(p+1)%3][c]) * agg[p][c]`.
        let mut bm_bits = Vec::with_capacity(18);
        let mut bm_vecs = Vec::with_capacity(18);
        for c in 0..3 {
            for p in 0..3 {
                let mask_b = e_bin[p][c].xor(e_bin[(p + 1) % 3][c]);
                bm_bits.push(mask_b);
                bm_vecs.push(u_in[p][c]);
                bm_bits.push(mask_b);
                bm_vecs.push(u_in[p][3 + c]);
            }
        }
        let bm_out = self.mul_bit_u128_batch(&bm_bits, &bm_vecs);
        let mut sl_on = [RssU128Share::default(); 3];
        let mut sr_on = [RssU128Share::default(); 3];
        for c in 0..3 {
            for p in 0..3 {
                let base = (3 * c + p) * 2;
                sl_on[c] = sl_on[c].xor(bm_out[base]);
                sr_on[c] = sr_on[c].xor(bm_out[base + 1]);
            }
        }

        // `[s_cw1] = (sz_r ^ so_r) ^ alpha_bit * (sz_l ^ so_l ^ sz_r ^ so_r)`, likewise `[s_cw2]`.
        let diff_zo_r = sr_on[0].xor(sr_on[1]);
        let diff_zb_r = sr_on[0].xor(sr_on[2]);
        let delta_zo = sl_on[0].xor(sl_on[1]).xor(diff_zo_r);
        let delta_zb = sl_on[0].xor(sl_on[2]).xor(diff_zb_r);
        let sel_s = self.mul_bit_u128_batch(&[alpha_bit, alpha_bit], &[delta_zo, delta_zb]);
        let s_cw1_sh = diff_zo_r.xor(sel_s[0]);
        let s_cw2_sh = diff_zb_r.xor(sel_s[1]);

        // Extract on-path `(cl_on[c], cr_on[c])` in Z_3 via `(e_z3[p][c] - e_z3[(p+1)%3][c]) * agg[p][c]`.
        let mut zm_lhs = Vec::with_capacity(18);
        let mut zm_rhs = Vec::with_capacity(18);
        for c in 0..3 {
            for p in 0..3 {
                let mask_z = e_z3[p][c].sub(e_z3[(p + 1) % 3][c]);
                zm_lhs.push(mask_z);
                zm_rhs.push(z_in[p][c]);
                zm_lhs.push(mask_z);
                zm_rhs.push(z_in[p][3 + c]);
            }
        }
        let zm_out = self.mul_z3_batch(&zm_lhs, &zm_rhs);
        let mut cl_on = [RssZ3Share::default(); 3];
        let mut cr_on = [RssZ3Share::default(); 3];
        for c in 0..3 {
            for p in 0..3 {
                let base = (3 * c + p) * 2;
                cl_on[c] = cl_on[c].add(zm_out[base]);
                cr_on[c] = cr_on[c].add(zm_out[base + 1]);
            }
        }

        // Fresh PRSS coin `flip in {0, 1}` -> `off_o = 1 + flip mod 3`, `off_b = 2 - flip mod 3`.
        let flip_bit = self.prss_bits_batch(1)[0];
        let flip_z3 = self.b2a_z3_batch(&[flip_bit])[0];
        let one_z3 = RssZ3Share::public_const(me, 1);
        let two_z3 = RssZ3Share::public_const(me, 2);
        let off_o = one_z3.add(flip_z3);
        let off_b = two_z3.sub(flip_z3);
        let not_a_z3 = one_z3.sub(alpha_z3);

        let off_muls = self.mul_z3_batch(&[not_a_z3, alpha_z3, not_a_z3, alpha_z3], &[off_o, off_o, off_b, off_b]);
        let c_cw1_l_sh = cl_on[0].sub(cl_on[1]).add(off_muls[0]);
        let c_cw1_r_sh = cr_on[0].sub(cr_on[1]).add(off_muls[1]);
        let c_cw2_l_sh = cl_on[0].sub(cl_on[2]).add(off_muls[2]);
        let c_cw2_r_sh = cr_on[0].sub(cr_on[2]).add(off_muls[3]);

        let (s_opened, c_opened) = self.open_u128_and_z3(
            &[s_cw1_sh, s_cw2_sh],
            &[c_cw1_l_sh, c_cw1_r_sh, c_cw2_l_sh, c_cw2_r_sh],
        );
        RssTreeLevelCw {
            s_cw1: s_opened[0].to_le_bytes(),
            s_cw2: s_opened[1].to_le_bytes(),
            c_cw1_l: c_opened[0],
            c_cw1_r: c_opened[1],
            c_cw2_l: c_opened[2],
            c_cw2_r: c_opened[3],
        }
    }

    /// Route `count` target payloads `targets[idx]` into 3 zero-sum correction-word tables
    /// `cw[id][idx] = [full[0], full[1]]` using owner indicators `e_ring[p][c]`, local bucket sums
    /// of `(acc0 + g_self)` and `(acc1 + g_next)` (where off-path sums cancel via RSS symmetry!).
    fn compute_zero_sum_value_cws(
        &mut self,
        e_ring: &[[RssShare; 3]; 3],
        targets: &[RssShare],
        my_self_sum: &[Vec<u64>; 3],
        my_next_sum: &[Vec<u64>; 3],
        acc0_sum: Option<[u64; 3]>,
        acc1_sum: Option<[u64; 3]>,
        ring: FssRing,
    ) -> [Vec<[u64; 2]>; 3] {
        let count = targets.len();
        let mut flat_local = Vec::with_capacity(6 * count + 6);
        for c in 0..3 {
            flat_local.extend_from_slice(&my_self_sum[c]);
            flat_local.extend_from_slice(&my_next_sum[c]);
        }
        if let (Some(a0), Some(a1)) = (acc0_sum, acc1_sum) {
            flat_local.extend_from_slice(&a0);
            flat_local.extend_from_slice(&a1);
        }
        let in_sh = self.input_ring_all(&flat_local, ring);

        // Fresh PRSS random masks `(r0, r1)` per target so `(w0, w1, target - w0 - w1)` is a fresh RSS split.
        let prss = self.prss_ring_batch(2 * count, ring);
        let mut w_splits: Vec<[RssShare; 3]> = Vec::with_capacity(count);
        for idx in 0..count {
            let w0 = prss[2 * idx];
            let w1 = prss[2 * idx + 1];
            let w2 = targets[idx].sub(w0, ring).sub(w1, ring);
            w_splits.push([w0, w1, w2]);
        }

        // First mul round: extract on-path `(g_self_on[c][idx], g_next_on[c][idx], w_pstar[c][idx], w_nxstar[c][idx])`
        // plus optional DCF `(acc0_on[c], acc1_on[c])`.
        let mut m1_l = Vec::new();
        let mut m1_r = Vec::new();
        for c in 0..3 {
            let base_self = 2 * c * count;
            let base_next = (2 * c + 1) * count;
            for idx in 0..count {
                for p in 0..3 {
                    // `g_self_on`: `e[p][c] * self_sum[p] - e[(p+1)%3][c] * next_sum[p]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(in_sh[p][base_self + idx]);
                    m1_l.push(e_ring[(p + 1) % 3][c]);
                    m1_r.push(in_sh[p][base_next + idx]);
                    // `g_next_on`: `e[p][c] * next_sum[p] - e[(p+2)%3][c] * self_sum[p]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(in_sh[p][base_next + idx]);
                    m1_l.push(e_ring[(p + 2) % 3][c]);
                    m1_r.push(in_sh[p][base_self + idx]);
                    // `w_pstar = sum_p e[p][c] * w[p]`, `w_nxstar = sum_p e[p][c] * w[(p+1)%3]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(w_splits[idx][p]);
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(w_splits[idx][(p + 1) % 3]);
                }
            }
            if acc0_sum.is_some() {
                let a0_off = 6 * count;
                let a1_off = 6 * count + 3;
                for p in 0..3 {
                    // `acc0_on`: `e[p][c] * A0[p][c] - e[(p+1)%3][c] * A1[p][c]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(in_sh[p][a0_off + c]);
                    m1_l.push(e_ring[(p + 1) % 3][c]);
                    m1_r.push(in_sh[p][a1_off + c]);
                    // `acc1_on`: `e[p][c] * A1[p][c] - e[(p+2)%3][c] * A0[p][c]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(in_sh[p][a1_off + c]);
                    m1_l.push(e_ring[(p + 2) % 3][c]);
                    m1_r.push(in_sh[p][a0_off + c]);
                }
            }
        }
        let m1_out = self.mul_ring_batch(&m1_l, &m1_r, ring);

        // Assemble `(lp, lnx, lpv)` per `(c, idx)` and route to `[full[0], full[1]]` in second mul round.
        let mut cursor = 0usize;
        let mut m2_l = Vec::with_capacity(3 * count * 6);
        let mut m2_r = Vec::with_capacity(3 * count * 6);
        for c in 0..3 {
            let mut lp_vec = Vec::with_capacity(count);
            let mut lnx_vec = Vec::with_capacity(count);
            for _idx in 0..count {
                let mut g_self_on = RssShare::default();
                let mut g_next_on = RssShare::default();
                let mut w_ps = RssShare::default();
                let mut w_nx = RssShare::default();
                for _p in 0..3 {
                    g_self_on = g_self_on.add(m1_out[cursor].sub(m1_out[cursor + 1], ring), ring);
                    g_next_on = g_next_on.add(m1_out[cursor + 2].sub(m1_out[cursor + 3], ring), ring);
                    w_ps = w_ps.add(m1_out[cursor + 4], ring);
                    w_nx = w_nx.add(m1_out[cursor + 5], ring);
                    cursor += 6;
                }
                lp_vec.push(w_ps.sub(g_self_on, ring));
                lnx_vec.push(w_nx.sub(g_next_on, ring));
            }
            if acc0_sum.is_some() {
                let mut acc0_on = RssShare::default();
                let mut acc1_on = RssShare::default();
                for _p in 0..3 {
                    acc0_on = acc0_on.add(m1_out[cursor].sub(m1_out[cursor + 1], ring), ring);
                    acc1_on = acc1_on.add(m1_out[cursor + 2].sub(m1_out[cursor + 3], ring), ring);
                    cursor += 4;
                }
                for idx in 0..count {
                    lp_vec[idx] = lp_vec[idx].sub(acc0_on, ring);
                    lnx_vec[idx] = lnx_vec[idx].sub(acc1_on, ring);
                }
            }
            for idx in 0..count {
                let lp = lp_vec[idx];
                let lnx = lnx_vec[idx];
                let zero = RssShare::default();
                let lpv = zero.sub(lp.add(lnx, ring), ring);
                // `full[0] = e[0]*lp + e[1]*lpv + e[2]*lnx`
                m2_l.extend_from_slice(&[e_ring[0][c], e_ring[1][c], e_ring[2][c]]);
                m2_r.extend_from_slice(&[lp, lpv, lnx]);
                // `full[1] = e[0]*lnx + e[1]*lp + e[2]*lpv`
                m2_l.extend_from_slice(&[e_ring[0][c], e_ring[1][c], e_ring[2][c]]);
                m2_r.extend_from_slice(&[lnx, lp, lpv]);
            }
        }
        let m2_out = self.mul_ring_batch(&m2_l, &m2_r, ring);
        let mut to_open = Vec::with_capacity(3 * count * 2);
        for i in 0..(3 * count * 2) {
            let s = m2_out[3 * i].add(m2_out[3 * i + 1], ring).add(m2_out[3 * i + 2], ring);
            to_open.push(s);
        }
        let opened = self.open_ring_batch(&to_open, ring);
        let mut out: [Vec<[u64; 2]>; 3] = std::array::from_fn(|_| Vec::with_capacity(count));
        for c in 0..3 {
            for idx in 0..count {
                let off = (c * count + idx) * 2;
                out[c].push([opened[off], opened[off + 1]]);
            }
        }
        out
    }

    /// Run this party's isolated 3PC distributed `RssDirectDpfKey` generation over message-passing channels.
    /// `alpha_bits_lsb` has length `domain_bits` (`alpha_bits_lsb[i]` is bit `(alpha >> i) & 1`).
    pub fn keygen_dpf(
        &mut self,
        domain_bits: usize,
        alpha_bits_lsb: &[RssBitShare],
        beta_rss: &[RssShare],
        ring: FssRing,
        own_root_seed: [u8; 16],
        use_early_termination: bool,
    ) -> RssDirectDpfKey {
        assert!((1..=20).contains(&domain_bits));
        assert_eq!(alpha_bits_lsb.len(), domain_bits);
        assert!(!beta_rss.is_empty());
        let leaf_bits = if use_early_termination && domain_bits >= RSS_DPF_LEAF_BITS {
            RSS_DPF_LEAF_BITS
        } else {
            0
        };
        let depth = domain_bits - leaf_bits;
        let slots = 1usize << leaf_bits;
        let payload_len = beta_rss.len();
        let me = self.party;

        let top_alpha_bits: Vec<RssBitShare> = (0..depth)
            .map(|lvl| alpha_bits_lsb[domain_bits - 1 - lvl])
            .collect();
        let top_alpha_z3 = self.b2a_z3_batch(&top_alpha_bits);

        let mut cur_nodes: Vec<([u8; 16], u8)> = vec![(own_root_seed, me as u8)];
        let mut levels = Vec::with_capacity(depth);

        for lvl in 0..depth {
            let mut parity = [false; 3];
            let mut sl_agg = [0u128; 3];
            let mut sr_agg = [0u128; 3];
            let mut cl_agg = [0u8; 3];
            let mut cr_agg = [0u8; 3];
            let mut expanded = Vec::with_capacity(cur_nodes.len());
            for &(s, id) in &cur_nodes {
                let ch = prg_rss_tree_children(&s, DOM_RSS_DPF_NODE);
                let c = id as usize;
                parity[c] = !parity[c];
                sl_agg[c] ^= u128::from_le_bytes(ch.0);
                sr_agg[c] ^= u128::from_le_bytes(ch.2);
                cl_agg[c] = z3_add(cl_agg[c], ch.1);
                cr_agg[c] = z3_add(cr_agg[c], ch.3);
                expanded.push((id, ch));
            }
            let e_bin = self.bucket_owner_indicators_bin(parity);
            let cw = self.compute_tree_level_cw(
                top_alpha_bits[lvl],
                top_alpha_z3[lvl],
                &e_bin,
                sl_agg,
                sr_agg,
                cl_agg,
                cr_agg,
            );
            let mut next_nodes = Vec::with_capacity(cur_nodes.len() * 2);
            for (id, ch) in expanded {
                next_nodes.push(rss_tree_step_eval(id, false, ch, &cw));
                next_nodes.push(rss_tree_step_eval(id, true, ch, &cw));
            }
            cur_nodes = next_nodes;
            levels.push(cw);
        }

        // Leaf correction words.
        let n_entries = slots * payload_len;
        let nx = (me + 1) % 3;
        let mut leaf_parity = [false; 3];
        let mut g_self_sum: [Vec<u64>; 3] = std::array::from_fn(|_| vec![0u64; n_entries]);
        let mut g_next_sum: [Vec<u64>; 3] = std::array::from_fn(|_| vec![0u64; n_entries]);
        for &(s, id) in &cur_nodes {
            let c = id as usize;
            leaf_parity[c] = !leaf_parity[c];
            let g_leaf = prg_rss_leaf_triples(&s, DOM_RSS_DPF_LEAF, n_entries, ring);
            for idx in 0..n_entries {
                g_self_sum[c][idx] = ring.add(g_self_sum[c][idx], g_leaf[idx][me]);
                g_next_sum[c][idx] = ring.add(g_next_sum[c][idx], g_leaf[idx][nx]);
            }
        }
        let e_bin = self.bucket_owner_indicators_bin(leaf_parity);
        let flat_ebin: Vec<RssBitShare> = (0..3).flat_map(|p| (0..3).map(move |c| e_bin[p][c])).collect();
        let flat_ering = self.b2a_ring_batch(&flat_ebin, ring);
        let mut e_ring = [[RssShare::default(); 3]; 3];
        for p in 0..3 {
            for c in 0..3 {
                e_ring[p][c] = flat_ering[3 * p + c];
            }
        }

        let one = match me {
            0 => RssShare { s0: 1, s1: 0 },
            1 => RssShare { s0: 0, s1: 0 },
            2 => RssShare { s0: 0, s1: 1 },
            _ => unreachable!(),
        };
        let e_slot: Vec<RssShare> = if leaf_bits == 0 {
            vec![one]
        } else {
            let low_r = self.b2a_ring_batch(&alpha_bits_lsb[..3], ring);
            let nb0 = one.sub(low_r[0], ring);
            let nb1 = one.sub(low_r[1], ring);
            let nb2 = one.sub(low_r[2], ring);
            let p2 = self.mul_ring_batch(&[nb0, low_r[0], nb0, low_r[0]], &[nb1, nb1, low_r[1], low_r[1]], ring);
            self.mul_ring_batch(
                &[p2[0], p2[1], p2[2], p2[3], p2[0], p2[1], p2[2], p2[3]],
                &[nb2, nb2, nb2, nb2, low_r[2], low_r[2], low_r[2], low_r[2]],
                ring,
            )
        };

        let mut t_lhs = Vec::with_capacity(n_entries);
        let mut t_rhs = Vec::with_capacity(n_entries);
        for slot in 0..slots {
            for m in 0..payload_len {
                t_lhs.push(e_slot[slot]);
                t_rhs.push(beta_rss[m]);
            }
        }
        let targets = if leaf_bits == 0 {
            beta_rss.to_vec()
        } else {
            self.mul_ring_batch(&t_lhs, &t_rhs, ring)
        };
        let leaf_cw = self.compute_zero_sum_value_cws(&e_ring, &targets, &g_self_sum, &g_next_sum, None, None, ring);

        RssDirectDpfKey {
            domain_bits,
            leaf_bits,
            payload_len,
            party: me as u8,
            ring,
            root_seed: own_root_seed,
            levels,
            leaf_cw,
        }
    }

    /// Run this party's isolated 3PC distributed `RssDirectDcfKey` generation over message-passing channels.
    /// `alpha_bits_lsb` has length `domain_bits` (`alpha_bits_lsb[i]` is bit `(alpha >> i) & 1`).
    pub fn keygen_dcf(
        &mut self,
        domain_bits: usize,
        alpha_bits_lsb: &[RssBitShare],
        beta_rss: RssShare,
        inclusive: bool,
        ring: FssRing,
        own_root_seed: [u8; 16],
    ) -> RssDirectDcfKey {
        assert!((1..=16).contains(&domain_bits));
        assert_eq!(alpha_bits_lsb.len(), domain_bits);
        let me = self.party;
        let nx = (me + 1) % 3;

        let alpha_msb: Vec<RssBitShare> = (0..domain_bits)
            .map(|lvl| alpha_bits_lsb[domain_bits - 1 - lvl])
            .collect();
        let alpha_z3 = self.b2a_z3_batch(&alpha_msb);
        let alpha_ring = self.b2a_ring_batch(&alpha_msb, ring);
        let one_ring = match me {
            0 => RssShare { s0: 1, s1: 0 },
            1 => RssShare { s0: 0, s1: 0 },
            2 => RssShare { s0: 0, s1: 1 },
            _ => unreachable!(),
        };

        let mut cur_nodes: Vec<([u8; 16], u8, u64, u64)> = vec![(own_root_seed, me as u8, 0, 0)];
        let mut levels = Vec::with_capacity(domain_bits);

        for lvl in 0..domain_bits {
            let mut parity = [false; 3];
            let mut sl_agg = [0u128; 3];
            let mut sr_agg = [0u128; 3];
            let mut cl_agg = [0u8; 3];
            let mut cr_agg = [0u8; 3];
            let mut vl_self = [0u64; 3];
            let mut vl_next = [0u64; 3];
            let mut vr_self = [0u64; 3];
            let mut vr_next = [0u64; 3];
            let mut acc0_agg = [0u64; 3];
            let mut acc1_agg = [0u64; 3];
            let mut expanded = Vec::with_capacity(cur_nodes.len());

            for &(s, id, a0, a1) in &cur_nodes {
                let (l, r) = prg_rss_dcf_children(&s, ring);
                let c = id as usize;
                parity[c] = !parity[c];
                sl_agg[c] ^= u128::from_le_bytes(l.0);
                sr_agg[c] ^= u128::from_le_bytes(r.0);
                cl_agg[c] = z3_add(cl_agg[c], l.1);
                cr_agg[c] = z3_add(cr_agg[c], r.1);
                vl_self[c] = ring.add(vl_self[c], l.2[me]);
                vl_next[c] = ring.add(vl_next[c], l.2[nx]);
                vr_self[c] = ring.add(vr_self[c], r.2[me]);
                vr_next[c] = ring.add(vr_next[c], r.2[nx]);
                acc0_agg[c] = ring.add(acc0_agg[c], a0);
                acc1_agg[c] = ring.add(acc1_agg[c], a1);
                expanded.push((id, a0, a1, l, r));
            }

            let e_bin = self.bucket_owner_indicators_bin(parity);
            let flat_ebin: Vec<RssBitShare> = (0..3).flat_map(|p| (0..3).map(move |c| e_bin[p][c])).collect();
            let flat_ering = self.b2a_ring_batch(&flat_ebin, ring);
            let mut e_ring = [[RssShare::default(); 3]; 3];
            for p in 0..3 {
                for c in 0..3 {
                    e_ring[p][c] = flat_ering[3 * p + c];
                }
            }

            // Select `v_lose = alpha_bit * vl + (1 - alpha_bit) * vr` and `target_lose = alpha_bit * beta`
            // by sharing `(vl_self, vl_next, vr_self, vr_next)`? Even cleaner: `compute_zero_sum_value_cws`
            // accepts `[vl, vr]` (count = 2: index 0 = L, index 1 = R)? No: `v_lose` depends on `alpha_bit`!
            // Let's select `v_lose_self[p][c]` and `v_lose_next[p][c]` in `ring` before routing!
            let vlr_in = self.input_ring_all(
                &[
                    vl_self[0], vl_self[1], vl_self[2],
                    vl_next[0], vl_next[1], vl_next[2],
                    vr_self[0], vr_self[1], vr_self[2],
                    vr_next[0], vr_next[1], vr_next[2],
                    acc0_agg[0], acc0_agg[1], acc0_agg[2],
                    acc1_agg[0], acc1_agg[1], acc1_agg[2],
                ],
                ring,
            );
            let ab = alpha_ring[lvl];
            let not_ab = one_ring.sub(ab, ring);
            let mut sel_l = Vec::with_capacity(19);
            let mut sel_r = Vec::with_capacity(19);
            sel_l.push(ab);
            sel_r.push(beta_rss);
            for p in 0..3 {
                for c in 0..3 {
                    // `v_lose_self = vr_self + ab * (vl_self - vr_self)`
                    sel_l.push(ab);
                    sel_r.push(vlr_in[p][c].sub(vlr_in[p][6 + c], ring));
                    // `v_lose_next = vr_next + ab * (vl_next - vr_next)`
                    sel_l.push(ab);
                    sel_r.push(vlr_in[p][3 + c].sub(vlr_in[p][9 + c], ring));
                }
            }
            let _ = not_ab;
            let sel_out = self.mul_ring_batch(&sel_l, &sel_r, ring);
            let target_lose = sel_out[0];
            let mut v_lose_s = [[RssShare::default(); 3]; 3];
            let mut v_lose_n = [[RssShare::default(); 3]; 3];
            for p in 0..3 {
                for c in 0..3 {
                    let base = 1 + (3 * p + c) * 2;
                    v_lose_s[p][c] = vlr_in[p][6 + c].add(sel_out[base], ring);
                    v_lose_n[p][c] = vlr_in[p][9 + c].add(sel_out[base + 1], ring);
                }
            }

            // Route `(target_lose - acc_on - v_lose_on)` to `v_cw[c]`.
            let prss = self.prss_ring_batch(2, ring);
            let w0 = prss[0];
            let w1 = prss[1];
            let w2 = target_lose.sub(w0, ring).sub(w1, ring);
            let w_arr = [w0, w1, w2];

            let mut m1_l = Vec::with_capacity(3 * 3 * 6);
            let mut m1_r = Vec::with_capacity(3 * 3 * 6);
            for c in 0..3 {
                for p in 0..3 {
                    // `(acc0 + v_lose_self)[p] - (acc1 + v_lose_next)[prev]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(vlr_in[p][12 + c].add(v_lose_s[p][c], ring));
                    m1_l.push(e_ring[(p + 1) % 3][c]);
                    m1_r.push(vlr_in[p][15 + c].add(v_lose_n[p][c], ring));

                    // `(acc1 + v_lose_next)[p] - (acc0 + v_lose_self)[next]`
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(vlr_in[p][15 + c].add(v_lose_n[p][c], ring));
                    m1_l.push(e_ring[(p + 2) % 3][c]);
                    m1_r.push(vlr_in[p][12 + c].add(v_lose_s[p][c], ring));

                    m1_l.push(e_ring[p][c]);
                    m1_r.push(w_arr[p]);
                    m1_l.push(e_ring[p][c]);
                    m1_r.push(w_arr[(p + 1) % 3]);
                }
            }
            let m1_out = self.mul_ring_batch(&m1_l, &m1_r, ring);
            let mut m2_l = Vec::with_capacity(18);
            let mut m2_r = Vec::with_capacity(18);
            for c in 0..3 {
                let mut av0 = RssShare::default();
                let mut av1 = RssShare::default();
                let mut w_ps = RssShare::default();
                let mut w_nx = RssShare::default();
                for p in 0..3 {
                    let base = (3 * c + p) * 6;
                    av0 = av0.add(m1_out[base].sub(m1_out[base + 1], ring), ring);
                    av1 = av1.add(m1_out[base + 2].sub(m1_out[base + 3], ring), ring);
                    w_ps = w_ps.add(m1_out[base + 4], ring);
                    w_nx = w_nx.add(m1_out[base + 5], ring);
                }
                let lp = w_ps.sub(av0, ring);
                let lnx = w_nx.sub(av1, ring);
                let lpv = RssShare::default().sub(lp.add(lnx, ring), ring);
                m2_l.extend_from_slice(&[e_ring[0][c], e_ring[1][c], e_ring[2][c]]);
                m2_r.extend_from_slice(&[lp, lpv, lnx]);
                m2_l.extend_from_slice(&[e_ring[0][c], e_ring[1][c], e_ring[2][c]]);
                m2_r.extend_from_slice(&[lnx, lp, lpv]);
            }
            let m2_out = self.mul_ring_batch(&m2_l, &m2_r, ring);
            let to_open: Vec<RssShare> = (0..6)
                .map(|i| m2_out[3 * i].add(m2_out[3 * i + 1], ring).add(m2_out[3 * i + 2], ring))
                .collect();
            let vc_open = self.open_ring_batch(&to_open, ring);
            let v_cw = [
                [vc_open[0], vc_open[1]],
                [vc_open[2], vc_open[3]],
                [vc_open[4], vc_open[5]],
            ];

            let tree = self.compute_tree_level_cw(
                alpha_msb[lvl],
                alpha_z3[lvl],
                &e_bin,
                sl_agg,
                sr_agg,
                cl_agg,
                cr_agg,
            );

            let mut next_nodes = Vec::with_capacity(cur_nodes.len() * 2);
            for (id, a0, a1, l, r) in expanded {
                let vc = ring.expand_zero_sum(v_cw[id as usize]);
                let a0_l = ring.add(a0, ring.add(l.2[me], vc[me]));
                let a1_l = ring.add(a1, ring.add(l.2[nx], vc[nx]));
                let (sl, cl) = rss_tree_step_eval(id, false, (l.0, l.1, r.0, r.1), &tree);
                next_nodes.push((sl, cl, a0_l, a1_l));

                let a0_r = ring.add(a0, ring.add(r.2[me], vc[me]));
                let a1_r = ring.add(a1, ring.add(r.2[nx], vc[nx]));
                let (sr, cr) = rss_tree_step_eval(id, true, (l.0, l.1, r.0, r.1), &tree);
                next_nodes.push((sr, cr, a0_r, a1_r));
            }
            cur_nodes = next_nodes;
            levels.push(RssDcfLevelCw { tree, v_cw });
        }

        // Terminal leaf correction word.
        let mut leaf_parity = [false; 3];
        let mut g_self: [Vec<u64>; 3] = std::array::from_fn(|_| vec![0u64; 1]);
        let mut g_next: [Vec<u64>; 3] = std::array::from_fn(|_| vec![0u64; 1]);
        let mut acc0_sum = [0u64; 3];
        let mut acc1_sum = [0u64; 3];
        for &(s, id, a0, a1) in &cur_nodes {
            let c = id as usize;
            leaf_parity[c] = !leaf_parity[c];
            let gl = prg_rss_leaf_triples(&s, DOM_RSS_DCF_LEAF, 1, ring)[0];
            g_self[c][0] = ring.add(g_self[c][0], gl[me]);
            g_next[c][0] = ring.add(g_next[c][0], gl[nx]);
            acc0_sum[c] = ring.add(acc0_sum[c], a0);
            acc1_sum[c] = ring.add(acc1_sum[c], a1);
        }
        let e_bin = self.bucket_owner_indicators_bin(leaf_parity);
        let flat_ebin: Vec<RssBitShare> = (0..3).flat_map(|p| (0..3).map(move |c| e_bin[p][c])).collect();
        let flat_ering = self.b2a_ring_batch(&flat_ebin, ring);
        let mut e_ring = [[RssShare::default(); 3]; 3];
        for p in 0..3 {
            for c in 0..3 {
                e_ring[p][c] = flat_ering[3 * p + c];
            }
        }
        let leaf_target = if inclusive { beta_rss } else { RssShare::default() };
        let lcw_vecs = self.compute_zero_sum_value_cws(
            &e_ring,
            &[leaf_target],
            &g_self,
            &g_next,
            Some(acc0_sum),
            Some(acc1_sum),
            ring,
        );
        let leaf_cw = [lcw_vecs[0][0], lcw_vecs[1][0], lcw_vecs[2][0]];

        RssDirectDcfKey {
            domain_bits,
            party: me as u8,
            ring,
            inclusive,
            root_seed: own_root_seed,
            levels,
            leaf_cw,
        }
    }

    /// Run this party's isolated 3PC distributed origin-cut step-spline keygen over message-passing channels.
    /// `mask_r_bits_lsb` is party `party`'s binary `(2, 3)` RSS bit shares of `mask_r` (`domain_bits` bits).
    pub fn keygen_step_spline(
        &mut self,
        domain_bits: usize,
        mask_r_bits_lsb: &[RssBitShare],
        base_rss: RssShare,
        knots: &[u64],
        step_deltas_rss: &[RssShare],
        ring: FssRing,
        own_step_roots: &[[u8; 16]],
        own_origin_root: [u8; 16],
    ) -> RssDirectStepSplinePartyKey {
        assert!((1..=16).contains(&domain_bits));
        assert_eq!(mask_r_bits_lsb.len(), domain_bits);
        assert_eq!(knots.len(), step_deltas_rss.len());
        assert_eq!(own_step_roots.len(), knots.len());

        let mut u_bits_per_knot = Vec::with_capacity(knots.len());
        let mut carry_bits = Vec::with_capacity(knots.len());
        for &knot in knots {
            if domain_bits < 64 {
                assert!(knot < (1u64 << domain_bits));
            }
            let (u_bits, carry) = self.binary_add_public(mask_r_bits_lsb, knot);
            u_bits_per_knot.push(u_bits);
            carry_bits.push(carry);
        }

        let carry_ring = self.b2a_ring_batch(&carry_bits, ring);
        let wrap_terms = self.mul_ring_batch(&carry_ring, step_deltas_rss, ring);
        let mut wrapped_base = base_rss;
        let mut total_delta = RssShare::default();
        for k in 0..knots.len() {
            wrapped_base = wrapped_base.add(wrap_terms[k], ring);
            total_delta = total_delta.add(step_deltas_rss[k], ring);
        }

        let mut steps = Vec::with_capacity(knots.len());
        for k in 0..knots.len() {
            steps.push(self.keygen_dcf(
                domain_bits,
                &u_bits_per_knot[k],
                step_deltas_rss[k],
                false,
                ring,
                own_step_roots[k],
            ));
        }

        let origin_cut = if !knots.is_empty() {
            let neg_total = RssShare::default().sub(total_delta, ring);
            Some(self.keygen_dcf(
                domain_bits,
                mask_r_bits_lsb,
                neg_total,
                false,
                ring,
                own_origin_root,
            ))
        } else {
            None
        };

        RssDirectStepSplinePartyKey {
            domain_bits,
            party: self.party as u8,
            ring,
            base_rss: wrapped_base,
            steps,
            origin_cut,
        }
    }
}

/// Run synchronous 3-party message-passing `RssDirectDpfKey` keygen across 3 isolated party threads.
pub fn run_distributed_3pc_rss_dpf_keygen(
    domain_bits: usize,
    alpha_bits_lsb: [Vec<RssBitShare>; 3],
    beta_rss: [Vec<RssShare>; 3],
    ring: FssRing,
    root_seeds: [[u8; 16]; 3],
    pair_seeds: [[u8; 32]; 3],
    use_early_termination: bool,
) -> ([RssDirectDpfKey; 3], Rss3PcKeygenStats) {
    let [p0, p1, p2] = Rss3PcKeygenParty::spawn_connected_triple(pair_seeds);
    let [a0, a1, a2] = alpha_bits_lsb;
    let [b0, b1, b2] = beta_rss;
    let (r0, r1, r2) = std::thread::scope(|s| {
        let h0 = s.spawn(move || {
            let mut p = p0;
            let k = p.keygen_dpf(domain_bits, &a0, &b0, ring, root_seeds[0], use_early_termination);
            (k, p.rounds, p.bytes_sent)
        });
        let h1 = s.spawn(move || {
            let mut p = p1;
            let k = p.keygen_dpf(domain_bits, &a1, &b1, ring, root_seeds[1], use_early_termination);
            (k, p.rounds, p.bytes_sent)
        });
        let h2 = s.spawn(move || {
            let mut p = p2;
            let k = p.keygen_dpf(domain_bits, &a2, &b2, ring, root_seeds[2], use_early_termination);
            (k, p.rounds, p.bytes_sent)
        });
        (h0.join().unwrap(), h1.join().unwrap(), h2.join().unwrap())
    });
    let stats = Rss3PcKeygenStats {
        domain_bits,
        rounds_per_party: [r0.1, r1.1, r2.1],
        bytes_sent_per_party: [r0.2, r1.2, r2.2],
    };
    ([r0.0, r1.0, r2.0], stats)
}

/// Run synchronous 3-party message-passing `RssDirectDcfKey` keygen across 3 isolated party threads.
pub fn run_distributed_3pc_rss_dcf_keygen(
    domain_bits: usize,
    alpha_bits_lsb: [Vec<RssBitShare>; 3],
    beta_rss: [RssShare; 3],
    inclusive: bool,
    ring: FssRing,
    root_seeds: [[u8; 16]; 3],
    pair_seeds: [[u8; 32]; 3],
) -> ([RssDirectDcfKey; 3], Rss3PcKeygenStats) {
    let [p0, p1, p2] = Rss3PcKeygenParty::spawn_connected_triple(pair_seeds);
    let [a0, a1, a2] = alpha_bits_lsb;
    let (r0, r1, r2) = std::thread::scope(|s| {
        let h0 = s.spawn(move || {
            let mut p = p0;
            let k = p.keygen_dcf(domain_bits, &a0, beta_rss[0], inclusive, ring, root_seeds[0]);
            (k, p.rounds, p.bytes_sent)
        });
        let h1 = s.spawn(move || {
            let mut p = p1;
            let k = p.keygen_dcf(domain_bits, &a1, beta_rss[1], inclusive, ring, root_seeds[1]);
            (k, p.rounds, p.bytes_sent)
        });
        let h2 = s.spawn(move || {
            let mut p = p2;
            let k = p.keygen_dcf(domain_bits, &a2, beta_rss[2], inclusive, ring, root_seeds[2]);
            (k, p.rounds, p.bytes_sent)
        });
        (h0.join().unwrap(), h1.join().unwrap(), h2.join().unwrap())
    });
    let stats = Rss3PcKeygenStats {
        domain_bits,
        rounds_per_party: [r0.1, r1.1, r2.1],
        bytes_sent_per_party: [r0.2, r1.2, r2.2],
    };
    ([r0.0, r1.0, r2.0], stats)
}

/// Run synchronous 3-party message-passing origin-cut `RssDirectStepSplinePartyKey` keygen across
/// 3 isolated party threads without any party reconstructing `mask_r`, `base_val`, or peers' root seeds.
#[allow(clippy::too_many_arguments)]
pub fn run_distributed_3pc_rss_step_spline_keygen(
    domain_bits: usize,
    mask_r_bits_lsb: [Vec<RssBitShare>; 3],
    base_rss: [RssShare; 3],
    knots: &[u64],
    step_deltas_rss: [Vec<RssShare>; 3],
    ring: FssRing,
    party_step_roots: [Vec<[u8; 16]>; 3],
    party_origin_roots: [[u8; 16]; 3],
    pair_seeds: [[u8; 32]; 3],
) -> ([RssDirectStepSplinePartyKey; 3], Rss3PcKeygenStats) {
    let [p0, p1, p2] = Rss3PcKeygenParty::spawn_connected_triple(pair_seeds);
    let [m0, m1, m2] = mask_r_bits_lsb;
    let [d0, d1, d2] = step_deltas_rss;
    let [sr0, sr1, sr2] = party_step_roots;
    let (r0, r1, r2) = std::thread::scope(|s| {
        let h0 = s.spawn(move || {
            let mut p = p0;
            let k = p.keygen_step_spline(domain_bits, &m0, base_rss[0], knots, &d0, ring, &sr0, party_origin_roots[0]);
            (k, p.rounds, p.bytes_sent)
        });
        let h1 = s.spawn(move || {
            let mut p = p1;
            let k = p.keygen_step_spline(domain_bits, &m1, base_rss[1], knots, &d1, ring, &sr1, party_origin_roots[1]);
            (k, p.rounds, p.bytes_sent)
        });
        let h2 = s.spawn(move || {
            let mut p = p2;
            let k = p.keygen_step_spline(domain_bits, &m2, base_rss[2], knots, &d2, ring, &sr2, party_origin_roots[2]);
            (k, p.rounds, p.bytes_sent)
        });
        (h0.join().unwrap(), h1.join().unwrap(), h2.join().unwrap())
    });
    let stats = Rss3PcKeygenStats {
        domain_bits,
        rounds_per_party: [r0.1, r1.1, r2.1],
        bytes_sent_per_party: [r0.2, r1.2, r2.2],
    };
    ([r0.0, r1.0, r2.0], stats)
}

// =================================================================================================
// 2. Stitched 7-Round Dealer-Free DPF Keygen (`ePrint 2026/3170`, §4.2 & Appendix A Figs. 9–11)
// =================================================================================================

/// Dinur LPN-PRG (`ePrint 2026/3170`, App. B.2): `G(x) = B * ((A x mod 2) xor ((A x mod 3) mod 2))`
/// mapping full 128-bit `x in {0,1}^128` to `{0,1}^258 = ((l_seed, l_tag), (r_seed, r_tag))`
/// with `A in F_2^{512 x 128}` and `B in F_2^{258 x 512}` (zero seed bit-clearing!).
/// Its only non-linearity is the `Z_2 <-> Z_3` modulus crossing, so evaluating ANY batch of
/// `2(n - nu)` PRG calls in 2PC takes strictly **2 parallel rounds**!
pub struct DinurLpnPrg {
    /// 512 rows of 128 bits (`A in {0,1}^{512 x 128}`).
    a_rows: [u128; 512],
    /// 258 rows of 512 bits stored as 8 x `u64` (`B in {0,1}^{258 x 512}`):
    /// rows `0..128` = `l_seed`, row `128` = `l_tag`, rows `129..257` = `r_seed`, row `257` = `r_tag`.
    b_rows: [[u64; 8]; 258],
}

impl DinurLpnPrg {
    /// Deterministically expand public matrices `(A, B)` from `TurboSHAKE256`.
    pub fn standard() -> Self {
        let mut a_raw = vec![0u8; 512 * 16];
        turboshake256(b"dark-nonlin/stitched-dpf/dinur-lpn-prg-A/v2", 0x1F, &mut a_raw);
        let a_rows: [u128; 512] = std::array::from_fn(|r| {
            u128::from_le_bytes(a_raw[16 * r..16 * r + 16].try_into().unwrap())
        });
        let mut b_raw = vec![0u8; 258 * 64];
        turboshake256(b"dark-nonlin/stitched-dpf/dinur-lpn-prg-B/v2", 0x1F, &mut b_raw);
        let b_rows: [[u64; 8]; 258] = std::array::from_fn(|r| {
            std::array::from_fn(|w| {
                let off = 64 * r + 8 * w;
                u64::from_le_bytes(b_raw[off..off + 8].try_into().unwrap())
            })
        });
        Self { a_rows, b_rows }
    }

    /// Evaluate `G(seed) -> ((l_seed, l_tag), (r_seed, r_tag))` using ALL 128 bits of `seed`.
    #[inline]
    pub fn eval(&self, seed: u128) -> ((u128, bool), (u128, bool)) {
        let mut w_bits = [0u64; 8];
        for r in 0..512 {
            let pop = (self.a_rows[r] & seed).count_ones();
            let bit = ((pop & 1) ^ ((pop % 3) & 1)) as u64;
            w_bits[r >> 6] |= bit << (r & 63);
        }
        self.apply_b(&w_bits)
    }

    #[inline]
    fn row_dot(&self, row_idx: usize, w_bits: &[u64; 8]) -> bool {
        let mut acc = 0u32;
        for w in 0..8 {
            acc ^= (self.b_rows[row_idx][w] & w_bits[w]).count_ones();
        }
        (acc & 1) == 1
    }

    #[inline]
    fn apply_b(&self, w_bits: &[u64; 8]) -> ((u128, bool), (u128, bool)) {
        let mut l_seed = 0u128;
        for out_bit in 0..128 {
            if self.row_dot(out_bit, w_bits) {
                l_seed |= 1u128 << out_bit;
            }
        }
        let l_tag = self.row_dot(128, w_bits);
        let mut r_seed = 0u128;
        for out_bit in 0..128 {
            if self.row_dot(129 + out_bit, w_bits) {
                r_seed |= 1u128 << out_bit;
            }
        }
        let r_tag = self.row_dot(257, w_bits);
        ((l_seed, l_tag), (r_seed, r_tag))
    }

    /// Compute `A * x_z3 mod 3` for a vector of 128 trits `x_z3[j] in {0, 1, 2}`.
    fn mul_a_mod3(&self, x_z3: &[u8; 128]) -> [u8; 512] {
        let mut out = [0u8; 512];
        for r in 0..512 {
            let mut row = self.a_rows[r];
            let mut sum = 0u32;
            while row != 0 {
                let j = row.trailing_zeros() as usize;
                sum += x_z3[j] as u32;
                row &= row - 1;
            }
            out[r] = (sum % 3) as u8;
        }
        out
    }

    /// Compute `A * x mod 2` packed into `[u64; 8]`.
    fn mul_a_mod2(&self, x: u128) -> [u64; 8] {
        let mut out = [0u64; 8];
        for r in 0..512 {
            let bit = ((self.a_rows[r] & x).count_ones() & 1) as u64;
            out[r >> 6] |= bit << (r & 63);
        }
        out
    }
}

#[inline(always)]
fn xor_st(a: (u128, bool), b: (u128, bool)) -> (u128, bool) {
    (a.0 ^ b.0, a.1 ^ b.1)
}

/// Stitched-tree dealer-free DPF public parameters (`ePrint 2026/3170`, Fig. 11) with full 128-bit seeds
/// and separate 1-bit active tags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StitchedDpfPublic {
    pub domain_bits: usize,
    pub top_depth_nu: usize,
    pub ring: FssRing,
    /// Per-level `(CW^L_l, CW^R_l)` (`128`-bit seed + `1`-bit tag) for `l = 0..domain_bits`.
    pub cw_lr: Vec<((u128, bool), (u128, bool))>,
    /// Public shifts `M_l` (`128`-bit seed + `1`-bit tag) for `l = top_depth_nu..domain_bits`.
    pub shifts_m: Vec<(u128, bool)>,
    /// Arithmetic leaf correction word `W_CW`.
    pub w_cw: u64,
}

/// One evaluator's stitched DPF key (`b in {0, 1}`, full 128-bit `root_seed` + `root_tag = (party == 1)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StitchedDpfKey {
    pub party: u8,
    pub root_seed: u128,
    pub root_tag: bool,
}

/// Exact round and byte instrumentation for stitched 7-round dealer-free DPF keygen (`2 prep + 5 online`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StitchedKeygenStats {
    pub domain_bits: usize,
    pub top_depth_nu: usize,
    /// Input-independent preprocessing rounds (2 rounds for COT/B2A/`Z_2-Z_3` trits).
    pub prep_rounds: usize,
    /// Online evaluator-to-evaluator simultaneous exchange rounds (`5` at `nu = 2` for any `n <= 64`).
    pub online_rounds: usize,
    /// Total rounds (`prep_rounds + online_rounds` = `7` at `nu = 2` for any `n <= 64`).
    pub total_rounds: usize,
    pub evaluator_bytes_each: usize,
    pub helper_bytes_total: usize,
}

/// Map a full 128-bit stitched leaf seed `seed` to an arithmetic ring element (`M61` or `Z_{2^64}`).
#[inline(always)]
pub fn stitched_leaf_mask(seed: u128, ring: FssRing) -> u64 {
    ring.reduce128(seed)
}

/// Evaluate a stitched-tree DPF key locally (`ePrint 2026/3170`, Fig. 11 `Pi_GGM.Eval`) using full
/// 128-bit PRG seeds and separate active tags.
/// Returns evaluator `key.party`'s additive share over `pp.ring`:
/// `eval(0, x) + eval(1, x) == beta * 1[x == alpha]`.
pub fn stitched_dpf_eval(prg: &DinurLpnPrg, key: &StitchedDpfKey, pp: &StitchedDpfPublic, x: u64) -> u64 {
    let mut st = (key.root_seed, key.root_tag);
    for lvl in 0..pp.domain_bits {
        let bit = ((x >> (pp.domain_bits - 1 - lvl)) & 1) == 1;
        let tag = st.1;
        let (l, r) = prg.eval(st.0);
        let st_prime = if bit { r } else { l };
        let cw = if bit { pp.cw_lr[lvl].1 } else { pp.cw_lr[lvl].0 };
        st = if tag { xor_st(st_prime, cw) } else { st_prime };
        // Level `lvl + 1` in 1-indexed notation: apply shift `M_{lvl+1}` whenever `lvl + 1 >= nu`.
        if lvl + 1 >= pp.top_depth_nu {
            st = xor_st(st, pp.shifts_m[lvl + 1 - pp.top_depth_nu]);
        }
    }
    let mut w = stitched_leaf_mask(st.0, pp.ring);
    if st.1 {
        w = pp.ring.add(w, pp.w_cw);
    }
    if key.party == 1 { pp.ring.neg(w) } else { w }
}

/// Input-independent commodity correlations dealt by helper `H` (or 2-round 2PC preprocessing)
/// for ONE stitched DPF keygen without `H` ever seeing `alpha` or `beta`.
#[derive(Clone, Debug)]
struct StitchedCorrHalf {
    /// Random pre-sampled 128-bit bottom seed differences `deltas[l]` (`Delta_l = (deltas[l], party == 0)`).
    deltas: Vec<u128>,
    /// Random pre-sampled 129-bit bottom on-path states `u0_bot` and masks `rho_bot`.
    u0_bot: Vec<(u128, bool)>,
    rho_bot: Vec<(u128, bool)>,
    /// 129-bit bit-vector Beaver triples `(a_bit, b_vec, c_vec = a_bit * b_vec)` for `F_BitMul`:
    /// count = `nu + 3 * (n - nu) + 2`.
    bm_a: Vec<bool>,
    bm_b: Vec<(u128, bool)>,
    bm_c: Vec<(u128, bool)>,
    /// `Z_2 -> Z_3` daBit shares `(r_z2, r_z3)` for `2 * (n - nu) * 128` PRG input seed bits.
    z2_to_z3_b: Vec<bool>,
    z2_to_z3_t: Vec<u8>,
    /// `Z_3 -> Z_2` trit-table shares `(t_z3, b0, b1, b2)` where `b_d = ((t + d) mod 3) mod 2`
    /// for `2 * (n - nu) * 512` PRG intermediate trits.
    z3_to_z2_t: Vec<u8>,
    z3_to_z2_tbl: Vec<[bool; 3]>,
    /// Leaf arithmetic B2A conversion shares `(r_bit, r_ring)` for `2 * 128 + 1 = 257` leaf bits.
    leaf_b2a_bit: Vec<bool>,
    leaf_b2a_ring: Vec<u64>,
    /// Arithmetic Beaver triple `(ta, tb, tc = ta * tb)` for `(1 - 2 r_n) * beta`.
    mul_a: u64,
    mul_b: u64,
    mul_c: u64,
}

fn generate_stitched_correlations(
    domain_bits: usize,
    nu: usize,
    ring: FssRing,
    helper_seed: [u8; 32],
) -> (StitchedCorrHalf, StitchedCorrHalf) {
    assert!((1..=64).contains(&domain_bits));
    assert!((1..=domain_bits).contains(&nu));
    let n_bot = domain_bits - nu;
    let n_prg = 2 * n_bot;
    let n_bm = nu + 3 * n_bot + 2;
    let mut rng = KeygenRng::new(helper_seed);

    let mut c0 = StitchedCorrHalf {
        deltas: Vec::with_capacity(domain_bits),
        u0_bot: Vec::with_capacity(n_bot + 1),
        rho_bot: Vec::with_capacity(n_bot + 1),
        bm_a: Vec::with_capacity(n_bm),
        bm_b: Vec::with_capacity(n_bm),
        bm_c: Vec::with_capacity(n_bm),
        z2_to_z3_b: Vec::with_capacity(n_prg * 128),
        z2_to_z3_t: Vec::with_capacity(n_prg * 128),
        z3_to_z2_t: Vec::with_capacity(n_prg * 512),
        z3_to_z2_tbl: Vec::with_capacity(n_prg * 512),
        leaf_b2a_bit: Vec::with_capacity(257),
        leaf_b2a_ring: Vec::with_capacity(257),
        mul_a: 0,
        mul_b: 0,
        mul_c: 0,
    };
    let mut c1 = c0.clone();

    let next_u128 = |r: &mut KeygenRng| u128::from_le_bytes(r.bytes::<16>());
    let next_st129 = |r: &mut KeygenRng| (u128::from_le_bytes(r.bytes::<16>()), r.bit());

    for _ in 0..domain_bits {
        c0.deltas.push(next_u128(&mut rng));
        c1.deltas.push(next_u128(&mut rng));
    }
    for _ in 0..=n_bot {
        c0.u0_bot.push(next_st129(&mut rng));
        c1.u0_bot.push(next_st129(&mut rng));
        c0.rho_bot.push(next_st129(&mut rng));
        c1.rho_bot.push(next_st129(&mut rng));
    }
    for _ in 0..n_bm {
        let a0 = rng.bit();
        let a1 = rng.bit();
        let b0 = next_st129(&mut rng);
        let b1 = next_st129(&mut rng);
        let prod = if a0 ^ a1 { xor_st(b0, b1) } else { (0, false) };
        let p0 = next_st129(&mut rng);
        let p1 = xor_st(prod, p0);
        c0.bm_a.push(a0);
        c1.bm_a.push(a1);
        c0.bm_b.push(b0);
        c1.bm_b.push(b1);
        c0.bm_c.push(p0);
        c1.bm_c.push(p1);
    }
    for _ in 0..(n_prg * 128) {
        let b = rng.bit();
        let b0 = rng.bit();
        let b1 = b ^ b0;
        let t0 = rng.bytes::<1>()[0] % 3;
        let t1 = z3_sub(b as u8, t0);
        c0.z2_to_z3_b.push(b0);
        c1.z2_to_z3_b.push(b1);
        c0.z2_to_z3_t.push(t0);
        c1.z2_to_z3_t.push(t1);
    }
    for _ in 0..(n_prg * 512) {
        let t = rng.bytes::<1>()[0] % 3;
        let t0 = rng.bytes::<1>()[0] % 3;
        let t1 = z3_sub(t, t0);
        let mut tb0 = [false; 3];
        let mut tb1 = [false; 3];
        for d in 0..3 {
            let val = (((t as usize + d) % 3) & 1) == 1;
            let s0 = rng.bit();
            tb0[d] = s0;
            tb1[d] = val ^ s0;
        }
        c0.z3_to_z2_t.push(t0);
        c1.z3_to_z2_t.push(t1);
        c0.z3_to_z2_tbl.push(tb0);
        c1.z3_to_z2_tbl.push(tb1);
    }
    for _ in 0..257 {
        let b = rng.bit();
        let b0 = rng.bit();
        let b1 = b ^ b0;
        let r0 = rng.ring_elem(ring);
        let r1 = ring.sub(b as u64, r0);
        c0.leaf_b2a_bit.push(b0);
        c1.leaf_b2a_bit.push(b1);
        c0.leaf_b2a_ring.push(r0);
        c1.leaf_b2a_ring.push(r1);
    }
    let ma0 = rng.ring_elem(ring);
    let ma1 = rng.ring_elem(ring);
    let mb0 = rng.ring_elem(ring);
    let mb1 = rng.ring_elem(ring);
    let mc = ring.mul(ring.add(ma0, ma1), ring.add(mb0, mb1));
    let mc0 = rng.ring_elem(ring);
    let mc1 = ring.sub(mc, mc0);
    c0.mul_a = ma0;
    c1.mul_a = ma1;
    c0.mul_b = mb0;
    c1.mul_b = mb1;
    c0.mul_c = mc0;
    c1.mul_c = mc1;
    (c0, c1)
}

#[inline]
fn enc_st129s(out: &mut Vec<u8>, xs: &[(u128, bool)]) {
    for &(s, t) in xs {
        out.extend_from_slice(&s.to_le_bytes());
        out.push(t as u8);
    }
}

#[inline]
fn dec_st129(buf: &[u8], off: &mut usize) -> (u128, bool) {
    let s = u128::from_le_bytes(buf[*off..*off + 16].try_into().unwrap());
    let t = buf[*off + 16] != 0;
    *off += 17;
    (s, t)
}

#[inline]
fn enc_bits(out: &mut Vec<u8>, bits: &[bool]) {
    let start = out.len();
    out.resize(start + bits.len().div_ceil(8), 0);
    for (i, &b) in bits.iter().enumerate() {
        if b {
            out[start + (i >> 3)] |= 1u8 << (i & 7);
        }
    }
}

#[inline]
fn dec_bits(buf: &[u8], off: &mut usize, n: usize) -> Vec<bool> {
    let nbytes = n.div_ceil(8);
    let slice = &buf[*off..*off + nbytes];
    *off += nbytes;
    (0..n).map(|i| ((slice[i >> 3] >> (i & 7)) & 1) == 1).collect()
}

/// Run the full **stitched 7-round dealer-free DPF keygen** (`ePrint 2026/3170`, App. A Figs. 9–11)
/// between two evaluators `(A, B)` with commodity helper `H` (who NEVER sees `alpha` or `beta`),
/// over an instrumented in-process 3-party channel!
///
/// At `nu = 2` (default when `domain_bits >= 2`), executes in strictly:
/// - **2 preprocessing rounds** (input-independent commodity correlations for 129-bit `F_BitMul`,
///   `Z_2 <-> Z_3` LPN-PRG crossings, 257 leaf B2A daBits, and arithmetic triple),
/// - **5 online rounds** (Online Round 0 real `F_BitMul` Beaver openings + 4 stitched-tree rounds,
///   **independent of `domain_bits`**!),
/// for **7 rounds total** (`2 prep + 5 online`) for any domain size `2^n` (`2 <= n <= 64`)!
pub fn run_stitched_6round_dpf_keygen(
    prg: &DinurLpnPrg,
    domain_bits: usize,
    top_depth_nu: usize,
    alpha_shares: [u64; 2],
    beta_shares: [u64; 2],
    ring: FssRing,
    eval_seeds: [[u8; 32]; 2],
    helper_seed: [u8; 32],
) -> ([StitchedDpfKey; 2], StitchedDpfPublic, StitchedKeygenStats) {
    assert!((2..=64).contains(&domain_bits));
    let nu = top_depth_nu.min(domain_bits).max(1);
    let n_bot = domain_bits - nu;

    // Two-party synchronous round-counting transport (with helper H sending commodity shares).
    let (tx01, rx01) = std::sync::mpsc::channel::<Vec<u8>>();
    let (tx10, rx10) = std::sync::mpsc::channel::<Vec<u8>>();
    let (txh0, rxh0) = std::sync::mpsc::channel::<Vec<u8>>();
    let (txh1, rxh1) = std::sync::mpsc::channel::<Vec<u8>>();

    struct LocalChan {
        peer_tx: std::sync::mpsc::Sender<Vec<u8>>,
        peer_rx: std::sync::mpsc::Receiver<Vec<u8>>,
        helper_rx: std::sync::mpsc::Receiver<Vec<u8>>,
        peer_rounds: usize,
        peer_bytes: usize,
    }
    impl Chan3 for LocalChan {
        fn send(&mut self, _to: usize, msg: Vec<u8>) {
            self.peer_bytes += msg.len();
            self.peer_tx.send(msg).unwrap();
        }
        fn recv(&mut self, from: usize) -> Vec<u8> {
            if from == ROLE_H {
                self.helper_rx.recv().unwrap()
            } else {
                self.peer_rx.recv().unwrap()
            }
        }
        fn swap(&mut self, _peer: usize, msg: Vec<u8>) -> Vec<u8> {
            self.peer_rounds += 1;
            self.peer_bytes += msg.len();
            self.peer_tx.send(msg).unwrap();
            self.peer_rx.recv().unwrap()
        }
    }

    // Helper generates strictly input-independent commodity correlations (zero access to alpha or beta!).
    let (corr0, corr1) = generate_stitched_correlations(domain_bits, nu, ring, helper_seed);
    let helper_bytes_total = 2
        * (domain_bits * 16
            + (n_bot + 1) * 34
            + (nu + 3 * n_bot + 2) * 35
            + 2 * n_bot * (128 + 512)
            + 257 * 9
            + 24);
    txh0.send(vec![1u8]).unwrap();
    txh1.send(vec![1u8]).unwrap();

    let run_party = |party: usize,
                     alpha_sh: u64,
                     beta_sh: u64,
                     seed: [u8; 32],
                     corr: StitchedCorrHalf,
                     mut ch: LocalChan|
     -> (StitchedDpfKey, StitchedDpfPublic, usize, usize) {
        let peer = if party == 0 { ROLE_B } else { ROLE_A };
        let _ = ch.recv(ROLE_H);
        let mut rng = KeygenRng::new(seed);
        let root_seed = u128::from_le_bytes(rng.bytes::<16>());
        let root_tag = party == 1;
        let alpha_bits: Vec<bool> = (0..domain_bits)
            .map(|l| ((alpha_sh >> (domain_bits - 1 - l)) & 1) == 1)
            .collect();
        let delta_st = |l: usize| -> (u128, bool) { (corr.deltas[l], party == 0) };
        let r_n_bit = corr.u0_bot[n_bot].1;

        // ---- Online Round 0: Real Beaver `F_BitMul` openings (`nu + 3 * n_bot + 1` triples) ----
        let n_bm0 = nu + 3 * n_bot + 1;
        let mut bm0_x = Vec::with_capacity(n_bm0);
        let mut bm0_v = Vec::with_capacity(n_bm0);
        for l in 0..domain_bits {
            bm0_x.push(alpha_bits[l]);
            bm0_v.push(delta_st(l));
        }
        for k in 0..n_bot {
            bm0_x.push(alpha_bits[nu + k]);
            bm0_v.push(corr.u0_bot[k]);
        }
        for k in 0..n_bot {
            bm0_x.push(alpha_bits[nu + k]);
            bm0_v.push(corr.rho_bot[k + 1]);
        }
        bm0_x.push(r_n_bit);
        bm0_v.push(delta_st(domain_bits - 1));
        debug_assert_eq!(bm0_x.len(), n_bm0);

        let mut bm0_d_sh = Vec::with_capacity(n_bm0);
        let mut bm0_e_sh = Vec::with_capacity(n_bm0);
        for i in 0..n_bm0 {
            bm0_d_sh.push(bm0_x[i] ^ corr.bm_a[i]);
            bm0_e_sh.push(xor_st(bm0_v[i], corr.bm_b[i]));
        }
        let mut msg0 = Vec::with_capacity(n_bm0.div_ceil(8) + 17 * n_bm0);
        enc_bits(&mut msg0, &bm0_d_sh);
        enc_st129s(&mut msg0, &bm0_e_sh);
        let peer0 = ch.swap(peer, msg0);
        let mut off0 = 0;
        let bm0_d_peer = dec_bits(&peer0, &mut off0, n_bm0);
        let mut bm0_out = Vec::with_capacity(n_bm0);
        for i in 0..n_bm0 {
            let d = bm0_d_sh[i] ^ bm0_d_peer[i];
            let e = xor_st(bm0_e_sh[i], dec_st129(&peer0, &mut off0));
            let mut prod = corr.bm_c[i];
            if d {
                prod = xor_st(prod, corr.bm_b[i]);
            }
            if corr.bm_a[i] {
                prod = xor_st(prod, e);
            }
            if party == 0 && d {
                prod = xor_st(prod, e);
            }
            bm0_out.push(prod);
        }
        let alpha_delta = &bm0_out[0..domain_bits];
        let alpha_u0_bot = &bm0_out[domain_bits..domain_bits + n_bot];
        let alpha_rho_bot = &bm0_out[domain_bits + n_bot..domain_bits + 2 * n_bot];
        let rn_delta_n = bm0_out[domain_bits + 2 * n_bot];

        let u1_bot: Vec<(u128, bool)> = (0..=n_bot)
            .map(|k| xor_st(corr.u0_bot[k], delta_st(nu + k - 1)))
            .collect();
        let st_n_0 = xor_st(corr.u0_bot[n_bot], rn_delta_n);
        let st_n_1 = xor_st(st_n_0, delta_st(domain_bits - 1));

        let mut top_states = vec![(root_seed, root_tag)];
        let mut cw_lr = vec![((0u128, false), (0u128, false)); domain_bits];

        // ---- Online Round 1: Top level 0 || Bottom PRG Round 1 (`Z_2 -> Z_3`) || Leaf B2A (257 bits) ----
        let (cwl0_sh, cwr0_sh) = {
            let (l, r) = prg.eval(top_states[0].0);
            (xor_st(xor_st(l, delta_st(0)), alpha_delta[0]), xor_st(r, alpha_delta[0]))
        };
        let mut prg_in_x_z2 = Vec::with_capacity(2 * n_bot);
        let mut prg_in_mask = Vec::with_capacity(2 * n_bot * 128);
        for k in 0..n_bot {
            for b in 0..2 {
                let x_sh = if b == 0 { corr.u0_bot[k].0 } else { u1_bot[k].0 };
                prg_in_x_z2.push(x_sh);
                let base = (2 * k + b) * 128;
                for j in 0..128 {
                    prg_in_mask.push((((x_sh >> j) & 1) == 1) ^ corr.z2_to_z3_b[base + j]);
                }
            }
        }
        let mut leaf_b2a_open = Vec::with_capacity(257);
        for j in 0..128 {
            leaf_b2a_open.push((((st_n_0.0 >> j) & 1) == 1) ^ corr.leaf_b2a_bit[j]);
        }
        for j in 0..128 {
            leaf_b2a_open.push((((st_n_1.0 >> j) & 1) == 1) ^ corr.leaf_b2a_bit[128 + j]);
        }
        leaf_b2a_open.push(r_n_bit ^ corr.leaf_b2a_bit[256]);

        let mut msg1 = Vec::new();
        enc_st129s(&mut msg1, &[cwl0_sh, cwr0_sh]);
        enc_bits(&mut msg1, &prg_in_mask);
        enc_bits(&mut msg1, &leaf_b2a_open);
        let peer1 = ch.swap(peer, msg1);
        let mut off = 0;
        let cwl0 = xor_st(cwl0_sh, dec_st129(&peer1, &mut off));
        let cwr0 = xor_st(cwr0_sh, dec_st129(&peer1, &mut off));
        cw_lr[0] = (cwl0, cwr0);
        let prg_in_peer = dec_bits(&peer1, &mut off, prg_in_mask.len());
        let leaf_b2a_peer = dec_bits(&peer1, &mut off, 257);

        // Advance top level 0 -> 1.
        {
            let tag = top_states[0].1;
            let (l, r) = prg.eval(top_states[0].0);
            top_states = vec![if tag { xor_st(l, cwl0) } else { l }, if tag { xor_st(r, cwr0) } else { r }];
        }

        // Complete PRG Round 1 (`Z_3` shares of `A * x mod 3`) & Leaf B2A (`<W^(0)>`, `<W^(1)>`, `<sign>`).
        let mut prg_z3_open = Vec::with_capacity(2 * n_bot * 512);
        for call in 0..(2 * n_bot) {
            let mut x_z3 = [0u8; 128];
            let base = call * 128;
            for j in 0..128 {
                let c_open = prg_in_mask[base + j] ^ prg_in_peer[base + j];
                let r_t = corr.z2_to_z3_t[base + j];
                x_z3[j] = if !c_open { r_t } else { z3_sub(if party == 0 { 1 } else { 0 }, r_t) };
            }
            let ax_z3 = prg.mul_a_mod3(&x_z3);
            let t_base = call * 512;
            for r in 0..512 {
                prg_z3_open.push(z3_sub(ax_z3[r], corr.z3_to_z2_t[t_base + r]));
            }
        }
        let finish_b2a = |idx: usize| -> u64 {
            let c = leaf_b2a_open[idx] ^ leaf_b2a_peer[idx];
            if !c {
                corr.leaf_b2a_ring[idx]
            } else {
                ring.sub(if party == 0 { 1 } else { 0 }, corr.leaf_b2a_ring[idx])
            }
        };
        let (mut w_tag0, mut w_tag1, mut pow2) = (0u64, 0u64, 1u64);
        for j in 0..128 {
            w_tag0 = ring.add(w_tag0, ring.mul(pow2, finish_b2a(j)));
            w_tag1 = ring.add(w_tag1, ring.mul(pow2, finish_b2a(128 + j)));
            pow2 = ring.add(pow2, pow2);
        }
        let rn_ring = finish_b2a(256);
        let sign_sh = ring.sub(if party == 0 { 1 } else { 0 }, ring.add(rn_ring, rn_ring));

        // ---- Online Round 2: Top level 1 (if `nu >= 2`) || Bottom PRG Round 2 (`Z_3 -> Z_2`) || Leaf Beaver `sign * beta` ----
        let (cwl1_sh, cwr1_sh) = if nu >= 2 {
            let (mut zl, mut zr) = ((0u128, false), (0u128, false));
            for &st in &top_states {
                let (l, r) = prg.eval(st.0);
                zl = xor_st(zl, l);
                zr = xor_st(zr, r);
            }
            (xor_st(xor_st(zl, delta_st(1)), alpha_delta[1]), xor_st(zr, alpha_delta[1]))
        } else {
            ((0, false), (0, false))
        };
        let mul_d_sh = ring.sub(sign_sh, corr.mul_a);
        let mul_e_sh = ring.sub(ring.reduce(beta_sh), corr.mul_b);

        let mut msg2 = Vec::new();
        if nu >= 2 {
            enc_st129s(&mut msg2, &[cwl1_sh, cwr1_sh]);
        }
        msg2.extend_from_slice(&prg_z3_open);
        msg2.extend_from_slice(&mul_d_sh.to_le_bytes());
        msg2.extend_from_slice(&mul_e_sh.to_le_bytes());
        let peer2 = ch.swap(peer, msg2);
        let mut off = 0;
        if nu >= 2 {
            let cwl1 = xor_st(cwl1_sh, dec_st129(&peer2, &mut off));
            let cwr1 = xor_st(cwr1_sh, dec_st129(&peer2, &mut off));
            cw_lr[1] = (cwl1, cwr1);
            let mut next = Vec::with_capacity(top_states.len() * 2);
            for &st in &top_states {
                let tag = st.1;
                let (l, r) = prg.eval(st.0);
                next.push(if tag { xor_st(l, cwl1) } else { l });
                next.push(if tag { xor_st(r, cwr1) } else { r });
            }
            top_states = next;
        }
        let prg_z3_peer = &peer2[off..off + prg_z3_open.len()];
        off += prg_z3_open.len();
        let mul_d = ring.add(mul_d_sh, u64::from_le_bytes(peer2[off..off + 8].try_into().unwrap()));
        off += 8;
        let mul_e = ring.add(mul_e_sh, u64::from_le_bytes(peer2[off..off + 8].try_into().unwrap()));

        // Complete leaf product `(1 - 2 r_n) * beta`.
        let mut sign_beta_sh = ring.add(
            corr.mul_c,
            ring.add(ring.mul(mul_d, corr.mul_b), ring.mul(mul_e, corr.mul_a)),
        );
        if party == 0 {
            sign_beta_sh = ring.add(sign_beta_sh, ring.mul(mul_d, mul_e));
        }

        // Extra top levels if caller explicitly chose `nu > 2` (for `nu = 2`, 0 extra rounds!).
        for lvl in 2..nu {
            let (mut zl, mut zr) = ((0u128, false), (0u128, false));
            for &st in &top_states {
                let (l, r) = prg.eval(st.0);
                zl = xor_st(zl, l);
                zr = xor_st(zr, r);
            }
            let cwl_sh = xor_st(xor_st(zl, delta_st(lvl)), alpha_delta[lvl]);
            let cwr_sh = xor_st(zr, alpha_delta[lvl]);
            let mut m = Vec::with_capacity(34);
            enc_st129s(&mut m, &[cwl_sh, cwr_sh]);
            let pm = ch.swap(peer, m);
            let mut o = 0;
            let cwl = xor_st(cwl_sh, dec_st129(&pm, &mut o));
            let cwr = xor_st(cwr_sh, dec_st129(&pm, &mut o));
            cw_lr[lvl] = (cwl, cwr);
            let mut next = Vec::with_capacity(top_states.len() * 2);
            for &st in &top_states {
                let tag = st.1;
                let (l, r) = prg.eval(st.0);
                next.push(if tag { xor_st(l, cwl) } else { l });
                next.push(if tag { xor_st(r, cwr) } else { r });
            }
            top_states = next;
        }

        // Complete all `2 * n_bot` 128-to-258-bit LPN-PRG outputs `[L^b_{nu+k+1}] || [R^b_{nu+k+1}]`.
        let (mut bot_l0, mut bot_r0, mut bot_l1, mut bot_r1) = (
            Vec::with_capacity(n_bot),
            Vec::with_capacity(n_bot),
            Vec::with_capacity(n_bot),
            Vec::with_capacity(n_bot),
        );
        for k in 0..n_bot {
            for b in 0..2 {
                let call = 2 * k + b;
                let ax_mod2 = prg.mul_a_mod2(prg_in_x_z2[call]);
                let t_base = call * 512;
                let mut w_bits = [0u64; 8];
                for r in 0..512 {
                    let d_open = z3_add(prg_z3_open[t_base + r], prg_z3_peer[t_base + r]) as usize;
                    let mod3_lsb_sh = corr.z3_to_z2_tbl[t_base + r][d_open] as u64;
                    let mod2_sh = (ax_mod2[r >> 6] >> (r & 63)) & 1;
                    w_bits[r >> 6] |= (mod2_sh ^ mod3_lsb_sh) << (r & 63);
                }
                let (lo, hi) = prg.apply_b(&w_bits);
                if b == 0 {
                    bot_l0.push(lo);
                    bot_r0.push(hi);
                } else {
                    bot_l1.push(lo);
                    bot_r1.push(hi);
                }
            }
        }

        // ---- Online Round 3: Glue `F_BitMul(!t_{nu,0}, delta_nu)` || Bottom Phase 2 Round 1 (`CW^L, CW^R, f_l`) ----
        let mut e_glue = (0u128, false);
        let mut a_count = 0u8;
        for &st in &top_states {
            if st.1 {
                e_glue = xor_st(e_glue, st);
                a_count = a_count.wrapping_add(1);
            }
        }
        let t_nu0_sh = if party == 0 {
            ((a_count & 3) >> 1) == 0
        } else {
            ((a_count.wrapping_neg() & 3) >> 1) == 1
        };
        let not_t_nu0_sh = if party == 0 { !t_nu0_sh } else { t_nu0_sh };
        let bm_glue_idx = nu + 3 * n_bot + 1;
        let glue_d_sh = not_t_nu0_sh ^ corr.bm_a[bm_glue_idx];
        let glue_e_sh = xor_st(delta_st(nu - 1), corr.bm_b[bm_glue_idx]);

        let mut bot_cwl_sh = Vec::with_capacity(n_bot);
        let mut bot_cwr_sh = Vec::with_capacity(n_bot);
        let mut bot_f_sh = Vec::with_capacity(n_bot);
        for k in 0..n_bot {
            let l = nu + k;
            bot_cwl_sh.push(xor_st(xor_st(xor_st(bot_l0[k], bot_l1[k]), delta_st(l)), alpha_delta[l]));
            bot_cwr_sh.push(xor_st(xor_st(bot_r0[k], bot_r1[k]), alpha_delta[l]));
            bot_f_sh.push(xor_st(xor_st(bot_l0[k], bot_r0[k]), corr.rho_bot[k + 1]));
        }

        let mut msg3 = Vec::new();
        msg3.push(glue_d_sh as u8);
        enc_st129s(&mut msg3, &[glue_e_sh]);
        enc_st129s(&mut msg3, &bot_cwl_sh);
        enc_st129s(&mut msg3, &bot_cwr_sh);
        enc_st129s(&mut msg3, &bot_f_sh);
        let peer3 = ch.swap(peer, msg3);
        let mut off = 0;
        let glue_d = glue_d_sh ^ (peer3[off] != 0);
        off += 1;
        let glue_e = xor_st(glue_e_sh, dec_st129(&peer3, &mut off));
        let mut not_t_delta = corr.bm_c[bm_glue_idx];
        if glue_d {
            not_t_delta = xor_st(not_t_delta, corr.bm_b[bm_glue_idx]);
        }
        if corr.bm_a[bm_glue_idx] {
            not_t_delta = xor_st(not_t_delta, glue_e);
        }
        if party == 0 && glue_d {
            not_t_delta = xor_st(not_t_delta, glue_e);
        }
        let st_nu0_sh = xor_st(e_glue, not_t_delta);

        let mut bot_f = Vec::with_capacity(n_bot);
        for k in 0..n_bot {
            cw_lr[nu + k].0 = xor_st(bot_cwl_sh[k], dec_st129(&peer3, &mut off));
        }
        for k in 0..n_bot {
            cw_lr[nu + k].1 = xor_st(bot_cwr_sh[k], dec_st129(&peer3, &mut off));
        }
        for k in 0..n_bot {
            bot_f.push(xor_st(bot_f_sh[k], dec_st129(&peer3, &mut off)));
        }

        // ---- Online Round 4: Glue `M_nu` || Bottom `M_{>nu}` || Leaf `W_CW` ----
        let mut shifts_sh = Vec::with_capacity(n_bot + 1);
        shifts_sh.push(xor_st(st_nu0_sh, corr.u0_bot[0]));
        for k in 0..n_bot {
            let l = nu + k;
            let cwl = cw_lr[l].0;
            let cwr = cw_lr[l].1;
            let r_prev = corr.u0_bot[k].1;
            let alpha_r_prev = alpha_u0_bot[k].1;
            let mut c_sh = xor_st(bot_l0[k], alpha_rho_bot[k]);
            if alpha_bits[l] {
                c_sh = xor_st(c_sh, bot_f[k]);
            }
            if r_prev {
                c_sh = xor_st(c_sh, cwl);
            }
            if alpha_r_prev {
                c_sh = xor_st(c_sh, xor_st(cwl, cwr));
            }
            shifts_sh.push(xor_st(c_sh, corr.u0_bot[k + 1]));
        }
        let w_cw_sh = ring.sub(ring.sub(w_tag0, w_tag1), sign_beta_sh);

        let mut msg4 = Vec::new();
        enc_st129s(&mut msg4, &shifts_sh);
        msg4.extend_from_slice(&w_cw_sh.to_le_bytes());
        let peer4 = ch.swap(peer, msg4);
        let mut off = 0;
        let shifts_m: Vec<(u128, bool)> = shifts_sh
            .iter()
            .map(|&s| xor_st(s, dec_st129(&peer4, &mut off)))
            .collect();
        let w_cw = ring.add(w_cw_sh, u64::from_le_bytes(peer4[off..off + 8].try_into().unwrap()));

        (
            StitchedDpfKey { party: party as u8, root_seed, root_tag },
            StitchedDpfPublic { domain_bits, top_depth_nu: nu, ring, cw_lr, shifts_m, w_cw },
            ch.peer_rounds,
            ch.peer_bytes,
        )
    };

    let ch0 = LocalChan { peer_tx: tx01, peer_rx: rx10, helper_rx: rxh0, peer_rounds: 0, peer_bytes: 0 };
    let ch1 = LocalChan { peer_tx: tx10, peer_rx: rx01, helper_rx: rxh1, peer_rounds: 0, peer_bytes: 0 };

    let (res0, res1) = std::thread::scope(|s| {
        let h0 = s.spawn(|| run_party(0, alpha_shares[0], beta_shares[0], eval_seeds[0], corr0, ch0));
        let h1 = s.spawn(|| run_party(1, alpha_shares[1], beta_shares[1], eval_seeds[1], corr1, ch1));
        (h0.join().unwrap(), h1.join().unwrap())
    });

    assert_eq!(res0.1, res1.1, "both evaluators must agree on stitched public parameters");
    let stats = StitchedKeygenStats {
        domain_bits,
        top_depth_nu: nu,
        prep_rounds: 2,
        online_rounds: res0.2,
        total_rounds: 2 + res0.2,
        evaluator_bytes_each: res0.3,
        helper_bytes_total,
    };
    ([res0.0, res1.0], res0.1, stats)
}

// =================================================================================================
// 3. VeriFSS (`ePrint 2026/1697`) Constant-Size Linear-Sketch Batch Verification + FLIOP Export
// =================================================================================================

/// Cubic extension `Ext3M61 = GF(M61)[X] / (X^3 - 5)` (`|E| = M61^3 ≈ 2^183`), matching
/// `dark_3pc_core::mpc::fliop::Ext3Q` bit-for-bit!
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext3M61(pub [u64; 3]);

impl Ext3M61 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);

    #[inline(always)]
    pub fn from_base(c0: u64) -> Self {
        Self([c0, 0, 0])
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            m61_add(self.0[0], rhs.0[0]),
            m61_add(self.0[1], rhs.0[1]),
            m61_add(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self([
            m61_sub(self.0[0], rhs.0[0]),
            m61_sub(self.0[1], rhs.0[1]),
            m61_sub(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    pub fn scale_base(self, s: u64) -> Self {
        Self([m61_mul(self.0[0], s), m61_mul(self.0[1], s), m61_mul(self.0[2], s)])
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let d0 = (a0 as u128) * (b0 as u128);
        let d1 = (a0 as u128) * (b1 as u128) + (a1 as u128) * (b0 as u128);
        let d2 = (a0 as u128) * (b2 as u128) + (a1 as u128) * (b1 as u128) + (a2 as u128) * (b0 as u128);
        let d3 = (a1 as u128) * (b2 as u128) + (a2 as u128) * (b1 as u128);
        let d4 = (a2 as u128) * (b2 as u128);
        Self([
            m61_reduce128(d0 + 5 * d3),
            m61_reduce128(d1 + 5 * d4),
            m61_reduce128(d2),
        ])
    }

    pub fn inv(self) -> Option<Self> {
        let [a0, a1, a2] = self.0;
        if a0 == 0 && a1 == 0 && a2 == 0 {
            return None;
        }
        let c0 = m61_sub(m61_mul(a0, a0), m61_mul(5, m61_mul(a1, a2)));
        let c1 = m61_sub(m61_mul(5, m61_mul(a2, a2)), m61_mul(a0, a1));
        let c2 = m61_sub(m61_mul(a1, a1), m61_mul(a0, a2));
        let det = m61_add(m61_mul(a0, c0), m61_mul(5, m61_add(m61_mul(a1, c2), m61_mul(a2, c1))));
        if det == 0 {
            return None;
        }
        let inv_det = m61_pow(det, M61 - 2);
        Some(Self([m61_mul(c0, inv_det), m61_mul(c1, inv_det), m61_mul(c2, inv_det)]))
    }
}

/// Quadratic extension `Ext2M61 = GF(M61)[X] / (X^2 + 1)` (`|E_mac| = M61^2 > 2^121.99`)
/// for `< 2^-120` two-plane VeriFSS output authentication keys `Lambda = (Lambda_0, Lambda_1)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext2M61(pub [u64; 2]);

impl Ext2M61 {
    pub const ZERO: Self = Self([0, 0]);
    pub const ONE: Self = Self([1, 0]);

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self([m61_add(self.0[0], rhs.0[0]), m61_add(self.0[1], rhs.0[1])])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self([m61_sub(self.0[0], rhs.0[0]), m61_sub(self.0[1], rhs.0[1])])
    }

    #[inline(always)]
    pub fn scale_base(self, s: u64) -> Self {
        Self([m61_mul(self.0[0], s), m61_mul(self.0[1], s)])
    }
}

/// Authenticated two-plane direct-to-RSS DPF key (`payload = [beta, Lambda_0 * beta, Lambda_1 * beta]`),
/// carrying value + `Ext2(M61)` MAC tag together inside a single GGM traversal (`ePrint 2026/1697`).
pub fn verifss_rss_dpf_gen(
    domain_bits: usize,
    alpha: u64,
    beta: u64,
    lambda_mac: Ext2M61,
    root_seeds: [[u8; 16]; 3],
    rng_seed: [u8; 32],
) -> [RssDirectDpfKey; 3] {
    let b = FssRing::M61.reduce(beta);
    let payload = [b, m61_mul(lambda_mac.0[0], b), m61_mul(lambda_mac.0[1], b)];
    rss_direct_dpf_gen(domain_bits, alpha, &payload, FssRing::M61, root_seeds, rng_seed, true)
}

/// Authenticated two-plane direct-to-RSS DCF key bundle (value + `Ext2(M61)` MAC planes).
#[derive(Clone, Debug)]
pub struct VeriFssDcfBundle {
    pub val: [RssDirectDcfKey; 3],
    pub mac0: [RssDirectDcfKey; 3],
    pub mac1: [RssDirectDcfKey; 3],
}

impl VeriFssDcfBundle {
    pub fn generate(
        domain_bits: usize,
        alpha: u64,
        beta: u64,
        lambda_mac: Ext2M61,
        seed: [u8; 32],
    ) -> Self {
        let mut rng = KeygenRng::new(seed);
        let b = FssRing::M61.reduce(beta);
        let r_val = std::array::from_fn(|_| rng.bytes::<16>());
        let r_m0 = std::array::from_fn(|_| rng.bytes::<16>());
        let r_m1 = std::array::from_fn(|_| rng.bytes::<16>());
        let s_val = rng.bytes::<32>();
        let s_m0 = rng.bytes::<32>();
        let s_m1 = rng.bytes::<32>();
        Self {
            val: rss_direct_dcf_gen(domain_bits, alpha, b, false, FssRing::M61, r_val, s_val),
            mac0: rss_direct_dcf_gen(domain_bits, alpha, m61_mul(lambda_mac.0[0], b), false, FssRing::M61, r_m0, s_m0),
            mac1: rss_direct_dcf_gen(domain_bits, alpha, m61_mul(lambda_mac.0[1], b), false, FssRing::M61, r_m1, s_m1),
        }
    }
}

/// Invertible discrete derivative `D` for VeriFSS DCF certification (`ePrint 2026/1697`, Eq. 7):
/// `(D g)(x) = g(x) - g(x + 1)` for `x < N - 1`, `(D g)(N - 1) = g(N - 1)`.
/// Maps `f^<_{alpha, beta}` to `beta * e_{alpha - 1}` for `alpha > 0` and `0` for `alpha == 0`.
pub fn verifss_discrete_derivative_m61(g: &[u64]) -> Vec<u64> {
    let n = g.len();
    let mut out = vec![0u64; n];
    for x in 0..n.saturating_sub(1) {
        out[x] = m61_sub(g[x], g[x + 1]);
    }
    if n > 0 {
        out[n - 1] = g[n - 1];
    }
    out
}

/// Six constant-size VeriFSS moments of one evaluated FSS instance (`z_1, z_rho, z_{rho^2}` on the
/// value plane, `u_•` on both `Ext2(M61)` MAC planes), independent of domain size `N = 2^n`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VeriFssMoments {
    pub z1: Ext3M61,
    pub z_rho: Ext3M61,
    pub z_rho2: Ext3M61,
    pub u1_m0: Ext3M61,
    pub u_rho_m0: Ext3M61,
    pub u_rho2_m0: Ext3M61,
    pub u1_m1: Ext3M61,
    pub u_rho_m1: Ext3M61,
    pub u_rho2_m1: Ext3M61,
}

/// Expand succinct tensor challenge weights `r_x = prod_{i < n} rho[i]^{x_i}` and `r_x^2`
/// (`ePrint 2026/1697`, Alg. 5 Line 1) in `O(N)` multiplications over `Ext3M61`.
pub fn verifss_tensor_weights(rho: &[Ext3M61]) -> (Vec<Ext3M61>, Vec<Ext3M61>) {
    let n = rho.len();
    let dom = 1usize << n;
    let mut r = Vec::with_capacity(dom);
    let mut r2 = Vec::with_capacity(dom);
    r.push(Ext3M61::ONE);
    r2.push(Ext3M61::ONE);
    for &ri in rho {
        let ri2 = ri.mul(ri);
        let cur = r.len();
        for j in 0..cur {
            r.push(r[j].mul(ri));
            r2.push(r2[j].mul(ri2));
        }
    }
    (r, r2)
}

/// Evaluate the target point tensor monomial `r_alpha = prod_{i < n} (1 + alpha_i * (rho_i - 1))`.
pub fn verifss_point_weight(rho: &[Ext3M61], alpha: u64) -> Ext3M61 {
    let mut acc = Ext3M61::ONE;
    for (i, &ri) in rho.iter().enumerate() {
        if ((alpha >> i) & 1) == 1 {
            acc = acc.mul(ri);
        }
    }
    acc
}

/// Compute VeriFSS moments of an evaluated value + `Ext2(M61)` tag vector `(g, h0, h1)`.
pub fn verifss_compute_moments(
    g: &[u64],
    h0: &[u64],
    h1: &[u64],
    r: &[Ext3M61],
    r2: &[Ext3M61],
) -> VeriFssMoments {
    assert_eq!(g.len(), r.len());
    assert_eq!(h0.len(), r.len());
    assert_eq!(h1.len(), r.len());
    let mut m = VeriFssMoments::default();
    let (mut z1_s, mut u1_0, mut u1_1) = (0u64, 0u64, 0u64);
    for x in 0..g.len() {
        z1_s = m61_add(z1_s, g[x]);
        u1_0 = m61_add(u1_0, h0[x]);
        u1_1 = m61_add(u1_1, h1[x]);
        m.z_rho = m.z_rho.add(r[x].scale_base(g[x]));
        m.z_rho2 = m.z_rho2.add(r2[x].scale_base(g[x]));
        m.u_rho_m0 = m.u_rho_m0.add(r[x].scale_base(h0[x]));
        m.u_rho2_m0 = m.u_rho2_m0.add(r2[x].scale_base(h0[x]));
        m.u_rho_m1 = m.u_rho_m1.add(r[x].scale_base(h1[x]));
        m.u_rho2_m1 = m.u_rho2_m1.add(r2[x].scale_base(h1[x]));
    }
    m.z1 = Ext3M61::from_base(z1_s);
    m.u1_m0 = Ext3M61::from_base(u1_0);
    m.u1_m1 = Ext3M61::from_base(u1_1);
    m
}

/// One degree-2 quadratic constraint `u * v + lin = 0` over `Ext3M61`, directly exportable to
/// `dark-3pc-core::mpc::fliop::FlIopBatchAccumulator` (where `Ext3M61 == Ext3Q`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FliopQuadConstraintExt3 {
    pub u: Ext3M61,
    pub v: Ext3M61,
    pub lin: Ext3M61,
}

const INV2_M61: u64 = 1u64 << 60;

/// One party's `(2, 3)` replicated secret share `(s0, s1)` in `Ext3M61 = GF(M61)[X]/(X^3 - 5)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RssExt3Share {
    pub s0: Ext3M61,
    pub s1: Ext3M61,
}

impl RssExt3Share {
    #[inline(always)]
    pub fn from_base_rss(sh: RssShare) -> Self {
        Self { s0: Ext3M61::from_base(sh.s0), s1: Ext3M61::from_base(sh.s1) }
    }

    #[inline(always)]
    pub fn public_const(party: usize, c: Ext3M61) -> Self {
        match party {
            0 => Self { s0: c, s1: Ext3M61::ZERO },
            1 => Self { s0: Ext3M61::ZERO, s1: Ext3M61::ZERO },
            2 => Self { s0: Ext3M61::ZERO, s1: c },
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { s0: self.s0.add(rhs.s0), s1: self.s1.add(rhs.s1) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { s0: self.s0.sub(rhs.s0), s1: self.s1.sub(rhs.s1) }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        Self { s0: Ext3M61::ZERO.sub(self.s0), s1: Ext3M61::ZERO.sub(self.s1) }
    }

    #[inline(always)]
    pub fn scale(self, c: Ext3M61) -> Self {
        Self { s0: self.s0.mul(c), s1: self.s1.mul(c) }
    }

    #[inline(always)]
    pub fn scale_base(self, c: u64) -> Self {
        Self { s0: self.s0.scale_base(c), s1: self.s1.scale_base(c) }
    }

    #[inline(always)]
    pub fn local_mul_additive(self, rhs: Self) -> Ext3M61 {
        self.s0.mul(rhs.s0).add(self.s0.mul(rhs.s1)).add(self.s1.mul(rhs.s0))
    }

    pub fn reconstruct(shares: &[Self; 3]) -> Result<Ext3M61, RssError> {
        for i in 0..3 {
            let nx = (i + 1) % 3;
            for limb in 0..3 {
                if shares[i].s1.0[limb] != shares[nx].s0.0[limb] {
                    return Err(RssError::InconsistentEdge {
                        edge: nx,
                        left: shares[i].s1.0[limb],
                        right: shares[nx].s0.0[limb],
                    });
                }
            }
        }
        Ok(shares[0].s0.add(shares[1].s0).add(shares[2].s0))
    }
}

/// Evaluate quadratic polynomial given by `[h(0), h(1), h(2)]` at arbitrary `tau in Ext3M61`:
/// `L_0(X) = 1/2 (X - 1)(X - 2)`, `L_1(X) = X(2 - X)`, `L_2(X) = 1/2 X(X - 1)`.
#[inline]
pub fn eval_deg2_on_012(h: &[Ext3M61; 3], tau: Ext3M61) -> Ext3M61 {
    let one = Ext3M61::ONE;
    let two = Ext3M61::from_base(2);
    let tm1 = tau.sub(one);
    let tm2 = tau.sub(two);
    let two_m_t = two.sub(tau);
    let l0 = tm1.mul(tm2).scale_base(INV2_M61);
    let l1 = tau.mul(two_m_t);
    let l2 = tau.mul(tm1).scale_base(INV2_M61);
    h[0].mul(l0).add(h[1].mul(l1)).add(h[2].mul(l2))
}

/// Evaluate degree-2 zero-sum blinding polynomial `b(X) = alpha * (1 - 2X) + beta * X * (X - 1)`
/// at `X in {0, 1, 2}`: `[b(0), b(1), b(2)] = [alpha, -alpha, -3 * alpha + 2 * beta]` (`b(0) + b(1) == 0`).
#[inline]
pub fn verifss_blinding_evals_012(alpha: Ext3M61, beta: Ext3M61) -> [Ext3M61; 3] {
    let b0 = alpha;
    let b1 = Ext3M61::ZERO.sub(alpha);
    let b2 = beta.scale_base(2).sub(alpha.scale_base(3));
    [b0, b1, b2]
}

#[inline]
fn verifss_blinding_at(alpha: Ext3M61, beta: Ext3M61, tau: Ext3M61) -> Ext3M61 {
    let one_minus_2t = Ext3M61::ONE.sub(tau.scale_base(2));
    let t_tm1 = tau.mul(tau.sub(Ext3M61::ONE));
    alpha.mul(one_minus_2t).add(beta.mul(t_tm1))
}

#[inline]
fn verifss_blinding_rss_evals_012(alpha: RssExt3Share, beta: RssExt3Share) -> [RssExt3Share; 3] {
    [alpha, alpha.neg(), beta.scale_base(2).sub(alpha.scale_base(3))]
}

#[inline]
fn verifss_blinding_rss_at(alpha: RssExt3Share, beta: RssExt3Share, tau: Ext3M61) -> RssExt3Share {
    let one_minus_2t = Ext3M61::ONE.sub(tau.scale_base(2));
    let t_tm1 = tau.mul(tau.sub(Ext3M61::ONE));
    alpha.scale(one_minus_2t).add(beta.scale(t_tm1))
}

/// Running `TurboSHAKE256` Fiat-Shamir sponge transcript for VeriFSS ZK-sumcheck proofs.
#[derive(Clone, Debug)]
struct VeriFssTranscript {
    state: [u8; 32],
    ctr: u64,
}

impl VeriFssTranscript {
    fn new(
        batch_seed: &[u8; 32],
        max_domain_bits: usize,
        instances: usize,
        m_quads: usize,
        k_lins: usize,
        num_vars: usize,
    ) -> Self {
        let mut inp = Vec::with_capacity(96);
        inp.extend_from_slice(b"dark-nonlin/verifss/zk-fliop-sponge/v2");
        inp.extend_from_slice(batch_seed);
        for v in [max_domain_bits as u64, instances as u64, m_quads as u64, k_lins as u64, num_vars as u64] {
            inp.extend_from_slice(&v.to_le_bytes());
        }
        let mut state = [0u8; 32];
        turboshake256(&inp, 0x1F, &mut state);
        Self { state, ctr: 0 }
    }

    fn absorb_bytes(&mut self, tag: &[u8], payload: &[u8]) {
        let mut inp = Vec::with_capacity(44 + tag.len() + payload.len());
        inp.extend_from_slice(&self.state);
        inp.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        inp.extend_from_slice(tag);
        inp.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        inp.extend_from_slice(payload);
        turboshake256(&inp, 0x1F, &mut self.state);
    }

    fn absorb_round(&mut self, round_idx: usize, h_evals: &[Ext3M61; 3]) {
        let mut buf = [0u8; 8 + 72];
        buf[0..8].copy_from_slice(&(round_idx as u64).to_le_bytes());
        let mut off = 8;
        for e in h_evals {
            for &limb in &e.0 {
                buf[off..off + 8].copy_from_slice(&limb.to_le_bytes());
                off += 8;
            }
        }
        self.absorb_bytes(b"round-h012", &buf);
    }

    fn squeeze_ext3(&mut self, label: &[u8]) -> Ext3M61 {
        let c = self.ctr;
        self.ctr += 1;
        let mut inp = Vec::with_capacity(48 + label.len());
        inp.extend_from_slice(&self.state);
        inp.extend_from_slice(&(label.len() as u32).to_le_bytes());
        inp.extend_from_slice(label);
        inp.extend_from_slice(&c.to_le_bytes());
        let mut raw = [0u8; 48];
        turboshake256(&inp, 0x1F, &mut raw);
        self.absorb_bytes(b"squeeze", &raw);
        Ext3M61([
            m61_reduce128(u128::from_le_bytes(raw[0..16].try_into().unwrap())),
            m61_reduce128(u128::from_le_bytes(raw[16..32].try_into().unwrap())),
            m61_reduce128(u128::from_le_bytes(raw[32..48].try_into().unwrap())),
        ])
    }

    fn squeeze_ext3_vec(&mut self, label: &[u8], count: usize) -> Vec<Ext3M61> {
        let c = self.ctr;
        self.ctr += 1;
        let mut inp = Vec::with_capacity(48 + label.len());
        inp.extend_from_slice(&self.state);
        inp.extend_from_slice(&(label.len() as u32).to_le_bytes());
        inp.extend_from_slice(label);
        inp.extend_from_slice(&c.to_le_bytes());
        let mut raw = vec![0u8; count * 48];
        if count > 0 {
            turboshake256(&inp, 0x1F, &mut raw);
        }
        let mut tag_digest = [0u8; 32];
        turboshake256(&raw, 0x1F, &mut tag_digest);
        self.absorb_bytes(b"squeeze-vec", &tag_digest);
        (0..count)
            .map(|i| {
                let b = &raw[48 * i..48 * i + 48];
                Ext3M61([
                    m61_reduce128(u128::from_le_bytes(b[0..16].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[16..32].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[32..48].try_into().unwrap())),
                ])
            })
            .collect()
    }
}

/// Serializable binary multilinear degree-2 ZK-sumcheck proof for `VeriFssFliopBatch`.
///
/// Pre-commits 3-party `(2, 3)` RSS shares of per-round zero-sum degree-2 blinding polynomials
/// `b_r(X) = alpha_r (1 - 2X) + beta_r X(X - 1)` (`b_r(0) + b_r(1) == 0`) BEFORE squeezing
/// Fiat-Shamir challenges `(gamma_j, tau_r)`, so:
/// - any single custodian's view sees uniform independent `(\tilde{h}_r(0), \tilde{h}_r(2))`, and
/// - a malicious prover cannot forge or post-select `B(\tau)` after seeing `\tau`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeriFssFliopProof {
    pub initial_claim: Ext3M61,
    pub round_evals: Vec<[Ext3M61; 3]>,
    pub blinding_rss_shares: Vec<([RssExt3Share; 3], [RssExt3Share; 3])>,
}

impl VeriFssFliopProof {
    fn encode_blinding_shares(blinding: &[([RssExt3Share; 3], [RssExt3Share; 3])]) -> Vec<u8> {
        let mut out = Vec::with_capacity(blinding.len() * 3 * 4 * 24);
        for (a_sh, b_sh) in blinding {
            for p in 0..3 {
                for e in [a_sh[p].s0, a_sh[p].s1, b_sh[p].s0, b_sh[p].s1] {
                    for &limb in &e.0 {
                        out.extend_from_slice(&limb.to_le_bytes());
                    }
                }
            }
        }
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let r = self.round_evals.len();
        assert_eq!(self.blinding_rss_shares.len(), r);
        let blind_bytes = Self::encode_blinding_shares(&self.blinding_rss_shares);
        let mut out = Vec::with_capacity(4 + 24 + r * 72 + blind_bytes.len());
        out.extend_from_slice(&(r as u32).to_le_bytes());
        for &limb in &self.initial_claim.0 {
            out.extend_from_slice(&limb.to_le_bytes());
        }
        for evals in &self.round_evals {
            for e in evals {
                for &limb in &e.0 {
                    out.extend_from_slice(&limb.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&blind_bytes);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 28 {
            return None;
        }
        let r = u32::from_le_bytes(bytes[0..4].try_into().ok()?) as usize;
        let expected = 4 + 24 + r * 72 + r * (3 * 4 * 24);
        if bytes.len() != expected {
            return None;
        }
        let mut off = 4;
        let read_ext3 = |buf: &[u8], o: &mut usize| -> Option<Ext3M61> {
            let l0 = u64::from_le_bytes(buf[*o..*o + 8].try_into().ok()?);
            let l1 = u64::from_le_bytes(buf[*o + 8..*o + 16].try_into().ok()?);
            let l2 = u64::from_le_bytes(buf[*o + 16..*o + 24].try_into().ok()?);
            if l0 >= M61 || l1 >= M61 || l2 >= M61 {
                return None;
            }
            *o += 24;
            Some(Ext3M61([l0, l1, l2]))
        };
        let initial_claim = read_ext3(bytes, &mut off)?;
        let mut round_evals = Vec::with_capacity(r);
        for _ in 0..r {
            round_evals.push([
                read_ext3(bytes, &mut off)?,
                read_ext3(bytes, &mut off)?,
                read_ext3(bytes, &mut off)?,
            ]);
        }
        let mut blinding_rss_shares = Vec::with_capacity(r);
        for _ in 0..r {
            let mut a_sh = [RssExt3Share::default(); 3];
            let mut b_sh = [RssExt3Share::default(); 3];
            for p in 0..3 {
                a_sh[p] = RssExt3Share { s0: read_ext3(bytes, &mut off)?, s1: read_ext3(bytes, &mut off)? };
                b_sh[p] = RssExt3Share { s0: read_ext3(bytes, &mut off)?, s1: read_ext3(bytes, &mut off)? };
            }
            blinding_rss_shares.push((a_sh, b_sh));
        }
        Some(Self { initial_claim, round_evals, blinding_rss_shares })
    }
}

/// VeriFSS verification verdict & FLIOP audit diagnostics.
#[derive(Clone, Debug, PartialEq)]
pub struct VeriFssAuditReport {
    pub accepted: bool,
    pub instances_checked: usize,
    pub quad_constraints: usize,
    pub linear_constraints: usize,
    /// Binary multilinear degree-2 ZK-sumcheck rounds (`ceil(log2(max(m, 2)))`).
    pub fliop_folding_rounds: usize,
    /// Total soundness error `log2(eps)` over `Ext3(M61)` + `Ext2(M61)` MACs (`< -120.9`).
    pub soundness_error_log2: f64,
    /// Total certification wire bytes per party (`O(1)` per instance + `O(log m)` sumcheck).
    pub cert_bytes_per_party: usize,
    pub folded_residual: Ext3M61,
}

/// Constant-size cross-domain VeriFSS batch verifier (`ePrint 2026/1697` §4.5 + binary multilinear
/// degree-2 ZK-sumcheck over `Ext3M61 = GF(M61)[X]/(X^3 - 5)`).
#[derive(Clone, Debug, Default)]
pub struct VeriFssFliopBatch {
    pub max_domain_bits: usize,
    pub instances: usize,
    pub quad_constraints: Vec<FliopQuadConstraintExt3>,
    pub linear_zeros: Vec<Ext3M61>,
}

impl VeriFssFliopBatch {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn num_sumcheck_vars(m: usize) -> usize {
        m.max(2).next_power_of_two().trailing_zeros() as usize
    }

    /// Derive post-sealing challenge vector `rho in Ext3M61^n` from `TurboSHAKE256` over the sealed
    /// key transcript digest and an evaluator-private coin seed.
    pub fn derive_rho(transcript_digest: &[u8; 32], coin_seed: &[u8; 32], n_bits: usize) -> Vec<Ext3M61> {
        let mut inp = Vec::with_capacity(88);
        inp.extend_from_slice(b"dark-nonlin/verifss/rho/v1");
        inp.extend_from_slice(transcript_digest);
        inp.extend_from_slice(coin_seed);
        let mut raw = vec![0u8; n_bits * 48];
        turboshake256(&inp, 0x1F, &mut raw);
        (0..n_bits)
            .map(|i| {
                let b = &raw[48 * i..48 * i + 48];
                Ext3M61([
                    m61_reduce128(u128::from_le_bytes(b[0..16].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[16..32].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[32..48].try_into().unwrap())),
                ])
            })
            .collect()
    }

    /// Push one VeriFSS instance's 6-residual ledger (Alg. 5 Line 6 / Alg. 6) into the FLIOP batch:
    /// - `R^fid_• = u_• - Lambda * z_•` (for both `Ext2(M61)` MAC coordinates `Lambda_0, Lambda_1`),
    /// - `R^mass = z_1 - beta_eff`,
    /// - `R^pos = z_rho - beta_eff * r_alpha`,
    /// - `R^sup = z_rho^2 - z_1 * z_{rho^2}`.
    pub fn push_instance_moments(
        &mut self,
        domain_bits: usize,
        moments: VeriFssMoments,
        beta_eff: u64,
        r_alpha: Ext3M61,
        lambda_mac: Ext2M61,
    ) {
        self.max_domain_bits = self.max_domain_bits.max(domain_bits);
        self.instances += 1;
        let b_ext = Ext3M61::from_base(FssRing::M61.reduce(beta_eff));
        let l0 = Ext3M61::from_base(lambda_mac.0[0]);
        let l1 = Ext3M61::from_base(lambda_mac.0[1]);

        // 1. Moment fidelity (`R^fid_• = u_• - Lambda * z_• = 0`, 6 quadratic MAC relations).
        for &(z, u0, u1) in &[
            (moments.z1, moments.u1_m0, moments.u1_m1),
            (moments.z_rho, moments.u_rho_m0, moments.u_rho_m1),
            (moments.z_rho2, moments.u_rho2_m0, moments.u_rho2_m1),
        ] {
            self.quad_constraints.push(FliopQuadConstraintExt3 {
                u: l0,
                v: z,
                lin: Ext3M61::ZERO.sub(u0),
            });
            self.quad_constraints.push(FliopQuadConstraintExt3 {
                u: l1,
                v: z,
                lin: Ext3M61::ZERO.sub(u1),
            });
        }

        // 2. Mass residual (`R^mass = z_1 - beta_eff = 0`, pure linear).
        self.linear_zeros.push(moments.z1.sub(b_ext));

        // 3. Position residual (`R^pos = beta_eff * r_alpha - z_rho = 0`).
        self.quad_constraints.push(FliopQuadConstraintExt3 {
            u: b_ext,
            v: r_alpha,
            lin: Ext3M61::ZERO.sub(moments.z_rho),
        });

        // 4. Support / one-hot residual (`R^sup = z_rho * z_rho - z_1 * z_{rho^2} = 0`).
        let s_sq = moments.z_rho.mul(moments.z_rho);
        self.quad_constraints.push(FliopQuadConstraintExt3 {
            u: moments.z_rho,
            v: moments.z_rho,
            lin: Ext3M61::ZERO.sub(s_sq),
        });
        self.quad_constraints.push(FliopQuadConstraintExt3 {
            u: moments.z1,
            v: moments.z_rho2,
            lin: Ext3M61::ZERO.sub(s_sq),
        });
    }

    /// Push a direct-to-RSS two-plane DPF triple `[k0, k1, k2]` (checking RSS consistency first,
    /// then folding its 6 VeriFSS moments into the FLIOP batch).
    pub fn push_rss_dpf(
        &mut self,
        keys: &[RssDirectDpfKey; 3],
        alpha: u64,
        beta: u64,
        lambda_mac: Ext2M61,
        rho: &[Ext3M61],
    ) -> Result<(), RssError> {
        let n = keys[0].domain_bits;
        assert_eq!(keys[0].payload_len, 3);
        let dom = 1usize << n;
        let evals: [Vec<RssShare>; 3] = std::array::from_fn(|p| rss_direct_dpf_eval_full(&keys[p]));
        let (mut g, mut h0, mut h1) = (vec![0u64; dom], vec![0u64; dom], vec![0u64; dom]);
        for x in 0..dom {
            g[x] = RssShare::reconstruct(&[evals[0][x], evals[1][x], evals[2][x]], FssRing::M61)?;
            h0[x] = RssShare::reconstruct(
                &[evals[0][dom + x], evals[1][dom + x], evals[2][dom + x]],
                FssRing::M61,
            )?;
            h1[x] = RssShare::reconstruct(
                &[evals[0][2 * dom + x], evals[1][2 * dom + x], evals[2][2 * dom + x]],
                FssRing::M61,
            )?;
        }
        let (r, r2) = verifss_tensor_weights(&rho[..n]);
        let moments = verifss_compute_moments(&g, &h0, &h1, &r, &r2);
        let r_alpha = verifss_point_weight(&rho[..n], alpha);
        self.push_instance_moments(n, moments, beta, r_alpha, lambda_mac);
        Ok(())
    }

    /// Push a direct-to-RSS two-plane DCF bundle via the discrete derivative `D` (`Alg. 6`).
    pub fn push_rss_dcf(
        &mut self,
        bundle: &VeriFssDcfBundle,
        alpha: u64,
        beta: u64,
        lambda_mac: Ext2M61,
        rho: &[Ext3M61],
    ) -> Result<(), RssError> {
        let n = bundle.val[0].domain_bits;
        let dom = 1usize << n;
        let (mut g, mut h0, mut h1) = (vec![0u64; dom], vec![0u64; dom], vec![0u64; dom]);
        for x in 0..dom {
            let xu = x as u64;
            g[x] = RssShare::reconstruct(
                &std::array::from_fn(|p| rss_direct_dcf_eval(&bundle.val[p], xu)),
                FssRing::M61,
            )?;
            h0[x] = RssShare::reconstruct(
                &std::array::from_fn(|p| rss_direct_dcf_eval(&bundle.mac0[p], xu)),
                FssRing::M61,
            )?;
            h1[x] = RssShare::reconstruct(
                &std::array::from_fn(|p| rss_direct_dcf_eval(&bundle.mac1[p], xu)),
                FssRing::M61,
            )?;
        }
        let dg = verifss_discrete_derivative_m61(&g);
        let dh0 = verifss_discrete_derivative_m61(&h0);
        let dh1 = verifss_discrete_derivative_m61(&h1);
        let (r, r2) = verifss_tensor_weights(&rho[..n]);
        let moments = verifss_compute_moments(&dg, &dh0, &dh1, &r, &r2);
        let (beta_eff, alpha_eff) = if alpha == 0 { (0u64, 0u64) } else { (beta, alpha - 1) };
        let r_alpha = verifss_point_weight(&rho[..n], alpha_eff);
        self.push_instance_moments(n, moments, beta_eff, r_alpha, lambda_mac);
        Ok(())
    }

    /// Constant-round FLIOP schedule helper retained for `FlIopBatchAccumulator` export callers.
    pub fn folding_schedule(m: usize) -> Vec<usize> {
        if m <= 1 {
            return Vec::new();
        }
        if m <= 16 {
            return vec![m];
        }
        if m <= 256 {
            let r1 = (m as f64).sqrt().ceil() as usize;
            let r2 = m.div_ceil(r1);
            return if r2 <= 1 { vec![r1] } else { vec![r1, r2] };
        }
        let r1 = (((m as f64).cbrt() * 0.5).ceil() as usize).clamp(8, 64);
        let rem = m.div_ceil(r1);
        let r2 = (rem as f64).sqrt().ceil() as usize;
        let r3 = rem.div_ceil(r2);
        let mut sched = vec![r1];
        if r2 > 1 {
            sched.push(r2);
        }
        if r3 > 1 {
            sched.push(r3);
        }
        sched
    }

    /// Exact upper bound on `log2(soundness_error)` for this VeriFSS + binary multilinear ZK-sumcheck batch:
    /// `eps <= (2 * max_n + 1 + 2 * num_vars) / M61^3 + 2 / M61^2 < 2^-120.9`.
    pub fn soundness_error_log2(&self) -> f64 {
        let num_vars = Self::num_sumcheck_vars(self.quad_constraints.len());
        let deg_sum = 2 * num_vars;
        let e3 = (M61 as f64).powi(3);
        let e2 = (M61 as f64).powi(2);
        let eps = ((2 * self.max_domain_bits + 1 + deg_sum) as f64) / e3 + 2.0 / e2;
        eps.log2()
    }

    /// Export base-field `M61` inner-product vectors `(u_limbs, v_limbs, lin_limbs)` compatible with
    /// `dark-3pc-core::mpc::fliop::FlIopBatchAccumulator` (`Ext3Q = GF(M61)[X]/(X^3 - 5)`).
    pub fn export_fliop_ext3_vectors(&self) -> (Vec<[u64; 3]>, Vec<[u64; 3]>, Vec<[u64; 3]>) {
        let us = self.quad_constraints.iter().map(|c| c.u.0).collect();
        let vs = self.quad_constraints.iter().map(|c| c.v.0).collect();
        let ls = self.quad_constraints.iter().map(|c| c.lin.0).collect();
        (us, vs, ls)
    }

    /// Sample pre-committed `(2, 3)` RSS shares of `num_vars` zero-sum degree-2 blinding polynomials
    /// `b_r(X) = alpha_r (1 - 2X) + beta_r X(X - 1)` from `blind_seed`.
    pub fn deal_blinding_rss_shares(
        num_vars: usize,
        blind_seed: &[u8; 32],
    ) -> Vec<([RssExt3Share; 3], [RssExt3Share; 3])> {
        let mut rng = KeygenRng::new(*blind_seed);
        let split_ext3 = |r: &mut KeygenRng| -> [RssExt3Share; 3] {
            let y0 = Ext3M61([r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61)]);
            let y1 = Ext3M61([r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61)]);
            let y2 = Ext3M61([r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61), r.ring_elem(FssRing::M61)]);
            [
                RssExt3Share { s0: y0, s1: y1 },
                RssExt3Share { s0: y1, s1: y2 },
                RssExt3Share { s0: y2, s1: y0 },
            ]
        };
        (0..num_vars).map(|_| (split_ext3(&mut rng), split_ext3(&mut rng))).collect()
    }

    fn build_padded_uv_and_target(
        &self,
        gammas: &[Ext3M61],
        num_vars: usize,
    ) -> (Vec<Ext3M61>, Vec<Ext3M61>, Ext3M61) {
        let m = self.quad_constraints.len();
        let padded = 1usize << num_vars;
        let mut u_vec = Vec::with_capacity(padded);
        let mut v_vec = Vec::with_capacity(padded);
        let mut target = Ext3M61::ZERO;
        for (j, c) in self.quad_constraints.iter().enumerate() {
            let g = gammas[j];
            u_vec.push(g.mul(c.u));
            v_vec.push(c.v);
            target = target.sub(g.mul(c.lin));
        }
        for (k, &lz) in self.linear_zeros.iter().enumerate() {
            let g = gammas[m + k];
            target = target.sub(g.mul(lz));
        }
        u_vec.resize(padded, Ext3M61::ZERO);
        v_vec.resize(padded, Ext3M61::ZERO);
        (u_vec, v_vec, target)
    }

    /// Generate a binary multilinear degree-2 ZK-sumcheck proof for this VeriFSS batch, absorbing
    /// `(r, \tilde{h}_r(0), \tilde{h}_r(1), \tilde{h}_r(2))` into `TurboSHAKE256` BEFORE squeezing `tau_r`.
    pub fn prove_fliop(&self, batch_seed: &[u8; 32], blind_seed: &[u8; 32]) -> VeriFssFliopProof {
        let m = self.quad_constraints.len();
        let k_lin = self.linear_zeros.len();
        let num_vars = Self::num_sumcheck_vars(m);
        let blinding_rss_shares = Self::deal_blinding_rss_shares(num_vars, blind_seed);

        let mut sponge = VeriFssTranscript::new(
            batch_seed,
            self.max_domain_bits,
            self.instances,
            m,
            k_lin,
            num_vars,
        );
        let blind_bytes = VeriFssFliopProof::encode_blinding_shares(&blinding_rss_shares);
        sponge.absorb_bytes(b"precommit-blinding-rss", &blind_bytes);

        let gammas = sponge.squeeze_ext3_vec(b"gamma", m + k_lin);
        let (mut u_vec, mut v_vec, initial_claim) = self.build_padded_uv_and_target(&gammas, num_vars);

        let mut carry = Ext3M61::ZERO;
        let mut round_evals = Vec::with_capacity(num_vars);

        for r in 0..num_vars {
            let half = u_vec.len() / 2;
            let (mut h0, mut h1, mut h2) = (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO);
            for i in 0..half {
                let u0 = u_vec[i];
                let u1 = u_vec[half + i];
                let v0 = v_vec[i];
                let v1 = v_vec[half + i];
                let u2 = u1.add(u1).sub(u0);
                let v2 = v1.add(v1).sub(v0);
                h0 = h0.add(u0.mul(v0));
                h1 = h1.add(u1.mul(v1));
                h2 = h2.add(u2.mul(v2));
            }
            let alpha_r = RssExt3Share::reconstruct(&blinding_rss_shares[r].0).expect("valid RSS blinding");
            let beta_r = RssExt3Share::reconstruct(&blinding_rss_shares[r].1).expect("valid RSS blinding");
            let b_evals = verifss_blinding_evals_012(alpha_r, beta_r);
            debug_assert_eq!(b_evals[0].add(b_evals[1]), Ext3M61::ZERO);

            let half_carry = carry.scale_base(INV2_M61);
            let h_tilde = [
                h0.add(half_carry).add(b_evals[0]),
                h1.add(half_carry).add(b_evals[1]),
                h2.add(half_carry).add(b_evals[2]),
            ];
            round_evals.push(h_tilde);

            // Absorb round evaluations BEFORE squeezing `tau_r`!
            sponge.absorb_round(r, &h_tilde);
            let tau_r = sponge.squeeze_ext3(b"tau");

            let mut next_u = Vec::with_capacity(half);
            let mut next_v = Vec::with_capacity(half);
            for i in 0..half {
                let du = u_vec[half + i].sub(u_vec[i]);
                let dv = v_vec[half + i].sub(v_vec[i]);
                next_u.push(u_vec[i].add(tau_r.mul(du)));
                next_v.push(v_vec[i].add(tau_r.mul(dv)));
            }
            u_vec = next_u;
            v_vec = next_v;
            carry = half_carry.add(verifss_blinding_at(alpha_r, beta_r, tau_r));
        }

        VeriFssFliopProof { initial_claim, round_evals, blinding_rss_shares }
    }

    /// Deterministically verify a `VeriFssFliopProof`, enforcing every per-round sumcheck identity
    /// `h_r(0) + h_r(1) == cur_claim`, absorbing `(r, h_r(0), h_r(1), h_r(2))` into `TurboSHAKE256`
    /// BEFORE squeezing `tau_r`, and checking the final blinded multilinear evaluation.
    pub fn verify_fliop_proof(
        &self,
        batch_seed: &[u8; 32],
        proof: &VeriFssFliopProof,
    ) -> VeriFssAuditReport {
        let m = self.quad_constraints.len();
        let k_lin = self.linear_zeros.len();
        let num_vars = Self::num_sumcheck_vars(m);
        let cert_bytes_per_party = (3 * num_vars + 1) * 24 + self.instances * (9 * 24);

        let reject = |residual: Ext3M61| VeriFssAuditReport {
            accepted: false,
            instances_checked: self.instances,
            quad_constraints: m,
            linear_constraints: k_lin,
            fliop_folding_rounds: num_vars,
            soundness_error_log2: self.soundness_error_log2(),
            cert_bytes_per_party,
            folded_residual: if residual == Ext3M61::ZERO { Ext3M61::ONE } else { residual },
        };

        if proof.round_evals.len() != num_vars || proof.blinding_rss_shares.len() != num_vars {
            return reject(Ext3M61::ONE);
        }

        let mut blind_coeffs = Vec::with_capacity(num_vars);
        for (a_sh, b_sh) in &proof.blinding_rss_shares {
            let Ok(a) = RssExt3Share::reconstruct(a_sh) else {
                return reject(Ext3M61::ONE);
            };
            let Ok(b) = RssExt3Share::reconstruct(b_sh) else {
                return reject(Ext3M61::ONE);
            };
            blind_coeffs.push((a, b));
        }

        let mut sponge = VeriFssTranscript::new(
            batch_seed,
            self.max_domain_bits,
            self.instances,
            m,
            k_lin,
            num_vars,
        );
        let blind_bytes = VeriFssFliopProof::encode_blinding_shares(&proof.blinding_rss_shares);
        sponge.absorb_bytes(b"precommit-blinding-rss", &blind_bytes);

        let gammas = sponge.squeeze_ext3_vec(b"gamma", m + k_lin);
        let (mut u_vec, mut v_vec, expected_target) = self.build_padded_uv_and_target(&gammas, num_vars);

        if proof.initial_claim != expected_target {
            return reject(proof.initial_claim.sub(expected_target));
        }

        let mut cur_claim = expected_target;
        let mut first_bad_round: Option<Ext3M61> = None;
        let mut carry = Ext3M61::ZERO;

        for r in 0..num_vars {
            let h_r = &proof.round_evals[r];
            let sum01 = h_r[0].add(h_r[1]);
            if sum01 != cur_claim && first_bad_round.is_none() {
                first_bad_round = Some(sum01.sub(cur_claim));
            }

            // Absorb `(r, h_r[0], h_r[1], h_r[2])` BEFORE squeezing `tau_r`!
            sponge.absorb_round(r, h_r);
            let tau_r = sponge.squeeze_ext3(b"tau");
            cur_claim = eval_deg2_on_012(h_r, tau_r);

            let half = u_vec.len() / 2;
            let mut next_u = Vec::with_capacity(half);
            let mut next_v = Vec::with_capacity(half);
            for i in 0..half {
                next_u.push(u_vec[i].add(tau_r.mul(u_vec[half + i].sub(u_vec[i]))));
                next_v.push(v_vec[i].add(tau_r.mul(v_vec[half + i].sub(v_vec[i]))));
            }
            u_vec = next_u;
            v_vec = next_v;
            let (alpha_r, beta_r) = blind_coeffs[r];
            carry = carry.scale_base(INV2_M61).add(verifss_blinding_at(alpha_r, beta_r, tau_r));
        }

        if let Some(bad) = first_bad_round {
            return reject(bad);
        }

        let folded_residual = u_vec[0].mul(v_vec[0]).add(carry).sub(cur_claim);
        VeriFssAuditReport {
            accepted: folded_residual == Ext3M61::ZERO,
            instances_checked: self.instances,
            quad_constraints: m,
            linear_constraints: k_lin,
            fliop_folding_rounds: num_vars,
            soundness_error_log2: self.soundness_error_log2(),
            cert_bytes_per_party,
            folded_residual,
        }
    }

    /// Generate and verify a binary multilinear degree-2 ZK-sumcheck proof for this VeriFSS batch.
    pub fn verify_fliop(&self, batch_seed: &[u8; 32]) -> VeriFssAuditReport {
        let mut blind_inp = [0u8; 64];
        blind_inp[..32].copy_from_slice(b"dark-nonlin/verifss/zk-blind-sd1");
        blind_inp[32..].copy_from_slice(batch_seed);
        let mut blind_seed = [0u8; 32];
        turboshake256(&blind_inp, 0x1F, &mut blind_seed);
        let proof = self.prove_fliop(batch_seed, &blind_seed);
        self.verify_fliop_proof(batch_seed, &proof)
    }
}

// =================================================================================================
// 3B. Distributed 3PC Per-Party `VeriFssPartyAccumulator` (Zero Omniscient RAM, Blinded ZK-Sumcheck)
// =================================================================================================

/// `(2, 3)` RSS-shared VeriFSS moments computed strictly locally by one party in its own RAM buffer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VeriFssMomentsRss {
    pub z1: RssExt3Share,
    pub z_rho: RssExt3Share,
    pub z_rho2: RssExt3Share,
    pub u1_m0: RssExt3Share,
    pub u_rho_m0: RssExt3Share,
    pub u_rho2_m0: RssExt3Share,
    pub u1_m1: RssExt3Share,
    pub u_rho_m1: RssExt3Share,
    pub u_rho2_m1: RssExt3Share,
}

fn verifss_compute_moments_rss(
    g_rss: &[RssShare],
    h0_rss: &[RssShare],
    h1_rss: &[RssShare],
    r: &[Ext3M61],
    r2: &[Ext3M61],
) -> VeriFssMomentsRss {
    let g0: Vec<u64> = g_rss.iter().map(|s| s.s0).collect();
    let g1: Vec<u64> = g_rss.iter().map(|s| s.s1).collect();
    let h0_0: Vec<u64> = h0_rss.iter().map(|s| s.s0).collect();
    let h0_1: Vec<u64> = h0_rss.iter().map(|s| s.s1).collect();
    let h1_0: Vec<u64> = h1_rss.iter().map(|s| s.s0).collect();
    let h1_1: Vec<u64> = h1_rss.iter().map(|s| s.s1).collect();

    let m0 = verifss_compute_moments(&g0, &h0_0, &h1_0, r, r2);
    let m1 = verifss_compute_moments(&g1, &h0_1, &h1_1, r, r2);
    VeriFssMomentsRss {
        z1: RssExt3Share { s0: m0.z1, s1: m1.z1 },
        z_rho: RssExt3Share { s0: m0.z_rho, s1: m1.z_rho },
        z_rho2: RssExt3Share { s0: m0.z_rho2, s1: m1.z_rho2 },
        u1_m0: RssExt3Share { s0: m0.u1_m0, s1: m1.u1_m0 },
        u_rho_m0: RssExt3Share { s0: m0.u_rho_m0, s1: m1.u_rho_m0 },
        u_rho2_m0: RssExt3Share { s0: m0.u_rho2_m0, s1: m1.u_rho2_m0 },
        u1_m1: RssExt3Share { s0: m0.u1_m1, s1: m1.u1_m1 },
        u_rho_m1: RssExt3Share { s0: m0.u_rho_m1, s1: m1.u_rho_m1 },
        u_rho2_m1: RssExt3Share { s0: m0.u_rho2_m1, s1: m1.u_rho2_m1 },
    }
}

/// Public wire transcript and per-party communication metrics of a 3PC distributed VeriFSS audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeriFssDistributedTranscript {
    pub round_evals: Vec<[Ext3M61; 3]>,
    pub final_residual: Ext3M61,
    pub rounds_per_party: [usize; 3],
    pub bytes_sent_per_party: [usize; 3],
}

/// Isolated single-custodian VeriFSS + ZK-sumcheck accumulator (`p in 0..3`).
///
/// Holds ONLY party `p`'s own `(2, 3)` RSS shares and pairwise PRZS seeds `(pair_prev, pair_next)` —
/// NEVER touching peers' FSS keys or reconstructing `alpha`, `beta`, `lambda_mac`, or any moment!
pub struct VeriFssPartyAccumulator {
    pub party: usize,
    pub pair_prev: [u8; 32],
    pub pair_next: [u8; 32],
    pub max_domain_bits: usize,
    pub instances: usize,
    /// `u * v + lin == 0` in `(2, 3)` RSS shares.
    quad_rss: Vec<(RssExt3Share, RssExt3Share, RssExt3Share)>,
    /// `u1 * v1 - u2 * v2 == 0` (`R^sup = z_rho^2 - z_1 * z_{rho^2} == 0`, 0 pre-sumcheck muls!).
    quad_diff_rss: Vec<(RssExt3Share, RssExt3Share, RssExt3Share, RssExt3Share)>,
    /// `lz == 0` in `(2, 3)` RSS shares.
    linear_rss: Vec<RssExt3Share>,
    /// Deferred DPF point-weight derivations `(n_bits, alpha_bits_rss_m61, beta_rss, lambda_mac_rss, moments_rss, rho_prefix)`.
    pending_dpfs: Vec<(usize, Vec<RssShare>, RssShare, [RssShare; 2], VeriFssMomentsRss, Vec<Ext3M61>)>,
    /// Deferred DCF point-weight derivations (`alpha == 0` handled obliviously via borrow chain!).
    pending_dcfs: Vec<(usize, Vec<RssShare>, RssShare, [RssShare; 2], VeriFssMomentsRss, Vec<Ext3M61>)>,
}

impl VeriFssPartyAccumulator {
    pub fn new(party: usize, pair_prev: [u8; 32], pair_next: [u8; 32]) -> Self {
        assert!(party < 3);
        Self {
            party,
            pair_prev,
            pair_next,
            max_domain_bits: 0,
            instances: 0,
            quad_rss: Vec::new(),
            quad_diff_rss: Vec::new(),
            linear_rss: Vec::new(),
            pending_dpfs: Vec::new(),
            pending_dcfs: Vec::new(),
        }
    }

    pub fn from_pairwise_bundle(party: usize, bundle: &PairwiseSeedBundle) -> Self {
        assert!(party < 3);
        let prev = (party + 2) % 3;
        Self::new(party, bundle.pair_seeds[prev], bundle.pair_seeds[party])
    }

    /// Push this party's single `RssDirectDpfKey` (`payload_len == 3`, `ring == M61`) together with
    /// `(2, 3)` RSS shares of `alpha` bits (`M61` bit shares, LSB-first), `beta`, and `lambda_mac`.
    /// Evaluates full domain and moments strictly locally in this party's isolated buffer (`0` peer RAM!).
    pub fn push_party_dpf(
        &mut self,
        own_key: &RssDirectDpfKey,
        alpha_bits_m61_lsb: &[RssShare],
        beta_rss: RssShare,
        lambda_mac_rss: [RssShare; 2],
        rho: &[Ext3M61],
    ) {
        assert_eq!(own_key.party as usize, self.party);
        assert_eq!(own_key.payload_len, 3);
        assert_eq!(own_key.ring, FssRing::M61);
        let n = own_key.domain_bits;
        assert_eq!(alpha_bits_m61_lsb.len(), n);
        let dom = 1usize << n;
        let eval_me = rss_direct_dpf_eval_full(own_key);
        let (r, r2) = verifss_tensor_weights(&rho[..n]);
        let moments = verifss_compute_moments_rss(
            &eval_me[0..dom],
            &eval_me[dom..2 * dom],
            &eval_me[2 * dom..3 * dom],
            &r,
            &r2,
        );
        self.pending_dpfs.push((
            n,
            alpha_bits_m61_lsb.to_vec(),
            beta_rss,
            lambda_mac_rss,
            moments,
            rho[..n].to_vec(),
        ));
    }

    /// Push this party's single DCF triple `(own_val, own_mac0, own_mac1)` together with `(2, 3)` RSS
    /// shares of `alpha` bits (`M61` bit shares, LSB-first), `beta`, and `lambda_mac`.
    /// Applies `verifss_discrete_derivative_m61` and computes moments strictly locally (`0` peer RAM!).
    pub fn push_party_dcf(
        &mut self,
        own_val: &RssDirectDcfKey,
        own_mac0: &RssDirectDcfKey,
        own_mac1: &RssDirectDcfKey,
        alpha_bits_m61_lsb: &[RssShare],
        beta_rss: RssShare,
        lambda_mac_rss: [RssShare; 2],
        rho: &[Ext3M61],
    ) {
        assert_eq!(own_val.party as usize, self.party);
        assert_eq!(own_mac0.party as usize, self.party);
        assert_eq!(own_mac1.party as usize, self.party);
        let n = own_val.domain_bits;
        assert_eq!(alpha_bits_m61_lsb.len(), n);
        let dom = 1usize << n;
        let (mut g0, mut g1) = (vec![0u64; dom], vec![0u64; dom]);
        let (mut h0_0, mut h0_1) = (vec![0u64; dom], vec![0u64; dom]);
        let (mut h1_0, mut h1_1) = (vec![0u64; dom], vec![0u64; dom]);
        for x in 0..dom {
            let xu = x as u64;
            let gv = rss_direct_dcf_eval(own_val, xu);
            let m0v = rss_direct_dcf_eval(own_mac0, xu);
            let m1v = rss_direct_dcf_eval(own_mac1, xu);
            g0[x] = gv.s0;
            g1[x] = gv.s1;
            h0_0[x] = m0v.s0;
            h0_1[x] = m0v.s1;
            h1_0[x] = m1v.s0;
            h1_1[x] = m1v.s1;
        }
        let dg0 = verifss_discrete_derivative_m61(&g0);
        let dg1 = verifss_discrete_derivative_m61(&g1);
        let dh0_0 = verifss_discrete_derivative_m61(&h0_0);
        let dh0_1 = verifss_discrete_derivative_m61(&h0_1);
        let dh1_0 = verifss_discrete_derivative_m61(&h1_0);
        let dh1_1 = verifss_discrete_derivative_m61(&h1_1);
        let dg_rss: Vec<RssShare> = (0..dom).map(|x| RssShare { s0: dg0[x], s1: dg1[x] }).collect();
        let dh0_rss: Vec<RssShare> = (0..dom).map(|x| RssShare { s0: dh0_0[x], s1: dh0_1[x] }).collect();
        let dh1_rss: Vec<RssShare> = (0..dom).map(|x| RssShare { s0: dh1_0[x], s1: dh1_1[x] }).collect();
        let (r, r2) = verifss_tensor_weights(&rho[..n]);
        let moments = verifss_compute_moments_rss(&dg_rss, &dh0_rss, &dh1_rss, &r, &r2);
        self.pending_dcfs.push((
            n,
            alpha_bits_m61_lsb.to_vec(),
            beta_rss,
            lambda_mac_rss,
            moments,
            rho[..n].to_vec(),
        ));
    }

    /// Push one instance's RSS-shared moments directly when `r_alpha_rss` and `beta_eff_rss` are already shared.
    pub fn push_instance_moments_rss(
        &mut self,
        domain_bits: usize,
        moments: VeriFssMomentsRss,
        beta_eff_rss: RssShare,
        r_alpha_rss: RssExt3Share,
        lambda_mac_rss: [RssShare; 2],
    ) {
        self.max_domain_bits = self.max_domain_bits.max(domain_bits);
        self.instances += 1;
        let b_ext = RssExt3Share::from_base_rss(beta_eff_rss);
        let l0 = RssExt3Share::from_base_rss(lambda_mac_rss[0]);
        let l1 = RssExt3Share::from_base_rss(lambda_mac_rss[1]);

        for &(z, u0, u1) in &[
            (moments.z1, moments.u1_m0, moments.u1_m1),
            (moments.z_rho, moments.u_rho_m0, moments.u_rho_m1),
            (moments.z_rho2, moments.u_rho2_m0, moments.u_rho2_m1),
        ] {
            self.quad_rss.push((l0, z, u0.neg()));
            self.quad_rss.push((l1, z, u1.neg()));
        }
        self.linear_rss.push(moments.z1.sub(b_ext));
        self.quad_rss.push((b_ext, r_alpha_rss, moments.z_rho.neg()));
        self.quad_diff_rss.push((moments.z_rho, moments.z_rho, moments.z1, moments.z_rho2));
    }
}

struct Ext3MpcChan {
    party: usize,
    pair_prev: [u8; 32],
    pair_next: [u8; 32],
    tx_prev: std::sync::mpsc::Sender<Vec<u8>>,
    rx_prev: std::sync::mpsc::Receiver<Vec<u8>>,
    tx_next: std::sync::mpsc::Sender<Vec<u8>>,
    rx_next: std::sync::mpsc::Receiver<Vec<u8>>,
    ctr: u64,
    rounds: usize,
    bytes_sent: usize,
}

impl Ext3MpcChan {
    fn spawn_triple(pair_seeds: [[u8; 32]; 3]) -> [Self; 3] {
        let (tx01, rx01) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx10, rx10) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx12, rx12) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx21, rx21) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx20, rx20) = std::sync::mpsc::channel::<Vec<u8>>();
        let (tx02, rx02) = std::sync::mpsc::channel::<Vec<u8>>();
        [
            Self { party: 0, pair_prev: pair_seeds[2], pair_next: pair_seeds[0], tx_prev: tx02, rx_prev: rx20, tx_next: tx01, rx_next: rx10, ctr: 0, rounds: 0, bytes_sent: 0 },
            Self { party: 1, pair_prev: pair_seeds[0], pair_next: pair_seeds[1], tx_prev: tx10, rx_prev: rx01, tx_next: tx12, rx_next: rx21, ctr: 0, rounds: 0, bytes_sent: 0 },
            Self { party: 2, pair_prev: pair_seeds[1], pair_next: pair_seeds[2], tx_prev: tx21, rx_prev: rx12, tx_next: tx20, rx_next: rx02, ctr: 0, rounds: 0, bytes_sent: 0 },
        ]
    }

    fn edge_ext3_vec(&self, seed: &[u8; 32], tag: &[u8], call: u64, n: usize) -> Vec<Ext3M61> {
        let mut inp = Vec::with_capacity(56 + tag.len());
        inp.extend_from_slice(b"dark-nonlin/verifss-3pc-ext3/v1/");
        inp.extend_from_slice(tag);
        inp.extend_from_slice(seed);
        inp.extend_from_slice(&call.to_le_bytes());
        let mut raw = vec![0u8; n * 48];
        if n > 0 {
            turboshake256(&inp, 0x1F, &mut raw);
        }
        (0..n)
            .map(|i| {
                let b = &raw[48 * i..48 * i + 48];
                Ext3M61([
                    m61_reduce128(u128::from_le_bytes(b[0..16].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[16..32].try_into().unwrap())),
                    m61_reduce128(u128::from_le_bytes(b[32..48].try_into().unwrap())),
                ])
            })
            .collect()
    }

    /// Zero-communication PRSS random `(2, 3)` `RssExt3Share`s unknown to any single party.
    fn prss_ext3_batch(&mut self, tag: &[u8], n: usize) -> Vec<RssExt3Share> {
        let call = self.ctr;
        self.ctr += 1;
        let ep = self.edge_ext3_vec(&self.pair_prev, tag, call, n);
        let en = self.edge_ext3_vec(&self.pair_next, tag, call, n);
        (0..n).map(|i| RssExt3Share { s0: ep[i], s1: en[i] }).collect()
    }

    fn mul_ext3_batch(&mut self, xs: &[RssExt3Share], ys: &[RssExt3Share]) -> Vec<RssExt3Share> {
        assert_eq!(xs.len(), ys.len());
        let n = xs.len();
        if n == 0 {
            return Vec::new();
        }
        let call = self.ctr;
        self.ctr += 1;
        let ep = self.edge_ext3_vec(&self.pair_prev, b"mul", call, n);
        let en = self.edge_ext3_vec(&self.pair_next, b"mul", call, n);
        let mut z_me = Vec::with_capacity(n);
        let mut msg = Vec::with_capacity(n * 24);
        for i in 0..n {
            let t = xs[i].local_mul_additive(ys[i]).add(en[i].sub(ep[i]));
            z_me.push(t);
            for &limb in &t.0 {
                msg.extend_from_slice(&limb.to_le_bytes());
            }
        }
        self.rounds += 1;
        self.bytes_sent += msg.len();
        self.tx_prev.send(msg).unwrap();
        let peer = self.rx_next.recv().unwrap();
        (0..n)
            .map(|i| {
                let b = &peer[24 * i..24 * i + 24];
                let s1 = Ext3M61([
                    u64::from_le_bytes(b[0..8].try_into().unwrap()),
                    u64::from_le_bytes(b[8..16].try_into().unwrap()),
                    u64::from_le_bytes(b[16..24].try_into().unwrap()),
                ]);
                RssExt3Share { s0: z_me[i], s1 }
            })
            .collect()
    }

    fn open_additive_ext3_batch(&mut self, raw_add: &[Ext3M61]) -> Vec<Ext3M61> {
        let n = raw_add.len();
        let call = self.ctr;
        self.ctr += 1;
        let ep = self.edge_ext3_vec(&self.pair_prev, b"open", call, n);
        let en = self.edge_ext3_vec(&self.pair_next, b"open", call, n);
        let mut masked = Vec::with_capacity(n);
        let mut msg = Vec::with_capacity(n * 24);
        for i in 0..n {
            let m = raw_add[i].add(en[i].sub(ep[i]));
            masked.push(m);
            for &limb in &m.0 {
                msg.extend_from_slice(&limb.to_le_bytes());
            }
        }
        self.rounds += 1;
        self.bytes_sent += 2 * msg.len();
        self.tx_prev.send(msg.clone()).unwrap();
        self.tx_next.send(msg).unwrap();
        let fp = self.rx_prev.recv().unwrap();
        let fnx = self.rx_next.recv().unwrap();
        let dec = |buf: &[u8], idx: usize| -> Ext3M61 {
            let b = &buf[24 * idx..24 * idx + 24];
            Ext3M61([
                u64::from_le_bytes(b[0..8].try_into().unwrap()),
                u64::from_le_bytes(b[8..16].try_into().unwrap()),
                u64::from_le_bytes(b[16..24].try_into().unwrap()),
            ])
        };
        (0..n).map(|i| masked[i].add(dec(&fp, i)).add(dec(&fnx, i))).collect()
    }

    /// Evaluate `prod_{i < n} (1 + b_i * (rho[i] - 1))` in `O(log n)` RSS multiplication rounds.
    fn point_weight_from_bits(&mut self, bits_m61: &[RssShare], rho: &[Ext3M61]) -> RssExt3Share {
        assert_eq!(bits_m61.len(), rho.len());
        let one = RssExt3Share::public_const(self.party, Ext3M61::ONE);
        let mut cur: Vec<RssExt3Share> = bits_m61
            .iter()
            .zip(rho)
            .map(|(&b, &ri)| {
                let b_ext = RssExt3Share::from_base_rss(b);
                one.add(b_ext.scale(ri.sub(Ext3M61::ONE)))
            })
            .collect();
        while cur.len() > 1 {
            let pairs = cur.len() / 2;
            let lhs: Vec<RssExt3Share> = (0..pairs).map(|i| cur[2 * i]).collect();
            let rhs: Vec<RssExt3Share> = (0..pairs).map(|i| cur[2 * i + 1]).collect();
            let mut next = self.mul_ext3_batch(&lhs, &rhs);
            if cur.len() % 2 == 1 {
                next.push(*cur.last().unwrap());
            }
            cur = next;
        }
        cur[0]
    }
}

fn run_single_verifss_party(
    mut acc: VeriFssPartyAccumulator,
    mut ch: Ext3MpcChan,
    batch_seed: [u8; 32],
) -> (VeriFssAuditReport, Vec<[Ext3M61; 3]>, Ext3M61, usize, usize) {
    let me = acc.party;
    let one_m61 = match me {
        0 => RssShare { s0: 1, s1: 0 },
        1 => RssShare { s0: 0, s1: 0 },
        2 => RssShare { s0: 0, s1: 1 },
        _ => unreachable!(),
    };
    let one_ext = RssExt3Share::public_const(me, Ext3M61::ONE);

    // 1. Resolve deferred DPF `r_alpha` shares without reconstructing `alpha`.
    let dpfs = std::mem::take(&mut acc.pending_dpfs);
    for (n, alpha_bits, beta_rss, lambda_rss, moments, rho_n) in dpfs {
        let r_alpha_rss = ch.point_weight_from_bits(&alpha_bits, &rho_n);
        acc.push_instance_moments_rss(n, moments, beta_rss, r_alpha_rss, lambda_rss);
    }

    // 2. Resolve deferred DCF `(alpha_eff, beta_eff)` obliviously via borrow chain `borrow_i = prod_{j < i} (1 - b_j)`:
    //    - `diff_bit_i = b_i - borrow_i + 2 * borrow_{i+1}` (exact bits of `(alpha - 1) mod 2^n`!),
    //    - `beta_eff = beta * (1 - borrow_n)` (`0` when `alpha == 0`, `beta` when `alpha > 0`, 0 leakage!).
    let dcfs = std::mem::take(&mut acc.pending_dcfs);
    for (n, alpha_bits, beta_rss, lambda_rss, moments, rho_n) in dcfs {
        let mut borrows = Vec::with_capacity(n + 1);
        borrows.push(one_ext);
        for i in 0..n {
            let not_bi = RssExt3Share::from_base_rss(one_m61.sub(alpha_bits[i], FssRing::M61));
            let next_b = ch.mul_ext3_batch(&[borrows[i]], &[not_bi])[0];
            borrows.push(next_b);
        }
        let mut factors = Vec::with_capacity(n);
        for i in 0..n {
            let bi = RssExt3Share::from_base_rss(alpha_bits[i]);
            let diff_i = bi.sub(borrows[i]).add(borrows[i + 1].scale_base(2));
            factors.push(one_ext.add(diff_i.scale(rho_n[i].sub(Ext3M61::ONE))));
        }
        while factors.len() > 1 {
            let pairs = factors.len() / 2;
            let lhs: Vec<RssExt3Share> = (0..pairs).map(|i| factors[2 * i]).collect();
            let rhs: Vec<RssExt3Share> = (0..pairs).map(|i| factors[2 * i + 1]).collect();
            let mut next = ch.mul_ext3_batch(&lhs, &rhs);
            if factors.len() % 2 == 1 {
                next.push(*factors.last().unwrap());
            }
            factors = next;
        }
        let r_alpha_eff = factors[0];
        let beta_ext = RssExt3Share::from_base_rss(beta_rss);
        let non_zero = one_ext.sub(borrows[n]);
        let beta_eff_ext = ch.mul_ext3_batch(&[beta_ext], &[non_zero])[0];
        let beta_eff_base = RssShare { s0: beta_eff_ext.s0.0[0], s1: beta_eff_ext.s1.0[0] };
        acc.push_instance_moments_rss(n, moments, beta_eff_base, r_alpha_eff, lambda_rss);
    }

    // 3. Build RSS-shared multilinear tables `(U_rss, V_rss)` with `(-C_target_rss, 1)` appended at the end
    //    so the initial honest sumcheck target is strictly `0` (even `C_target` is never opened!).
    let m_q = acc.quad_rss.len();
    let m_d = acc.quad_diff_rss.len();
    let k_lin = acc.linear_rss.len();
    let total_terms = m_q + 2 * m_d + 1;
    let num_vars = VeriFssFliopBatch::num_sumcheck_vars(total_terms);
    let padded = 1usize << num_vars;

    let mut sponge = VeriFssTranscript::new(
        &batch_seed,
        acc.max_domain_bits,
        acc.instances,
        m_q + 2 * m_d,
        k_lin,
        num_vars,
    );
    let gammas = sponge.squeeze_ext3_vec(b"gamma-3pc", m_q + m_d + k_lin);

    let mut u_rss = Vec::with_capacity(padded);
    let mut v_rss = Vec::with_capacity(padded);
    let mut neg_c_target = RssExt3Share::default();

    for (j, &(u, v, lin)) in acc.quad_rss.iter().enumerate() {
        let g = gammas[j];
        u_rss.push(u.scale(g));
        v_rss.push(v);
        neg_c_target = neg_c_target.add(lin.scale(g));
    }
    for (j, &(u1, v1, u2, v2)) in acc.quad_diff_rss.iter().enumerate() {
        let g = gammas[m_q + j];
        u_rss.push(u1.scale(g));
        v_rss.push(v1);
        u_rss.push(u2.scale(Ext3M61::ZERO.sub(g)));
        v_rss.push(v2);
    }
    for (k, &lz) in acc.linear_rss.iter().enumerate() {
        let g = gammas[m_q + m_d + k];
        neg_c_target = neg_c_target.add(lz.scale(g));
    }
    // Append `(neg_c_target, 1)` so `sum_i U[i] * V[i] == sum gamma_j (u_j v_j + lin_j) + sum gamma_k lz_k == 0`.
    u_rss.push(neg_c_target);
    v_rss.push(one_ext);
    u_rss.resize(padded, RssExt3Share::default());
    v_rss.resize(padded, RssExt3Share::default());

    // Pre-sample all `num_vars` zero-sum degree-2 blinding polynomials `b_r(X)` from pairwise PRSS (0 comm!).
    let alphas_rss = ch.prss_ext3_batch(b"blind-alpha", num_vars);
    let betas_rss = ch.prss_ext3_batch(b"blind-beta", num_vars);

    let mut cur_claim = Ext3M61::ZERO;
    let mut carry_rss = RssExt3Share::default();
    let mut round_evals = Vec::with_capacity(num_vars);
    let mut first_bad: Option<Ext3M61> = None;

    for r in 0..num_vars {
        let half = u_rss.len() / 2;
        let (mut h0_add, mut h1_add, mut h2_add) = (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO);
        for i in 0..half {
            let u0 = u_rss[i];
            let u1 = u_rss[half + i];
            let v0 = v_rss[i];
            let v1 = v_rss[half + i];
            let u2 = u1.add(u1).sub(u0);
            let v2 = v1.add(v1).sub(v0);
            h0_add = h0_add.add(u0.local_mul_additive(v0));
            h1_add = h1_add.add(u1.local_mul_additive(v1));
            h2_add = h2_add.add(u2.local_mul_additive(v2));
        }

        let b_rss = verifss_blinding_rss_evals_012(alphas_rss[r], betas_rss[r]);
        let half_carry_rss = carry_rss.scale_base(INV2_M61);
        // Add `.s0` of `half_carry_rss + b_rss` (recall `sum_{p=0}^2 share_p.s0 == reconstructed_value`!).
        let open_in = [
            h0_add.add(half_carry_rss.s0).add(b_rss[0].s0),
            h1_add.add(half_carry_rss.s0).add(b_rss[1].s0),
            h2_add.add(half_carry_rss.s0).add(b_rss[2].s0),
        ];
        let opened = ch.open_additive_ext3_batch(&open_in);
        let h_tilde = [opened[0], opened[1], opened[2]];
        round_evals.push(h_tilde);

        let sum01 = h_tilde[0].add(h_tilde[1]);
        if sum01 != cur_claim && first_bad.is_none() {
            first_bad = Some(sum01.sub(cur_claim));
        }

        // Absorb `(r, \tilde{h}_r(0), \tilde{h}_r(1), \tilde{h}_r(2))` BEFORE squeezing `tau_r`!
        sponge.absorb_round(r, &h_tilde);
        let tau_r = sponge.squeeze_ext3(b"tau-3pc");
        cur_claim = eval_deg2_on_012(&h_tilde, tau_r);

        let mut next_u = Vec::with_capacity(half);
        let mut next_v = Vec::with_capacity(half);
        for i in 0..half {
            next_u.push(u_rss[i].add(u_rss[half + i].sub(u_rss[i]).scale(tau_r)));
            next_v.push(v_rss[i].add(v_rss[half + i].sub(v_rss[i]).scale(tau_r)));
        }
        u_rss = next_u;
        v_rss = next_v;
        carry_rss = half_carry_rss.add(verifss_blinding_rss_at(alphas_rss[r], betas_rss[r], tau_r));
    }

    // Final leaf check: 1 RSS multiplication + 1 masked opening of `W_final = U(tau)*V(tau) + carry_d - cur_claim`.
    let prod_rss = ch.mul_ext3_batch(&[u_rss[0]], &[v_rss[0]])[0];
    let claim_pub = RssExt3Share::public_const(me, cur_claim);
    let w_final_rss = prod_rss.add(carry_rss).sub(claim_pub);
    let w_final = ch.open_additive_ext3_batch(&[w_final_rss.s0])[0];

    let folded_residual = if let Some(bad) = first_bad {
        if bad == Ext3M61::ZERO { Ext3M61::ONE } else { bad }
    } else {
        w_final
    };
    let e3 = (M61 as f64).powi(3);
    let e2 = (M61 as f64).powi(2);
    let soundness_error_log2 = (((2 * acc.max_domain_bits + 1 + 2 * num_vars) as f64) / e3 + 2.0 / e2).log2();

    let rep = VeriFssAuditReport {
        accepted: first_bad.is_none() && w_final == Ext3M61::ZERO,
        instances_checked: acc.instances,
        quad_constraints: m_q + 2 * m_d,
        linear_constraints: k_lin,
        fliop_folding_rounds: num_vars,
        soundness_error_log2,
        cert_bytes_per_party: ch.bytes_sent,
        folded_residual,
    };
    (rep, round_evals, folded_residual, ch.rounds, ch.bytes_sent)
}

/// Execute 3 isolated `VeriFssPartyAccumulator` state machines concurrently across real message-passing
/// channels, returning each party's `VeriFssAuditReport` and the wire transcript.
pub fn run_distributed_verifss_audit(
    parties: [VeriFssPartyAccumulator; 3],
    batch_seed: &[u8; 32],
) -> ([VeriFssAuditReport; 3], VeriFssDistributedTranscript) {
    let pair_seeds = [parties[0].pair_next, parties[1].pair_next, parties[2].pair_next];
    let [c0, c1, c2] = Ext3MpcChan::spawn_triple(pair_seeds);
    let [p0, p1, p2] = parties;
    let seed = *batch_seed;
    let (r0, r1, r2) = std::thread::scope(|s| {
        let h0 = s.spawn(move || run_single_verifss_party(p0, c0, seed));
        let h1 = s.spawn(move || run_single_verifss_party(p1, c1, seed));
        let h2 = s.spawn(move || run_single_verifss_party(p2, c2, seed));
        (h0.join().unwrap(), h1.join().unwrap(), h2.join().unwrap())
    });
    assert_eq!(r0.1, r1.1);
    assert_eq!(r1.1, r2.1);
    assert_eq!(r0.2, r1.2);
    assert_eq!(r1.2, r2.2);
    let transcript = VeriFssDistributedTranscript {
        round_evals: r0.1,
        final_residual: r0.2,
        rounds_per_party: [r0.3, r1.3, r2.3],
        bytes_sent_per_party: [r0.4, r1.4, r2.4],
    };
    ([r0.0, r1.0, r2.0], transcript)
}

// =================================================================================================
// Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rss_direct_dpf_reconstructs_and_is_consistent_both_rings() {
        let bundle = PairwiseSeedBundle { pair_seeds: [[0x11; 32], [0x22; 32], [0x33; 32]] };
        for ring in [FssRing::M61, FssRing::Z2_64] {
            for &(bits, early) in &[(3usize, true), (6, true), (8, true), (5, false)] {
                let dom = 1u64 << bits;
                for &alpha in &[0u64, 1, dom - 1, (dom / 3) ^ 1] {
                    let beta = [ring.reduce(0x1234_5678_9abc_def1), ring.reduce(0xfedc_ba98_7654_3210)];
                    let roots: [[u8; 16]; 3] = std::array::from_fn(|p| {
                        bundle.derive_party_root(p, &[(p as u8 + 1) * 17; 16], alpha)
                    });
                    let keys = rss_direct_dpf_gen(bits, alpha, &beta, ring, roots, [0x42 ^ bits as u8; 32], early);

                    // Full-domain eval matches point eval and reconstructs exact RSS shares everywhere!
                    let fulls: [Vec<RssShare>; 3] = std::array::from_fn(|p| rss_direct_dpf_eval_full(&keys[p]));
                    for x in 0..dom {
                        let pts: [Vec<RssShare>; 3] = std::array::from_fn(|p| rss_direct_dpf_eval_point(&keys[p], x));
                        for m in 0..beta.len() {
                            for p in 0..3 {
                                assert_eq!(pts[p][m], fulls[p][m * (dom as usize) + (x as usize)]);
                            }
                            let rec = RssShare::reconstruct(&[pts[0][m], pts[1][m], pts[2][m]], ring)
                                .expect("RSS shares must agree on every overlapping edge");
                            let want = if x == alpha { beta[m] } else { 0 };
                            assert_eq!(rec, want, "ring {ring:?} bits {bits} alpha {alpha} x {x} m {m}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn rss_direct_dpf_64bit_point_lookup_zero_reshare() {
        let alpha = 0xDEAD_BEEF_CAFE_BABEu64;
        let beta = [0x0123_4567_89AB_CDEFu64 & M61];
        let roots = [[1u8; 16], [2u8; 16], [3u8; 16]];
        let keys = rss_direct_dpf_gen(64, alpha, &beta, FssRing::M61, roots, [0x99; 32], false);
        for &x in &[0u64, 1, alpha - 1, alpha, alpha + 1, u64::MAX, alpha ^ (1u64 << 63)] {
            let sh: [RssShare; 3] = std::array::from_fn(|p| rss_direct_dpf_eval_point(&keys[p], x)[0]);
            let rec = RssShare::reconstruct(&sh, FssRing::M61).unwrap();
            assert_eq!(rec, if x == alpha { beta[0] } else { 0 });
        }
    }

    #[test]
    fn rss_direct_dcf_and_step_spline_both_rings() {
        for ring in [FssRing::M61, FssRing::Z2_64] {
            for inclusive in [false, true] {
                let bits = 7usize;
                let dom = 1u64 << bits;
                for &alpha in &[0u64, 1, 17, 64, 127] {
                    let beta = ring.reduce(0x0012_3456_789a_bcde);
                    let roots = [[0xA0; 16], [0xB1; 16], [0xC2; 16]];
                    let keys = rss_direct_dcf_gen(bits, alpha, beta, inclusive, ring, roots, [alpha as u8; 32]);
                    for x in 0..dom {
                        let sh: [RssShare; 3] = std::array::from_fn(|p| rss_direct_dcf_eval(&keys[p], x));
                        let rec = RssShare::reconstruct(&sh, ring).unwrap();
                        let cond = if inclusive { x <= alpha } else { x < alpha };
                        assert_eq!(rec, if cond { beta } else { 0 }, "ring {ring:?} inc {inclusive} alpha {alpha} x {x}");
                    }
                }
            }
        }
        // Step-spline batch combine with 0 post-eval reshare communication!
        let knots = [16u64, 48, 96, 120];
        let deltas = [10u64, 25, 40, 5];
        let base = 7u64;
        let spline = RssDirectStepSpline::generate(7, base, &knots, &deltas, FssRing::M61, [0x77; 32]);
        for x in 0..128u64 {
            let sh: [RssShare; 3] = std::array::from_fn(|p| spline.eval_party(p, x));
            let rec = RssShare::reconstruct(&sh, FssRing::M61).unwrap();
            let mut want = base;
            for (&k, &d) in knots.iter().zip(&deltas) {
                if x < k {
                    want = m61_add(want, d);
                }
            }
            assert_eq!(rec, want, "step spline x={x}");
        }
    }

    #[test]
    fn stitched_6round_dealerfree_dpf_exact_rounds_and_reconstruction() {
        let prg = DinurLpnPrg::standard();
        for &(bits, alpha) in &[(4usize, 11u64), (8, 173), (16, 41_987), (32, 0xCAFE_1234)] {
            let alpha_s0 = 0x5A5A_1234_5678_9ABCu64 & ((1u64 << bits) - 1);
            let alpha_s1 = alpha ^ alpha_s0;
            let beta = 0x00AB_CDEF_1234_5678u64 % M61;
            let beta_s0 = 0x0011_2233_4455_6677u64 % M61;
            let beta_s1 = m61_sub(beta, beta_s0);

            let (keys, pp, stats) = run_stitched_6round_dpf_keygen(
                &prg,
                bits,
                2,
                [alpha_s0, alpha_s1],
                [beta_s0, beta_s1],
                FssRing::M61,
                [[0x10; 32], [0x20; 32]],
                [0x30; 32],
            );
            assert_eq!(stats.prep_rounds, 2);
            assert_eq!(stats.online_rounds, 5, "online rounds must be 5 regardless of n={bits}");
            assert_eq!(stats.total_rounds, 7, "total stitched DPF keygen rounds must be 7 for n={bits}");
            let cost = crate::dpf_dkg3::stitched_6round_cost(bits, 1);
            assert_eq!(cost.rounds, 7);
            assert_eq!(cost.rounds, stats.total_rounds);
            assert_eq!(cost.a_to_b, stats.evaluator_bytes_each);
            assert_eq!(cost.b_to_a, stats.evaluator_bytes_each);
            assert_eq!(cost.helper_to_a + cost.helper_to_b, stats.helper_bytes_total);

            // Check reconstruction at target, neighbors, and random points (full domain for small n).
            let probes: Vec<u64> = if bits <= 8 {
                (0..(1u64 << bits)).collect()
            } else {
                vec![0, 1, alpha.saturating_sub(1), alpha, (alpha + 1) & ((1u64 << bits) - 1), (1u64 << bits) - 1, alpha ^ 1, alpha ^ (1u64 << (bits - 1))]
            };
            for x in probes {
                let y0 = stitched_dpf_eval(&prg, &keys[0], &pp, x);
                let y1 = stitched_dpf_eval(&prg, &keys[1], &pp, x);
                let rec = m61_add(y0, y1);
                assert_eq!(rec, if x == alpha { beta } else { 0 }, "bits {bits} alpha {alpha} x {x}");
            }
        }
    }

    #[test]
    fn verifss_fliop_batch_accepts_honest_and_rejects_every_malicious_corruption() {
        let lambda = Ext2M61([0x0123_4567_89ab_cdef % M61, 0x0fed_cba9_8765_4321 % M61]);
        let rho = VeriFssFliopBatch::derive_rho(&[0xAA; 32], &[0xBB; 32], 8);

        // 1. Honest heterogeneous batch: 4 DPFs + 2 DCFs (including boundary alpha = 0).
        let mut batch = VeriFssFliopBatch::new();
        for g in 0..4u64 {
            let alpha = (g * 53 + 7) & 255;
            let beta = (g + 1) * 1234567;
            let keys = verifss_rss_dpf_gen(8, alpha, beta, lambda, [[g as u8 + 1; 16], [g as u8 + 2; 16], [g as u8 + 3; 16]], [g as u8 + 9; 32]);
            batch.push_rss_dpf(&keys, alpha, beta, lambda, &rho).unwrap();
        }
        for &(alpha, beta, tag) in &[(0u64, 999u64, 1u8), (137, 777_888, 2)] {
            let dcf = VeriFssDcfBundle::generate(8, alpha, beta, lambda, [tag; 32]);
            batch.push_rss_dcf(&dcf, alpha, beta, lambda, &rho).unwrap();
        }
        let rep = batch.verify_fliop(&[0xCC; 32]);
        assert!(rep.accepted, "honest batch must pass VeriFSS FLIOP");
        assert!(rep.soundness_error_log2 < -120.0, "soundness error log2 = {}", rep.soundness_error_log2);
        assert_eq!(rep.fliop_folding_rounds, 6);
        let proof = batch.prove_fliop(&[0xCC; 32], &[0x44; 32]);
        let decoded = VeriFssFliopProof::from_bytes(&proof.to_bytes()).expect("canonical proof roundtrip");
        assert_eq!(proof, decoded);
        assert!(batch.verify_fliop_proof(&[0xCC; 32], &decoded).accepted);

        // 2. Malicious blended-support corruption (`(1 + delta) e_alpha - delta e_{alpha'}` preserving total mass = 1 AND RSS consistency!).
        let alpha = 42u64;
        let beta = 1u64;
        let mut bad_keys = verifss_rss_dpf_gen(6, alpha, beta, lambda, [[1; 16], [2; 16], [3; 16]], [4; 32]);
        // Find each party's terminal control ID at `alpha` so we inject a consistent RSS shift on `y_0`.
        let leaf_id = |k: &RssDirectDpfKey| -> usize {
            let mut s = k.root_seed;
            let mut id = k.party;
            for lvl in 0..k.levels.len() {
                let bit = ((alpha >> (k.domain_bits - 1 - lvl)) & 1) == 1;
                (s, id) = rss_tree_step_eval(id, bit, prg_rss_tree_children(&s, DOM_RSS_DPF_NODE), &k.levels[lvl]);
            }
            id as usize
        };
        let c0 = leaf_id(&bad_keys[0]);
        let c2 = leaf_id(&bad_keys[2]);
        let delta = 777u64;
        let s0 = (alpha as usize) & 7;
        let s1 = (s0 + 1) & 7;
        let shift_y0 = |keys: &mut [RssDirectDpfKey; 3], slot: usize, comp: usize, d: u64| {
            let idx = slot * 3 + comp;
            for k in keys.iter_mut() {
                // `c0`: P0 reads [0] and [1], so shifting [0] += d leaves [1] intact and moves y_0 by +d.
                k.leaf_cw[c0][idx][0] = m61_add(k.leaf_cw[c0][idx][0], d);
                // `c2`: P2 reads [2] and [0]; shifting [0] += d and [1] -= d keeps [2] = -([0]+[1]) invariant!
                k.leaf_cw[c2][idx][0] = m61_add(k.leaf_cw[c2][idx][0], d);
                k.leaf_cw[c2][idx][1] = m61_sub(k.leaf_cw[c2][idx][1], d);
            }
        };
        let dm0 = m61_mul(lambda.0[0], delta);
        let dm1 = m61_mul(lambda.0[1], delta);
        shift_y0(&mut bad_keys, s0, 0, delta);
        shift_y0(&mut bad_keys, s1, 0, m61_neg(delta));
        shift_y0(&mut bad_keys, s0, 1, dm0);
        shift_y0(&mut bad_keys, s1, 1, m61_neg(dm0));
        shift_y0(&mut bad_keys, s0, 2, dm1);
        shift_y0(&mut bad_keys, s1, 2, m61_neg(dm1));
        // Confirm the mutated key really has total mass 1 and non-unit support!
        let f0 = rss_direct_dpf_eval_full(&bad_keys[0]);
        let f1 = rss_direct_dpf_eval_full(&bad_keys[1]);
        let f2 = rss_direct_dpf_eval_full(&bad_keys[2]);
        let g_vec: Vec<u64> = (0..64)
            .map(|x| RssShare::reconstruct(&[f0[x], f1[x], f2[x]], FssRing::M61).unwrap())
            .collect();
        assert_eq!(g_vec.iter().fold(0u64, |a, &b| m61_add(a, b)), 1, "blended key keeps unit sum");
        assert_eq!(g_vec[alpha as usize], m61_add(1, delta));
        let mut bad_batch = VeriFssFliopBatch::new();
        bad_batch.push_rss_dpf(&bad_keys, alpha, beta, lambda, &rho).unwrap();
        let bad_rep = bad_batch.verify_fliop(&[0xDD; 32]);
        assert!(!bad_rep.accepted, "blended-support key must be rejected by VeriFSS FLIOP!");

        // 3. Malicious shifted position (`alpha' != alpha`, valid unit vector & valid MAC).
        let shifted = verifss_rss_dpf_gen(6, alpha ^ 1, beta, lambda, [[1; 16], [2; 16], [3; 16]], [5; 32]);
        let mut shifted_batch = VeriFssFliopBatch::new();
        shifted_batch.push_rss_dpf(&shifted, alpha, beta, lambda, &rho).unwrap();
        assert!(!shifted_batch.verify_fliop(&[0xEE; 32]).accepted, "shifted alpha must be rejected by R^pos!");

        // 4. Malicious MAC forgery (`tag != Lambda * val` with consistent RSS shift on MAC plane 0 only).
        let mut mac_bad = verifss_rss_dpf_gen(6, alpha, beta, lambda, [[1; 16], [2; 16], [3; 16]], [6; 32]);
        let mc0 = leaf_id(&mac_bad[0]);
        let mc2 = leaf_id(&mac_bad[2]);
        for k in mac_bad.iter_mut() {
            k.leaf_cw[mc0][s0 * 3 + 1][0] = m61_add(k.leaf_cw[mc0][s0 * 3 + 1][0], 1);
            k.leaf_cw[mc2][s0 * 3 + 1][0] = m61_add(k.leaf_cw[mc2][s0 * 3 + 1][0], 1);
            k.leaf_cw[mc2][s0 * 3 + 1][1] = m61_sub(k.leaf_cw[mc2][s0 * 3 + 1][1], 1);
        }
        let mut mac_batch = VeriFssFliopBatch::new();
        mac_batch.push_rss_dpf(&mac_bad, alpha, beta, lambda, &rho).unwrap();
        assert!(!mac_batch.verify_fliop(&[0xFF; 32]).accepted, "corrupted tag plane must be rejected by R^fid!");
    }

    #[test]
    fn benchmark_rss_direct_dpf_dcf_stitched_and_verifss() {
        use std::time::Instant;
        // 1. Direct-to-RSS DPF (`n = 8`, 256-bucket spline LUT, degree-2 payload len = 3).
        let keys_dpf = rss_direct_dpf_gen(8, 173, &[1, 1234, 5678], FssRing::M61, [[1; 16], [2; 16], [3; 16]], [9; 32], true);
        let t0 = Instant::now();
        let mut sink = 0u64;
        for _ in 0..256 {
            let full = rss_direct_dpf_eval_full(&keys_dpf[0]);
            sink ^= full[173].s0;
        }
        let dpf_full_us = t0.elapsed().as_secs_f64() * 1e6 / 256.0;

        // 2. Direct-to-RSS DPF point lookup (`n = 16`, single traversal, 0 reshare bytes).
        let keys_pt = rss_direct_dpf_gen(16, 42_001, &[999], FssRing::M61, [[4; 16], [5; 16], [6; 16]], [10; 32], false);
        let t1 = Instant::now();
        for i in 0..2048u64 {
            sink ^= rss_direct_dpf_eval_point(&keys_pt[0], i)[0].s0;
        }
        let dpf_pt16_us = t1.elapsed().as_secs_f64() * 1e6 / 2048.0;

        // 3. Direct-to-RSS DCF comparison (`n = 16`, single traversal, 0 reshare bytes).
        let keys_dcf = rss_direct_dcf_gen(16, 30_000, 1, false, FssRing::M61, [[7; 16], [8; 16], [9; 16]], [11; 32]);
        let t2 = Instant::now();
        for i in 0..2048u64 {
            sink ^= rss_direct_dcf_eval(&keys_dcf[0], i).s0;
        }
        let dcf_pt16_us = t2.elapsed().as_secs_f64() * 1e6 / 2048.0;

        // 4. Stitched 6-round dealer-free DPF (`n = 16, nu = 2`).
        let prg = DinurLpnPrg::standard();
        let t3 = Instant::now();
        let (sk, spp, st_stats) = run_stitched_6round_dpf_keygen(
            &prg, 16, 2, [0x1234, 0x1234 ^ 7777], [100, m61_sub(1, 100)], FssRing::M61, [[0xA; 32], [0xB; 32]], [0xC; 32],
        );
        let stitched_gen_ms = t3.elapsed().as_secs_f64() * 1e3;
        let t4 = Instant::now();
        for i in 0..256u64 {
            sink ^= stitched_dpf_eval(&prg, &sk[0], &spp, i);
        }
        let stitched_eval_us = t4.elapsed().as_secs_f64() * 1e6 / 256.0;

        // 5. VeriFSS FLIOP batch (`16` 8-bit authenticated direct-to-RSS DPFs).
        let lambda = Ext2M61([12345, 67890]);
        let rho = VeriFssFliopBatch::derive_rho(&[0x11; 32], &[0x22; 32], 8);
        let mut vb = VeriFssFliopBatch::new();
        for g in 0..16u64 {
            let ks = verifss_rss_dpf_gen(8, (g * 17) & 255, g + 1, lambda, [[g as u8; 16], [g as u8 + 1; 16], [g as u8 + 2; 16]], [g as u8 + 3; 32]);
            vb.push_rss_dpf(&ks, (g * 17) & 255, g + 1, lambda, &rho).unwrap();
        }
        let t5 = Instant::now();
        let vrep = vb.verify_fliop(&[0x33; 32]);
        let verifss_verify_us = t5.elapsed().as_secs_f64() * 1e6;
        assert!(vrep.accepted);
        assert!(vrep.soundness_error_log2 < -120.0);

        println!(
            "RSS_FSS_BENCH: dpf_n8_l3_key_B={} dpf_n8_l3_full_us={:.2} dpf_n16_pt_key_B={} dpf_n16_pt_us={:.2} dcf_n16_key_B={} dcf_n16_pt_us={:.2} stitched_n16_rounds={} stitched_n16_eval_B={} stitched_n16_gen_ms={:.2} stitched_n16_eval_us={:.2} verifss_16inst_verify_us={:.2} verifss_cert_B={} verifss_fold_rounds={} verifss_log2_eps={:.2} sink={}",
            keys_dpf[0].wire_bytes(), dpf_full_us,
            keys_pt[0].wire_bytes(), dpf_pt16_us,
            keys_dcf[0].wire_bytes(), dcf_pt16_us,
            st_stats.total_rounds, st_stats.evaluator_bytes_each, stitched_gen_ms, stitched_eval_us,
            verifss_verify_us, vrep.cert_bytes_per_party, vrep.fliop_folding_rounds, vrep.soundness_error_log2, sink
        );
    }

    #[test]
    fn dinur_lpn_prg_uses_full_128bit_seed_lsb_and_stitched_both_rings() {
        let prg = DinurLpnPrg::standard();
        // Flipping bit 0 (the former tag bit) MUST change the PRG output (`0` bit-clearing!).
        for s in [
            0xA5A5_5A5A_F0F0_0F0F_3333_CCCC_5555_AAAAu128,
            0x1234_5678_9abc_def0_fedc_ba98_7654_3210u128,
            u128::MAX - 1,
        ] {
            assert_ne!(prg.eval(s), prg.eval(s ^ 1), "LSB of 128-bit seed must not be cleared");
        }
        // Test stitched 7-round DPF over `Z_{2^64}` (`Mod2Pow64`) including full 64-bit domain point lookup!
        let alpha64 = 0xFEDC_BA98_7654_3211u64;
        let a0 = 0x1357_9BDF_2468_ACE0u64;
        let beta64 = 0xCAFE_BABE_DEAD_BEEFu64;
        let b0 = 0x0102_0304_0506_0708u64;
        let (keys, pp, stats) = run_stitched_6round_dpf_keygen(
            &prg,
            64,
            2,
            [a0, alpha64 ^ a0],
            [b0, beta64.wrapping_sub(b0)],
            FssRing::Mod2Pow64,
            [[0x51; 32], [0x52; 32]],
            [0x53; 32],
        );
        assert_eq!(stats.total_rounds, 7);
        for &x in &[0u64, alpha64.wrapping_sub(1), alpha64, alpha64.wrapping_add(1), u64::MAX] {
            let y = stitched_dpf_eval(&prg, &keys[0], &pp, x)
                .wrapping_add(stitched_dpf_eval(&prg, &keys[1], &pp, x));
            assert_eq!(y, if x == alpha64 { beta64 } else { 0 });
        }
    }

    #[test]
    fn verifss_fliop_rejects_tattler2_round0_h2_fiat_shamir_forgery() {
        let lambda = Ext2M61([0x1122_3344_5566_7788 % M61, 0x7766_5544_3322_1100 % M61]);
        let rho = VeriFssFliopBatch::derive_rho(&[0x21; 32], &[0x22; 32], 6);

        // Corrupted key (`alpha' != alpha`, so `total != C_target`).
        let bad_keys = verifss_rss_dpf_gen(6, 19, 1, lambda, [[1; 16], [2; 16], [3; 16]], [7; 32]);
        let mut bad_batch = VeriFssFliopBatch::new();
        bad_batch.push_rss_dpf(&bad_keys, 18, 1, lambda, &rho).unwrap();

        let batch_seed = [0x88; 32];
        let blind_seed = [0x99; 32];
        let mut forged = bad_batch.prove_fliop(&batch_seed, &blind_seed);
        assert!(!bad_batch.verify_fliop_proof(&batch_seed, &forged).accepted);

        // Execute the exact TATTLER2 F1.4b round-0 forgery attempt:
        // 1) Set `h_0(0) = fake`, `h_0(1) = C_target - fake` so `h_0(0) + h_0(1) == C_target` passes round 0.
        // 2) Try to solve for `h_0(2)` using a pre-predicted `tau_0` (as if `tau_0` did not absorb `h_0(2)`).
        let m = bad_batch.quad_constraints.len();
        let k_lin = bad_batch.linear_zeros.len();
        let num_vars = VeriFssFliopBatch::num_sumcheck_vars(m);
        let mut probe_sponge = VeriFssTranscript::new(
            &batch_seed,
            bad_batch.max_domain_bits,
            bad_batch.instances,
            m,
            k_lin,
            num_vars,
        );
        let blind_bytes = VeriFssFliopProof::encode_blinding_shares(&forged.blinding_rss_shares);
        probe_sponge.absorb_bytes(b"precommit-blinding-rss", &blind_bytes);
        let gammas = probe_sponge.squeeze_ext3_vec(b"gamma", m + k_lin);
        let (u_vec, v_vec, c_target) = bad_batch.build_padded_uv_and_target(&gammas, num_vars);

        let fake_h0 = Ext3M61([123_456, 789_012, 345_678]);
        let fake_h1 = c_target.sub(fake_h0);
        assert_eq!(fake_h0.add(fake_h1), c_target);

        // Attacker predicts `tau_0` using a placeholder `h_0(2) = 0` (or pre-round-0 state) and solves
        // `L_0(tau_0)*fake_h0 + L_1(tau_0)*fake_h1 + L_2(tau_0)*forged_h2 == true_folded_claim(tau_0)`.
        let mut guess_sponge = probe_sponge.clone();
        guess_sponge.absorb_round(0, &[fake_h0, fake_h1, Ext3M61::ZERO]);
        let predicted_tau0 = guess_sponge.squeeze_ext3(b"tau");

        let half = u_vec.len() / 2;
        let mut true_folded_prod = Ext3M61::ZERO;
        for i in 0..half {
            let fu = u_vec[i].add(predicted_tau0.mul(u_vec[half + i].sub(u_vec[i])));
            let fv = v_vec[i].add(predicted_tau0.mul(v_vec[half + i].sub(v_vec[i])));
            true_folded_prod = true_folded_prod.add(fu.mul(fv));
        }
        let a0 = RssExt3Share::reconstruct(&forged.blinding_rss_shares[0].0).unwrap();
        let b0 = RssExt3Share::reconstruct(&forged.blinding_rss_shares[0].1).unwrap();
        let desired_claim = true_folded_prod.add(verifss_blinding_at(a0, b0, predicted_tau0));

        let one = Ext3M61::ONE;
        let two = Ext3M61::from_base(2);
        let l0 = predicted_tau0.sub(one).mul(predicted_tau0.sub(two)).scale_base(INV2_M61);
        let l1 = predicted_tau0.mul(two.sub(predicted_tau0));
        let l2 = predicted_tau0.mul(predicted_tau0.sub(one)).scale_base(INV2_M61);
        let forged_h2 = desired_claim
            .sub(fake_h0.mul(l0))
            .sub(fake_h1.mul(l1))
            .mul(l2.inv().expect("L_2(predicted_tau0) != 0"));
        assert_eq!(
            eval_deg2_on_012(&[fake_h0, fake_h1, forged_h2], predicted_tau0),
            desired_claim,
            "confirm attack equation holds at pre-predicted tau_0"
        );

        forged.initial_claim = c_target;
        forged.round_evals[0] = [fake_h0, fake_h1, forged_h2];

        // Even if the attacker honestly completes all subsequent rounds 1..num_vars using the REAL `tau_0`
        // squeezed AFTER `forged_h2`, verification MUST deterministically reject!
        let mut atk_sponge = probe_sponge;
        atk_sponge.absorb_round(0, &forged.round_evals[0]);
        let real_tau0 = atk_sponge.squeeze_ext3(b"tau");
        assert_ne!(real_tau0, predicted_tau0, "absorbing h_0(2) must change tau_0");

        let mut cur_u: Vec<Ext3M61> = (0..half)
            .map(|i| u_vec[i].add(real_tau0.mul(u_vec[half + i].sub(u_vec[i]))))
            .collect();
        let mut cur_v: Vec<Ext3M61> = (0..half)
            .map(|i| v_vec[i].add(real_tau0.mul(v_vec[half + i].sub(v_vec[i]))))
            .collect();
        let mut carry = verifss_blinding_at(a0, b0, real_tau0);
        for r in 1..num_vars {
            let hlf = cur_u.len() / 2;
            let (mut r0, mut r1, mut r2) = (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO);
            for i in 0..hlf {
                let (u0, u1) = (cur_u[i], cur_u[hlf + i]);
                let (v0, v1) = (cur_v[i], cur_v[hlf + i]);
                r0 = r0.add(u0.mul(v0));
                r1 = r1.add(u1.mul(v1));
                r2 = r2.add(u1.add(u1).sub(u0).mul(v1.add(v1).sub(v0)));
            }
            let ar = RssExt3Share::reconstruct(&forged.blinding_rss_shares[r].0).unwrap();
            let br = RssExt3Share::reconstruct(&forged.blinding_rss_shares[r].1).unwrap();
            let bev = verifss_blinding_evals_012(ar, br);
            let hc = carry.scale_base(INV2_M61);
            let hr = [r0.add(hc).add(bev[0]), r1.add(hc).add(bev[1]), r2.add(hc).add(bev[2])];
            forged.round_evals[r] = hr;
            atk_sponge.absorb_round(r, &hr);
            let tr = atk_sponge.squeeze_ext3(b"tau");
            cur_u = (0..hlf).map(|i| cur_u[i].add(tr.mul(cur_u[hlf + i].sub(cur_u[i])))).collect();
            cur_v = (0..hlf).map(|i| cur_v[i].add(tr.mul(cur_v[hlf + i].sub(cur_v[i])))).collect();
            carry = hc.add(verifss_blinding_at(ar, br, tr));
        }

        let rep = bad_batch.verify_fliop_proof(&batch_seed, &forged);
        assert!(!rep.accepted, "verify_fliop_proof must deterministically reject TATTLER2 F1.4b forgery");
        assert_ne!(rep.folded_residual, Ext3M61::ZERO);
    }

    #[test]
    fn verifss_distributed_3party_accumulators_zero_omniscient_ram_and_blinded_h() {
        let bundle_a = PairwiseSeedBundle { pair_seeds: [[0x31; 32], [0x32; 32], [0x33; 32]] };
        let bundle_b = PairwiseSeedBundle { pair_seeds: [[0x71; 32], [0x72; 32], [0x73; 32]] };
        let lambda = Ext2M61([0x1234_5678_9abc % M61, 0xfedc_ba98_7654 % M61]);
        let l0_sh = rss_share_value(lambda.0[0], FssRing::M61, [0x41; 32]);
        let l1_sh = rss_share_value(lambda.0[1], FssRing::M61, [0x42; 32]);
        let rho = VeriFssFliopBatch::derive_rho(&[0x55; 32], &[0x66; 32], 7);

        let share_m61_bits = |val: u64, n: usize, tag: u8| -> [Vec<RssShare>; 3] {
            let mut out: [Vec<RssShare>; 3] = Default::default();
            for i in 0..n {
                let sh = rss_share_value((val >> i) & 1, FssRing::M61, [tag ^ (i as u8); 32]);
                for p in 0..3 {
                    out[p].push(sh[p]);
                }
            }
            out
        };

        let dpf_keys = verifss_rss_dpf_gen(7, 89, 4321, lambda, [[1; 16], [2; 16], [3; 16]], [8; 32]);
        let dcf_zero = VeriFssDcfBundle::generate(7, 0, 999, lambda, [9; 32]);
        let dcf_pos = VeriFssDcfBundle::generate(7, 73, 6543, lambda, [10; 32]);

        let build_parties = |bnd: &PairwiseSeedBundle, dpf_k: &[RssDirectDpfKey; 3]| -> [VeriFssPartyAccumulator; 3] {
            let a_dpf = share_m61_bits(89, 7, 0x10);
            let b_dpf = rss_share_value(4321, FssRing::M61, [0x11; 32]);
            let a_dcf0 = share_m61_bits(0, 7, 0x20);
            let b_dcf0 = rss_share_value(999, FssRing::M61, [0x21; 32]);
            let a_dcf1 = share_m61_bits(73, 7, 0x30);
            let b_dcf1 = rss_share_value(6543, FssRing::M61, [0x31; 32]);

            std::array::from_fn(|p| {
                let mut acc = VeriFssPartyAccumulator::from_pairwise_bundle(p, bnd);
                acc.push_party_dpf(&dpf_k[p], &a_dpf[p], b_dpf[p], [l0_sh[p], l1_sh[p]], &rho);
                acc.push_party_dcf(
                    &dcf_zero.val[p],
                    &dcf_zero.mac0[p],
                    &dcf_zero.mac1[p],
                    &a_dcf0[p],
                    b_dcf0[p],
                    [l0_sh[p], l1_sh[p]],
                    &rho,
                );
                acc.push_party_dcf(
                    &dcf_pos.val[p],
                    &dcf_pos.mac0[p],
                    &dcf_pos.mac1[p],
                    &a_dcf1[p],
                    b_dcf1[p],
                    [l0_sh[p], l1_sh[p]],
                    &rho,
                );
                acc
            })
        };

        // 1. Verify zero-sum property `b_r(0) + b_r(1) == 0` and uniform blinding independence.
        let bv = verifss_blinding_evals_012(Ext3M61([11, 22, 33]), Ext3M61([44, 55, 66]));
        assert_eq!(bv[0].add(bv[1]), Ext3M61::ZERO);

        let (reps_a, tr_a) = run_distributed_verifss_audit(build_parties(&bundle_a, &dpf_keys), &[0xAB; 32]);
        let (reps_b, tr_b) = run_distributed_verifss_audit(build_parties(&bundle_b, &dpf_keys), &[0xAB; 32]);
        for p in 0..3 {
            assert!(reps_a[p].accepted);
            assert!(reps_b[p].accepted);
            assert!(reps_a[p].soundness_error_log2 < -120.0);
        }
        assert_eq!(tr_a.final_residual, Ext3M61::ZERO);
        assert_eq!(tr_a.round_evals[0][0].add(tr_a.round_evals[0][1]), Ext3M61::ZERO, "round 0 hides C_target");
        // Identical witnesses under independent pairwise PRSS seeds yield completely distinct blinded `h_evals`!
        for r in 0..tr_a.round_evals.len() {
            assert_ne!(tr_a.round_evals[r][0], tr_b.round_evals[r][0]);
            assert_ne!(tr_a.round_evals[r][2], tr_b.round_evals[r][2]);
        }

        // 2. Tampered DPF key (wrong alpha = 88 != 89) is deterministically rejected by all 3 isolated parties!
        let tampered_dpf = verifss_rss_dpf_gen(7, 88, 4321, lambda, [[1; 16], [2; 16], [3; 16]], [8; 32]);
        let (bad_reps, bad_tr) = run_distributed_verifss_audit(build_parties(&bundle_a, &tampered_dpf), &[0xAB; 32]);
        for p in 0..3 {
            assert!(!bad_reps[p].accepted);
        }
        assert_ne!(bad_tr.final_residual, Ext3M61::ZERO);
    }

    #[test]
    fn rss_direct_step_spline_masked_wraparound_u16_and_u64_exact() {
        for ring in [FssRing::M61, FssRing::Mod2Pow64] {
            // 1. Full-range u16 (`domain_bits = 16`) with heavy wraparound `x + r >= 2^16`.
            let knots16 = [0u64, 1_024, 16_384, 32_768, 49_152, 65_500];
            let deltas16 = [
                ring.reduce(111),
                ring.reduce(2_222),
                ring.reduce(33_333),
                ring.reduce(444_444),
                ring.reduce(5_555_555),
                ring.reduce(66_666_666),
            ];
            let base16 = ring.reduce(987_654_321);
            for &mask_r in &[0u64, 1, 20_000, 50_000, 65_535] {
                let sp = RssDirectStepSpline::generate_masked(
                    16,
                    mask_r,
                    base16,
                    &knots16,
                    &deltas16,
                    ring,
                    [mask_r as u8 ^ 0x3C; 32],
                );
                for &x in &[0u64, 1, 1_023, 1_024, 16_384, 32_767, 32_768, 49_152, 65_499, 65_500, 65_535] {
                    let hat_x = (x + mask_r) & 0xFFFF;
                    let sh: [RssShare; 3] = std::array::from_fn(|p| sp.eval_party(p, hat_x));
                    let rec = RssShare::reconstruct(&sh, ring).unwrap();
                    let mut want = base16;
                    for (&k, &d) in knots16.iter().zip(&deltas16) {
                        if x < k {
                            want = ring.add(want, d);
                        }
                    }
                    assert_eq!(rec, want, "u16 ring={ring:?} r={mask_r} x={x} hat_x={hat_x}");
                }
            }

            // 2. Full-range u64 (`domain_bits = 64`) wrapping past `2^64` (`x.wrapping_add(r) < x`).
            let knots64 = [
                1u64,
                1u64 << 32,
                1u64 << 62,
                1u64 << 63,
                u64::MAX - 100,
                u64::MAX,
            ];
            let deltas64 = [
                ring.reduce(0x1010_2020_3030),
                ring.reduce(0x4040_5050_6060),
                ring.reduce(0x7070_8080_9090),
                ring.reduce(0x0A0A_0B0B_0C0C),
                ring.reduce(0x1111_2222_3333),
                ring.reduce(0x4444_5555_6666),
            ];
            let base64 = ring.reduce(0x0123_4567_89AB_CDEF);
            for &mask_r in &[0u64, 1, (1u64 << 63) + 777, u64::MAX - 50, u64::MAX] {
                let sp = RssDirectStepSpline::generate_masked(
                    64,
                    mask_r,
                    base64,
                    &knots64,
                    &deltas64,
                    ring,
                    [(mask_r & 0xFF) as u8 ^ 0xA5; 32],
                );
                for &x in &[
                    0u64,
                    1,
                    50,
                    51,
                    (1u64 << 32) - 1,
                    1u64 << 32,
                    1u64 << 62,
                    (1u64 << 63) - 1,
                    1u64 << 63,
                    u64::MAX - 101,
                    u64::MAX - 100,
                    u64::MAX - 1,
                    u64::MAX,
                ] {
                    let hat_x = x.wrapping_add(mask_r);
                    let sh: [RssShare; 3] = std::array::from_fn(|p| sp.eval_party(p, hat_x));
                    let rec = RssShare::reconstruct(&sh, ring).unwrap();
                    let mut want = base64;
                    for (&k, &d) in knots64.iter().zip(&deltas64) {
                        if x < k {
                            want = ring.add(want, d);
                        }
                    }
                    assert_eq!(rec, want, "u64 ring={ring:?} r={mask_r} x={x} hat_x={hat_x}");
                }
            }
        }
    }

    #[test]
    fn distributed_3pc_rss_keygen_dpf_dcf_and_masked_step_spline() {
        let pair_seeds = [[0xA1; 32], [0xB2; 32], [0xC3; 32]];

        // 1. 3PC Distributed `RssDirectDpfKey` (early termination + point lookup, both rings).
        for ring in [FssRing::M61, FssRing::Mod2Pow64] {
            for &(bits, early, alpha) in &[(6usize, true, 45u64), (5, false, 19)] {
                let beta = [ring.reduce(0x1234_5678_9ABC), ring.reduce(0x0FED_CBA9_8765)];
                let a_sh = RssBitShare::share_u64_bits(alpha, bits, [0x11; 32]);
                let b0 = rss_share_value(beta[0], ring, [0x12; 32]);
                let b1 = rss_share_value(beta[1], ring, [0x13; 32]);
                let b_sh = [vec![b0[0], b1[0]], vec![b0[1], b1[1]], vec![b0[2], b1[2]]];
                let (keys, stats) = run_distributed_3pc_rss_dpf_keygen(
                    bits,
                    a_sh,
                    b_sh,
                    ring,
                    [[1; 16], [2; 16], [3; 16]],
                    pair_seeds,
                    early,
                );
                assert!(stats.rounds_per_party[0] > 0 && stats.bytes_sent_per_party[0] > 0);
                for x in 0..(1u64 << bits) {
                    let pts: [Vec<RssShare>; 3] = std::array::from_fn(|p| rss_direct_dpf_eval_point(&keys[p], x));
                    for m in 0..2 {
                        let rec = RssShare::reconstruct(&[pts[0][m], pts[1][m], pts[2][m]], ring).unwrap();
                        assert_eq!(rec, if x == alpha { beta[m] } else { 0 });
                    }
                }
            }
        }

        // 2. 3PC Distributed `RssDirectDcfKey` (exclusive + inclusive, both rings).
        for ring in [FssRing::M61, FssRing::Mod2Pow64] {
            for &inclusive in &[false, true] {
                let bits = 5usize;
                let alpha = 21u64;
                let beta = ring.reduce(0x7777_8888_9999);
                let a_sh = RssBitShare::share_u64_bits(alpha, bits, [0x21; 32]);
                let b_sh = rss_share_value(beta, ring, [0x22; 32]);
                let (keys, stats) = run_distributed_3pc_rss_dcf_keygen(
                    bits,
                    a_sh,
                    b_sh,
                    inclusive,
                    ring,
                    [[4; 16], [5; 16], [6; 16]],
                    pair_seeds,
                );
                assert!(stats.rounds_per_party[0] > 0 && stats.bytes_sent_per_party[0] > 0);
                for x in 0..(1u64 << bits) {
                    let sh: [RssShare; 3] = std::array::from_fn(|p| rss_direct_dcf_eval(&keys[p], x));
                    let rec = RssShare::reconstruct(&sh, ring).unwrap();
                    let cond = if inclusive { x <= alpha } else { x < alpha };
                    assert_eq!(rec, if cond { beta } else { 0 });
                }
            }
        }

        // 3. 3PC Distributed Origin-Cut `RssDirectStepSplinePartyKey` with wraparound `x + r >= 2^n`!
        let bits = 6usize;
        let dom = 1u64 << bits;
        let knots = [8u64, 24, 48, 60];
        let deltas = [100u64, 250, 400, 900];
        let base = 42u64;
        for &mask_r in &[0u64, 19, 53, 63] {
            let r_sh = RssBitShare::share_u64_bits(mask_r, bits, [0x31 ^ mask_r as u8; 32]);
            let base_sh = rss_share_value(base, FssRing::M61, [0x32; 32]);
            let mut d_sh: [Vec<RssShare>; 3] = Default::default();
            for (i, &d) in deltas.iter().enumerate() {
                let s = rss_share_value(d, FssRing::M61, [0x40 + i as u8; 32]);
                for p in 0..3 {
                    d_sh[p].push(s[p]);
                }
            }
            let step_roots: [Vec<[u8; 16]>; 3] = std::array::from_fn(|p| {
                (0..knots.len()).map(|k| [(p * 17 + k + 1) as u8; 16]).collect()
            });
            let (pkeys, stats) = run_distributed_3pc_rss_step_spline_keygen(
                bits,
                r_sh,
                base_sh,
                &knots,
                d_sh,
                FssRing::M61,
                step_roots,
                [[0xE0; 16], [0xE1; 16], [0xE2; 16]],
                pair_seeds,
            );
            assert!(stats.rounds_per_party[0] > 0);
            for x in 0..dom {
                let hat_x = (x + mask_r) & (dom - 1);
                let sh: [RssShare; 3] = std::array::from_fn(|p| pkeys[p].eval(hat_x));
                let rec = RssShare::reconstruct(&sh, FssRing::M61).unwrap();
                let mut want = base;
                for (&k, &d) in knots.iter().zip(&deltas) {
                    if x < k {
                        want = m61_add(want, d);
                    }
                }
                assert_eq!(rec, want, "3pc step spline r={mask_r} x={x} hat_x={hat_x}");
            }
        }
    }
}
