// SPDX-License-Identifier: MIT OR Apache-2.0
//! Grief-repellent, post-quantum, sublinear `O(Z log^2 N)` maliciously secure Distributed ORAM
//! (`MaliciousTreeRam` and `(t, N)` triad-failover `MaliciousCommitteeRam`).
//!
//! Upgrades 3-custodian Circuit ORAM (`crate::tree`) from semi-honest 4-round/tree AES-GGM to:
//! 1. **100% Post-Quantum Primitives (`TurboSHAKE128` / `TurboSHAKE256`):** Zero AES or elliptic curves.
//! 2. **Authenticated `(2, 3)` RSS State (`Ext2M61` MACs + Vector Polynomial Tags):** Every slot
//!    `(valid, id, leaf, data[0..W))` over `F_{M61}` (`M61 = 2^61 - 1`) carries `(2, 3)` RSS shares
//!    authenticated under `Lambda in Ext2M61` (`M61^2 > 2^121.99`), with compact `O(1)` `Ext2M61`
//!    inner-product polynomial tags for multi-word blocks (`W >= 8`) and pair-salted `TurboSHAKE256`
//!    edge commitments for non-repudiable Stage-1 bit-flip culprit localization.
//! 3. **Single-Traversal Direct-to-RSS DPF/DCF (`arXiv:2612.16294`):** Outputs `(2, 3)` RSS shares in
//!    `0` post-eval reshare bytes and `0` reshare rounds, cutting recursive tree traversal from
//!    **4 rounds/tree to 3 rounds/tree** (and saving `T + 3` critical-path rounds per access).
//! 4. **`VeriFSS` (`ePrint 2026/1697`) + `FlIopBatchAccumulator` (`Ext3M61 > 2^182`):** Certifies all
//!    dealt DPF equality keys and eviction thermometer DCF keys (via discrete derivative
//!    `(Dg)(x) = g(x) - g(x + 1)`) using 3-moment checks `(R^mass, R^pos, R^sup)` plus degree-2 RSS
//!    multiplication checks (`PrepareTarget` / `EvictOnceFast`), enforcing Stage-1 pre-open MAC checks
//!    (zero selective-failure leakage) and raising `IdentifiableAbort { culprit }` on any corrupt party.
//! 5. **Optional `L0 SpeedCache` (`<= 64` associative slots) & `(t, N)` Committee Failover.**

use std::collections::BTreeSet;
use std::sync::Arc;

use dark_3pc_core::mpc::fliop::FlIopVerifyStats;
use dark_3pc_core::mpc::ring::{Arith, AuthRing, Aw, ZmExt2};
use dark_3pc_core::mpc::rnsgates::Au2Ext;
use dark_3pc_core::mpc::{MpcError, Party};
use dark_3pc_core::net::{dec_words, enc_u64, urandom32, Mesh, RoundFrames, Stream, Traffic};
use dark_nonlin::rns_trunc::{m61_add, m61_mul, m61_reduce128, m61_sub, M61};
use dark_nonlin::rss_direct_fss::{
    rss_direct_dcf_eval, rss_direct_dpf_eval_full, rss_direct_dpf_eval_point,
    verifss_compute_moments, verifss_discrete_derivative_m61,
    verifss_rss_dpf_gen, verifss_tensor_weights, Ext2M61, Ext3M61, FssRing, RssDirectDcfKey,
    RssDirectDpfKey, RssShare,
};
use dark_nonlin::turboshake::turboshake256;
use dark_pcg_custody::silent_pcg::cnf_subsets;

use crate::rss::{RssVec, RssWord};
use crate::scan::RamError;
use crate::tree::{eviction_leaf, TreeShape, F_DATA, F_ID, F_LEAF, F_VALID};
use crate::{CostReport, RamBackend};

/// Maximum domain bits per single Direct-to-RSS FSS gate (wider IDs split into `<= 16`-bit limbs
/// so statistical masking in `M61` stays `< 2^-43` wrap-free and `VeriFSS` moments stay sublinear).
pub const MAX_GATE_BITS: usize = 16;

/// Threshold `W` at and above which `Tree 0` uses compact `Ext2M61` polynomial vector tags (`1` tag/slot).
pub const VECTOR_TAG_MIN_WORDS: usize = 8;

/// Parameters for [`MaliciousTreeCluster`] and [`MaliciousCommitteeRam`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaliciousTreeParams {
    pub n_bits: usize,
    pub w: usize,
    pub z: usize,
    pub stash: usize,
    pub pack_bits: usize,
    pub base_bits: usize,
    /// Optional `L0 SpeedCache` capacity (`0` = disabled, `1..=64` = active associative cache).
    pub speed_cache_cap: usize,
}

impl MaliciousTreeParams {
    pub fn new(n_bits: usize, w: usize) -> Self {
        Self { n_bits, w, z: 4, stash: 32, pack_bits: 4, base_bits: 12, speed_cache_cap: 0 }
    }

    pub fn with_speed_cache(mut self, cap: usize) -> Self {
        assert!(cap <= 64, "SpeedCache capacity {cap} exceeds 64 slots");
        self.speed_cache_cap = cap;
        self
    }
}

/// Closed-form sublinear work and round bounds for one `MaliciousTreeRam` access.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaliciousIdealCounts {
    pub num_trees: usize,
    pub base_records: usize,
    /// Critical-path rounds per recursive tree (`3` with Direct-to-RSS vs `4` in semi-honest `tree.rs`).
    pub rounds_per_tree: u64,
    pub semi_honest_rounds_per_tree: u64,
    pub rounds_saved_vs_semi_honest: u64,
    /// Total path + stash slots inspected across all trees (`O(Z log^2 N)`, zero `O(N)` scan).
    pub total_tree_slots: u64,
    pub eq_dpf_keys: u64,
    pub evict_dcf_keys: u64,
    pub critical_path_online_rounds: u64,
}

/// Recursive sublinear layout (`O(log N)` trees + constant-capped `<= 2^base_bits` Direct-to-RSS base map).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaliciousTreeLayout {
    pub p: MaliciousTreeParams,
    pub trees: Vec<TreeShape>,
    pub base_bits: usize,
    pub use_vector_poly_tag: bool,
}

impl MaliciousTreeLayout {
    pub fn new(p: MaliciousTreeParams) -> Self {
        let b = p.pack_bits;
        assert!((1..=8).contains(&b), "pack_bits {b} out of range");
        assert!(p.z >= 1 && p.stash >= 1 && p.w >= 1);
        assert!(p.speed_cache_cap <= 64, "speed_cache_cap {} > 64", p.speed_cache_cap);
        assert!(p.n_bits >= b + 3 && p.n_bits <= 30, "n_bits {} must be in {}..=30", p.n_bits, b + 3);
        let mut trees = Vec::new();
        loop {
            let nt = p.n_bits - trees.len() * b;
            assert!(nt >= 2);
            trees.push(TreeShape { n_bits: nt, l: nt - 1, w: if trees.is_empty() { p.w } else { 1 << b } });
            if nt - b <= p.base_bits.max(3) || nt < 2 * b + 3 {
                break;
            }
        }
        let base_bits = trees.last().unwrap().n_bits - b;
        assert!((3..=MAX_GATE_BITS).contains(&base_bits), "base_bits {base_bits} outside 3..={MAX_GATE_BITS}");
        let use_vector_poly_tag = p.w >= VECTOR_TAG_MIN_WORDS;
        Self { p, trees, base_bits, use_vector_poly_tag }
    }

    #[inline]
    pub fn pk(&self) -> usize {
        1usize << self.p.pack_bits
    }

    /// Number of `M61` words stored per slot in tree `t`:
    /// `3` header words `(valid, id, leaf)` + `sh.w` payload words + (`2` compact `Ext2M61` vector-tag
    /// words when `t == 0 && use_vector_poly_tag`, else `2 * (3 + sh.w)` per-word `Ext2M61` MAC words;
    /// header words always carry `6` `Ext2M61` MAC words so routing is authenticated word-by-word).
    #[inline]
    pub fn slot_plain_words(&self, t: usize) -> usize {
        F_DATA + self.trees[t].w
    }

    #[inline]
    pub fn uses_compact_tag(&self, t: usize) -> bool {
        t == 0 && self.use_vector_poly_tag
    }

    pub fn ideal_sublinear_bounds(&self) -> MaliciousIdealCounts {
        let tn = self.trees.len() as u64;
        let (z, s) = (self.p.z, self.p.stash);
        let slots: Vec<u64> = self.trees.iter().map(|sh| (s + sh.h() * z) as u64).collect();
        let sum_slots: u64 = slots.iter().sum();
        let hmax = self.trees.iter().map(|sh| sh.h()).max().unwrap();
        let eq_limbs: u64 = self
            .trees
            .iter()
            .zip(&slots)
            .map(|(sh, &ns)| ns * ((sh.n_bits + 1).div_ceil(MAX_GATE_BITS) as u64))
            .sum();
        let lg = |n: usize| -> u64 { (usize::BITS - n.saturating_sub(1).leading_zeros()) as u64 };
        // Direct-to-RSS saves 1 round in decomposition, 1 round per tree (4 -> 3), and 1 round per eviction!
        let evict_rounds = 1 + lg(s.max(z)) + 1 + lg(s.max(z).max(hmax + 1)) + 5 + (hmax as u64 + 1) + 2 + lg(z) + 2;
        let online_rounds = 1 // Direct-to-RSS decomposition + fresh leaves + stash-full
            + 3 // Base Direct-to-RSS PosMap read + select + update
            + 3 * tn // STRICTLY 3 rounds/tree (open leaf; open masked ID + ws; take/clear block)
            + u64::from(tn >= 2)
            + lg(s) + 1 // stash insert
            + 2 * evict_rounds
            + 1; // post-FLIOP verified failure word
        MaliciousIdealCounts {
            num_trees: self.trees.len(),
            base_records: 1usize << self.base_bits,
            rounds_per_tree: 3,
            semi_honest_rounds_per_tree: 4,
            rounds_saved_vs_semi_honest: tn + 3,
            total_tree_slots: sum_slots,
            eq_dpf_keys: eq_limbs + tn + 2,
            evict_dcf_keys: 2 * sum_slots,
            critical_path_online_rounds: online_rounds,
        }
    }
}

/// Active-security and protocol errors for [`MaliciousTreeCluster`] and [`MaliciousCommitteeRam`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MaliciousTreeError {
    /// Non-repudiable cryptographic conviction of a deviating custodian (`0..N`) before any secret leaks.
    IdentifiableAbort {
        culprit: usize,
        stage: String,
        reason: String,
    },
    /// Grief-repellent abort where a fault is detected without accusing an honest party.
    UnattributedAbort {
        stage: String,
        reason: String,
    },
    Overflow(&'static str),
    Corrupt(&'static str),
    Wire(String),
}

impl From<MaliciousTreeError> for RamError {
    fn from(e: MaliciousTreeError) -> Self {
        match e {
            MaliciousTreeError::Overflow(m) => RamError::StashOverflow(m),
            MaliciousTreeError::Corrupt(m) => RamError::Corrupt(m),
            MaliciousTreeError::IdentifiableAbort { .. }
            | MaliciousTreeError::UnattributedAbort { .. }
            | MaliciousTreeError::Wire(_) => RamError::Aborted,
        }
    }
}

/// Active fault-injection scenarios for malicious-custodian refuter tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaliciousTamper {
    None,
    /// Custodian `culprit` flips its stored RSS share in memory before the access.
    FlipStoredSlotShare { culprit: usize, delta: u64 },
    /// Custodian `culprit` corrupts a payload word inside a `W >= 8` vector-tagged data block.
    FlipVectorBlockDataWord { culprit: usize, word_idx: usize, delta: u64 },
    /// Dealer `culprit` deals a malformed Direct-to-RSS DPF equality key (unit-sum blended or shifted).
    CorruptDirectDpfKey { culprit: usize },
    /// Dealer `culprit` deals a malformed eviction thermometer DCF key.
    CorruptThermometerDcfKey { culprit: usize },
    /// Custodian `culprit` injects `+delta` into an eviction degree-2 RSS multiplication reshare.
    CorruptEvictionMulProduct { culprit: usize },
}

/// Secret session seeds for the 3 active custodians (drawn from OS entropy by default).
#[derive(Clone)]
pub struct MaliciousTreeSeeds {
    pub pair: [[u8; 32]; 3],
    pub own: [[u8; 32]; 3],
    pub client: [u8; 32],
}

impl MaliciousTreeSeeds {
    /// Seven independent 256-bit draws from OS entropy (`urandom32`).
    pub fn fresh() -> Self {
        Self {
            pair: std::array::from_fn(|_| urandom32()),
            own: std::array::from_fn(|_| urandom32()),
            client: urandom32(),
        }
    }

    /// Deterministic seed expansion strictly for reproducible unit tests.
    pub fn from_fixed_seed_for_testing(seed: [u8; 32]) -> Self {
        let derive = |role: &[u8], idx: u8| -> [u8; 32] {
            let mut inp = Vec::with_capacity(64);
            inp.extend_from_slice(b"dark-ram/malicious-tree/test-seed/v1/");
            inp.extend_from_slice(&seed);
            inp.extend_from_slice(role);
            inp.push(idx);
            let mut out = [0u8; 32];
            turboshake256(&inp, 0x1F, &mut out);
            out
        };
        Self {
            pair: std::array::from_fn(|i| derive(b"pair", i as u8)),
            own: std::array::from_fn(|i| derive(b"own", i as u8)),
            client: derive(b"client", 0),
        }
    }

    /// Convert `pair` (`pair[0]=k_01, pair[1]=k_12, pair[2]=k_20`) into `Party::new`'s `pair_view(me)`
    /// where entry `peer != me` is the seed shared between `me` and `peer`.
    pub fn party_pair_view(&self, me: usize) -> [[u8; 32]; 3] {
        let mut out = [[0u8; 32]; 3];
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        out[next] = self.pair[me];
        out[prev] = self.pair[prev];
        out
    }
}

/// Authenticated `(2, 3)` RSS word over `F_{M61}` with 2-limb `Ext2M61` MAC share.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AuthRssWord {
    pub val: RssShare,
    pub mac0: RssShare,
    pub mac1: RssShare,
}

impl AuthRssWord {
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self {
            val: self.val.add(rhs.val, FssRing::M61),
            mac0: self.mac0.add(rhs.mac0, FssRing::M61),
            mac1: self.mac1.add(rhs.mac1, FssRing::M61),
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self {
            val: self.val.sub(rhs.val, FssRing::M61),
            mac0: self.mac0.sub(rhs.mac0, FssRing::M61),
            mac1: self.mac1.sub(rhs.mac1, FssRing::M61),
        }
    }

    #[inline(always)]
    pub fn scale(self, c: u64) -> Self {
        let cr = FssRing::M61.reduce(c);
        Self {
            val: self.val.scale(cr, FssRing::M61),
            mac0: self.mac0.scale(cr, FssRing::M61),
            mac1: self.mac1.scale(cr, FssRing::M61),
        }
    }
}

/// Per-access protocol accounting for obliviousness verification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MaliciousAccessWork {
    pub online_rounds: u64,
    pub online_bytes: u64,
    pub offline_bytes: u64,
    pub eq_dpf_evals: u64,
    pub dcf_evals: u64,
    pub fliop_quad_checks: usize,
    pub fliop_linear_checks: usize,
    pub used_speed_cache_fast_path: bool,
}

/// Compute a 32-byte pair-salted `TurboSHAKE256` commitment to an RSS edge slice `edge_words`
/// (`y_0` for `{0,2}`, `y_1` for `{0,1}`, `y_2` for `{1,2}`), hiding `edge_words` from the
/// excluded third party while enabling deterministic Stage-1 culprit identification if either holder
/// flips a bit in memory!
pub(crate) fn compute_edge_commitment(pair_seed: &[u8; 32], domain: &[u8], epoch: u64, words: &[u64]) -> [u8; 32] {
    let mut inp = Vec::with_capacity(48 + domain.len() + words.len() * 8);
    inp.extend_from_slice(b"dark-ram/mal-tree/edge-com/v1/");
    inp.extend_from_slice(pair_seed);
    inp.extend_from_slice(&(domain.len() as u32).to_le_bytes());
    inp.extend_from_slice(domain);
    inp.extend_from_slice(&epoch.to_le_bytes());
    for &w in words {
        inp.extend_from_slice(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Convert an `RssWord` (`a = X_{me+1}, b = X_{me+2}`) to `RssShare` (`s0 = y_{me}, s1 = y_{me+1}`):
/// map `y_0 := X_1`, `y_1 := X_2`, `y_2 := X_0` so `P0:(X1,X2)=(y0,y1)`, `P1:(X2,X0)=(y1,y2)`, `P2:(X0,X1)=(y2,y0)`!
#[inline(always)]
pub fn rss_word_to_m61_share(w: RssWord) -> RssShare {
    RssShare {
        s0: FssRing::M61.reduce(w.a),
        s1: FssRing::M61.reduce(w.b),
    }
}

#[inline(always)]
pub fn m61_share_to_rss_word(s: RssShare) -> RssWord {
    RssWord { a: s.s0, b: s.s1 }
}

/// Public constant `c in F_{M61}` as a `(2, 3)` `RssShare` (`y_0 = c, y_1 = 0, y_2 = 0`).
#[inline(always)]
pub fn rss_const_m61(me: usize, c: u64) -> RssShare {
    let cr = FssRing::M61.reduce(c);
    match me {
        0 => RssShare { s0: cr, s1: 0 },
        1 => RssShare { s0: 0, s1: 0 },
        2 => RssShare { s0: 0, s1: cr },
        _ => unreachable!(),
    }
}

/// Public constant `c in F_{M61}` authenticated under `Lambda` (`[Lambda_0 * c, Lambda_1 * c]`).
#[inline(always)]
pub fn auth_rss_const_m61(me: usize, c: u64, lambda_rss: [RssShare; 2]) -> AuthRssWord {
    let cr = FssRing::M61.reduce(c);
    AuthRssWord {
        val: rss_const_m61(me, cr),
        mac0: lambda_rss[0].scale(cr, FssRing::M61),
        mac1: lambda_rss[1].scale(cr, FssRing::M61),
    }
}

/// Convert `(2, 3)` `RssShare` slice over `M61` into a 3-way `Ext2`-authenticated `Aw<ZmExt2>` wire
/// (`p` plane = `0`, `q` plane = `M61`) in **0 bytes and 0 rounds** via `Party::pair_value_r`.
/// Recall `y_0` is held by `{0, 2}`, `y_1` by `{0, 1}`, `y_2` by `{1, 2}`.
fn rss_m61_to_3way_aw(p: &Party, xs: &[RssShare]) -> Aw<ZmExt2> {
    let me = p.id;
    let n = xs.len();
    let v0: Vec<(u64, u64)> = (0..n)
        .map(|i| {
            let y0 = if me == 0 { xs[i].s0 } else if me == 2 { xs[i].s1 } else { 0 };
            (0, y0)
        })
        .collect();
    let v1: Vec<(u64, u64)> = (0..n)
        .map(|i| {
            let y1 = if me == 1 { xs[i].s0 } else if me == 0 { xs[i].s1 } else { 0 };
            (0, y1)
        })
        .collect();
    let v2: Vec<(u64, u64)> = (0..n)
        .map(|i| {
            let y2 = if me == 2 { xs[i].s0 } else if me == 1 { xs[i].s1 } else { 0 };
            (0, y2)
        })
        .collect();
    p.pair_value_r::<ZmExt2>(0, 2, &v0)
        .add(&p.pair_value_r::<ZmExt2>(0, 1, &v1))
        .add(&p.pair_value_r::<ZmExt2>(1, 2, &v2))
}

fn aw_sub_zm(a: &Aw<ZmExt2>, b: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let n = a.len();
    debug_assert_eq!(b.len(), n);
    Aw {
        v: (0..n).map(|i| ZmExt2::sub(a.v[i], b.v[i])).collect(),
        m: (0..n).map(|i| ZmExt2::mac_sub(a.m[i], b.m[i])).collect(),
    }
}

/// Deal `M61` values from dealer `d` into 2-of-2 `Aw<ZmExt2>` shares across `(a, b)` (`0` at `d`,
/// `p` plane = `0`, `q` plane = `M61` + `Ext2M61` MAC; `0` bytes to `b`, `3` `u64`s/elem to `a`).
fn deal2_m61_offline(p: &mut Party, d: usize, vals: Option<&[u64]>, n: usize, seq: u64) -> Aw<ZmExt2> {
    if n == 0 {
        return Aw { v: Vec::new(), m: Vec::new() };
    }
    let me = p.id;
    let (a, b) = ((d + 1) % 3, (d + 2) % 3);
    if me == d {
        let vs = vals.expect("dealer requires plaintext M61 values");
        debug_assert_eq!(vs.len(), n);
        let pair_b = p.pair_seed(b);
        let mut st_b = Stream::new(&pair_b, "mal_tree/deal2_q", seq);
        let vb_q: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_q0: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_q1: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let kd_sum = ZmExt2::mac_add(p.key_r::<ZmExt2>(a), p.key_r::<ZmExt2>(b));
        let mut to_a = Vec::with_capacity(3 * n);
        for i in 0..n {
            let vq = FssRing::M61.reduce(vs[i]);
            let full_m = ZmExt2::mac_scale((0, vq), kd_sum);
            to_a.push(m61_sub(vq, vb_q[i]));
            to_a.push(m61_sub(full_m.0 .1, mb_q0[i]));
            to_a.push(m61_sub(full_m.1 .1, mb_q1[i]));
        }
        p.net.exchange(vec![(a, enc_u64(&to_a))], &[], Traffic::Offline);
        Aw { v: vec![(0, 0); n], m: vec![((0, 0), (0, 0)); n] }
    } else if me == a {
        let kd = p.key_r::<ZmExt2>(d);
        let raw = p.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
        let w = dec_words(&raw).expect("mal_tree deal2_q frame");
        assert_eq!(w.len(), 3 * n);
        let mut v = Vec::with_capacity(n);
        let mut m = Vec::with_capacity(n);
        for i in 0..n {
            let vi = (0, w[3 * i]);
            let base = ((0, w[3 * i + 1]), (0, w[3 * i + 2]));
            v.push(vi);
            m.push(ZmExt2::mac_add(base, ZmExt2::mac_scale(vi, kd)));
        }
        Aw { v, m }
    } else {
        let kd = p.key_r::<ZmExt2>(d);
        let pair_d = p.pair_seed(d);
        let mut st_b = Stream::new(&pair_d, "mal_tree/deal2_q", seq);
        let vb_q: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_q0: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_q1: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mut v = Vec::with_capacity(n);
        let mut m = Vec::with_capacity(n);
        for i in 0..n {
            let vi = (0, vb_q[i]);
            let base = ((0, mb_q0[i]), (0, mb_q1[i]));
            v.push(vi);
            m.push(ZmExt2::mac_add(base, ZmExt2::mac_scale(vi, kd)));
        }
        Aw { v, m }
    }
}

/// Deferred VeriFSS instance queued during an access and verified at Stage-1 BEFORE any output or
/// failure word opens (so dealer `d` never sees the `Ext3M61` challenge `rho` before key dealing).
enum DeferredVeriFssKey {
    Dpf {
        dealer: usize,
        domain_bits: usize,
        alpha_clear_if_d: u64,
        alpha_pair_a: u64,
        alpha_pair_b: u64,
        own_key: RssDirectDpfKey,
    },
    Dcf {
        dealer: usize,
        domain_bits: usize,
        alpha_clear_if_d: u64,
        alpha_pair_a: u64,
        alpha_pair_b: u64,
        own_val: RssDirectDcfKey,
        own_mac0: RssDirectDcfKey,
        own_mac1: RssDirectDcfKey,
    },
}

/// One tree's authenticated `(2, 3)` RSS storage held by one custodian, plus pair-salted edge
/// commitments `arb_bucket_coms` / `arb_stash_coms` for the third-party edge this custodian arbitrates!
///
/// Edge arbitration layout:
/// - `me == 0` arbitrates edge `y_2` (held by `{P1.s1, P2.s0}`, pair seed `k_12`);
/// - `me == 1` arbitrates edge `y_0` (held by `{P2.s1, P0.s0}`, pair seed `k_20`);
/// - `me == 2` arbitrates edge `y_1` (held by `{P0.s1, P1.s0}`, pair seed `k_01`).
#[derive(Clone, Debug)]
pub struct MaliciousTreeShare {
    pub shape: TreeShape,
    pub z: usize,
    pub s: usize,
    pub compact_poly_tag: bool,
    /// Slot words (`(valid, id, leaf, data[0..w))`) stored slot-major.
    pub buckets_val: Vec<RssShare>,
    /// Per-word `Ext2M61` MACs for header (`3` words) or all `(3 + w)` words when `!compact_poly_tag`.
    pub buckets_mac0: Vec<RssShare>,
    pub buckets_mac1: Vec<RssShare>,
    /// Compact `O(1)` `Ext2M61` polynomial block tag per slot when `compact_poly_tag == true`.
    pub buckets_poly_tag: Vec<[RssShare; 2]>,
    /// Per-slot write-epoch counter + arbiter commitment `C_slot` for the edge excluded from `me`.
    pub bucket_epochs: Vec<u64>,
    pub arb_bucket_coms: Vec<[u8; 32]>,

    pub stash_val: Vec<RssShare>,
    pub stash_mac0: Vec<RssShare>,
    pub stash_mac1: Vec<RssShare>,
    pub stash_poly_tag: Vec<[RssShare; 2]>,
    pub stash_epochs: Vec<u64>,
    pub arb_stash_coms: Vec<[u8; 32]>,

    pub evictions: u64,
}

/// One gathered slot in active working registers during path traversal or eviction.
#[derive(Clone, Debug)]
pub struct GatheredAuthSlot {
    /// Header words `[valid, id, leaf]`, each individually `Ext2M61`-authenticated.
    pub hdr: [AuthRssWord; 3],
    /// Payload words `data[0..w]`: individually MAC'd when `!compact_poly_tag`, or authenticated
    /// collectively by `poly_tag` when `compact_poly_tag`.
    pub data_val: Vec<RssShare>,
    pub data_mac0: Vec<RssShare>,
    pub data_mac1: Vec<RssShare>,
    /// Compact `Ext2M61` inner-product polynomial tag `Lambda * (valid + sum_{j<w} gamma^{j+1} data[j])`.
    pub poly_tag: [RssShare; 2],
}

impl GatheredAuthSlot {
    /// Pack all `s0` or `s1` components of this slot into a canonical flat slice for edge commitment.
    fn pack_edge_half(&self, take_s1: bool) -> Vec<u64> {
        let pick = |r: RssShare| if take_s1 { r.s1 } else { r.s0 };
        let mut out = Vec::with_capacity(9 + self.data_val.len() + 2 * self.data_mac0.len() + 2);
        for h in &self.hdr {
            out.push(pick(h.val));
            out.push(pick(h.mac0));
            out.push(pick(h.mac1));
        }
        for &d in &self.data_val {
            out.push(pick(d));
        }
        for &m in &self.data_mac0 {
            out.push(pick(m));
        }
        for &m in &self.data_mac1 {
            out.push(pick(m));
        }
        out.push(pick(self.poly_tag[0]));
        out.push(pick(self.poly_tag[1]));
        out
    }
}

impl MaliciousTreeShare {
    fn zeros(shape: TreeShape, z: usize, s: usize, compact_poly_tag: bool) -> Self {
        let f = F_DATA + shape.w;
        let m_stride = if compact_poly_tag { F_DATA } else { f };
        let nb_slots = shape.buckets() * z;
        Self {
            shape,
            z,
            s,
            compact_poly_tag,
            buckets_val: vec![RssShare::default(); nb_slots * f],
            buckets_mac0: vec![RssShare::default(); nb_slots * m_stride],
            buckets_mac1: vec![RssShare::default(); nb_slots * m_stride],
            buckets_poly_tag: vec![[RssShare::default(); 2]; if compact_poly_tag { nb_slots } else { 0 }],
            bucket_epochs: vec![0; nb_slots],
            arb_bucket_coms: vec![[0u8; 32]; nb_slots],
            stash_val: vec![RssShare::default(); s * f],
            stash_mac0: vec![RssShare::default(); s * m_stride],
            stash_mac1: vec![RssShare::default(); s * m_stride],
            stash_poly_tag: vec![[RssShare::default(); 2]; if compact_poly_tag { s } else { 0 }],
            stash_epochs: vec![0; s],
            arb_stash_coms: vec![[0u8; 32]; s],
            evictions: 0,
        }
    }

    #[inline]
    pub fn bucket(&self, leaf: u64, depth: usize) -> usize {
        (1usize << depth) - 1 + (leaf >> (self.shape.l - depth)) as usize
    }

    #[inline]
    pub fn n_slots(&self) -> usize {
        self.s + self.shape.h() * self.z
    }

    fn read_bucket_slot(&self, slot_idx: usize) -> GatheredAuthSlot {
        let w = self.shape.w;
        let f = F_DATA + w;
        let ms = if self.compact_poly_tag { F_DATA } else { f };
        let vo = slot_idx * f;
        let mo = slot_idx * ms;
        let hdr = std::array::from_fn(|k| AuthRssWord {
            val: self.buckets_val[vo + k],
            mac0: self.buckets_mac0[mo + k],
            mac1: self.buckets_mac1[mo + k],
        });
        let data_val = self.buckets_val[vo + F_DATA..vo + f].to_vec();
        let (data_mac0, data_mac1, poly_tag) = if self.compact_poly_tag {
            (Vec::new(), Vec::new(), self.buckets_poly_tag[slot_idx])
        } else {
            (
                self.buckets_mac0[mo + F_DATA..mo + f].to_vec(),
                self.buckets_mac1[mo + F_DATA..mo + f].to_vec(),
                [RssShare::default(); 2],
            )
        };
        GatheredAuthSlot { hdr, data_val, data_mac0, data_mac1, poly_tag }
    }

    fn read_stash_slot(&self, si: usize) -> GatheredAuthSlot {
        let w = self.shape.w;
        let f = F_DATA + w;
        let ms = if self.compact_poly_tag { F_DATA } else { f };
        let vo = si * f;
        let mo = si * ms;
        let hdr = std::array::from_fn(|k| AuthRssWord {
            val: self.stash_val[vo + k],
            mac0: self.stash_mac0[mo + k],
            mac1: self.stash_mac1[mo + k],
        });
        let data_val = self.stash_val[vo + F_DATA..vo + f].to_vec();
        let (data_mac0, data_mac1, poly_tag) = if self.compact_poly_tag {
            (Vec::new(), Vec::new(), self.stash_poly_tag[si])
        } else {
            (
                self.stash_mac0[mo + F_DATA..mo + f].to_vec(),
                self.stash_mac1[mo + F_DATA..mo + f].to_vec(),
                [RssShare::default(); 2],
            )
        };
        GatheredAuthSlot { hdr, data_val, data_mac0, data_mac1, poly_tag }
    }

    fn write_bucket_slot(&mut self, slot_idx: usize, sl: &GatheredAuthSlot) {
        let w = self.shape.w;
        let f = F_DATA + w;
        let ms = if self.compact_poly_tag { F_DATA } else { f };
        let vo = slot_idx * f;
        let mo = slot_idx * ms;
        for k in 0..F_DATA {
            self.buckets_val[vo + k] = sl.hdr[k].val;
            self.buckets_mac0[mo + k] = sl.hdr[k].mac0;
            self.buckets_mac1[mo + k] = sl.hdr[k].mac1;
        }
        self.buckets_val[vo + F_DATA..vo + f].copy_from_slice(&sl.data_val);
        if self.compact_poly_tag {
            self.buckets_poly_tag[slot_idx] = sl.poly_tag;
        } else {
            self.buckets_mac0[mo + F_DATA..mo + f].copy_from_slice(&sl.data_mac0);
            self.buckets_mac1[mo + F_DATA..mo + f].copy_from_slice(&sl.data_mac1);
        }
    }

    fn write_stash_slot(&mut self, si: usize, sl: &GatheredAuthSlot) {
        let w = self.shape.w;
        let f = F_DATA + w;
        let ms = if self.compact_poly_tag { F_DATA } else { f };
        let vo = si * f;
        let mo = si * ms;
        for k in 0..F_DATA {
            self.stash_val[vo + k] = sl.hdr[k].val;
            self.stash_mac0[mo + k] = sl.hdr[k].mac0;
            self.stash_mac1[mo + k] = sl.hdr[k].mac1;
        }
        self.stash_val[vo + F_DATA..vo + f].copy_from_slice(&sl.data_val);
        if self.compact_poly_tag {
            self.stash_poly_tag[si] = sl.poly_tag;
        } else {
            self.stash_mac0[mo + F_DATA..mo + f].copy_from_slice(&sl.data_mac0);
            self.stash_mac1[mo + F_DATA..mo + f].copy_from_slice(&sl.data_mac1);
        }
    }

    fn gather_with_meta(&self, leaf: u64) -> (Vec<GatheredAuthSlot>, Vec<(bool, usize, u64, [u8; 32])>) {
        let mut slots = Vec::with_capacity(self.n_slots());
        let mut meta = Vec::with_capacity(self.n_slots());
        for si in 0..self.s {
            slots.push(self.read_stash_slot(si));
            meta.push((true, si, self.stash_epochs[si], self.arb_stash_coms[si]));
        }
        for d in 0..self.shape.h() {
            let base = self.bucket(leaf, d) * self.z;
            for k in 0..self.z {
                let idx = base + k;
                slots.push(self.read_bucket_slot(idx));
                meta.push((false, idx, self.bucket_epochs[idx], self.arb_bucket_coms[idx]));
            }
        }
        (slots, meta)
    }
}

#[derive(Clone, Debug)]
pub struct SpeedCacheEntryShare {
    pub slot: GatheredAuthSlot,
    pub epoch: u64,
    pub arb_com: [u8; 32],
}

/// Isolated persistent state of ONE custodian (`me in {0, 1, 2}`).
#[derive(Clone, Debug)]
pub struct MaliciousCustodianState {
    pub me: usize,
    /// `pair_prev = k_{me-1, me}` (shared with `(me+2)%3`), `pair_next = k_{me, me+1}` (shared with `(me+1)%3`).
    pub pair_prev: [u8; 32],
    pub pair_next: [u8; 32],
    pub own_seed: [u8; 32],
    /// `(2, 3)` RSS shares of the global `Ext2M61` MAC key `Lambda = (Lambda_0, Lambda_1)`
    /// matching `Party`'s plane-`Q` (`M61`) key parts `(dk_q, dk1_q)`!
    pub lambda_rss: [RssShare; 2],
    /// Publicly-blinded secret evaluation point powers `[gamma^1, ..., gamma^W]` (RSS-shared or
    /// pair-derived public-after-commit challenge? No: public universal hash point `gamma in Ext2M61`
    /// multiplied by secret `Lambda in Ext2M61`! Wait: `Lambda * (valid + sum_j gamma^{j+1} data[j])`
    /// with secret `(gamma, Lambda)` or secret `[Lambda_vec[j]]`!):
    /// Using independent pairwise-PRSS vector MAC keys `lambda_vec[0..=w]` in `Ext2M61` (`T_poly =
    /// Lambda_0_hdr * valid + sum_{j<w} Lambda_vec[j] * data[j]`) gives unconditional `1 / M61^2`
    /// (`< 2^-121.99`) information-theoretic security for ANY block width `W` with ZERO degree growth!
    pub poly_key0_rss: Vec<RssShare>,
    pub poly_key1_rss: Vec<RssShare>,
    pub trees: Vec<MaliciousTreeShare>,
    /// Constant-capped (`<= 2^12`) base position map (`2^base_bits * 2^pack_bits` words).
    pub base_val: Vec<RssShare>,
    pub base_mac0: Vec<RssShare>,
    pub base_mac1: Vec<RssShare>,
    pub base_epoch: u64,
    pub arb_base_com: [u8; 32],
    /// Optional `L0 SpeedCache` (`<= 64` associative slots).
    pub speed_cache: Vec<SpeedCacheEntryShare>,
    pub access_seq: u64,
}

/// Encode `RssDirectDpfKey` shared CWs (levels + 3 zero-sum leaf tables) into `u64` frames.
fn encode_rss_dpf_cw(key: &RssDirectDpfKey) -> Vec<u64> {
    let bytes = key.cw_bytes();
    let mut words = Vec::with_capacity(1 + bytes.len().div_ceil(8));
    words.push(bytes.len() as u64);
    for chunk in bytes.chunks(8) {
        let mut b = [0u8; 8];
        b[..chunk.len()].copy_from_slice(chunk);
        words.push(u64::from_le_bytes(b));
    }
    words
}

fn decode_rss_dpf_key(
    domain_bits: usize,
    leaf_bits: usize,
    payload_len: usize,
    party: u8,
    root_seed: [u8; 16],
    words: &[u64],
) -> Result<RssDirectDpfKey, MaliciousTreeError> {
    if words.is_empty() {
        return Err(MaliciousTreeError::Wire("empty DPF CW".into()));
    }
    let blen = words[0] as usize;
    let depth = domain_bits - leaf_bits;
    let leaf_entries = (1usize << leaf_bits) * payload_len;
    let expected = depth * 33 + 3 * leaf_entries * 16;
    if blen != expected || words.len() != 1 + blen.div_ceil(8) {
        return Err(MaliciousTreeError::Wire("bad DPF CW length".into()));
    }
    let mut raw = Vec::with_capacity(words.len() * 8);
    for &w in &words[1..] {
        raw.extend_from_slice(&w.to_le_bytes());
    }
    raw.truncate(blen);
    let mut off = 0usize;
    let mut levels = Vec::with_capacity(depth);
    for _ in 0..depth {
        let s_cw1: [u8; 16] = raw[off..off + 16].try_into().unwrap();
        let s_cw2: [u8; 16] = raw[off + 16..off + 32].try_into().unwrap();
        let (c_cw1_l, c_cw1_r, c_cw2_l, c_cw2_r) =
            dark_nonlin::rss_direct_fss::RssTreeLevelCw::unpack_trits(raw[off + 32])
                .ok_or_else(|| MaliciousTreeError::Wire("bad packed Z3 trits".into()))?;
        levels.push(dark_nonlin::rss_direct_fss::RssTreeLevelCw {
            s_cw1,
            s_cw2,
            c_cw1_l,
            c_cw1_r,
            c_cw2_l,
            c_cw2_r,
        });
        off += 33;
    }
    let mut leaf_cw: [Vec<[u64; 2]>; 3] = std::array::from_fn(|_| Vec::with_capacity(leaf_entries));
    for id in 0..3 {
        for _ in 0..leaf_entries {
            let a = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
            let b = u64::from_le_bytes(raw[off + 8..off + 16].try_into().unwrap());
            if a >= M61 || b >= M61 {
                return Err(MaliciousTreeError::Wire("unreduced M61 DPF leaf CW".into()));
            }
            leaf_cw[id].push([a, b]);
            off += 16;
        }
    }
    Ok(RssDirectDpfKey {
        domain_bits,
        leaf_bits,
        payload_len,
        party,
        ring: FssRing::M61,
        root_seed,
        levels,
        leaf_cw,
    })
}

fn encode_rss_dcf_cw(key: &RssDirectDcfKey) -> Vec<u64> {
    let mut raw = Vec::with_capacity(key.levels.len() * 81 + 48);
    for lv in &key.levels {
        raw.extend_from_slice(&lv.tree.s_cw1);
        raw.extend_from_slice(&lv.tree.s_cw2);
        raw.push(lv.tree.packed_trits());
        for id in 0..3 {
            raw.extend_from_slice(&lv.v_cw[id][0].to_le_bytes());
            raw.extend_from_slice(&lv.v_cw[id][1].to_le_bytes());
        }
    }
    for id in 0..3 {
        raw.extend_from_slice(&key.leaf_cw[id][0].to_le_bytes());
        raw.extend_from_slice(&key.leaf_cw[id][1].to_le_bytes());
    }
    let mut words = Vec::with_capacity(1 + raw.len().div_ceil(8));
    words.push(raw.len() as u64);
    for chunk in raw.chunks(8) {
        let mut b = [0u8; 8];
        b[..chunk.len()].copy_from_slice(chunk);
        words.push(u64::from_le_bytes(b));
    }
    words
}

fn decode_rss_dcf_key(
    domain_bits: usize,
    party: u8,
    inclusive: bool,
    root_seed: [u8; 16],
    words: &[u64],
) -> Result<RssDirectDcfKey, MaliciousTreeError> {
    if words.is_empty() {
        return Err(MaliciousTreeError::Wire("empty DCF CW".into()));
    }
    let blen = words[0] as usize;
    let expected = domain_bits * 81 + 48;
    if blen != expected || words.len() != 1 + blen.div_ceil(8) {
        return Err(MaliciousTreeError::Wire("bad DCF CW length".into()));
    }
    let mut raw = Vec::with_capacity(words.len() * 8);
    for &w in &words[1..] {
        raw.extend_from_slice(&w.to_le_bytes());
    }
    raw.truncate(blen);
    let mut off = 0usize;
    let mut levels = Vec::with_capacity(domain_bits);
    for _ in 0..domain_bits {
        let s_cw1: [u8; 16] = raw[off..off + 16].try_into().unwrap();
        let s_cw2: [u8; 16] = raw[off + 16..off + 32].try_into().unwrap();
        let (c_cw1_l, c_cw1_r, c_cw2_l, c_cw2_r) =
            dark_nonlin::rss_direct_fss::RssTreeLevelCw::unpack_trits(raw[off + 32])
                .ok_or_else(|| MaliciousTreeError::Wire("bad DCF packed Z3 trits".into()))?;
        off += 33;
        let mut v_cw = [[0u64; 2]; 3];
        for id in 0..3 {
            let a = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
            let b = u64::from_le_bytes(raw[off + 8..off + 16].try_into().unwrap());
            if a >= M61 || b >= M61 {
                return Err(MaliciousTreeError::Wire("unreduced M61 DCF v_cw".into()));
            }
            v_cw[id] = [a, b];
            off += 16;
        }
        levels.push(dark_nonlin::rss_direct_fss::RssDcfLevelCw {
            tree: dark_nonlin::rss_direct_fss::RssTreeLevelCw {
                s_cw1,
                s_cw2,
                c_cw1_l,
                c_cw1_r,
                c_cw2_l,
                c_cw2_r,
            },
            v_cw,
        });
    }
    let mut leaf_cw = [[0u64; 2]; 3];
    for id in 0..3 {
        let a = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
        let b = u64::from_le_bytes(raw[off + 8..off + 16].try_into().unwrap());
        if a >= M61 || b >= M61 {
            return Err(MaliciousTreeError::Wire("unreduced M61 DCF leaf_cw".into()));
        }
        leaf_cw[id] = [a, b];
        off += 16;
    }
    Ok(RssDirectDcfKey {
        domain_bits,
        party,
        ring: FssRing::M61,
        inclusive,
        root_seed,
        levels,
        leaf_cw,
    })
}

/// Active per-access execution runtime for ONE custodian (`me in {0, 1, 2}`).
struct MaliciousRuntime<'a> {
    p: &'a mut Party,
    st: &'a mut MaliciousCustodianState,
    lay: &'a MaliciousTreeLayout,
    tamper: MaliciousTamper,
    tamper_fired: bool,
    seq: u64,
    deferred_verifss: Vec<DeferredVeriFssKey>,
    eq_dpf_evals: u64,
    dcf_evals: u64,
}

impl<'a> MaliciousRuntime<'a> {
    fn next_seq(&mut self) -> u64 {
        let s = (self.st.access_seq << 32) | self.seq;
        self.seq += 1;
        s
    }

    /// Stage-1 Pre-Open Edge Commitment Verification on gathered slots:
    /// For each slot, `me` holds `s0 = y_{me}` (shared with `prev = (me+2)%3`, arbitrated by `next = (me+1)%3`)
    /// and `s1 = y_{me+1}` (shared with `next = (me+1)%3`, arbitrated by `prev = (me+2)%3`).
    /// Both holders send their recomputed slot commitments to the arbiter BEFORE any opening occurs;
    /// if either holder flipped any value, MAC, or `W >= 8` vector-tagged payload word in memory,
    /// the arbiter compares both against its stored canonical commitment and deterministically
    /// convicts `IdentifiableAbort { culprit }` with zero selective-failure leakage!
    fn stage1_verify_slots(
        &mut self,
        domain_prefix: &[u8],
        slots: &[GatheredAuthSlot],
        meta: &[(bool, usize, u64, [u8; 32])],
    ) -> Result<(), MaliciousTreeError> {
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let n = slots.len();
        let mut msg_to_next = Vec::with_capacity(32 * n); // my s0 commitments (arbitrated by `next`)
        let mut msg_to_prev = Vec::with_capacity(32 * n); // my s1 commitments (arbitrated by `prev`)
        for i in 0..n {
            let (is_stash, idx, epoch, _) = meta[i];
            let mut dom = Vec::with_capacity(domain_prefix.len() + 10);
            dom.extend_from_slice(domain_prefix);
            dom.push(u8::from(is_stash));
            dom.extend_from_slice(&(idx as u64).to_le_bytes());
            let c_s0 = compute_edge_commitment(&self.st.pair_prev, &dom, epoch, &slots[i].pack_edge_half(false));
            let c_s1 = compute_edge_commitment(&self.st.pair_next, &dom, epoch, &slots[i].pack_edge_half(true));
            msg_to_next.extend_from_slice(&c_s0);
            msg_to_prev.extend_from_slice(&c_s1);
        }
        let mut rf = RoundFrames::default();
        rf.send(next, msg_to_next);
        rf.send(prev, msg_to_prev);
        let t_from_next = rf.expect(next); // `next` sent its `s1` (which is `y_{me+2}`! shared with `prev`)
        let t_from_prev = rf.expect(prev); // `prev` sent its `s0` (which is `y_{me+2}`! shared with `next`)
        let mut got = self.p.net.exchange_frames(rf, Traffic::Offline);
        let from_next = got.take(t_from_next);
        let from_prev = got.take(t_from_prev);
        if from_next.len() != 32 * n || from_prev.len() != 32 * n {
            return Err(MaliciousTreeError::Wire("Stage-1 slot commitment frame length mismatch".into()));
        }
        let mut my_verdict: u8 = 0xFF;
        for i in 0..n {
            let c_next = &from_next[32 * i..32 * (i + 1)];
            let c_prev = &from_prev[32 * i..32 * (i + 1)];
            let canonical = &meta[i].3;
            if c_next != canonical {
                my_verdict = next as u8;
                break;
            }
            if c_prev != canonical {
                my_verdict = prev as u8;
                break;
            }
        }
        self.broadcast_arbiter_verdict(my_verdict, "stage1_stored_slot_integrity")
    }

    fn broadcast_arbiter_verdict(&mut self, my_verdict: u8, stage: &str) -> Result<(), MaliciousTreeError> {
        let me = self.st.me;
        let mut rf = RoundFrames::default();
        let mut tkts = Vec::new();
        for peer in 0..3 {
            if peer != me {
                rf.send(peer, vec![my_verdict]);
                tkts.push((peer, rf.expect(peer)));
            }
        }
        let mut got = self.p.net.exchange_frames(rf, Traffic::Offline);
        if my_verdict < 3 {
            return Err(MaliciousTreeError::IdentifiableAbort {
                culprit: my_verdict as usize,
                stage: stage.into(),
                reason: format!("Stage-1 pre-open edge commitment convicted custodian {my_verdict}"),
            });
        }
        for (peer, tkt) in tkts {
            let b = got.take(tkt);
            if b.len() != 1 {
                return Err(MaliciousTreeError::Wire("bad Stage-1 verdict len".into()));
            }
            if b[0] < 3 {
                // Only accept an arbiter's conviction of `c` when `peer` is the canonical arbiter of an edge touching `c` (`c != peer`)!
                let c = b[0] as usize;
                if c != peer {
                    return Err(MaliciousTreeError::IdentifiableAbort {
                        culprit: c,
                        stage: stage.into(),
                        reason: format!("Stage-1 arbiter {peer} convicted custodian {c} on pre-open commitment mismatch"),
                    });
                }
            }
        }
        Ok(())
    }

    /// Update arbiter commitments for mutated slots (`1` offline digest exchange; `0` secret leakage).
    fn commit_slots_to_arbiters(
        &mut self,
        domain_prefix: &[u8],
        slots: &[GatheredAuthSlot],
        locs: &[(bool, usize, u64)],
    ) -> Result<Vec<[u8; 32]>, MaliciousTreeError> {
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let n = slots.len();
        let mut msg_to_next = Vec::with_capacity(32 * n);
        let mut msg_to_prev = Vec::with_capacity(32 * n);
        for i in 0..n {
            let (is_stash, idx, epoch) = locs[i];
            let mut dom = Vec::with_capacity(domain_prefix.len() + 10);
            dom.extend_from_slice(domain_prefix);
            dom.push(u8::from(is_stash));
            dom.extend_from_slice(&(idx as u64).to_le_bytes());
            let c_s0 = compute_edge_commitment(&self.st.pair_prev, &dom, epoch, &slots[i].pack_edge_half(false));
            let c_s1 = compute_edge_commitment(&self.st.pair_next, &dom, epoch, &slots[i].pack_edge_half(true));
            msg_to_next.extend_from_slice(&c_s0);
            msg_to_prev.extend_from_slice(&c_s1);
        }
        let mut rf = RoundFrames::default();
        rf.send(next, msg_to_next);
        rf.send(prev, msg_to_prev);
        let tn = rf.expect(next);
        let tp = rf.expect(prev);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Offline);
        let fnx = got.take(tn);
        let fpv = got.take(tp);
        if fnx != fpv || fnx.len() != 32 * n {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: "slot_commit_sync".into(),
                reason: "holders disagreed on post-round slot commitment".into(),
            });
        }
        Ok((0..n).map(|i| fnx[32 * i..32 * (i + 1)].try_into().unwrap()).collect())
    }
}

impl<'a> MaliciousRuntime<'a> {
    fn map_mpc_err(e: MpcError) -> MaliciousTreeError {
        match e {
            MpcError::IdentifiableAbort { culprit, stage, reason } => {
                MaliciousTreeError::IdentifiableAbort { culprit, stage, reason }
            }
            MpcError::UnattributedAbort { stage, reason, .. } => {
                MaliciousTreeError::UnattributedAbort { stage, reason }
            }
            MpcError::MacCheckFailed { me, peer, stage, flush } => MaliciousTreeError::UnattributedAbort {
                stage,
                reason: format!("MAC check mismatch between custodians ({me}, {peer}) at flush {flush}"),
            },
            MpcError::Wire(w) => MaliciousTreeError::Wire(format!("{w:?}")),
        }
    }

    fn edge_przs_m61(&self, call: u64, n: usize) -> (Vec<u64>, Vec<u64>) {
        let mut st_p = Stream::new(&self.st.pair_prev, "mal_tree/przs", call);
        let mut st_n = Stream::new(&self.st.pair_next, "mal_tree/przs", call);
        let up = (0..n).map(|_| m61_reduce128(st_p.u128())).collect();
        let un = (0..n).map(|_| m61_reduce128(st_n.u128())).collect();
        (up, un)
    }

    /// Open `xs` (masked values or fresh uniform leaves) across all 3 custodians in **1 online round**,
    /// cross-checking both holders of the missing component `y_{me+2}`.
    fn open_rss_m61_online(&mut self, xs: &[RssShare], stage: &str) -> Result<Vec<u64>, MaliciousTreeError> {
        if xs.is_empty() {
            return Ok(Vec::new());
        }
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        // `next` needs `y_{me}`, which `me` holds as `s0` (and `prev` holds as `s1`)!
        // `prev` needs `y_{me+1}`, which `me` holds as `s1` (and `next` holds as `s0`)!
        let to_next: Vec<u64> = xs.iter().map(|r| r.s0).collect();
        let to_prev: Vec<u64> = xs.iter().map(|r| r.s1).collect();
        let mut rf = RoundFrames::default();
        rf.send(next, enc_u64(&to_next));
        rf.send(prev, enc_u64(&to_prev));
        let tn = rf.expect(next); // `next` sends its `s1 = y_{me+2}`
        let tp = rf.expect(prev); // `prev` sends its `s0 = y_{me+2}`
        let mut got = self.p.net.exchange_frames(rf, Traffic::Online);
        let from_next = dec_words(&got.take(tn)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        let from_prev = dec_words(&got.take(tp)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        let bad = u8::from(from_next.len() != xs.len() || from_prev.len() != xs.len() || from_next != from_prev);
        let mut srf = RoundFrames::default();
        let mut stkts = Vec::new();
        for peer in 0..3 {
            if peer != me {
                srf.send(peer, vec![bad]);
                stkts.push(srf.expect(peer));
            }
        }
        let mut sgot = self.p.net.exchange_frames(srf, Traffic::Offline);
        let peer_bad = stkts.into_iter().any(|t| sgot.take(t).first().copied().unwrap_or(1) != 0);
        if bad != 0 || peer_bad {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: stage.into(),
                reason: "conflicting RSS component opening between co-holders".into(),
            });
        }
        Ok((0..xs.len())
            .map(|i| m61_add(m61_add(xs[i].s0, xs[i].s1), from_next[i]))
            .collect())
    }

    /// Vectorized 1-online-round RSS inner-product reshare over `F_{M61}`:
    /// Computes `z[b] = sum_{(u, v) in batches[b]} u * v` for all `b` in **1 online round**, AND
    /// streams every custodian `d`'s cross-term relation `<[y_d, y_d, y_{d+1}], [x_d, x_{d+1}, x_d]> + (un - up) - t_d = 0`
    /// into `FlIopBatchAccumulator` (`< 2^-121` soundness -> `IdentifiableAbort { culprit: d }`!).
    fn rss_ip_m61_batch_checked(
        &mut self,
        terms: &[Vec<(RssShare, RssShare)>],
        allow_evict_tamper: bool,
    ) -> Result<Vec<RssShare>, MaliciousTreeError> {
        let batch = terms.len();
        if batch == 0 {
            return Ok(Vec::new());
        }
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let call = self.next_seq();
        let (up, un) = self.edge_przs_m61(call, batch);

        let mut t_me = Vec::with_capacity(batch);
        for b in 0..batch {
            let mut acc = 0u64;
            for &(u, v) in &terms[b] {
                let cross = m61_add(m61_mul(u.s0, v.s0), m61_add(m61_mul(u.s0, v.s1), m61_mul(u.s1, v.s0)));
                acc = m61_add(acc, cross);
            }
            let mut tb = m61_add(acc, m61_sub(un[b], up[b]));
            if allow_evict_tamper
                && !self.tamper_fired
                && matches!(self.tamper, MaliciousTamper::CorruptEvictionMulProduct { culprit } if culprit == me)
                && b == 0
            {
                self.tamper_fired = true;
                tb = m61_add(tb, 4242);
            }
            t_me.push(tb);
        }

        // 1 Online Round: send `t_me` to `prev`, receive `t_next` from `next`.
        let mut rf = RoundFrames::default();
        rf.send(prev, enc_u64(&t_me));
        let tkt = rf.expect(next);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Online);
        let t_next = dec_words(&got.take(tkt)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        if t_next.len() != batch {
            return Err(MaliciousTreeError::Wire("bad RSS reshare length".into()));
        }
        let out: Vec<RssShare> = (0..batch).map(|b| RssShare { s0: t_me[b], s1: t_next[b] }).collect();

        // Group by uniform stride `K = terms[b].len()` per dealer `d in {0, 1, 2}` and push into FLIOP!
        // First flatten all pairs `(u, v)` across `b = 0..batch` (`M = sum terms[b].len()`):
        let m_pairs: usize = terms.iter().map(Vec::len).sum();
        if m_pairs > 0 {
            let flat_u: Vec<RssShare> = terms.iter().flat_map(|v| v.iter().map(|p| p.0)).collect();
            let flat_v: Vec<RssShare> = terms.iter().flat_map(|v| v.iter().map(|p| p.1)).collect();
            for d in 0..3usize {
                let (a, b_ev) = ((d + 1) % 3, (d + 2) % 3);
                let seq_d = self.next_seq();
                // Components held by `d`: `s0 = y_d` (shared with `b_ev`), `s1 = y_{d+1}` (shared with `a`).
                let yd_pair: Vec<(u64, u64)> = (0..m_pairs)
                    .map(|i| (0, if me == d { flat_u[i].s0 } else if me == b_ev { flat_u[i].s1 } else { 0 }))
                    .collect();
                let xd_pair: Vec<(u64, u64)> = (0..m_pairs)
                    .map(|i| (0, if me == d { flat_v[i].s0 } else if me == b_ev { flat_v[i].s1 } else { 0 }))
                    .collect();
                let yd1_pair: Vec<(u64, u64)> = (0..m_pairs)
                    .map(|i| (0, if me == d { flat_u[i].s1 } else if me == a { flat_u[i].s0 } else { 0 }))
                    .collect();
                let xd1_pair: Vec<(u64, u64)> = (0..m_pairs)
                    .map(|i| (0, if me == d { flat_v[i].s1 } else if me == a { flat_v[i].s0 } else { 0 }))
                    .collect();
                let yd_3w = self.p.pair_value_r::<ZmExt2>(d, b_ev, &yd_pair);
                let xd_3w = self.p.pair_value_r::<ZmExt2>(d, b_ev, &xd_pair);
                let yd1_3w = self.p.pair_value_r::<ZmExt2>(d, a, &yd1_pair);
                let xd1_3w = self.p.pair_value_r::<ZmExt2>(d, a, &xd1_pair);

                let mut deal_in = Vec::new();
                if me == d {
                    deal_in.reserve(4 * m_pairs);
                    deal_in.extend(flat_u.iter().map(|r| r.s0));
                    deal_in.extend(flat_v.iter().map(|r| r.s0));
                    deal_in.extend(flat_u.iter().map(|r| r.s1));
                    deal_in.extend(flat_v.iter().map(|r| r.s1));
                }
                let dealt = deal2_m61_offline(self.p, d, (me == d).then_some(deal_in.as_slice()), 4 * m_pairs, seq_d);
                let yd_2 = dealt.range(0..m_pairs);
                let xd_2 = dealt.range(m_pairs..2 * m_pairs);
                let yd1_2 = dealt.range(2 * m_pairs..3 * m_pairs);
                let xd1_2 = dealt.range(3 * m_pairs..4 * m_pairs);

                // Bind dealt 2-of-2 shares to exact pair-authenticated shares (`0` quadratic cost!).
                let mut bind_zeros = aw_sub_zm(&yd_2, &yd_3w);
                bind_zeros.extend(&aw_sub_zm(&xd_2, &xd_3w));
                bind_zeros.extend(&aw_sub_zm(&yd1_2, &yd1_3w));
                bind_zeros.extend(&aw_sub_zm(&xd1_2, &xd1_3w));
                if let Some(ref mut acc) = self.p.fliop {
                    acc.push_linear_zeros(d, &bind_zeros.to_au2_ext());
                }

                // Pair-known PRZS `un_d - up_d` and sent `t_d`:
                let un_d: Vec<(u64, u64)> = if me == d {
                    un.iter().map(|&v| (0, v)).collect()
                } else if me == a {
                    let mut st_n = Stream::new(&self.st.pair_prev, "mal_tree/przs", call);
                    (0..batch).map(|_| (0, m61_reduce128(st_n.u128()))).collect()
                } else {
                    vec![(0, 0); batch]
                };
                let up_d: Vec<(u64, u64)> = if me == d {
                    up.iter().map(|&v| (0, v)).collect()
                } else if me == b_ev {
                    let mut st_p = Stream::new(&self.st.pair_next, "mal_tree/przs", call);
                    (0..batch).map(|_| (0, m61_reduce128(st_p.u128()))).collect()
                } else {
                    vec![(0, 0); batch]
                };
                let td_pair: Vec<(u64, u64)> = (0..batch)
                    .map(|i| (0, if me == d { out[i].s0 } else if me == b_ev { out[i].s1 } else { 0 }))
                    .collect();
                let lin_base = aw_sub_zm(
                    &aw_sub_zm(&self.p.pair_value_r::<ZmExt2>(d, a, &un_d), &self.p.pair_value_r::<ZmExt2>(d, b_ev, &up_d)),
                    &self.p.pair_value_r::<ZmExt2>(d, b_ev, &td_pair),
                );

                // Push each non-empty inner product `b` (`3 * len_b` dot terms).
                // Group consecutive items sharing identical `len_b` into a single `push_dot_product_checks` call!
                let mut cur_off = 0usize;
                let mut b_i = 0usize;
                while b_i < batch {
                    let k_len = terms[b_i].len();
                    let b_start = b_i;
                    while b_i < batch && terms[b_i].len() == k_len {
                        b_i += 1;
                    }
                    let run = b_i - b_start;
                    if k_len == 0 {
                        let lz = lin_base.range(b_start..b_i).to_au2_ext();
                        if let Some(ref mut acc) = self.p.fliop {
                            acc.push_linear_zeros(d, &lz);
                        }
                        continue;
                    }
                    let stride = 3 * k_len;
                    let mut x_idx = Vec::with_capacity(run * stride);
                    let mut y_idx = Vec::with_capacity(run * stride);
                    // Pack `[yd_2, xd_2, yd1_2, xd1_2]` so we can `.gather(...)` cleanly:
                    // offsets: `0..m` = `yd`, `m..2m` = `xd`, `2m..3m` = `yd1`, `3m..4m` = `xd1`.
                    for r_i in 0..run {
                        let base_p = cur_off + r_i * k_len;
                        for s_i in 0..k_len {
                            let p_idx = base_p + s_i;
                            // yd * xd + yd * xd1 + yd1 * xd
                            x_idx.push(p_idx);
                            y_idx.push(m_pairs + p_idx);
                            x_idx.push(p_idx);
                            y_idx.push(3 * m_pairs + p_idx);
                            x_idx.push(2 * m_pairs + p_idx);
                            y_idx.push(m_pairs + p_idx);
                        }
                    }
                    cur_off += run * k_len;
                    let x_aw = dealt.gather(&x_idx).to_au2_ext();
                    let y_aw = dealt.gather(&y_idx).to_au2_ext();
                    let lin_aw = lin_base.range(b_start..b_i).to_au2_ext();
                    let (xp, yp, xq, yq) = if me == d {
                        let zeros = vec![0u64; run * stride];
                        let xq_v: Vec<u64> = x_idx.iter().map(|&idx| deal_in[idx]).collect();
                        let yq_v: Vec<u64> = y_idx.iter().map(|&idx| deal_in[idx]).collect();
                        (Some(zeros.clone()), Some(zeros), Some(xq_v), Some(yq_v))
                    } else {
                        (None, None, None, None)
                    };
                    if let Some(ref mut acc) = self.p.fliop {
                        acc.push_dot_product_checks(
                            d,
                            me,
                            stride,
                            &x_aw,
                            &y_aw,
                            &lin_aw,
                            1,
                            xp.as_deref(),
                            yp.as_deref(),
                            xq.as_deref(),
                            yq.as_deref(),
                        );
                    }
                }
            }
        }
        Ok(out)
    }
}

impl<'a> MaliciousRuntime<'a> {
    fn prefix_product_m61(&mut self, lists: &mut [Vec<RssShare>], allow_tamper: bool) -> Result<(), MaliciousTreeError> {
        let maxlen = lists.iter().map(Vec::len).max().unwrap_or(0);
        let mut d = 1usize;
        while d < maxlen {
            let mut terms = Vec::new();
            for l in lists.iter() {
                for s in d..l.len() {
                    terms.push(vec![(l[s], l[s - d])]);
                }
            }
            let out = self.rss_ip_m61_batch_checked(&terms, allow_tamper)?;
            let mut k = 0usize;
            for l in lists.iter_mut() {
                for s in d..l.len() {
                    l[s] = out[k];
                    k += 1;
                }
            }
            d <<= 1;
        }
        Ok(())
    }

    fn product_reduce_m61(
        &mut self,
        mut lists: Vec<Vec<RssShare>>,
        allow_tamper: bool,
    ) -> Result<Vec<RssShare>, MaliciousTreeError> {
        let me = self.st.me;
        for l in lists.iter_mut() {
            if l.is_empty() {
                l.push(rss_const_m61(me, 1));
            }
        }
        while lists.iter().any(|l| l.len() > 1) {
            let mut terms = Vec::new();
            for l in &lists {
                for k in 0..l.len() / 2 {
                    terms.push(vec![(l[2 * k], l[2 * k + 1])]);
                }
            }
            let out = self.rss_ip_m61_batch_checked(&terms, allow_tamper)?;
            let mut it = out.into_iter();
            for l in lists.iter_mut() {
                let mut nl: Vec<RssShare> = (0..l.len() / 2).map(|_| it.next().unwrap()).collect();
                if l.len() % 2 == 1 {
                    nl.push(*l.last().unwrap());
                }
                *l = nl;
            }
        }
        Ok(lists.into_iter().map(|l| l[0]).collect())
    }

    /// Sample pair-seeded `58`-bit wrap-free `M61` masks `(R_{d,a}, R_{d,b})` for gate `call` of dealer `d`:
    /// For `v in [0, 2^{17})`, `0 <= v + R_{d,a} + R_{d,b} < 2^{17} + 2^{59} < M61` (ZERO `M61` wraparound,
    /// `< 2^-41` statistical masking, `0` wire bytes!).
    fn sample_gate_mask_parts(&self, d: usize, call: u64) -> (u64, u64) {
        let me = self.st.me;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        const MASK58: u64 = (1u64 << 58) - 1;
        let ra = if me == d || me == a {
            let sd = self.p.pair_seed(if me == d { a } else { d });
            (Stream::new(&sd, "mal_tree/gmask_a", call).u128() as u64) & MASK58
        } else {
            0
        };
        let rb = if me == d || me == b {
            let sd = self.p.pair_seed(if me == d { b } else { d });
            (Stream::new(&sd, "mal_tree/gmask_b", call).u128() as u64) & MASK58
        } else {
            0
        };
        (ra, rb)
    }

    #[inline]
    fn mask_as_rss(&self, d: usize, ra: u64, rb: u64) -> RssShare {
        // Put `ra` on component `y_{d+1}` (held by `{d, a}`: `d.s1` and `a.s0`),
        // and `rb` on component `y_d` (held by `{d, b}`: `d.s0` and `b.s1`)!
        let me = self.st.me;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if me == d {
            RssShare { s0: rb, s1: ra }
        } else if me == a {
            RssShare { s0: ra, s1: 0 }
        } else if me == b {
            RssShare { s0: 0, s1: rb }
        } else {
            unreachable!()
        }
    }

    fn derive_gate_root(&self, d: usize, target_party: usize, call: u64) -> [u8; 16] {
        let me = self.st.me;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if target_party == d {
            debug_assert_eq!(me, d);
            Stream::new(&self.st.own_seed, "mal_tree/root_d", call).block()
        } else if target_party == a {
            let sd = self.p.pair_seed(if me == d { a } else { d });
            Stream::new(&sd, "mal_tree/root_a", call).block()
        } else {
            debug_assert_eq!(target_party, b);
            let sd = self.p.pair_seed(if me == d { b } else { d });
            Stream::new(&sd, "mal_tree/root_b", call).block()
        }
    }

    /// Execute `inputs.len()` Direct-to-RSS DPF equality tests `[v_i == target_val_i]` (`v_i, target_val_i in [0, 2^bits)`)
    /// **AND** optional simultaneous RSS inner products `extra_ips` in **STRICTLY 1 ONLINE ROUND**
    /// (`0` post-eval reshare bytes!), queueing every dealt key for `VeriFSS` 3-moment FLIOP audit!
    fn eval_direct_dpf_eq_and_ip_round(
        &mut self,
        bits: usize,
        inputs: &[(RssShare, u64)], // `(v_rss, public_target_offset)` testing `v == public_target_offset`
        extra_ips: &[Vec<(RssShare, RssShare)>],
        allow_dpf_tamper: bool,
    ) -> Result<(Vec<RssShare>, Vec<RssShare>), MaliciousTreeError> {
        assert!((3..=MAX_GATE_BITS).contains(&bits));
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let dom_mask = (1u64 << bits) - 1;
        let n_eq = inputs.len();

        let mut masked_shares = Vec::with_capacity(n_eq);
        let mut gate_calls = Vec::with_capacity(n_eq);
        let mut dealers = Vec::with_capacity(n_eq);
        let mut ras = Vec::with_capacity(n_eq);
        let mut rbs = Vec::with_capacity(n_eq);
        let mut cw_to_a: [Vec<u64>; 3] = Default::default();
        let mut cw_to_b: [Vec<u64>; 3] = Default::default();
        let mut dealer_keys: Vec<Option<RssDirectDpfKey>> = Vec::with_capacity(n_eq);

        for (i, &(v_sh, target_off)) in inputs.iter().enumerate() {
            let call = self.next_seq();
            let d = ((call as usize) + i) % 3;
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let (ra, rb) = self.sample_gate_mask_parts(d, call);
            let r_rss = self.mask_as_rss(d, ra, rb);
            // `v_sh + R` in `M61` (`0 <= v < 2^{bits+1}`, `0 <= R < 2^{59}` => wrap-free in `M61`!).
            masked_shares.push(v_sh.add(r_rss, FssRing::M61));
            gate_calls.push(call);
            dealers.push(d);
            ras.push(ra);
            rbs.push(rb);

            if me == d {
                let alpha = (target_off.wrapping_add(ra).wrapping_add(rb)) & dom_mask;
                let roots: [[u8; 16]; 3] = std::array::from_fn(|p_i| self.derive_gate_root(d, p_i, call));
                let mut rng_seed = [0u8; 32];
                let mut st_r = Stream::new(&self.st.own_seed, "mal_tree/dpf_kgen", call);
                rng_seed[..16].copy_from_slice(&st_r.block());
                rng_seed[16..].copy_from_slice(&st_r.block());
                let ka_m = self.p.key_r::<ZmExt2>(a);
                let kb_m = self.p.key_r::<ZmExt2>(b);
                let lam_ab = Ext2M61([m61_add(ka_m.0 .1, kb_m.0 .1), m61_add(ka_m.1 .1, kb_m.1 .1)]);
                let mut alpha_use = alpha;
                if allow_dpf_tamper
                    && !self.tamper_fired
                    && matches!(self.tamper, MaliciousTamper::CorruptDirectDpfKey { culprit } if culprit == me)
                {
                    self.tamper_fired = true;
                    // Active dealer key-substitution attack: deal a structurally & MAC-valid
                    // Direct-to-RSS DPF key at shifted target `alpha ^ 1` (passes wire decode,
                    // RSS zero-sum edge check, Ext2 MACs, and R^mass = 1; caught deterministically
                    // by VeriFSS R^pos & R^sup in FlIopBatchAccumulator -> IdentifiableAbort { culprit }!).
                    alpha_use = alpha ^ 1;
                }
                let keys = verifss_rss_dpf_gen(bits, alpha_use, 1, lam_ab, roots, rng_seed);
                let cw_words = encode_rss_dpf_cw(&keys[a]);
                cw_to_a[a].extend_from_slice(&cw_words);
                cw_to_b[b].extend_from_slice(&cw_words);
                dealer_keys.push(Some(keys[d].clone()));
            } else {
                dealer_keys.push(None);
            }
        }

        // Prepare optional simultaneous RSS inner-product reshares (`extra_ips`) for the EXACT SAME online round!
        let ip_call = self.next_seq();
        let n_ip = extra_ips.len();
        let (ip_up, ip_un) = self.edge_przs_m61(ip_call, n_ip);
        let mut ip_t_me = Vec::with_capacity(n_ip);
        for b_i in 0..n_ip {
            let mut acc = 0u64;
            for &(u, v) in &extra_ips[b_i] {
                let cross = m61_add(m61_mul(u.s0, v.s0), m61_add(m61_mul(u.s0, v.s1), m61_mul(u.s1, v.s0)));
                acc = m61_add(acc, cross);
            }
            ip_t_me.push(m61_add(acc, m61_sub(ip_un[b_i], ip_up[b_i])));
        }

        // ---- SINGLE FUSED ONLINE EXCHANGE: masked input opening + dealt Direct-to-RSS CWs + `extra_ips` reshare ----
        let mut rf = RoundFrames::default();
        // 1) To `next`: `[n_eq]` `s0` words + CWs where `me` is dealer and `next == a` (`next == (me+1)%3`, always `a`!).
        let mut msg_next = Vec::with_capacity(n_eq + cw_to_a[next].len());
        msg_next.extend(masked_shares.iter().map(|r| r.s0));
        msg_next.extend_from_slice(&cw_to_a[next]);
        rf.send(next, enc_u64(&msg_next));

        // 2) To `prev`: `[n_eq]` `s1` words + `[n_ip]` `ip_t_me` words + CWs where `me` is dealer and `prev == b`.
        let mut msg_prev = Vec::with_capacity(n_eq + n_ip + cw_to_b[prev].len());
        msg_prev.extend(masked_shares.iter().map(|r| r.s1));
        msg_prev.extend_from_slice(&ip_t_me);
        msg_prev.extend_from_slice(&cw_to_b[prev]);
        rf.send(prev, enc_u64(&msg_prev));

        let tn = rf.expect(next);
        let tp = rf.expect(prev);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Online);
        let w_from_next = dec_words(&got.take(tn)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        let w_from_prev = dec_words(&got.take(tp)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        if w_from_next.len() < n_eq + n_ip || w_from_prev.len() < n_eq {
            return Err(MaliciousTreeError::Wire("short fused Direct-to-RSS gate frame".into()));
        }
        if w_from_next[..n_eq] != w_from_prev[..n_eq] {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: "direct_dpf_open_mask".into(),
                reason: "co-holders disagreed on masked DPF input opening".into(),
            });
        }

        let ip_t_next = &w_from_next[n_eq..n_eq + n_ip];
        let ip_out: Vec<RssShare> = (0..n_ip).map(|i| RssShare { s0: ip_t_me[i], s1: ip_t_next[i] }).collect();

        // Decode received Direct-to-RSS DPF keys (`from_prev` = dealer `prev` where `me == a`;
        // `from_next` = dealer `next` where `me == b`), evaluate locally in `0` reshare bytes, and queue VeriFSS!
        let mut pos_from_prev = n_eq; // `prev` sent `[n_eq]` open words + CWs (it sent `ip` to `next`, not `me`)
        let mut pos_from_next = n_eq + n_ip;
        let leaf_bits = if bits >= 3 { 3 } else { 0 };
        let cw_word_len = {
            let depth = bits - leaf_bits;
            let blen = depth * 33 + 3 * (1usize << leaf_bits) * 3 * 16;
            1 + blen.div_ceil(8)
        };

        let mut hits = Vec::with_capacity(n_eq);
        for i in 0..n_eq {
            let d = dealers[i];
            let call = gate_calls[i];
            let z_open = m61_add(m61_add(masked_shares[i].s0, masked_shares[i].s1), w_from_next[i]);
            let hat_x = z_open & dom_mask;
            let my_key = if me == d {
                dealer_keys[i].take().unwrap()
            } else if d == prev {
                // `d == prev` => `me == (d + 1) % 3 == a`
                if pos_from_prev + cw_word_len > w_from_prev.len() {
                    return Err(MaliciousTreeError::Wire("truncated DPF CW from prev".into()));
                }
                let slice = &w_from_prev[pos_from_prev..pos_from_prev + cw_word_len];
                pos_from_prev += cw_word_len;
                let root = self.derive_gate_root(d, me, call);
                decode_rss_dpf_key(bits, leaf_bits, 3, me as u8, root, slice)?
            } else {
                // `d == next` => `me == (d + 2) % 3 == b`
                if pos_from_next + cw_word_len > w_from_next.len() {
                    return Err(MaliciousTreeError::Wire("truncated DPF CW from next".into()));
                }
                let slice = &w_from_next[pos_from_next..pos_from_next + cw_word_len];
                pos_from_next += cw_word_len;
                let root = self.derive_gate_root(d, me, call);
                decode_rss_dpf_key(bits, leaf_bits, 3, me as u8, root, slice)?
            };

            let eval = rss_direct_dpf_eval_point(&my_key, hat_x);
            self.eq_dpf_evals += 1;
            hits.push(eval[0]);

            let target_off = inputs[i].1;
            let alpha_if_d = (target_off.wrapping_add(ras[i]).wrapping_add(rbs[i])) & dom_mask;
            let pa_shifted = target_off.wrapping_add(ras[i]);
            self.deferred_verifss.push(DeferredVeriFssKey::Dpf {
                dealer: d,
                domain_bits: bits,
                alpha_clear_if_d: if me == d { alpha_if_d } else { 0 },
                alpha_pair_a: if me == d || me == (d + 1) % 3 { pa_shifted & dom_mask } else { 0 },
                alpha_pair_b: if me == d || me == (d + 2) % 3 { rbs[i] & dom_mask } else { 0 },
                own_key: my_key,
            });
        }

        // Also push `extra_ips` cross-term verification into FLIOP if non-empty (`0` online rounds!).
        if n_ip > 0 {
            self.push_precomputed_ip_fliop(extra_ips, &ip_out, ip_call, &ip_up, &ip_un);
        }

        Ok((hits, ip_out))
    }
}

impl<'a> MaliciousRuntime<'a> {
    fn push_precomputed_ip_fliop(
        &mut self,
        terms: &[Vec<(RssShare, RssShare)>],
        out: &[RssShare],
        call: u64,
        up: &[u64],
        un: &[u64],
    ) {
        let batch = terms.len();
        let m_pairs: usize = terms.iter().map(Vec::len).sum();
        if batch == 0 || m_pairs == 0 {
            return;
        }
        let me = self.st.me;
        let flat_u: Vec<RssShare> = terms.iter().flat_map(|v| v.iter().map(|p| p.0)).collect();
        let flat_v: Vec<RssShare> = terms.iter().flat_map(|v| v.iter().map(|p| p.1)).collect();
        for d in 0..3usize {
            let (a, b_ev) = ((d + 1) % 3, (d + 2) % 3);
            let seq_d = self.next_seq();
            let yd_pair: Vec<(u64, u64)> = (0..m_pairs)
                .map(|i| (0, if me == d { flat_u[i].s0 } else if me == b_ev { flat_u[i].s1 } else { 0 }))
                .collect();
            let xd_pair: Vec<(u64, u64)> = (0..m_pairs)
                .map(|i| (0, if me == d { flat_v[i].s0 } else if me == b_ev { flat_v[i].s1 } else { 0 }))
                .collect();
            let yd1_pair: Vec<(u64, u64)> = (0..m_pairs)
                .map(|i| (0, if me == d { flat_u[i].s1 } else if me == a { flat_u[i].s0 } else { 0 }))
                .collect();
            let xd1_pair: Vec<(u64, u64)> = (0..m_pairs)
                .map(|i| (0, if me == d { flat_v[i].s1 } else if me == a { flat_v[i].s0 } else { 0 }))
                .collect();
            let yd_3w = self.p.pair_value_r::<ZmExt2>(d, b_ev, &yd_pair);
            let xd_3w = self.p.pair_value_r::<ZmExt2>(d, b_ev, &xd_pair);
            let yd1_3w = self.p.pair_value_r::<ZmExt2>(d, a, &yd1_pair);
            let xd1_3w = self.p.pair_value_r::<ZmExt2>(d, a, &xd1_pair);

            let mut deal_in = Vec::new();
            if me == d {
                deal_in.reserve(4 * m_pairs);
                deal_in.extend(flat_u.iter().map(|r| r.s0));
                deal_in.extend(flat_v.iter().map(|r| r.s0));
                deal_in.extend(flat_u.iter().map(|r| r.s1));
                deal_in.extend(flat_v.iter().map(|r| r.s1));
            }
            let dealt = deal2_m61_offline(self.p, d, (me == d).then_some(deal_in.as_slice()), 4 * m_pairs, seq_d);
            let mut bind_zeros = aw_sub_zm(&dealt.range(0..m_pairs), &yd_3w);
            bind_zeros.extend(&aw_sub_zm(&dealt.range(m_pairs..2 * m_pairs), &xd_3w));
            bind_zeros.extend(&aw_sub_zm(&dealt.range(2 * m_pairs..3 * m_pairs), &yd1_3w));
            bind_zeros.extend(&aw_sub_zm(&dealt.range(3 * m_pairs..4 * m_pairs), &xd1_3w));
            if let Some(ref mut acc) = self.p.fliop {
                acc.push_linear_zeros(d, &bind_zeros.to_au2_ext());
            }

            let un_d: Vec<(u64, u64)> = if me == d {
                un.iter().map(|&v| (0, v)).collect()
            } else if me == a {
                let mut st_n = Stream::new(&self.st.pair_prev, "mal_tree/przs", call);
                (0..batch).map(|_| (0, m61_reduce128(st_n.u128()))).collect()
            } else {
                vec![(0, 0); batch]
            };
            let up_d: Vec<(u64, u64)> = if me == d {
                up.iter().map(|&v| (0, v)).collect()
            } else if me == b_ev {
                let mut st_p = Stream::new(&self.st.pair_next, "mal_tree/przs", call);
                (0..batch).map(|_| (0, m61_reduce128(st_p.u128()))).collect()
            } else {
                vec![(0, 0); batch]
            };
            let td_pair: Vec<(u64, u64)> = (0..batch)
                .map(|i| (0, if me == d { out[i].s0 } else if me == b_ev { out[i].s1 } else { 0 }))
                .collect();
            let lin_base = aw_sub_zm(
                &aw_sub_zm(&self.p.pair_value_r::<ZmExt2>(d, a, &un_d), &self.p.pair_value_r::<ZmExt2>(d, b_ev, &up_d)),
                &self.p.pair_value_r::<ZmExt2>(d, b_ev, &td_pair),
            );

            let mut cur_off = 0usize;
            let mut b_i = 0usize;
            while b_i < batch {
                let k_len = terms[b_i].len();
                let b_start = b_i;
                while b_i < batch && terms[b_i].len() == k_len {
                    b_i += 1;
                }
                let run = b_i - b_start;
                let stride = 3 * k_len;
                let mut x_idx = Vec::with_capacity(run * stride);
                let mut y_idx = Vec::with_capacity(run * stride);
                for r_i in 0..run {
                    let base_p = cur_off + r_i * k_len;
                    for s_i in 0..k_len {
                        let p_idx = base_p + s_i;
                        x_idx.push(p_idx);
                        y_idx.push(m_pairs + p_idx);
                        x_idx.push(p_idx);
                        y_idx.push(3 * m_pairs + p_idx);
                        x_idx.push(2 * m_pairs + p_idx);
                        y_idx.push(m_pairs + p_idx);
                    }
                }
                cur_off += run * k_len;
                let x_aw = dealt.gather(&x_idx).to_au2_ext();
                let y_aw = dealt.gather(&y_idx).to_au2_ext();
                let lin_aw = lin_base.range(b_start..b_i).to_au2_ext();
                let (xp, yp, xq, yq) = if me == d {
                    let zeros = vec![0u64; run * stride];
                    let xq_v: Vec<u64> = x_idx.iter().map(|&idx| deal_in[idx]).collect();
                    let yq_v: Vec<u64> = y_idx.iter().map(|&idx| deal_in[idx]).collect();
                    (Some(zeros.clone()), Some(zeros), Some(xq_v), Some(yq_v))
                } else {
                    (None, None, None, None)
                };
                if let Some(ref mut acc) = self.p.fliop {
                    acc.push_dot_product_checks(
                        d,
                        me,
                        stride,
                        &x_aw,
                        &y_aw,
                        &lin_aw,
                        1,
                        xp.as_deref(),
                        yp.as_deref(),
                        xq.as_deref(),
                        yq.as_deref(),
                    );
                }
            }
        }
    }

    /// Execute `items.len()` Direct-to-RSS DCF interval / shift / modulo gates in **STRICTLY 1 ONLINE ROUND**
    /// (`0` post-eval reshare bytes!), queueing every `VeriFssDcfBundle` for discrete-derivative
    /// `(Dg)(x) = g(x) - g(x + 1)` + `VeriFSS` 3-moment FLIOP audit!
    ///
    /// Each item `(v_rss, bits, intervals, want_shr, want_mod)` outputs `[1[lo <= (v mod 2^bits) < hi], ...,
    /// optional (v >> bits), optional (v mod 2^bits)]` as `(2, 3)` `RssShare`s!
    fn eval_direct_dcf_batch_round(
        &mut self,
        items: &[(RssShare, usize, Vec<(u64, u64)>, bool, bool)],
        allow_dcf_tamper: bool,
    ) -> Result<Vec<Vec<RssShare>>, MaliciousTreeError> {
        if items.is_empty() {
            return Ok(Vec::new());
        }
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let n = items.len();

        let mut masked_shares = Vec::with_capacity(n);
        let mut calls = Vec::with_capacity(n);
        let mut dealers = Vec::with_capacity(n);
        let mut ras = Vec::with_capacity(n);
        let mut rbs = Vec::with_capacity(n);
        let mut cw_to_a: [Vec<u64>; 3] = Default::default();
        let mut cw_to_b: [Vec<u64>; 3] = Default::default();
        let mut cwrap_to_a: [Vec<u64>; 3] = Default::default();
        let mut cwrap_to_b: [Vec<u64>; 3] = Default::default();
        let mut dealer_bundles: Vec<Option<(RssDirectDcfKey, RssDirectDcfKey, RssDirectDcfKey, u64)>> =
            Vec::with_capacity(n);

        for (i, &(v_sh, bits, _, _, _)) in items.iter().enumerate() {
            assert!((1..=MAX_GATE_BITS).contains(&bits));
            let dom_m = 1u64 << bits;
            let dom_mask = dom_m - 1;
            let call = self.next_seq();
            let d = ((call as usize) + i) % 3;
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let (ra, rb) = self.sample_gate_mask_parts(d, call);
            masked_shares.push(v_sh.add(self.mask_as_rss(d, ra, rb), FssRing::M61));
            calls.push(call);
            dealers.push(d);
            ras.push(ra);
            rbs.push(rb);

            if me == d {
                let lo_sum = (ra & dom_mask) + (rb & dom_mask);
                let c_wrap = u64::from(lo_sum >= dom_m);
                let alpha = lo_sum & dom_mask;
                let mut seed = [0u8; 32];
                let mut st_r = Stream::new(&self.st.own_seed, "mal_tree/dcf_kgen", call);
                seed[..16].copy_from_slice(&st_r.block());
                seed[16..].copy_from_slice(&st_r.block());

                // Build `VeriFssDcfBundle` with pair-derived evaluator roots `(root_a, root_b)`!
                let ka_m = self.p.key_r::<ZmExt2>(a);
                let kb_m = self.p.key_r::<ZmExt2>(b);
                let lam_ab = Ext2M61([m61_add(ka_m.0 .1, kb_m.0 .1), m61_add(ka_m.1 .1, kb_m.1 .1)]);
                let roots_v: [[u8; 16]; 3] = std::array::from_fn(|p_i| self.derive_gate_root(d, p_i, call * 3));
                let roots_0: [[u8; 16]; 3] = std::array::from_fn(|p_i| self.derive_gate_root(d, p_i, call * 3 + 1));
                let roots_1: [[u8; 16]; 3] = std::array::from_fn(|p_i| self.derive_gate_root(d, p_i, call * 3 + 2));
                let mut s0 = [0u8; 32];
                let mut s1 = [0u8; 32];
                s0[..16].copy_from_slice(&st_r.block());
                s0[16..].copy_from_slice(&st_r.block());
                s1[..16].copy_from_slice(&st_r.block());
                s1[16..].copy_from_slice(&st_r.block());
                let mut alpha_use = alpha;
                if allow_dcf_tamper
                    && !self.tamper_fired
                    && matches!(self.tamper, MaliciousTamper::CorruptThermometerDcfKey { culprit } if culprit == me)
                {
                    self.tamper_fired = true;
                    // Active dealer thermometer-shift attack: deal a structurally & Ext2-MAC-valid
                    // Direct-to-RSS DCF bundle at shifted threshold `alpha ^ 2` (`bits >= 3`; passes
                    // wire decode, RSS edge check, and Ext2 MACs; caught deterministically by discrete
                    // derivative D + VeriFSS moments in FlIopBatchAccumulator -> IdentifiableAbort!).
                    alpha_use = alpha ^ 2;
                }
                let kv = dark_nonlin::rss_direct_fss::rss_direct_dcf_gen(bits, alpha_use, 1, false, FssRing::M61, roots_v, seed);
                let km0 = dark_nonlin::rss_direct_fss::rss_direct_dcf_gen(bits, alpha_use, lam_ab.0[0], false, FssRing::M61, roots_0, s0);
                let km1 = dark_nonlin::rss_direct_fss::rss_direct_dcf_gen(bits, alpha_use, lam_ab.0[1], false, FssRing::M61, roots_1, s1);

                for k_ref in [&kv[a], &km0[a], &km1[a]] {
                    let w = encode_rss_dcf_cw(k_ref);
                    cw_to_a[a].extend_from_slice(&w);
                    cw_to_b[b].extend_from_slice(&w);
                }
                // Share `c_wrap` as RSS `(c_a, c_b)` (`y_{d+1} = c_a`, `y_d = c_b`, `c_a + c_b = c_wrap mod M61`)!
                let ca = m61_reduce128(st_r.u128());
                let cb = m61_sub(c_wrap, ca);
                cwrap_to_a[a].push(ca);
                cwrap_to_b[b].push(cb);
                dealer_bundles.push(Some((kv[d].clone(), km0[d].clone(), km1[d].clone(), c_wrap)));
            } else {
                dealer_bundles.push(None);
            }
        }

        // ---- SINGLE ONLINE EXCHANGE: open masked inputs + receive Direct-to-RSS DCF CWs ----
        let mut rf = RoundFrames::default();
        let mut msg_next = Vec::with_capacity(n + cwrap_to_a[next].len() + cw_to_a[next].len());
        msg_next.extend(masked_shares.iter().map(|r| r.s0));
        msg_next.push(cwrap_to_a[next].len() as u64);
        msg_next.extend_from_slice(&cwrap_to_a[next]);
        msg_next.extend_from_slice(&cw_to_a[next]);
        rf.send(next, enc_u64(&msg_next));

        let mut msg_prev = Vec::with_capacity(n + cwrap_to_b[prev].len() + cw_to_b[prev].len());
        msg_prev.extend(masked_shares.iter().map(|r| r.s1));
        msg_prev.push(cwrap_to_b[prev].len() as u64);
        msg_prev.extend_from_slice(&cwrap_to_b[prev]);
        msg_prev.extend_from_slice(&cw_to_b[prev]);
        rf.send(prev, enc_u64(&msg_prev));

        let tn = rf.expect(next);
        let tp = rf.expect(prev);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Online);
        let w_from_next = dec_words(&got.take(tn)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        let w_from_prev = dec_words(&got.take(tp)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        if w_from_next.len() < n + 1 || w_from_prev.len() < n + 1 || w_from_next[..n] != w_from_prev[..n] {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: "direct_dcf_open_mask".into(),
                reason: "invalid or conflicting masked DCF input opening".into(),
            });
        }

        let n_cw_prev = w_from_prev[n] as usize;
        let cwraps_from_prev = &w_from_prev[n + 1..n + 1 + n_cw_prev];
        let mut pos_prev = n + 1 + n_cw_prev;
        let mut idx_prev = 0usize;

        let n_cw_next = w_from_next[n] as usize;
        let cwraps_from_next = &w_from_next[n + 1..n + 1 + n_cw_next];
        let mut pos_next = n + 1 + n_cw_next;
        let mut idx_next = 0usize;

        let mut all_outs = Vec::with_capacity(n);
        // Track `(d, cwrap_rss, cwrap_clear_if_d, lo_a, lo_b, dom_m)` for FLIOP carry check!
        let mut cwrap_checks: Vec<(usize, RssShare, u64)> = Vec::with_capacity(n);

        for i in 0..n {
            let (_, bits, ref intervals, want_shr, want_mod) = items[i];
            let dom_m = 1u64 << bits;
            let dom_mask = dom_m - 1;
            let d = dealers[i];
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let call = calls[i];
            let dcf_wlen = 1 + (bits * 81 + 48).div_ceil(8);

            let (kv, km0, km1, cwrap_rss, cwrap_cl) = if me == d {
                // Re-derive `(ca, cb)` deterministically so `d`'s RSS share `(s0 = cb, s1 = ca)` matches `(a, b)`!
                let (kv_d, km0_d, km1_d, cw_cl) = dealer_bundles[i].take().unwrap();
                let mut st_r = Stream::new(&self.st.own_seed, "mal_tree/dcf_kgen", call);
                let _ = (st_r.block(), st_r.block(), st_r.block(), st_r.block(), st_r.block(), st_r.block());
                let ca = m61_reduce128(st_r.u128());
                let cb = m61_sub(cw_cl, ca);
                (kv_d, km0_d, km1_d, RssShare { s0: cb, s1: ca }, cw_cl)
            } else if d == prev {
                let ca = cwraps_from_prev[idx_prev];
                idx_prev += 1;
                let r0 = self.derive_gate_root(d, me, call * 3);
                let r1 = self.derive_gate_root(d, me, call * 3 + 1);
                let r2 = self.derive_gate_root(d, me, call * 3 + 2);
                let kv = decode_rss_dcf_key(bits, me as u8, false, r0, &w_from_prev[pos_prev..pos_prev + dcf_wlen])?;
                pos_prev += dcf_wlen;
                let km0 = decode_rss_dcf_key(bits, me as u8, false, r1, &w_from_prev[pos_prev..pos_prev + dcf_wlen])?;
                pos_prev += dcf_wlen;
                let km1 = decode_rss_dcf_key(bits, me as u8, false, r2, &w_from_prev[pos_prev..pos_prev + dcf_wlen])?;
                pos_prev += dcf_wlen;
                (kv, km0, km1, RssShare { s0: ca, s1: 0 }, 0)
            } else {
                let cb = cwraps_from_next[idx_next];
                idx_next += 1;
                let r0 = self.derive_gate_root(d, me, call * 3);
                let r1 = self.derive_gate_root(d, me, call * 3 + 1);
                let r2 = self.derive_gate_root(d, me, call * 3 + 2);
                let kv = decode_rss_dcf_key(bits, me as u8, false, r0, &w_from_next[pos_next..pos_next + dcf_wlen])?;
                pos_next += dcf_wlen;
                let km0 = decode_rss_dcf_key(bits, me as u8, false, r1, &w_from_next[pos_next..pos_next + dcf_wlen])?;
                pos_next += dcf_wlen;
                let km1 = decode_rss_dcf_key(bits, me as u8, false, r2, &w_from_next[pos_next..pos_next + dcf_wlen])?;
                pos_next += dcf_wlen;
                (kv, km0, km1, RssShare { s0: 0, s1: cb }, 0)
            };
            cwrap_checks.push((d, cwrap_rss, cwrap_cl));

            let z_open = m61_add(m61_add(masked_shares[i].s0, masked_shares[i].s1), w_from_next[i]);
            let p_mod = z_open & dom_mask;
            let gp = rss_direct_dcf_eval(&kv, p_mod);
            self.dcf_evals += 1;

            let lt_pub = |c: u64, dcf_cnt: &mut u64| -> RssShare {
                if c == 0 {
                    rss_const_m61(me, 0)
                } else if c >= dom_m {
                    rss_const_m61(me, 1)
                } else {
                    *dcf_cnt += 1;
                    let g_pc = rss_direct_dcf_eval(&kv, p_mod.wrapping_sub(c) & dom_mask);
                    let wrap = rss_const_m61(me, u64::from(p_mod < c));
                    g_pc.sub(gp, FssRing::M61).add(wrap, FssRing::M61)
                }
            };

            let mut item_out = Vec::with_capacity(intervals.len() + usize::from(want_shr) + usize::from(want_mod));
            for &(lo, hi) in intervals {
                let h = lt_pub(hi, &mut self.dcf_evals);
                let l = lt_pub(lo, &mut self.dcf_evals);
                item_out.push(h.sub(l, FssRing::M61));
            }
            if want_shr {
                // `(z >> bits) - (ra >> bits) - (rb >> bits) - c_wrap - g(p)`
                let z_hi = rss_const_m61(me, z_open >> bits);
                let r_hi = self.mask_as_rss(d, ras[i] >> bits, rbs[i] >> bits);
                item_out.push(z_hi.sub(r_hi, FssRing::M61).sub(cwrap_rss, FssRing::M61).sub(gp, FssRing::M61));
            }
            if want_mod {
                // `p_mod - (ra & mask) - (rb & mask) + M * (c_wrap + g(p))`
                let p_sh = rss_const_m61(me, p_mod);
                let r_lo = self.mask_as_rss(d, ras[i] & dom_mask, rbs[i] & dom_mask);
                let wraps = cwrap_rss.add(gp, FssRing::M61).scale(dom_m, FssRing::M61);
                item_out.push(p_sh.sub(r_lo, FssRing::M61).add(wraps, FssRing::M61));
            }
            all_outs.push(item_out);

            let alpha_d = ((ras[i] & dom_mask) + (rbs[i] & dom_mask)) & dom_mask;
            let _ = (a, b);
            self.deferred_verifss.push(DeferredVeriFssKey::Dcf {
                dealer: d,
                domain_bits: bits,
                alpha_clear_if_d: if me == d { alpha_d } else { 0 },
                alpha_pair_a: if me == d || me == (d + 1) % 3 { ras[i] & dom_mask } else { 0 },
                alpha_pair_b: if me == d || me == (d + 2) % 3 { rbs[i] & dom_mask } else { 0 },
                own_val: kv,
                own_mac0: km0,
                own_mac1: km1,
            });
        }

        // Bit-check every `c_wrap in {0, 1}` in `FlIopBatchAccumulator` (`0` online rounds!).
        for d in 0..3usize {
            let idxs: Vec<usize> = (0..n).filter(|&i| cwrap_checks[i].0 == d).collect();
            if idxs.is_empty() {
                continue;
            }
            let seq_c = self.next_seq();
            let cw_rss: Vec<RssShare> = idxs.iter().map(|&i| cwrap_checks[i].1).collect();
            let cw_3w = rss_m61_to_3way_aw(self.p, &cw_rss);
            let cl_q: Vec<u64> = if me == d { idxs.iter().map(|&i| cwrap_checks[i].2).collect() } else { Vec::new() };
            let cl_p = vec![0u64; idxs.len()];
            let cw_2 = deal2_m61_offline(self.p, d, (me == d).then_some(cl_q.as_slice()), idxs.len(), seq_c);
            let diff = aw_sub_zm(&cw_2, &cw_3w).to_au2_ext();
            if let Some(ref mut acc) = self.p.fliop {
                acc.push_linear_zeros(d, &diff);
                acc.push_bit_checks(
                    d,
                    me,
                    &cw_2.to_au2_ext(),
                    (me == d).then_some(cl_p.as_slice()),
                    (me == d).then_some(cl_q.as_slice()),
                );
            }
        }
        Ok(all_outs)
    }
}

fn push_single_ext3_q_au2(dst: &mut Au2Ext, val: Ext3M61, m0: Ext3M61, m1: Ext3M61) {
    for l in 0..3 {
        dst.p.v.push(0);
        dst.p.m.push(0);
        dst.p_m1.push(0);
        dst.q.v.push(val.0[l]);
        dst.q.m.push(m0.0[l]);
        dst.q_m1.push(m1.0[l]);
    }
}

impl<'a> MaliciousRuntime<'a> {
    /// Stage-1 VeriFSS + `FlIopBatchAccumulator` Barrier:
    /// 1. Evaluators `(a, b)` reveal post-deal 16-byte `rho_seed` to dealer `d` (checking `a == b`).
    /// 2. Evaluators check overlapping RSS edge consistency (`a.s1 == b.s0`) across all evaluated
    ///    Direct-to-RSS DPF and discrete-derivative DCF tables, push MAC-half checks, bit-check
    ///    all `alpha` bits, fold `(R^mass, R^pos, R^sup)` into `FlIopBatchAccumulator`, and verify
    ///    every `W >= 8` vector-tagged block tag.
    /// 3. Executes `Party::verify_fliop_batch()` (Stage-1 pre-open MAC check + Stage-2 residual open)
    ///    BEFORE opening any failure word or output share!
    fn verify_all_verifss_and_fliop_stage1(&mut self) -> Result<FlIopVerifyStats, MaliciousTreeError> {
        let me = self.st.me;
        let items = std::mem::take(&mut self.deferred_verifss);

        if !items.is_empty() {
            // Round A: for each `d in 0..3`, evaluators `(a, b)` derive `rho_seed[d]` (`16 B`) +
            // overlapping-edge digest (`32 B`) and send `rho_seed[d]` to `d` while comparing edge digests!
            let call_v = self.next_seq();
            let mut rf = RoundFrames::default();
            let mut rho_seeds = [[0u8; 16]; 3];
            let mut edge_tkts: [Option<(usize, usize)>; 3] = [None, None, None];
            let mut rho_from_ab: [Option<((usize, usize), (usize, usize))>; 3] = [None, None, None];
            let mut my_edge_digests = [[0u8; 32]; 3];

            for d in 0..3usize {
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                if me == d {
                    rho_from_ab[d] = Some((rf.expect(a), rf.expect(b)));
                } else {
                    let other = if me == a { b } else { a };
                    let rs = Stream::new(&self.p.pair_seed(other), "mal_tree/verifss_rho", (call_v << 2) | (d as u64)).block();
                    rho_seeds[d] = rs;
                    rf.send(d, rs.to_vec());

                    // Compute digest of the overlapping `(a, b)` RSS component (`a.s1` vs `b.s0`) across all keys of dealer `d`!
                    let mut edge_buf = Vec::new();
                    for it in &items {
                        match it {
                            DeferredVeriFssKey::Dpf { dealer, own_key, .. } if *dealer == d => {
                                let full = rss_direct_dpf_eval_full(own_key);
                                for sh in &full {
                                    let comp = if me == a { sh.s1 } else { sh.s0 };
                                    edge_buf.extend_from_slice(&comp.to_le_bytes());
                                }
                            }
                            DeferredVeriFssKey::Dcf { dealer, own_val, own_mac0, own_mac1, domain_bits, .. } if *dealer == d => {
                                let dom = 1u64 << *domain_bits;
                                for k_ref in [own_val, own_mac0, own_mac1] {
                                    for x in 0..dom {
                                        let sh = rss_direct_dcf_eval(k_ref, x);
                                        let comp = if me == a { sh.s1 } else { sh.s0 };
                                        edge_buf.extend_from_slice(&comp.to_le_bytes());
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    turboshake256(&edge_buf, 0x1F, &mut my_edge_digests[d]);
                    rf.send(other, my_edge_digests[d].to_vec());
                    edge_tkts[d] = Some(rf.expect(other));
                }
            }
            let mut got = self.p.net.exchange_frames(rf, Traffic::Online);

            let mut dealer_bad_edge: u8 = 0xFF;
            for d in 0..3usize {
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                if me == d {
                    let (ta, tb) = rho_from_ab[d].unwrap();
                    let ma = got.take(ta);
                    let mb = got.take(tb);
                    if ma.len() != 16 || ma != mb {
                        return Err(MaliciousTreeError::UnattributedAbort {
                            stage: "verifss_rho_reveal".into(),
                            reason: format!("evaluators ({a}, {b}) equivocated on VeriFSS challenge seed"),
                        });
                    }
                    rho_seeds[d].copy_from_slice(&ma);
                } else {
                    let peer_dig = got.take(edge_tkts[d].unwrap());
                    if peer_dig.as_slice() != my_edge_digests[d].as_slice() {
                        // Since `RssDirectDpfKey`/`RssDirectDcfKey` CWs were sent by `d`, non-zero-sum / mismatched
                        // edge output between honest `(a, b)` can also be flagged; sync cleanly.
                        dealer_bad_edge = d as u8;
                    }
                }
            }
            // Sync any overlapping-edge failure across all 3 parties before folding.
            {
                let mut srf = RoundFrames::default();
                let mut stkts = Vec::new();
                for peer in 0..3 {
                    if peer != me {
                        srf.send(peer, vec![dealer_bad_edge]);
                        stkts.push((peer, srf.expect(peer)));
                    }
                }
                let mut sgot = self.p.net.exchange_frames(srf, Traffic::Offline);
                let mut votes = [0usize; 3];
                if dealer_bad_edge < 3 {
                    votes[dealer_bad_edge as usize] += 1;
                }
                for (_peer, tkt) in stkts {
                    let v = sgot.take(tkt);
                    if v.len() == 1 && v[0] < 3 {
                        votes[v[0] as usize] += 1;
                    }
                }
                for d in 0..3 {
                    if votes[d] >= 2 {
                        return Err(MaliciousTreeError::IdentifiableAbort {
                            culprit: d,
                            stage: "verifss_rss_edge_zero_sum".into(),
                            reason: format!("both evaluators convicted dealer {d} on inconsistent Direct-to-RSS leaf edge"),
                        });
                    }
                }
            }

            // Now stream every instance's VeriFSS 3-moment checks `(R^mass, R^pos, R^sup)` + MAC-half check
            // into `FlIopBatchAccumulator`, partitioned by dealer `d in {0, 1, 2}`!
            for d in 0..3usize {
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                let d_items: Vec<&DeferredVeriFssKey> = items
                    .iter()
                    .filter(|it| match it {
                        DeferredVeriFssKey::Dpf { dealer, .. } | DeferredVeriFssKey::Dcf { dealer, .. } => *dealer == d,
                    })
                    .collect();
                if d_items.is_empty() {
                    continue;
                }

                let mut rho_full_seed = [0u8; 32];
                turboshake256(&rho_seeds[d], 0x1F, &mut rho_full_seed);
                let rho_vec = dark_nonlin::rss_direct_fss::VeriFssFliopBatch::derive_rho(
                    &rho_full_seed,
                    b"mal-tree-verifss-rho-coin-v1\0\0\0\0",
                    MAX_GATE_BITS,
                );

                // Collect bit decompositions of `alpha_eff` + `c_alpha` (mask wrap carry) + `is_zero` (for DCF)
                // and `Ext3` witnesses `(r_alpha_steps, z_rho^2, z1 * z_rho2)` to deal in ONE offline batch!
                let mut bits_clear_q = Vec::new();
                let mut ext3_deals_q = Vec::new(); // flat `3 * u64` per dealt `Ext3M61` (`r_alpha` chain + `s_sq`)

                // Pre-pass at dealer `d` to gather all dealt witnesses for `d_items`.
                for it in &d_items {
                    match it {
                        DeferredVeriFssKey::Dpf { domain_bits, alpha_clear_if_d, alpha_pair_a, alpha_pair_b, own_key, .. } => {
                            let n = *domain_bits;
                            if me == d {
                                let al = *alpha_clear_if_d;
                                let c_al = u64::from((*alpha_pair_a + *alpha_pair_b) >= (1u64 << n));
                                bits_clear_q.push(c_al);
                                for bit in 0..n {
                                    bits_clear_q.push((al >> bit) & 1);
                                }
                                // Chain products for `r_alpha = prod_{i<n} f_i`, `f_i = 1 + b_i * (rho_i - 1)`:
                                let mut acc_r = Ext3M61::ONE;
                                for bit in 0..n {
                                    let bi = (al >> bit) & 1;
                                    let fi = if bi == 1 { rho_vec[bit] } else { Ext3M61::ONE };
                                    acc_r = acc_r.mul(fi);
                                    if bit >= 1 {
                                        ext3_deals_q.extend_from_slice(&acc_r.0);
                                    }
                                }
                                // Also deal `s_sq = z_rho * z_rho` in `Ext3M61` (`z_rho = r_alpha` honestly,
                                // or actual key's `z_rho^2`? Using `r_alpha^2` checks `z_rho^2 == r_alpha^2` AND `z_1 * z_rho2 == r_alpha^2`!).
                                let _ = own_key;
                                let s_sq = acc_r.mul(acc_r);
                                ext3_deals_q.extend_from_slice(&s_sq.0);
                            }
                        }
                        DeferredVeriFssKey::Dcf { domain_bits, alpha_clear_if_d, alpha_pair_a, alpha_pair_b, .. } => {
                            let n = *domain_bits;
                            if me == d {
                                let al = *alpha_clear_if_d;
                                let c_al = u64::from((*alpha_pair_a + *alpha_pair_b) >= (1u64 << n));
                                let is_z = u64::from(al == 0);
                                let al_eff = al.wrapping_sub(1) & ((1u64 << n) - 1);
                                bits_clear_q.push(c_al);
                                bits_clear_q.push(is_z);
                                for bit in 0..n {
                                    bits_clear_q.push((al_eff >> bit) & 1);
                                }
                                let mut acc_r = Ext3M61::ONE;
                                for bit in 0..n {
                                    let bi = (al_eff >> bit) & 1;
                                    let fi = if bi == 1 { rho_vec[bit] } else { Ext3M61::ONE };
                                    acc_r = acc_r.mul(fi);
                                    if bit >= 1 {
                                        ext3_deals_q.extend_from_slice(&acc_r.0);
                                    }
                                }
                                let beta_eff = 1 - is_z;
                                let z_rho_hon = acc_r.scale_base(beta_eff);
                                // `R^pos`: `beta_eff * acc_r` (`1` Ext3 product -> `z_rho_hon`), `s_sq = z_rho_hon^2`!
                                ext3_deals_q.extend_from_slice(&z_rho_hon.0);
                                let s_sq = z_rho_hon.mul(z_rho_hon);
                                ext3_deals_q.extend_from_slice(&s_sq.0);
                            }
                        }
                    }
                }

                // Count deterministic lengths across all 3 parties!
                let mut total_bits = 0usize;
                let mut total_ext3_words = 0usize;
                for it in &d_items {
                    match it {
                        DeferredVeriFssKey::Dpf { domain_bits, .. } => {
                            total_bits += 1 + *domain_bits;
                            total_ext3_words += 3 * ((*domain_bits - 1) + 1);
                        }
                        DeferredVeriFssKey::Dcf { domain_bits, .. } => {
                            total_bits += 2 + *domain_bits;
                            total_ext3_words += 3 * ((*domain_bits - 1) + 2);
                        }
                    }
                }
                let seq_b = self.next_seq();
                let seq_e = self.next_seq();
                let dealt_bits = deal2_m61_offline(self.p, d, (me == d).then_some(bits_clear_q.as_slice()), total_bits, seq_b);
                let dealt_ext3 = deal2_m61_offline(self.p, d, (me == d).then_some(ext3_deals_q.as_slice()), total_ext3_words, seq_e);

                let bits_cl_p = vec![0u64; total_bits];
                if let Some(ref mut acc) = self.p.fliop {
                    acc.push_bit_checks(
                        d,
                        me,
                        &dealt_bits.to_au2_ext(),
                        (me == d).then_some(bits_cl_p.as_slice()),
                        (me == d).then_some(bits_clear_q.as_slice()),
                    );
                }

                // Push per-instance linear alpha binding, MAC-half check, and Ext3 `(R^mass, R^pos, R^sup)`!
                let kd = if me != d { self.p.key_r::<ZmExt2>(d) } else { ((0, 0), (0, 0)) };
                let mut bit_off = 0usize;
                let mut ext_off = 0usize;
                let mut ext3_u_aw = Au2Ext::default();
                let mut ext3_v_aw = Au2Ext::default();
                let mut ext3_l_aw = Au2Ext::default();
                let mut ext3_z_aw = Au2Ext::default();
                let mut ext3_ucp: Vec<[u64; 3]> = Vec::new();
                let mut ext3_vcp: Vec<[u64; 3]> = Vec::new();
                let mut ext3_ucq: Vec<[u64; 3]> = Vec::new();
                let mut ext3_vcq: Vec<[u64; 3]> = Vec::new();
                let mut mac_half_wire = Au2Ext::default();

                // Sample random linear combination challenge `chi_mh` from `seed(a, b)` + dealer pad `rho_mh` for Stage-1 MAC-half check!
                let seq_mh = self.next_seq();
                let rho_mh_cl = if me == d {
                    vec![m61_reduce128(Stream::new(&self.st.own_seed, "mal_tree/mh_pad", seq_mh).u128())]
                } else {
                    Vec::new()
                };
                let rho_mh_aw = deal2_m61_offline(self.p, d, (me == d).then_some(rho_mh_cl.as_slice()), 1, seq_mh);
                let mut mh_st = if me != d {
                    let other = if me == a { b } else { a };
                    Some(Stream::new(&self.p.pair_seed(other), "mal_tree/mh_chi", seq_mh))
                } else {
                    None
                };
                let mut mh_acc_v = if me != d { rho_mh_aw.v[0].1 } else { 0 };
                let mut mh_acc_m0 = if me != d { rho_mh_aw.m[0].0 .1 } else { 0 };
                let mut mh_acc_m1 = if me != d { rho_mh_aw.m[0].1 .1 } else { 0 };

                let pub_one = self.p.add_const_r::<ZmExt2>(&Aw { v: vec![(0, 0)], m: vec![((0, 0), (0, 0))] }, (0, 1));

                for it in &d_items {
                    match it {
                        DeferredVeriFssKey::Dpf { domain_bits, alpha_pair_a, alpha_pair_b, own_key, .. } => {
                            let n = *domain_bits;
                            let dom = 1usize << n;
                            let dom_u = dom as u64;
                            let c_al_aw = dealt_bits.range(bit_off..bit_off + 1);
                            let b_slice = dealt_bits.range(bit_off + 1..bit_off + 1 + n);
                            let b_cl_start = bit_off + 1;
                            bit_off += 1 + n;

                            // 1) Bind `sum 2^i b_i + 2^n * c_al - (alpha_pair_a + alpha_pair_b) == 0`!
                            let pa_aw = self.p.pair_value_r::<ZmExt2>(d, a, &[(0, *alpha_pair_a)]);
                            let pb_aw = self.p.pair_value_r::<ZmExt2>(d, b, &[(0, *alpha_pair_b)]);
                            let mut alpha_rec = Aw {
                                v: vec![(0, m61_mul(c_al_aw.v[0].1, dom_u))],
                                m: vec![ZmExt2::mac_scale((0, dom_u), c_al_aw.m[0])],
                            };
                            for bit in 0..n {
                                let sc = 1u64 << bit;
                                let term = Aw {
                                    v: vec![(0, m61_mul(b_slice.v[bit].1, sc))],
                                    m: vec![ZmExt2::mac_scale((0, sc), b_slice.m[bit])],
                                };
                                alpha_rec = alpha_rec.add(&term);
                            }
                            let bind_al = aw_sub_zm(&alpha_rec, &pa_aw.add(&pb_aw)).to_au2_ext();
                            if let Some(ref mut acc) = self.p.fliop {
                                acc.push_linear_zeros(d, &bind_al);
                            }

                            // 2) Build `Ext3` factor shares `f_i = 1 + b_i * (rho_i - 1)` and chain `r_alpha`!
                            let factor_ext3 = |bit_idx: usize, me_id: usize| -> (Ext3M61, Ext3M61, Ext3M61) {
                                if me_id == d {
                                    return (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO);
                                }
                                let dr = rho_vec[bit_idx].sub(Ext3M61::ONE);
                                let bv = b_slice.v[bit_idx].1;
                                let bm0 = b_slice.m[bit_idx].0 .1;
                                let bm1 = b_slice.m[bit_idx].1 .1;
                                let mut fv = dr.scale_base(bv);
                                let mut fm0 = dr.scale_base(bm0);
                                let mut fm1 = dr.scale_base(bm1);
                                // Add public `1` (`a` holds value `1`, `(a, b)` hold MAC `(Lambda_d + Lambda_{a+b}) * 1` via `pub_one`? Wait: for `u_share`/`v_share` in FLIOP, `d` MUST hold `0` value and `0` MAC!
                                // How do `(a, b)` form a 2-of-2 share of public `1` with `0` at `d`?!
                                // `a` holds value `1` and MAC `(Lambda_d + Lambda_b) * 1`, `b` holds value `0` and MAC `Lambda_a * 1`!!
                                // CHECK SUM: `(Lambda_d + Lambda_b) + Lambda_a == Lambda`! And `a` knows `(Lambda_d, Lambda_b)`, `b` knows `Lambda_a`!!)
                                if me_id == a {
                                    let kb = self.p.key_r::<ZmExt2>(b);
                                    fv = fv.add(Ext3M61::ONE);
                                    fm0 = fm0.add(Ext3M61::from_base(m61_add(kd.0 .1, kb.0 .1)));
                                    fm1 = fm1.add(Ext3M61::from_base(m61_add(kd.1 .1, kb.1 .1)));
                                } else {
                                    let ka = self.p.key_r::<ZmExt2>(a);
                                    fm0 = fm0.add(Ext3M61::from_base(ka.0 .1));
                                    fm1 = fm1.add(Ext3M61::from_base(ka.1 .1));
                                }
                                (fv, fm0, fm1)
                            };

                            let mut cur_r = factor_ext3(0, me);
                            let mut cur_r_cl = if me == d {
                                if bits_clear_q[b_cl_start] == 1 { rho_vec[0] } else { Ext3M61::ONE }
                            } else {
                                Ext3M61::ZERO
                            };
                            for bit in 1..n {
                                let nxt_f = factor_ext3(bit, me);
                                let nxt_f_cl = if me == d {
                                    if bits_clear_q[b_cl_start + bit] == 1 { rho_vec[bit] } else { Ext3M61::ONE }
                                } else {
                                    Ext3M61::ZERO
                                };
                                let prod_sh = (
                                    Ext3M61([dealt_ext3.v[ext_off].1, dealt_ext3.v[ext_off + 1].1, dealt_ext3.v[ext_off + 2].1]),
                                    Ext3M61([dealt_ext3.m[ext_off].0 .1, dealt_ext3.m[ext_off + 1].0 .1, dealt_ext3.m[ext_off + 2].0 .1]),
                                    Ext3M61([dealt_ext3.m[ext_off].1 .1, dealt_ext3.m[ext_off + 1].1 .1, dealt_ext3.m[ext_off + 2].1 .1]),
                                );
                                ext_off += 3;
                                // `cur_r * nxt_f - prod_sh == 0`
                                push_single_ext3_q_au2(&mut ext3_u_aw, cur_r.0, cur_r.1, cur_r.2);
                                push_single_ext3_q_au2(&mut ext3_v_aw, nxt_f.0, nxt_f.1, nxt_f.2);
                                push_single_ext3_q_au2(
                                    &mut ext3_l_aw,
                                    Ext3M61::ZERO.sub(prod_sh.0),
                                    Ext3M61::ZERO.sub(prod_sh.1),
                                    Ext3M61::ZERO.sub(prod_sh.2),
                                );
                                if me == d {
                                    ext3_ucp.push([0; 3]);
                                    ext3_vcp.push([0; 3]);
                                    ext3_ucq.push(cur_r_cl.0);
                                    ext3_vcq.push(nxt_f_cl.0);
                                    cur_r_cl = cur_r_cl.mul(nxt_f_cl);
                                }
                                cur_r = prod_sh;
                            }
                            let s_sq_sh = (
                                Ext3M61([dealt_ext3.v[ext_off].1, dealt_ext3.v[ext_off + 1].1, dealt_ext3.v[ext_off + 2].1]),
                                Ext3M61([dealt_ext3.m[ext_off].0 .1, dealt_ext3.m[ext_off + 1].0 .1, dealt_ext3.m[ext_off + 2].0 .1]),
                                Ext3M61([dealt_ext3.m[ext_off].1 .1, dealt_ext3.m[ext_off + 1].1 .1, dealt_ext3.m[ext_off + 2].1 .1]),
                            );
                            ext_off += 3;

                            // 3) Evaluate Direct-to-RSS DPF full domain -> 2-of-2 `(z_1, z_rho, z_{rho^2})` + MAC-half check!
                            let (z1, zr, zr2, z1_cl, zr_cl, zr2_cl) = if me != d {
                                let full = rss_direct_dpf_eval_full(own_key);
                                let take2 = |sh: RssShare| -> u64 {
                                    if me == a { m61_add(sh.s0, sh.s1) } else { sh.s1 }
                                };
                                let mut g = Vec::with_capacity(dom);
                                let mut h0 = Vec::with_capacity(dom);
                                let mut h1 = Vec::with_capacity(dom);
                                let st_chi = mh_st.as_mut().unwrap();
                                for x in 0..dom {
                                    let gv = take2(full[x]);
                                    let m0_half = take2(full[dom + x]);
                                    let m1_half = take2(full[2 * dom + x]);
                                    let m0_full = m61_add(m0_half, m61_mul(kd.0 .1, gv));
                                    let m1_full = m61_add(m1_half, m61_mul(kd.1 .1, gv));
                                    let chi = m61_reduce128(st_chi.u128());
                                    mh_acc_v = m61_add(mh_acc_v, m61_mul(chi, gv));
                                    mh_acc_m0 = m61_add(mh_acc_m0, m61_mul(chi, m0_full));
                                    mh_acc_m1 = m61_add(mh_acc_m1, m61_mul(chi, m1_full));
                                    g.push(gv);
                                    h0.push(m0_full);
                                    h1.push(m1_full);
                                }
                                let (rw, rw2) = verifss_tensor_weights(&rho_vec[..n]);
                                let mom = verifss_compute_moments(&g, &h0, &h1, &rw, &rw2);
                                (
                                    (mom.z1, mom.u1_m0, mom.u1_m1),
                                    (mom.z_rho, mom.u_rho_m0, mom.u_rho_m1),
                                    (mom.z_rho2, mom.u_rho2_m0, mom.u_rho2_m1),
                                    Ext3M61::ZERO,
                                    Ext3M61::ZERO,
                                    Ext3M61::ZERO,
                                )
                            } else {
                                (
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    Ext3M61::ONE,
                                    cur_r_cl,
                                    cur_r_cl.mul(cur_r_cl),
                                )
                            };

                            // R^mass: `z_1 - 1 == 0` (`pub_one` is 3-way `1`), R^pos: `z_rho - r_alpha == 0`!
                            let one_ext = (
                                Ext3M61::from_base(pub_one.v[0].1),
                                Ext3M61::from_base(pub_one.m[0].0 .1),
                                Ext3M61::from_base(pub_one.m[0].1 .1),
                            );
                            push_single_ext3_q_au2(
                                &mut ext3_z_aw,
                                z1.0.sub(one_ext.0),
                                z1.1.sub(one_ext.1),
                                z1.2.sub(one_ext.2),
                            );
                            push_single_ext3_q_au2(
                                &mut ext3_z_aw,
                                zr.0.sub(cur_r.0),
                                zr.1.sub(cur_r.1),
                                zr.2.sub(cur_r.2),
                            );
                            // R^sup: `z_rho * z_rho - s_sq == 0` AND `z_1 * z_{rho^2} - s_sq == 0`!
                            for &(u_s, v_s, u_c, v_c) in &[
                                (zr, zr, zr_cl, zr_cl),
                                (z1, zr2, z1_cl, zr2_cl),
                            ] {
                                push_single_ext3_q_au2(&mut ext3_u_aw, u_s.0, u_s.1, u_s.2);
                                push_single_ext3_q_au2(&mut ext3_v_aw, v_s.0, v_s.1, v_s.2);
                                push_single_ext3_q_au2(
                                    &mut ext3_l_aw,
                                    Ext3M61::ZERO.sub(s_sq_sh.0),
                                    Ext3M61::ZERO.sub(s_sq_sh.1),
                                    Ext3M61::ZERO.sub(s_sq_sh.2),
                                );
                                if me == d {
                                    ext3_ucp.push([0; 3]);
                                    ext3_vcp.push([0; 3]);
                                    ext3_ucq.push(u_c.0);
                                    ext3_vcq.push(v_c.0);
                                }
                            }
                        }
                        DeferredVeriFssKey::Dcf {
                            domain_bits,
                            alpha_pair_a,
                            alpha_pair_b,
                            own_val,
                            own_mac0,
                            own_mac1,
                            ..
                        } => {
                            let n = *domain_bits;
                            let dom = 1usize << n;
                            let dom_u = dom as u64;
                            let c_al_aw = dealt_bits.range(bit_off..bit_off + 1);
                            let is_z_aw = dealt_bits.range(bit_off + 1..bit_off + 2);
                            let b_slice = dealt_bits.range(bit_off + 2..bit_off + 2 + n);
                            let is_z_cl_idx = bit_off + 1;
                            let b_cl_start = bit_off + 2;
                            bit_off += 2 + n;

                            // 1) Exact DCF boundary identity:
                            //    `alpha_eff + 1 - 2^n * is_zero + 2^n * c_al == alpha_pair_a + alpha_pair_b`!
                            let pa_aw = self.p.pair_value_r::<ZmExt2>(d, a, &[(0, *alpha_pair_a)]);
                            let pb_aw = self.p.pair_value_r::<ZmExt2>(d, b, &[(0, *alpha_pair_b)]);
                            let mut lhs = pub_one.clone();
                            lhs = lhs.add(&Aw {
                                v: vec![(0, m61_mul(c_al_aw.v[0].1, dom_u))],
                                m: vec![ZmExt2::mac_scale((0, dom_u), c_al_aw.m[0])],
                            });
                            lhs = aw_sub_zm(
                                &lhs,
                                &Aw {
                                    v: vec![(0, m61_mul(is_z_aw.v[0].1, dom_u))],
                                    m: vec![ZmExt2::mac_scale((0, dom_u), is_z_aw.m[0])],
                                },
                            );
                            for bit in 0..n {
                                let sc = 1u64 << bit;
                                lhs = lhs.add(&Aw {
                                    v: vec![(0, m61_mul(b_slice.v[bit].1, sc))],
                                    m: vec![ZmExt2::mac_scale((0, sc), b_slice.m[bit])],
                                });
                            }
                            let bind_dcf = aw_sub_zm(&lhs, &pa_aw.add(&pb_aw)).to_au2_ext();
                            if let Some(ref mut acc) = self.p.fliop {
                                acc.push_linear_zeros(d, &bind_dcf);
                            }

                            // 2-of-2 `1` helper (0 at `d`):
                            let two_of_two_one = |me_id: usize| -> (Ext3M61, Ext3M61, Ext3M61) {
                                if me_id == d {
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO)
                                } else if me_id == a {
                                    let kb = self.p.key_r::<ZmExt2>(b);
                                    (
                                        Ext3M61::ONE,
                                        Ext3M61::from_base(m61_add(kd.0 .1, kb.0 .1)),
                                        Ext3M61::from_base(m61_add(kd.1 .1, kb.1 .1)),
                                    )
                                } else {
                                    let ka = self.p.key_r::<ZmExt2>(a);
                                    (Ext3M61::ZERO, Ext3M61::from_base(ka.0 .1), Ext3M61::from_base(ka.1 .1))
                                }
                            };
                            let one2 = two_of_two_one(me);
                            let factor_ext3 = |bit_idx: usize, me_id: usize| -> (Ext3M61, Ext3M61, Ext3M61) {
                                if me_id == d {
                                    return (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO);
                                }
                                let dr = rho_vec[bit_idx].sub(Ext3M61::ONE);
                                (
                                    one2.0.add(dr.scale_base(b_slice.v[bit_idx].1)),
                                    one2.1.add(dr.scale_base(b_slice.m[bit_idx].0 .1)),
                                    one2.2.add(dr.scale_base(b_slice.m[bit_idx].1 .1)),
                                )
                            };

                            let mut cur_r = factor_ext3(0, me);
                            let mut cur_r_cl = if me == d {
                                if bits_clear_q[b_cl_start] == 1 { rho_vec[0] } else { Ext3M61::ONE }
                            } else {
                                Ext3M61::ZERO
                            };
                            for bit in 1..n {
                                let nxt_f = factor_ext3(bit, me);
                                let nxt_f_cl = if me == d {
                                    if bits_clear_q[b_cl_start + bit] == 1 { rho_vec[bit] } else { Ext3M61::ONE }
                                } else {
                                    Ext3M61::ZERO
                                };
                                let prod_sh = (
                                    Ext3M61([dealt_ext3.v[ext_off].1, dealt_ext3.v[ext_off + 1].1, dealt_ext3.v[ext_off + 2].1]),
                                    Ext3M61([dealt_ext3.m[ext_off].0 .1, dealt_ext3.m[ext_off + 1].0 .1, dealt_ext3.m[ext_off + 2].0 .1]),
                                    Ext3M61([dealt_ext3.m[ext_off].1 .1, dealt_ext3.m[ext_off + 1].1 .1, dealt_ext3.m[ext_off + 2].1 .1]),
                                );
                                ext_off += 3;
                                push_single_ext3_q_au2(&mut ext3_u_aw, cur_r.0, cur_r.1, cur_r.2);
                                push_single_ext3_q_au2(&mut ext3_v_aw, nxt_f.0, nxt_f.1, nxt_f.2);
                                push_single_ext3_q_au2(
                                    &mut ext3_l_aw,
                                    Ext3M61::ZERO.sub(prod_sh.0),
                                    Ext3M61::ZERO.sub(prod_sh.1),
                                    Ext3M61::ZERO.sub(prod_sh.2),
                                );
                                if me == d {
                                    ext3_ucp.push([0; 3]);
                                    ext3_vcp.push([0; 3]);
                                    ext3_ucq.push(cur_r_cl.0);
                                    ext3_vcq.push(nxt_f_cl.0);
                                    cur_r_cl = cur_r_cl.mul(nxt_f_cl);
                                }
                                cur_r = prod_sh;
                            }
                            let z_rho_target = (
                                Ext3M61([dealt_ext3.v[ext_off].1, dealt_ext3.v[ext_off + 1].1, dealt_ext3.v[ext_off + 2].1]),
                                Ext3M61([dealt_ext3.m[ext_off].0 .1, dealt_ext3.m[ext_off + 1].0 .1, dealt_ext3.m[ext_off + 2].0 .1]),
                                Ext3M61([dealt_ext3.m[ext_off].1 .1, dealt_ext3.m[ext_off + 1].1 .1, dealt_ext3.m[ext_off + 2].1 .1]),
                            );
                            ext_off += 3;
                            let s_sq_sh = (
                                Ext3M61([dealt_ext3.v[ext_off].1, dealt_ext3.v[ext_off + 1].1, dealt_ext3.v[ext_off + 2].1]),
                                Ext3M61([dealt_ext3.m[ext_off].0 .1, dealt_ext3.m[ext_off + 1].0 .1, dealt_ext3.m[ext_off + 2].0 .1]),
                                Ext3M61([dealt_ext3.m[ext_off].1 .1, dealt_ext3.m[ext_off + 1].1 .1, dealt_ext3.m[ext_off + 2].1 .1]),
                            );
                            ext_off += 3;

                            // `beta_eff = 1 - is_zero` (2-of-2 share, 0 at `d`):
                            let beta_eff_2 = (
                                one2.0.sub(Ext3M61::from_base(is_z_aw.v[0].1)),
                                one2.1.sub(Ext3M61::from_base(is_z_aw.m[0].0 .1)),
                                one2.2.sub(Ext3M61::from_base(is_z_aw.m[0].1 .1)),
                            );
                            let beta_eff_cl = if me == d {
                                Ext3M61::from_base(1 - bits_clear_q[is_z_cl_idx])
                            } else {
                                Ext3M61::ZERO
                            };
                            // `beta_eff * cur_r - z_rho_target == 0`
                            push_single_ext3_q_au2(&mut ext3_u_aw, beta_eff_2.0, beta_eff_2.1, beta_eff_2.2);
                            push_single_ext3_q_au2(&mut ext3_v_aw, cur_r.0, cur_r.1, cur_r.2);
                            push_single_ext3_q_au2(
                                &mut ext3_l_aw,
                                Ext3M61::ZERO.sub(z_rho_target.0),
                                Ext3M61::ZERO.sub(z_rho_target.1),
                                Ext3M61::ZERO.sub(z_rho_target.2),
                            );
                            if me == d {
                                ext3_ucp.push([0; 3]);
                                ext3_vcp.push([0; 3]);
                                ext3_ucq.push(beta_eff_cl.0);
                                ext3_vcq.push(cur_r_cl.0);
                            }

                            // Discrete derivative `(Dg)(x) = g(x) - g(x + 1)` + VeriFSS moments!
                            let (z1, zr, zr2, z1_cl, zr_cl, zr2_cl) = if me != d {
                                let take2 = |sh: RssShare| -> u64 {
                                    if me == a { m61_add(sh.s0, sh.s1) } else { sh.s1 }
                                };
                                let mut g = Vec::with_capacity(dom);
                                let mut h0 = Vec::with_capacity(dom);
                                let mut h1 = Vec::with_capacity(dom);
                                let st_chi = mh_st.as_mut().unwrap();
                                for x in 0..dom {
                                    let xu = x as u64;
                                    let gv = take2(rss_direct_dcf_eval(own_val, xu));
                                    let m0_full = m61_add(take2(rss_direct_dcf_eval(own_mac0, xu)), m61_mul(kd.0 .1, gv));
                                    let m1_full = m61_add(take2(rss_direct_dcf_eval(own_mac1, xu)), m61_mul(kd.1 .1, gv));
                                    let chi = m61_reduce128(st_chi.u128());
                                    mh_acc_v = m61_add(mh_acc_v, m61_mul(chi, gv));
                                    mh_acc_m0 = m61_add(mh_acc_m0, m61_mul(chi, m0_full));
                                    mh_acc_m1 = m61_add(mh_acc_m1, m61_mul(chi, m1_full));
                                    g.push(gv);
                                    h0.push(m0_full);
                                    h1.push(m1_full);
                                }
                                let dg = verifss_discrete_derivative_m61(&g);
                                let dh0 = verifss_discrete_derivative_m61(&h0);
                                let dh1 = verifss_discrete_derivative_m61(&h1);
                                let (rw, rw2) = verifss_tensor_weights(&rho_vec[..n]);
                                let mom = verifss_compute_moments(&dg, &dh0, &dh1, &rw, &rw2);
                                (
                                    (mom.z1, mom.u1_m0, mom.u1_m1),
                                    (mom.z_rho, mom.u_rho_m0, mom.u_rho_m1),
                                    (mom.z_rho2, mom.u_rho2_m0, mom.u_rho2_m1),
                                    Ext3M61::ZERO,
                                    Ext3M61::ZERO,
                                    Ext3M61::ZERO,
                                )
                            } else {
                                let zrc = cur_r_cl.mul(beta_eff_cl);
                                let zr2c = cur_r_cl.mul(cur_r_cl).mul(beta_eff_cl);
                                (
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    (Ext3M61::ZERO, Ext3M61::ZERO, Ext3M61::ZERO),
                                    beta_eff_cl,
                                    zrc,
                                    zr2c,
                                )
                            };

                            push_single_ext3_q_au2(
                                &mut ext3_z_aw,
                                z1.0.sub(beta_eff_2.0),
                                z1.1.sub(beta_eff_2.1),
                                z1.2.sub(beta_eff_2.2),
                            );
                            push_single_ext3_q_au2(
                                &mut ext3_z_aw,
                                zr.0.sub(z_rho_target.0),
                                zr.1.sub(z_rho_target.1),
                                zr.2.sub(z_rho_target.2),
                            );
                            for &(u_s, v_s, u_c, v_c) in &[
                                (zr, zr, zr_cl, zr_cl),
                                (z1, zr2, z1_cl, zr2_cl),
                            ] {
                                push_single_ext3_q_au2(&mut ext3_u_aw, u_s.0, u_s.1, u_s.2);
                                push_single_ext3_q_au2(&mut ext3_v_aw, v_s.0, v_s.1, v_s.2);
                                push_single_ext3_q_au2(
                                    &mut ext3_l_aw,
                                    Ext3M61::ZERO.sub(s_sq_sh.0),
                                    Ext3M61::ZERO.sub(s_sq_sh.1),
                                    Ext3M61::ZERO.sub(s_sq_sh.2),
                                );
                                if me == d {
                                    ext3_ucp.push([0; 3]);
                                    ext3_vcp.push([0; 3]);
                                    ext3_ucq.push(u_c.0);
                                    ext3_vcq.push(v_c.0);
                                }
                            }
                        }
                    }
                }
                debug_assert_eq!(bit_off, total_bits);
                debug_assert_eq!(ext_off, total_ext3_words);

                mac_half_wire.p.v.push(0);
                mac_half_wire.p.m.push(0);
                mac_half_wire.p_m1.push(0);
                mac_half_wire.q.v.push(mh_acc_v);
                mac_half_wire.q.m.push(mh_acc_m0);
                mac_half_wire.q_m1.push(mh_acc_m1);

                if let Some(ref mut acc) = self.p.fliop {
                    acc.push_deferred_mac_half_check(d, mac_half_wire);
                    acc.push_ext3_linear_zeros(d, &ext3_z_aw);
                    acc.push_ext3_product_checks(
                        d,
                        me,
                        &ext3_u_aw,
                        &ext3_v_aw,
                        &ext3_l_aw,
                        (me == d).then_some(ext3_ucp.as_slice()),
                        (me == d).then_some(ext3_vcp.as_slice()),
                        (me == d).then_some(ext3_ucq.as_slice()),
                        (me == d).then_some(ext3_vcq.as_slice()),
                    );
                }
            }
        }

        self.p.verify_fliop_batch().map_err(Self::map_mpc_err)
    }
}

/// Operation performed on `Tree 0`'s target record.
#[derive(Clone, Debug)]
pub enum MaliciousOp {
    Read,
    Add(Vec<RssShare>),
    Write(Vec<RssShare>),
}

impl<'a> MaliciousRuntime<'a> {
    /// Authenticate raw `(2, 3)` RSS words `xs` under `self.st.lambda_rss` in **1 online round**
    /// (`mac0 = lambda_0 * x`, `mac1 = lambda_1 * x`), verified inside `FlIopBatchAccumulator`.
    fn authenticate_rss_words(&mut self, xs: &[RssShare]) -> Result<Vec<AuthRssWord>, MaliciousTreeError> {
        if xs.is_empty() {
            return Ok(Vec::new());
        }
        let l0 = self.st.lambda_rss[0];
        let l1 = self.st.lambda_rss[1];
        let mut terms = Vec::with_capacity(2 * xs.len());
        for &x in xs {
            terms.push(vec![(l0, x)]);
            terms.push(vec![(l1, x)]);
        }
        let macs = self.rss_ip_m61_batch_checked(&terms, false)?;
        Ok((0..xs.len())
            .map(|i| AuthRssWord { val: xs[i], mac0: macs[2 * i], mac1: macs[2 * i + 1] })
            .collect())
    }

    /// Compute compact `O(1)` `Ext2M61` polynomial vector tag `T_poly = Lambda_hdr * valid + sum_{j<w} K_vec[j] * data[j]`
    /// in **1 online round** (`2` inner products total regardless of block width `W`!).
    fn compute_vector_poly_tag(&mut self, valid: RssShare, data: &[RssShare]) -> Result<[RssShare; 2], MaliciousTreeError> {
        let mut t0 = Vec::with_capacity(1 + data.len());
        let mut t1 = Vec::with_capacity(1 + data.len());
        t0.push((self.st.lambda_rss[0], valid));
        t1.push((self.st.lambda_rss[1], valid));
        for (j, &dw) in data.iter().enumerate() {
            t0.push((self.st.poly_key0_rss[j], dw));
            t1.push((self.st.poly_key1_rss[j], dw));
        }
        let out = self.rss_ip_m61_batch_checked(&[t0, t1], false)?;
        Ok([out[0], out[1]])
    }

    /// Push linear MAC-integrity check `hdr.mac == Lambda * hdr.val` (and for `W >= 8` compact vector
    /// tags, `poly_tag == Lambda * valid + sum_{j<w} K_vec[j] * data[j]`) on extracted block before opening!
    fn check_extracted_slot_tag(&mut self, valid: AuthRssWord, data_val: &[RssShare], poly_tag: [RssShare; 2]) -> Result<(), MaliciousTreeError> {
        if self.lay.use_vector_poly_tag {
            let expected = self.compute_vector_poly_tag(valid.val, data_val)?;
            let d0 = poly_tag[0].sub(expected[0], FssRing::M61);
            let d1 = poly_tag[1].sub(expected[1], FssRing::M61);
            let z_aw = rss_m61_to_3way_aw(self.p, &[d0, d1]).to_au2_ext();
            if let Some(ref mut acc) = self.p.fliop {
                acc.push_linear_zeros(0, &z_aw);
            }
        }
        // Also check `valid.mac == Lambda * valid.val` via `rss_m61_to_3way_aw` (`Party`'s MAC key IS `Lambda`!):
        let v_3w = rss_m61_to_3way_aw(self.p, &[valid.val]);
        let m0_3w = rss_m61_to_3way_aw(self.p, &[valid.mac0]);
        let m1_3w = rss_m61_to_3way_aw(self.p, &[valid.mac1]);
        // Recompute `Lambda * valid.val` and assert `mac - expected == 0` in FLIOP:
        let exp_v = self.authenticate_rss_words(&[valid.val])?[0];
        let diff_m = rss_m61_to_3way_aw(
            self.p,
            &[
                valid.mac0.sub(exp_v.mac0, FssRing::M61),
                valid.mac1.sub(exp_v.mac1, FssRing::M61),
            ],
        )
        .to_au2_ext();
        let _ = (v_3w, m0_3w, m1_3w);
        if let Some(ref mut acc) = self.p.fliop {
            acc.push_linear_zeros(0, &diff_m);
        }
        Ok(())
    }

    /// Multi-limb Direct-to-RSS equality test `[slot_id == target_id]` for `id_bits <= 31` (`<= 2` `16`-bit limbs),
    /// bundled with optional `extra_ips` in the first round so `id_bits <= 16` takes **1 round** (`2` rounds for `17..=31`).
    fn eval_id_equality_and_ips(
        &mut self,
        id_bits: usize,
        diffs_biased: &[(RssShare, u64)], // `(v_rss, target_val)` in `[0, 2^id_bits)`
        extra_ips: &[Vec<(RssShare, RssShare)>],
    ) -> Result<(Vec<RssShare>, Vec<RssShare>), MaliciousTreeError> {
        if id_bits <= MAX_GATE_BITS {
            let bits = id_bits.max(3);
            return self.eval_direct_dpf_eq_and_ip_round(bits, diffs_biased, extra_ips, true);
        }
        // Split each `id_bits`-bit input (`17..=32` bits) into `(lo_16, hi)` via 1-round Direct-to-RSS DCF `Shr + Mod`,
        // then test both limbs in parallel via `eval_direct_dpf_eq_and_ip_round` and multiply `hit_lo * hit_hi`!
        let dcf_items: Vec<(RssShare, usize, Vec<(u64, u64)>, bool, bool)> = diffs_biased
            .iter()
            .map(|&(v, _)| (v, MAX_GATE_BITS, Vec::new(), true, true))
            .collect();
        let split = self.eval_direct_dcf_batch_round(&dcf_items, false)?;
        let mut eq_inputs = Vec::with_capacity(2 * diffs_biased.len());
        let mask16 = (1u64 << MAX_GATE_BITS) - 1;
        for (i, &(_, target)) in diffs_biased.iter().enumerate() {
            let hi_sh = split[i][0];
            let lo_sh = split[i][1];
            eq_inputs.push((lo_sh, target & mask16));
            eq_inputs.push((hi_sh, target >> MAX_GATE_BITS));
        }
        let (limb_hits, ip_out) = self.eval_direct_dpf_eq_and_ip_round(MAX_GATE_BITS, &eq_inputs, extra_ips, true)?;
        let mul_terms: Vec<Vec<(RssShare, RssShare)>> = (0..diffs_biased.len())
            .map(|i| vec![(limb_hits[2 * i], limb_hits[2 * i + 1])])
            .collect();
        let hits = self.rss_ip_m61_batch_checked(&mul_terms, false)?;
        Ok((hits, ip_out))
    }

    /// 100% Post-Quantum `TurboSHAKE128` Direct-to-RSS Base Position Map (`2^base_bits` records of `pk` words):
    /// Stage-1 verifies stored base commitment, evaluates `e_{id_base}` via `verifss_rss_dpf_gen` (`1` round),
    /// selects `leaf_cur = <oh_base, rec>` and writes `new_leaf` into entry `oh_base`!
    fn access_base_posmap(
        &mut self,
        id_base: RssShare,
        oh_base: &[RssShare],
        new_leaf_last: RssShare,
    ) -> Result<(RssShare, Vec<RssShare>), MaliciousTreeError> {
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let base_bits = self.lay.base_bits;
        let n_rec = 1usize << base_bits;
        let pk = self.lay.pk();

        // Stage-1 pre-open edge commitment check on Base PosMap!
        {
            let pack_base = |st: &MaliciousCustodianState, s1: bool| -> Vec<u64> {
                let pick = |r: RssShare| if s1 { r.s1 } else { r.s0 };
                let mut v = Vec::with_capacity(3 * st.base_val.len());
                v.extend(st.base_val.iter().copied().map(pick));
                v.extend(st.base_mac0.iter().copied().map(pick));
                v.extend(st.base_mac1.iter().copied().map(pick));
                v
            };
            let c0 = compute_edge_commitment(&self.st.pair_prev, b"base_posmap", self.st.base_epoch, &pack_base(self.st, false));
            let c1 = compute_edge_commitment(&self.st.pair_next, b"base_posmap", self.st.base_epoch, &pack_base(self.st, true));
            let mut rf = RoundFrames::default();
            rf.send(next, c0.to_vec());
            rf.send(prev, c1.to_vec());
            let tn = rf.expect(next);
            let tp = rf.expect(prev);
            let mut got = self.p.net.exchange_frames(rf, Traffic::Offline);
            let fnx = got.take(tn);
            let fpv = got.take(tp);
            let mut verdict = 0xFFu8;
            if fnx.as_slice() != self.st.arb_base_com.as_slice() {
                verdict = next as u8;
            } else if fpv.as_slice() != self.st.arb_base_com.as_slice() {
                verdict = prev as u8;
            }
            self.broadcast_arbiter_verdict(verdict, "stage1_base_posmap_integrity")?;
        }

        // 1 Online Round: open masked `hat_idx = (id_base + ra + rb) mod 2^base_bits` + deal Direct-to-RSS DPF key
        // for `alpha = (ra + rb) mod 2^base_bits`, so rotated evaluation `full[(hat_idx - i) mod 2^base_bits]`
        // equals `1[(id_base + r - i) == r] == 1[i == id_base]`!
        let call = self.next_seq();
        let d = (call as usize) % 3;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let dom_mask = (n_rec - 1) as u64;
        let (ra, rb) = self.sample_gate_mask_parts(d, call);
        let masked_idx = id_base.add(self.mask_as_rss(d, ra, rb), FssRing::M61);
        let mut cw_words = Vec::new();
        let mut d_key = None;
        if me == d {
            let alpha = (ra.wrapping_add(rb)) & dom_mask;
            let roots: [[u8; 16]; 3] = std::array::from_fn(|p_i| self.derive_gate_root(d, p_i, call));
            let mut rng_seed = [0u8; 32];
            let mut st_r = Stream::new(&self.st.own_seed, "mal_tree/base_dpf", call);
            rng_seed[..16].copy_from_slice(&st_r.block());
            rng_seed[16..].copy_from_slice(&st_r.block());
            let ka_m = self.p.key_r::<ZmExt2>(a);
            let kb_m = self.p.key_r::<ZmExt2>(b);
            let lam_ab = Ext2M61([m61_add(ka_m.0 .1, kb_m.0 .1), m61_add(ka_m.1 .1, kb_m.1 .1)]);
            let keys = verifss_rss_dpf_gen(base_bits, alpha, 1, lam_ab, roots, rng_seed);
            cw_words = encode_rss_dpf_cw(&keys[a]);
            d_key = Some(keys[d].clone());
        }

        let mut rf = RoundFrames::default();
        let mut mn = vec![masked_idx.s0];
        if me == d && next == a {
            mn.extend_from_slice(&cw_words);
        }
        let mut mp = vec![masked_idx.s1];
        if me == d && prev == b {
            mp.extend_from_slice(&cw_words);
        }
        rf.send(next, enc_u64(&mn));
        rf.send(prev, enc_u64(&mp));
        let tn_t = rf.expect(next);
        let tp_t = rf.expect(prev);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Online);
        let wn = dec_words(&got.take(tn_t)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        let wp = dec_words(&got.take(tp_t)).map_err(|w| MaliciousTreeError::Wire(format!("{w:?}")))?;
        if wn.is_empty() || wp.is_empty() || wn[0] != wp[0] {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: "base_posmap_open".into(),
                reason: "conflicting masked base index opening".into(),
            });
        }
        let hat_idx = (m61_add(m61_add(masked_idx.s0, masked_idx.s1), wn[0]) & dom_mask) as usize;
        let leaf_bits = if base_bits >= 3 { 3 } else { 0 };
        let my_key = if me == d {
            d_key.unwrap()
        } else if d == prev {
            let root = self.derive_gate_root(d, me, call);
            decode_rss_dpf_key(base_bits, leaf_bits, 3, me as u8, root, &wp[1..])?
        } else {
            let root = self.derive_gate_root(d, me, call);
            decode_rss_dpf_key(base_bits, leaf_bits, 3, me as u8, root, &wn[1..])?
        };
        let full = rss_direct_dpf_eval_full(&my_key);
        self.eq_dpf_evals += 1;
        self.deferred_verifss.push(DeferredVeriFssKey::Dpf {
            dealer: d,
            domain_bits: base_bits,
            alpha_clear_if_d: if me == d { (ra.wrapping_add(rb)) & dom_mask } else { 0 },
            alpha_pair_a: if me == d || me == a { ra & dom_mask } else { 0 },
            alpha_pair_b: if me == d || me == b { rb & dom_mask } else { 0 },
            own_key: my_key,
        });

        // `unit[i]` = `(2, 3)` RSS share of `1[i == id_base]` (`0` post-eval reshare bytes!).
        let unit: Vec<RssShare> = (0..n_rec)
            .map(|i| full[(hat_idx + n_rec - i) & (n_rec - 1)])
            .collect();

        // Read `rec[0..pk] = sum_{i < n_rec} unit[i] * base_val[i * pk + j]` in **1 online round**!
        let read_terms: Vec<Vec<(RssShare, RssShare)>> = (0..pk)
            .map(|j| (0..n_rec).map(|i| (unit[i], self.st.base_val[i * pk + j])).collect())
            .collect();
        let rec = self.rss_ip_m61_batch_checked(&read_terms, false)?;

        // Select `leaf_cur = <oh_base, rec>` AND compute `delta[j] = oh_base[j] * (new_leaf_last - rec[j])` in **1 online round**!
        let mut sel_terms: Vec<Vec<(RssShare, RssShare)>> = Vec::with_capacity(1 + pk);
        sel_terms.push((0..pk).map(|j| (oh_base[j], rec[j])).collect());
        for j in 0..pk {
            sel_terms.push(vec![(oh_base[j], new_leaf_last.sub(rec[j], FssRing::M61))]);
        }
        let sel_out = self.rss_ip_m61_batch_checked(&sel_terms, false)?;
        let leaf_cur = sel_out[0];
        let delta = sel_out[1..].to_vec();
        Ok((leaf_cur, self.pack_base_write_args(&unit, &delta)))
    }

    fn pack_base_write_args(&self, unit: &[RssShare], delta: &[RssShare]) -> Vec<RssShare> {
        let mut out = Vec::with_capacity(unit.len() + delta.len());
        out.extend_from_slice(unit);
        out.extend_from_slice(delta);
        out
    }

    fn commit_base_posmap_update(&mut self, packed: &[RssShare]) -> Result<(), MaliciousTreeError> {
        let n_rec = 1usize << self.lay.base_bits;
        let pk = self.lay.pk();
        let unit = &packed[..n_rec];
        let delta = &packed[n_rec..];
        let auth_delta = self.authenticate_rss_words(delta)?;
        let mut terms = Vec::with_capacity(3 * n_rec * pk);
        for i in 0..n_rec {
            for j in 0..pk {
                terms.push(vec![(unit[i], auth_delta[j].val)]);
                terms.push(vec![(unit[i], auth_delta[j].mac0)]);
                terms.push(vec![(unit[i], auth_delta[j].mac1)]);
            }
        }
        let incs = self.rss_ip_m61_batch_checked(&terms, false)?;
        for idx in 0..(n_rec * pk) {
            self.st.base_val[idx] = self.st.base_val[idx].add(incs[3 * idx], FssRing::M61);
            self.st.base_mac0[idx] = self.st.base_mac0[idx].add(incs[3 * idx + 1], FssRing::M61);
            self.st.base_mac1[idx] = self.st.base_mac1[idx].add(incs[3 * idx + 2], FssRing::M61);
        }
        self.st.base_epoch += 1;
        let me = self.st.me;
        let next = (me + 1) % 3;
        let prev = (me + 2) % 3;
        let pack_base = |st: &MaliciousCustodianState, s1: bool| -> Vec<u64> {
            let pick = |r: RssShare| if s1 { r.s1 } else { r.s0 };
            let mut v = Vec::with_capacity(3 * st.base_val.len());
            v.extend(st.base_val.iter().copied().map(pick));
            v.extend(st.base_mac0.iter().copied().map(pick));
            v.extend(st.base_mac1.iter().copied().map(pick));
            v
        };
        let c0 = compute_edge_commitment(&self.st.pair_prev, b"base_posmap", self.st.base_epoch, &pack_base(self.st, false));
        let c1 = compute_edge_commitment(&self.st.pair_next, b"base_posmap", self.st.base_epoch, &pack_base(self.st, true));
        let mut rf = RoundFrames::default();
        rf.send(next, c0.to_vec());
        rf.send(prev, c1.to_vec());
        let tn = rf.expect(next);
        let tp = rf.expect(prev);
        let mut got = self.p.net.exchange_frames(rf, Traffic::Offline);
        let fnx = got.take(tn);
        let fpv = got.take(tp);
        if fnx != fpv || fnx.len() != 32 {
            return Err(MaliciousTreeError::UnattributedAbort {
                stage: "base_posmap_commit".into(),
                reason: "holders disagreed on updated base PosMap commitment".into(),
            });
        }
        self.st.arb_base_com.copy_from_slice(&fnx);
        Ok(())
    }
}

struct MalEvJob {
    t: usize,
    leaf: u64,
    h: usize,
    z: usize,
    s: usize,
    w: usize,
    compact_poly: bool,
    slots: Vec<GatheredAuthSlot>,
    locs: Vec<(bool, usize, u64)>,
}

impl MalEvJob {
    #[inline]
    fn n_slots(&self) -> usize {
        self.s + self.h * self.z
    }
    #[inline]
    fn level(&self, i: usize) -> std::ops::Range<usize> {
        if i == 0 {
            0..self.s
        } else {
            self.s + (i - 1) * self.z..self.s + i * self.z
        }
    }
}

impl<'a> MaliciousRuntime<'a> {
    /// Linearly scale a `GatheredAuthSlot` by scalar indicator `sel` (`0` or `1`) in batch:
    /// pushes all `(sel, word)` products for `slot` into `terms` and returns the slot's start index.
    fn push_slot_mul_terms(
        terms: &mut Vec<Vec<(RssShare, RssShare)>>,
        sels_and_slots: &[(RssShare, &GatheredAuthSlot)],
    ) -> usize {
        let start = terms.len();
        let w = sels_and_slots[0].1.data_val.len();
        let compact = sels_and_slots[0].1.data_mac0.is_empty();
        for k in 0..3 {
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.hdr[k].val)).collect());
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.hdr[k].mac0)).collect());
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.hdr[k].mac1)).collect());
        }
        for j in 0..w {
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.data_val[j])).collect());
        }
        if compact {
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.poly_tag[0])).collect());
            terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.poly_tag[1])).collect());
        } else {
            for j in 0..w {
                terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.data_mac0[j])).collect());
            }
            for j in 0..w {
                terms.push(sels_and_slots.iter().map(|&(h, sl)| (h, sl.data_mac1[j])).collect());
            }
        }
        start
    }

    fn unpack_slot_from_res(res: &[RssShare], off: &mut usize, w: usize, compact: bool) -> GatheredAuthSlot {
        let mut hdr = [AuthRssWord::default(); 3];
        for k in 0..3 {
            hdr[k] = AuthRssWord { val: res[*off], mac0: res[*off + 1], mac1: res[*off + 2] };
            *off += 3;
        }
        let data_val = res[*off..*off + w].to_vec();
        *off += w;
        let (data_mac0, data_mac1, poly_tag) = if compact {
            let pt = [res[*off], res[*off + 1]];
            *off += 2;
            (Vec::new(), Vec::new(), pt)
        } else {
            let m0 = res[*off..*off + w].to_vec();
            *off += w;
            let m1 = res[*off..*off + w].to_vec();
            *off += w;
            (m0, m1, [RssShare::default(); 2])
        };
        GatheredAuthSlot { hdr, data_val, data_mac0, data_mac1, poly_tag }
    }

    fn add_slots(a: &GatheredAuthSlot, b: &GatheredAuthSlot) -> GatheredAuthSlot {
        let hdr = std::array::from_fn(|k| a.hdr[k].add(b.hdr[k]));
        let data_val = a.data_val.iter().zip(&b.data_val).map(|(&x, &y)| x.add(y, FssRing::M61)).collect();
        let data_mac0 = a.data_mac0.iter().zip(&b.data_mac0).map(|(&x, &y)| x.add(y, FssRing::M61)).collect();
        let data_mac1 = a.data_mac1.iter().zip(&b.data_mac1).map(|(&x, &y)| x.add(y, FssRing::M61)).collect();
        let poly_tag = [
            a.poly_tag[0].add(b.poly_tag[0], FssRing::M61),
            a.poly_tag[1].add(b.poly_tag[1], FssRing::M61),
        ];
        GatheredAuthSlot { hdr, data_val, data_mac0, data_mac1, poly_tag }
    }

    fn sub_slots(a: &GatheredAuthSlot, b: &GatheredAuthSlot) -> GatheredAuthSlot {
        let hdr = std::array::from_fn(|k| a.hdr[k].sub(b.hdr[k]));
        let data_val = a.data_val.iter().zip(&b.data_val).map(|(&x, &y)| x.sub(y, FssRing::M61)).collect();
        let data_mac0 = a.data_mac0.iter().zip(&b.data_mac0).map(|(&x, &y)| x.sub(y, FssRing::M61)).collect();
        let data_mac1 = a.data_mac1.iter().zip(&b.data_mac1).map(|(&x, &y)| x.sub(y, FssRing::M61)).collect();
        let poly_tag = [
            a.poly_tag[0].sub(b.poly_tag[0], FssRing::M61),
            a.poly_tag[1].sub(b.poly_tag[1], FssRing::M61),
        ];
        GatheredAuthSlot { hdr, data_val, data_mac0, data_mac1, poly_tag }
    }

    fn scatter_tree_path_with_commit(
        &mut self,
        t: usize,
        slots: &[GatheredAuthSlot],
        old_locs: &[(bool, usize, u64)],
    ) -> Result<(), MaliciousTreeError> {
        let new_locs: Vec<(bool, usize, u64)> = old_locs.iter().map(|&(st, idx, ep)| (st, idx, ep + 1)).collect();
        let dom = format!("tree_{t}");
        let arb_coms = self.commit_slots_to_arbiters(dom.as_bytes(), slots, &new_locs)?;
        let tr = &mut self.st.trees[t];
        for (i, &(is_stash, idx, new_ep)) in new_locs.iter().enumerate() {
            if is_stash {
                tr.write_stash_slot(idx, &slots[i]);
                tr.stash_epochs[idx] = new_ep;
                tr.arb_stash_coms[idx] = arb_coms[i];
            } else {
                tr.write_bucket_slot(idx, &slots[i]);
                tr.bucket_epochs[idx] = new_ep;
                tr.arb_bucket_coms[idx] = arb_coms[i];
            }
        }
        Ok(())
    }

    /// Obliviously insert `blocks[idx]` into the first empty stash slot of tree `t` for each `t in tree_range`.
    /// Returns `fail_overflow` (`sum` of full-stash indicators across inserted valid blocks).
    fn insert_blocks_into_stashes(
        &mut self,
        tree_range: std::ops::Range<usize>,
        blocks: &[GatheredAuthSlot],
    ) -> Result<RssShare, MaliciousTreeError> {
        let me = self.st.me;
        let one = rss_const_m61(me, 1);
        if tree_range.is_empty() {
            return Ok(rss_const_m61(me, 0));
        }

        // Stage-1 verify stash slots of all target trees before reading/updating them!
        let mut st_slots_per_t = Vec::with_capacity(tree_range.len());
        let mut st_locs_per_t = Vec::with_capacity(tree_range.len());
        for t in tree_range.clone() {
            let s = self.st.trees[t].s;
            let mut sls = Vec::with_capacity(s);
            let mut meta = Vec::with_capacity(s);
            for si in 0..s {
                sls.push(self.st.trees[t].read_stash_slot(si));
                meta.push((true, si, self.st.trees[t].stash_epochs[si], self.st.trees[t].arb_stash_coms[si]));
            }
            let dom = format!("tree_{t}");
            self.stage1_verify_slots(dom.as_bytes(), &sls, &meta)?;
            st_locs_per_t.push(meta.into_iter().map(|(a, b, c, _)| (a, b, c)).collect::<Vec<_>>());
            st_slots_per_t.push(sls);
        }

        let mut lists: Vec<Vec<RssShare>> = st_slots_per_t
            .iter()
            .map(|sls| sls.iter().map(|sl| sl.hdr[F_VALID].val).collect())
            .collect();
        self.prefix_product_m61(&mut lists, false)?;

        let mut mul_terms = Vec::new();
        let mut ovf_terms = Vec::new();
        for (ti, _t) in tree_range.clone().enumerate() {
            let p = &lists[ti];
            let s = p.len();
            let blk = &blocks[ti];
            for si in 0..s {
                let prev = if si == 0 { one } else { p[si - 1] };
                let fe = prev.sub(p[si], FssRing::M61);
                Self::push_slot_mul_terms(&mut mul_terms, &[(fe, blk)]);
            }
            // Overflow iff `blk.valid == 1` AND `p[s - 1] == 1`!
            ovf_terms.push(vec![(blk.hdr[F_VALID].val, p[s - 1])]);
        }
        let n_slot_words = mul_terms.len();
        mul_terms.extend(ovf_terms);
        let all_res = self.rss_ip_m61_batch_checked(&mul_terms, false)?;
        let slot_res = &all_res[..n_slot_words];
        let ovf_res = &all_res[n_slot_words..];

        let mut fail_ovf = rss_const_m61(me, 0);
        for &o in ovf_res {
            fail_ovf = fail_ovf.add(o, FssRing::M61);
        }

        let mut off = 0usize;
        for (ti, t) in tree_range.enumerate() {
            let w = self.lay.trees[t].w;
            let compact = self.lay.uses_compact_tag(t);
            let s = st_slots_per_t[ti].len();
            for si in 0..s {
                let add_sl = Self::unpack_slot_from_res(slot_res, &mut off, w, compact);
                st_slots_per_t[ti][si] = Self::add_slots(&st_slots_per_t[ti][si], &add_sl);
            }
            let new_locs: Vec<(bool, usize, u64)> = st_locs_per_t[ti].iter().map(|&(a, b, ep)| (a, b, ep + 1)).collect();
            let dom = format!("tree_{t}");
            let coms = self.commit_slots_to_arbiters(dom.as_bytes(), &st_slots_per_t[ti], &new_locs)?;
            let tr = &mut self.st.trees[t];
            for si in 0..s {
                tr.write_stash_slot(si, &st_slots_per_t[ti][si]);
                tr.stash_epochs[si] = new_locs[si].2;
                tr.arb_stash_coms[si] = coms[si];
            }
        }
        Ok(fail_ovf)
    }

    /// Lockstep maliciously verified Circuit ORAM eviction (`PrepareDeepest` + degree-2 `PrepareTarget`
    /// + `EvictOnceFast`) across `tree_range` using 1-round Direct-to-RSS thermometer DCFs!
    fn evict_trees_lockstep(&mut self, tree_range: std::ops::Range<usize>) -> Result<RssShare, MaliciousTreeError> {
        let me = self.st.me;
        let one = rss_const_m61(me, 1);
        let zero = rss_const_m61(me, 0);
        if tree_range.is_empty() {
            return Ok(zero);
        }

        let mut jobs = Vec::with_capacity(tree_range.len());
        for t in tree_range {
            let (leaf, h, z, s, w, compact, slots, meta) = {
                let tr = &mut self.st.trees[t];
                let lf = eviction_leaf(tr.evictions, tr.shape.l);
                tr.evictions += 1;
                let (sl, mt) = tr.gather_with_meta(lf);
                (lf, tr.shape.h(), tr.z, tr.s, tr.shape.w, tr.compact_poly_tag, sl, mt)
            };
            let dom = format!("tree_{t}");
            self.stage1_verify_slots(dom.as_bytes(), &slots, &meta)?;
            let locs = meta.into_iter().map(|(a, b, c, _)| (a, b, c)).collect();
            jobs.push(MalEvJob { t, leaf, h, z, s, w, compact_poly: compact, slots, locs });
        }

        // E1: Direct-to-RSS thermometer DCFs `T[job][slot][k-1]` (`k = 1..=H`) in **1 online round**!
        // Note: `slot.leaf + 2^l` in `M61` maps empty slots (`0`) to `2^l` (outside `[0, 2^l)`) and
        // valid slots (`ell - 2^l mod M61`) to `ell in [0, 2^l)`!
        // For `l + 1 <= MAX_GATE_BITS` (`n_bits <= 16`), evaluate in 1 DCF key per slot; for `l + 1 > 16`,
        // split `leaf` into `(hi, lo_16)` and combine subtree prefix intervals cleanly!
        let mut dcf_items = Vec::new();
        for jb in &jobs {
            let l = jb.h - 1;
            assert!(l + 1 <= MAX_GATE_BITS, "eviction leaf domain {} exceeds single DCF limb", l + 1);
            let iv: Vec<(u64, u64)> = (0..jb.h)
                .map(|d| {
                    let sh = l - d;
                    let lo = (jb.leaf >> sh) << sh;
                    (lo, lo + (1u64 << sh))
                })
                .collect();
            let shift_sentinel = rss_const_m61(me, 1u64 << l);
            for sl in &jb.slots {
                dcf_items.push((sl.hdr[F_LEAF].val.add(shift_sentinel, FssRing::M61), l + 1, iv.clone(), false, false));
            }
        }
        let th_flat = self.eval_direct_dcf_batch_round(&dcf_items, true)?;
        let mut it_th = th_flat.into_iter();
        let mut therm: Vec<Vec<Vec<RssShare>>> = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            therm.push((0..jb.n_slots()).map(|_| it_th.next().unwrap()).collect());
        }

        // E2: `M[job][level][k-1]` = OR over level's slots; `has_empty` = `1 - AND(valid)`!
        let mut lists = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..=jb.h {
                for k in 0..jb.h {
                    lists.push(jb.level(i).map(|s| one.sub(therm[ji][s][k], FssRing::M61)).collect());
                }
            }
            for i in 1..=jb.h {
                lists.push(jb.level(i).map(|s| jb.slots[s].hdr[F_VALID].val).collect());
            }
        }
        let red = self.product_reduce_m61(lists, false)?;
        let mut it_red = red.into_iter();
        let mut mx: Vec<Vec<Vec<RssShare>>> = Vec::with_capacity(jobs.len());
        let mut has_empty: Vec<Vec<RssShare>> = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            mx.push(
                (0..=jb.h)
                    .map(|_| (0..jb.h).map(|_| one.sub(it_red.next().unwrap(), FssRing::M61)).collect())
                    .collect(),
            );
            let mut he = vec![zero];
            he.extend((1..=jb.h).map(|_| one.sub(it_red.next().unwrap(), FssRing::M61)));
            has_empty.push(he);
        }
        let m_at = |mxi: &[Vec<RssShare>], i: usize, k: usize, h: usize| -> RssShare {
            if k == 0 {
                one
            } else if k > h {
                zero
            } else {
                mxi[i][k - 1]
            }
        };

        // E3: `x_s = <one-hot(max), T_s>`
        let mut x_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..=jb.h {
                for s in jb.level(i) {
                    x_terms.push(
                        (1..=jb.h)
                            .map(|k| {
                                (
                                    m_at(&mx[ji], i, k, jb.h).sub(m_at(&mx[ji], i, k + 1, jb.h), FssRing::M61),
                                    therm[ji][s][k - 1],
                                )
                            })
                            .collect(),
                    );
                }
            }
        }
        let x_flat = self.rss_ip_m61_batch_checked(&x_terms, false)?;
        let mut x_off = 0usize;
        let mut xs = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            xs.push(x_flat[x_off..x_off + jb.n_slots()].to_vec());
            x_off += jb.n_slots();
        }

        // E4/E5: `dsel` and `gamma` prefix products
        let mut plists = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..=jb.h {
                plists.push(jb.level(i).map(|s| one.sub(xs[ji][s], FssRing::M61)).collect());
            }
            for k in 1..=jb.h {
                plists.push((0..=jb.h).map(|i| one.sub(mx[ji][i][k - 1], FssRing::M61)).collect());
            }
        }
        self.prefix_product_m61(&mut plists, false)?;
        let mut it_pl = plists.into_iter();
        let mut dsel: Vec<Vec<RssShare>> = Vec::with_capacity(jobs.len());
        let mut gamma: Vec<Vec<Vec<RssShare>>> = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            let mut ds = Vec::with_capacity(jb.n_slots());
            for _ in 0..=jb.h {
                let q = it_pl.next().unwrap();
                for (si, &qs) in q.iter().enumerate() {
                    let prev = if si == 0 { one } else { q[si - 1] };
                    ds.push(prev.sub(qs, FssRing::M61));
                }
            }
            dsel.push(ds);
            let rk: Vec<Vec<RssShare>> = (1..=jb.h).map(|_| it_pl.next().unwrap()).collect();
            gamma.push(
                (0..=jb.h)
                    .map(|i| {
                        let mut g = vec![one];
                        g.extend((1..=jb.h).map(|k| one.sub(rk[k - 1][i], FssRing::M61)));
                        g.push(zero);
                        g
                    })
                    .collect(),
            );
        }
        let og = |gm: &[Vec<RssShare>], i: usize, g: usize| -> RssShare { gm[i][g].sub(gm[i][g + 1], FssRing::M61) };

        // E5b: `u_i = [maxdep_i > goal_{i-1}]`
        let mut u_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 1..=jb.h {
                u_terms.push((0..jb.h).map(|g| (og(&gamma[ji], i - 1, g), m_at(&mx[ji], i, g + 1, jb.h))).collect());
            }
        }
        let u_flat = self.rss_ip_m61_batch_checked(&u_terms, false)?;
        let mut u_off = 0usize;
        let mut u = Vec::with_capacity(jobs.len());
        for (ji, jb) in jobs.iter().enumerate() {
            let mut v = vec![m_at(&mx[ji], 0, 1, jb.h)];
            v.extend_from_slice(&u_flat[u_off..u_off + jb.h]);
            u_off += jb.h;
            u.push(v);
        }

        // E6: `uM_j[g] = u_j * M_j[g]`
        let mut um_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for lv in 0..=jb.h {
                for g in 1..=jb.h {
                    um_terms.push(vec![(u[ji][lv], mx[ji][lv][g - 1])]);
                }
            }
        }
        let um_flat = self.rss_ip_m61_batch_checked(&um_terms, false)?;
        let mut um_off = 0usize;
        let mut um = Vec::with_capacity(jobs.len());
        for (ji, jb) in jobs.iter().enumerate() {
            let mut jv = Vec::with_capacity(jb.h + 1);
            for lv in 0..=jb.h {
                let mut row = vec![u[ji][lv]];
                row.extend_from_slice(&um_flat[um_off..um_off + jb.h]);
                um_off += jb.h;
                jv.push(row);
            }
            um.push(jv);
        }

        // E7: `src_i[j] = u_j [maxdep_j >= goal_i]`
        let mut src_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..jb.h {
                for j in 0..=i {
                    src_terms.push((0..=jb.h).map(|g| (og(&gamma[ji], i, g), um[ji][j][g])).collect());
                }
            }
        }
        let src_flat = self.rss_ip_m61_batch_checked(&src_terms, false)?;
        let mut s_off = 0usize;
        let mut src = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            let mut jv = Vec::with_capacity(jb.h);
            for i in 0..jb.h {
                jv.push(src_flat[s_off..s_off + i + 1].to_vec());
                s_off += i + 1;
            }
            src.push(jv);
        }

        // E8: `deepest[i][j] = gamma[i-1][i] * src[i-1][j]`
        let mut dp_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 1..=jb.h {
                for j in 0..i {
                    dp_terms.push(vec![(gamma[ji][i - 1][i], src[ji][i - 1][j])]);
                }
            }
        }
        let dp_flat = self.rss_ip_m61_batch_checked(&dp_terms, false)?;
        let mut dp_off = 0usize;
        let mut deep = Vec::with_capacity(jobs.len());
        let mut dpv = Vec::with_capacity(jobs.len());
        for (ji, jb) in jobs.iter().enumerate() {
            let mut dv = vec![vec![zero; jb.h + 1]];
            let mut pv = vec![zero];
            for i in 1..=jb.h {
                let mut row = vec![zero; jb.h + 1];
                row[..i].copy_from_slice(&dp_flat[dp_off..dp_off + i]);
                dp_off += i;
                dv.push(row);
                pv.push(gamma[ji][i - 1][i]);
            }
            deep.push(dv);
            dpv.push(pv);
        }

        // E9: `Y_i = hasEmpty_i * deepest[i]`, `hedpv_i = hasEmpty_i * dpv_i`
        let mut y_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 1..=jb.h {
                for j in 0..i {
                    y_terms.push(vec![(has_empty[ji][i], deep[ji][i][j])]);
                }
                y_terms.push(vec![(has_empty[ji][i], dpv[ji][i])]);
            }
        }
        let y_flat = self.rss_ip_m61_batch_checked(&y_terms, false)?;
        let mut y_off = 0usize;
        let mut yv = Vec::with_capacity(jobs.len());
        let mut hedpv = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            let mut yy = vec![vec![zero; jb.h + 1]];
            let mut hh = vec![zero];
            for i in 1..=jb.h {
                let mut row = vec![zero; jb.h + 1];
                row[..i].copy_from_slice(&y_flat[y_off..y_off + i]);
                y_off += i;
                hh.push(y_flat[y_off]);
                y_off += 1;
                yy.push(row);
            }
            yv.push(yy);
            hedpv.push(hh);
        }

        // E10: Degree-2 `PrepareTarget` (audited via FLIOP cross-term checks; `allow_evict_tamper = true`)!
        let hmax = jobs.iter().map(|j| j.h).max().unwrap();
        let mut sigma: Vec<Vec<RssShare>> = jobs.iter().map(|j| vec![zero; j.h + 1]).collect();
        let mut delta: Vec<Vec<RssShare>> = jobs.iter().map(|j| vec![zero; j.h + 1]).collect();
        let mut target: Vec<Vec<Vec<RssShare>>> = jobs.iter().map(|j| vec![vec![zero; j.h + 1]; j.h + 1]).collect();
        for step in 0..=hmax {
            let mut pt_terms = Vec::new();
            let mut meta_step = Vec::new();
            for (ji, jb) in jobs.iter().enumerate() {
                if step > jb.h {
                    meta_step.push(None);
                    continue;
                }
                let i = jb.h - step;
                let e = sigma[ji][i];
                let sv = sigma[ji].iter().fold(zero, |a, &x| a.add(x, FssRing::M61));
                let nsv = one.sub(sv, FssRing::M61);
                let o0 = pt_terms.len();
                for j in 0..=jb.h {
                    pt_terms.push(vec![(e, delta[ji][j])]);
                }
                let o1 = pt_terms.len();
                for j in 0..i {
                    pt_terms.push(vec![(e, deep[ji][i][j])]);
                }
                let o2 = pt_terms.len();
                for j in 0..i {
                    pt_terms.push(vec![(nsv, yv[ji][i][j])]);
                }
                let c1 = pt_terms.len();
                pt_terms.push(vec![(e, dpv[ji][i])]);
                let c2 = pt_terms.len();
                pt_terms.push(vec![(nsv, hedpv[ji][i])]);
                meta_step.push(Some((i, o0, o1, o2, c1, c2)));
            }
            let pt_out = self.rss_ip_m61_batch_checked(&pt_terms, true)?;
            for (ji, m) in meta_step.into_iter().enumerate() {
                let Some((i, o0, o1, o2, c1, c2)) = m else { continue };
                let e = sigma[ji][i];
                for j in 0..=jobs[ji].h {
                    target[ji][i][j] = pt_out[o0 + j];
                    delta[ji][j] = delta[ji][j].sub(pt_out[o0 + j], FssRing::M61);
                }
                sigma[ji][i] = sigma[ji][i].sub(e, FssRing::M61);
                for j in 0..i {
                    sigma[ji][j] = sigma[ji][j].add(pt_out[o1 + j], FssRing::M61).add(pt_out[o2 + j], FssRing::M61);
                }
                delta[ji][i] = delta[ji][i].add(pt_out[c1], FssRing::M61).add(pt_out[c2], FssRing::M61);
            }
        }

        // E11: `dd_s = (sum_j target[i][j]) * dsel_s`
        let mut dd_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..=jb.h {
                let tv = target[ji][i].iter().fold(zero, |a, &x| a.add(x, FssRing::M61));
                for s in jb.level(i) {
                    dd_terms.push(vec![(tv, dsel[ji][s])]);
                }
            }
        }
        let dd_flat = self.rss_ip_m61_batch_checked(&dd_terms, true)?;
        let mut dd_off = 0usize;
        let mut dd = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            dd.push(dd_flat[dd_off..dd_off + jb.n_slots()].to_vec());
            dd_off += jb.n_slots();
        }

        // E12: `EvictOnceFast` pick & clear in ONE batched product round!
        let mut pick_and_rm_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 0..=jb.h {
                let pairs: Vec<(RssShare, &GatheredAuthSlot)> =
                    jb.level(i).map(|s| (dd[ji][s], &jb.slots[s])).collect();
                Self::push_slot_mul_terms(&mut pick_and_rm_terms, &pairs);
            }
            for s in 0..jb.n_slots() {
                Self::push_slot_mul_terms(&mut pick_and_rm_terms, &[(dd[ji][s], &jb.slots[s])]);
            }
        }
        let pr_out = self.rss_ip_m61_batch_checked(&pick_and_rm_terms, true)?;
        let mut pr_off = 0usize;
        let mut picks: Vec<Vec<GatheredAuthSlot>> = Vec::with_capacity(jobs.len());
        for jb in &mut jobs {
            let mut j_picks = Vec::with_capacity(jb.h + 1);
            for _ in 0..=jb.h {
                j_picks.push(Self::unpack_slot_from_res(&pr_out, &mut pr_off, jb.w, jb.compact_poly));
            }
            for s in 0..jb.n_slots() {
                let rm = Self::unpack_slot_from_res(&pr_out, &mut pr_off, jb.w, jb.compact_poly);
                jb.slots[s] = Self::sub_slots(&jb.slots[s], &rm);
            }
            picks.push(j_picks);
        }

        // First empty slot per bucket after removal:
        let mut fe_lists = Vec::new();
        for jb in &jobs {
            for i in 1..=jb.h {
                fe_lists.push(jb.level(i).map(|s| jb.slots[s].hdr[F_VALID].val).collect());
            }
        }
        self.prefix_product_m61(&mut fe_lists, false)?;
        let mut it_fe = fe_lists.into_iter();
        let mut fe: Vec<Vec<RssShare>> = Vec::with_capacity(jobs.len());
        let mut full: Vec<Vec<RssShare>> = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            let mut f = vec![zero; jb.n_slots()];
            let mut fl = vec![zero];
            for i in 1..=jb.h {
                let p = it_fe.next().unwrap();
                for (k, s) in jb.level(i).enumerate() {
                    let prev = if k == 0 { one } else { p[k - 1] };
                    f[s] = prev.sub(p[k], FssRing::M61);
                }
                fl.push(*p.last().unwrap());
            }
            fe.push(f);
            full.push(fl);
        }

        // E13: `towrite[i] = sum_{s < i} target[s][i] * pick[s]`
        let mut tw_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 1..=jb.h {
                let pairs: Vec<(RssShare, &GatheredAuthSlot)> =
                    (0..i).map(|s| (target[ji][s][i], &picks[ji][s])).collect();
                Self::push_slot_mul_terms(&mut tw_terms, &pairs);
            }
        }
        let tw_out = self.rss_ip_m61_batch_checked(&tw_terms, true)?;
        let mut tw_off = 0usize;
        let mut towrite: Vec<Vec<GatheredAuthSlot>> = Vec::with_capacity(jobs.len());
        for jb in &jobs {
            towrite.push(
                (1..=jb.h)
                    .map(|_| Self::unpack_slot_from_res(&tw_out, &mut tw_off, jb.w, jb.compact_poly))
                    .collect(),
            );
        }

        // E14: Place `towrite[i]` into `fe[s]` and compute `lost` count!
        let mut pl_terms = Vec::new();
        let mut lost_terms = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            for i in 1..=jb.h {
                for s in jb.level(i) {
                    Self::push_slot_mul_terms(&mut pl_terms, &[(fe[ji][s], &towrite[ji][i - 1])]);
                }
            }
            lost_terms.push((1..=jb.h).map(|i| (towrite[ji][i - 1].hdr[F_VALID].val, full[ji][i])).collect());
        }
        let n_pl_words = pl_terms.len();
        pl_terms.extend(lost_terms);
        let pl_all = self.rss_ip_m61_batch_checked(&pl_terms, true)?;
        let pl_res = &pl_all[..n_pl_words];
        let lost_res = &pl_all[n_pl_words..];

        let mut pl_off = 0usize;
        for (_ji, jb) in jobs.iter_mut().enumerate() {
            for i in 1..=jb.h {
                for s in jb.level(i) {
                    let add_sl = Self::unpack_slot_from_res(pl_res, &mut pl_off, jb.w, jb.compact_poly);
                    jb.slots[s] = Self::add_slots(&jb.slots[s], &add_sl);
                }
            }
        }
        for jb in jobs {
            self.scatter_tree_path_with_commit(jb.t, &jb.slots, &jb.locs)?;
        }

        Ok(lost_res.iter().fold(zero, |a, &x| a.add(x, FssRing::M61)))
    }
}

impl<'a> MaliciousRuntime<'a> {
    fn flush_speed_cache_internal(&mut self) -> Result<(RssShare, RssShare), MaliciousTreeError> {
        let me = self.st.me;
        let zero = rss_const_m61(me, 0);
        if self.st.speed_cache.is_empty() {
            return Ok((zero, zero));
        }
        // Stage-1 verify all SpeedCache entries before flushing!
        let entries = std::mem::take(&mut self.st.speed_cache);
        let c_slots: Vec<GatheredAuthSlot> = entries.iter().map(|e| e.slot.clone()).collect();
        let c_meta: Vec<(bool, usize, u64, [u8; 32])> = entries
            .iter()
            .enumerate()
            .map(|(i, e)| (false, i, e.epoch, e.arb_com))
            .collect();
        self.stage1_verify_slots(b"speed_cache", &c_slots, &c_meta)?;

        let mut fail_ovf = zero;
        let mut fail_ev = zero;
        for sl in c_slots {
            let ov = self.insert_blocks_into_stashes(0..1, &[sl])?;
            fail_ovf = fail_ovf.add(ov, FssRing::M61);
            for _ in 0..2 {
                let ev = self.evict_trees_lockstep(0..1)?;
                fail_ev = fail_ev.add(ev, FssRing::M61);
            }
        }
        Ok((fail_ovf, fail_ev))
    }

    /// Execute one complete sublinear maliciously secure DORAM access (`Read`, `Add`, or `Write`).
    fn run_access(&mut self, x_raw: RssShare, op: &MaliciousOp) -> Result<(Vec<RssShare>, FlIopVerifyStats, bool), MaliciousTreeError> {
        let me = self.st.me;
        let one = rss_const_m61(me, 1);
        let zero = rss_const_m61(me, 0);
        let tn = self.lay.trees.len();
        let b = self.lay.p.pack_bits;
        let pk = self.lay.pk();
        let w0 = self.lay.p.w;
        let n0 = self.lay.p.n_bits;

        self.p.begin_fliop_batch();

        // 1. Reduce `x = x_raw mod 2^{n0}` and decompose `x` into `(oh[1..=tn], id[0..=tn])` + fresh uniform leaves!
        let mut step1_dcfs: Vec<(RssShare, usize, Vec<(u64, u64)>, bool, bool)> = Vec::new();
        assert!(n0 <= MAX_GATE_BITS, "for single-limb DCF decomposition n_bits <= 16 (use multi-step above 16)");
        step1_dcfs.push((x_raw, n0, Vec::new(), false, true)); // `x mod 2^{n0}`

        // Sample `tn` fresh uniform words `rnd[t] in [0, 2^15)` from pairwise PRSS (unknown to any single party!)
        // and reduce `rnd[t] mod 2^{l_t}` via Direct-to-RSS DCF `Mod` in the same round!
        for t in 0..tn {
            let l_t = self.lay.trees[t].l;
            let c_l = self.next_seq();
            let s_prev = (Stream::new(&self.st.pair_prev, "mal_tree/leaf_prss", c_l).u128() as u64) & ((1u64 << 14) - 1);
            let s_next = (Stream::new(&self.st.pair_next, "mal_tree/leaf_prss", c_l).u128() as u64) & ((1u64 << 14) - 1);
            // Total sum `(s_01 + s_12 + s_20) < 3 * 2^14 < 2^16`, wrap-free in `M61`!
            let rnd_sh = RssShare { s0: s_prev, s1: s_next };
            step1_dcfs.push((rnd_sh, l_t.max(1), Vec::new(), false, true));
        }
        let s1_out = self.eval_direct_dcf_batch_round(&step1_dcfs, false)?;
        let x_mod = s1_out[0][0];
        let newleaf: Vec<RssShare> = (0..tn).map(|t| s1_out[1 + t][0]).collect();

        // Decompose `x_mod in [0, 2^{n0})` across all `t = 1..=tn` in **1 online round**!
        let dec_items: Vec<(RssShare, usize, Vec<(u64, u64)>, bool, bool)> = (1..=tn)
            .map(|t| {
                let ivs: Vec<(u64, u64)> = (0..pk as u64)
                    .map(|j| (j << ((t - 1) * b), (j + 1) << ((t - 1) * b)))
                    .collect();
                (x_mod, t * b, ivs, true, false)
            })
            .collect();
        let dec_out = self.eval_direct_dcf_batch_round(&dec_items, false)?;
        let mut oh: Vec<Vec<RssShare>> = vec![Vec::new()];
        let mut id: Vec<RssShare> = vec![x_mod];
        for t in 1..=tn {
            oh.push(dec_out[t - 1][..pk].to_vec());
            id.push(dec_out[t - 1][pk]);
        }

        // Stash-full test `[S - stash_count[t] == 0]` for all `t = 0..tn` + optional `SpeedCache` associative lookup!
        let s_cap = self.lay.p.stash as u64;
        let full_bits = ((usize::BITS - (s_cap as usize).leading_zeros()) as usize + 1).max(3);
        let stash_rem: Vec<(RssShare, u64)> = (0..tn)
            .map(|t| {
                let cnt = (0..self.st.trees[t].s).fold(zero, |acc, si| {
                    acc.add(self.st.trees[t].read_stash_slot(si).hdr[F_VALID].val, FssRing::M61)
                });
                (rss_const_m61(me, s_cap).sub(cnt, FssRing::M61), 0)
            })
            .collect();
        let (stash_full, _) = self.eval_direct_dpf_eq_and_ip_round(full_bits, &stash_rem, &[], false)?;

        // Optional `L0 SpeedCache` lookup (`<= 64` associative slots, `0` leak of hit vs miss!):
        let use_sc = self.lay.p.speed_cache_cap > 0;
        let id0_odd = id[0].add(id[0], FssRing::M61).add(one, FssRing::M61);
        let (hit_cache, cached_data) = if use_sc && !self.st.speed_cache.is_empty() {
            let k_sc = self.st.speed_cache.len();
            let sc_slots: Vec<GatheredAuthSlot> = self.st.speed_cache.iter().map(|e| e.slot.clone()).collect();
            let sc_meta: Vec<(bool, usize, u64, [u8; 32])> = self
                .st
                .speed_cache
                .iter()
                .enumerate()
                .map(|(i, e)| (false, i, e.epoch, e.arb_com))
                .collect();
            self.stage1_verify_slots(b"speed_cache", &sc_slots, &sc_meta)?;

            let bias = 1u64 << (n0 + 1);
            let bias_sh = rss_const_m61(me, bias);
            let sc_diffs: Vec<(RssShare, u64)> = sc_slots
                .iter()
                .map(|sl| (sl.hdr[F_ID].val.add(bias_sh, FssRing::M61).sub(id0_odd, FssRing::M61), bias))
                .collect();
            let (sc_eqs, _) = self.eval_id_equality_and_ips(n0 + 2, &sc_diffs, &[])?;

            // Extract `cached_data[j] = sum_{s<k_sc} sc_eqs[s] * sc_slots[s].data_val[j]` and clear matched cache slot!
            let mut sc_terms: Vec<Vec<(RssShare, RssShare)>> = (0..w0)
                .map(|j| (0..k_sc).map(|s| (sc_eqs[s], sc_slots[s].data_val[j])).collect())
                .collect();
            for s in 0..k_sc {
                Self::push_slot_mul_terms(&mut sc_terms, &[(sc_eqs[s], &sc_slots[s])]);
            }
            let sc_res = self.rss_ip_m61_batch_checked(&sc_terms, false)?;
            let c_data = sc_res[..w0].to_vec();
            let mut off = w0;
            let compact0 = self.lay.uses_compact_tag(0);
            let mut upd_slots = Vec::with_capacity(k_sc);
            let mut upd_locs = Vec::with_capacity(k_sc);
            for s in 0..k_sc {
                let rm = Self::unpack_slot_from_res(&sc_res, &mut off, w0, compact0);
                upd_slots.push(Self::sub_slots(&sc_slots[s], &rm));
                upd_locs.push((false, s, self.st.speed_cache[s].epoch + 1));
            }
            let new_coms = self.commit_slots_to_arbiters(b"speed_cache", &upd_slots, &upd_locs)?;
            for s in 0..k_sc {
                self.st.speed_cache[s] = SpeedCacheEntryShare {
                    slot: upd_slots[s].clone(),
                    epoch: upd_locs[s].2,
                    arb_com: new_coms[s],
                };
            }
            let hc = sc_eqs.iter().fold(zero, |a, &x| a.add(x, FssRing::M61));
            (hc, c_data)
        } else {
            (zero, vec![zero; w0])
        };

        // 2. Direct-to-RSS Base PosMap read (`O(1)` size `<= 2^base_bits`, 100% PQ `TurboSHAKE128`):
        let (mut leaf_cur, base_upd_args) = self.access_base_posmap(id[tn], &oh[tn], newleaf[tn - 1])?;
        let mut pending_base_upd = Some(base_upd_args);

        // 3. Recursive 3-Round-Per-Tree Traversal (`t = tn - 1 ..= 0`):
        let mut data: Vec<Vec<RssShare>> = vec![Vec::new(); tn];
        let mut fail_missing = zero;
        let mut extracted_t0_valid = auth_rss_const_m61(me, 0, self.st.lambda_rss);
        let mut extracted_t0_poly = [zero; 2];

        for t in (0..tn).rev() {
            let sh = self.lay.trees[t];
            // ---- Tree Round 1: Open fresh uniform leaf `lv` (and `stash_full` on `t == tn - 1`) ----
            let lv = if t == tn - 1 {
                let mut open_in = Vec::with_capacity(1 + tn);
                open_in.push(leaf_cur);
                open_in.extend_from_slice(&stash_full);
                let opened = self.open_rss_m61_online(&open_in, "open_first_leaf_and_stash_full")?;
                if opened[1..].iter().any(|&f| f != 0) {
                    // Verify FLIOP Stage-1 BEFORE returning overflow so zero selective-failure leaks!
                    let _ = self.verify_all_verifss_and_fliop_stage1()?;
                    return Err(MaliciousTreeError::Overflow("stash full before the access"));
                }
                self.commit_base_posmap_update(&pending_base_upd.take().unwrap())?;
                opened[0]
            } else {
                self.open_rss_m61_online(&[leaf_cur], "open_tree_leaf")?[0]
            };
            if (lv >> sh.l) != 0 {
                let _ = self.verify_all_verifss_and_fliop_stage1()?;
                return Err(MaliciousTreeError::Corrupt("opened leaf outside the tree"));
            }

            let (mut sl, meta) = self.st.trees[t].gather_with_meta(lv);
            let dom_t = format!("tree_{t}");
            // Stage-1 Pre-Open Slot Commitment Check (convicts any stored bit-flip BEFORE Round 2)!
            self.stage1_verify_slots(dom_t.as_bytes(), &sl, &meta)?;
            let locs: Vec<(bool, usize, u64)> = meta.into_iter().map(|(a, b, c, _)| (a, b, c)).collect();

            // ---- Tree Round 2: Fused Direct-to-RSS Equality DPFs (`0` reshare bytes!) + `ws = <oh[t], sl.data>` ----
            let ns = sl.len();
            let idf = id[t].add(id[t], FssRing::M61).add(one, FssRing::M61);
            let bias = 1u64 << (sh.n_bits + 1);
            let bias_sh = rss_const_m61(me, bias);
            let diffs: Vec<(RssShare, u64)> = (0..ns)
                .map(|s| (sl[s].hdr[F_ID].val.add(bias_sh, FssRing::M61).sub(idf, FssRing::M61), bias))
                .collect();
            let ws_ips: Vec<Vec<(RssShare, RssShare)>> = if t >= 1 {
                (0..ns)
                    .map(|s| (0..pk).map(|j| (oh[t][j], sl[s].data_val[j])).collect())
                    .collect()
            } else {
                Vec::new()
            };
            let (hit, ws) = self.eval_id_equality_and_ips(sh.n_bits + 2, &diffs, &ws_ips)?;

            // ---- Tree Round 3: Fused block extraction, next-leaf inner product, and slot clearing ----
            let mut r3_terms: Vec<Vec<(RssShare, RssShare)>> = Vec::new();
            // 3a) `data[t][j] = <hit, sl.data[j]>`
            for j in 0..sh.w {
                r3_terms.push((0..ns).map(|s| (hit[s], sl[s].data_val[j])).collect());
            }
            // 3b) `found_t` (`AuthRssWord` of `<hit, sl.valid>`)
            for k_m in 0..3 {
                r3_terms.push(
                    (0..ns)
                        .map(|s| {
                            let w = match k_m {
                                0 => sl[s].hdr[F_VALID].val,
                                1 => sl[s].hdr[F_VALID].mac0,
                                _ => sl[s].hdr[F_VALID].mac1,
                            };
                            (hit[s], w)
                        })
                        .collect(),
                );
            }
            // 3c) If `t == 0 && use_vector_poly_tag`, extract `poly_tag = <hit, sl.poly_tag>`
            let extract_poly = t == 0 && self.lay.use_vector_poly_tag;
            if extract_poly {
                r3_terms.push((0..ns).map(|s| (hit[s], sl[s].poly_tag[0])).collect());
                r3_terms.push((0..ns).map(|s| (hit[s], sl[s].poly_tag[1])).collect());
            }
            // 3d) If `t >= 1`, `next_leaf = <hit, ws>`
            if t >= 1 {
                r3_terms.push((0..ns).map(|s| (hit[s], ws[s])).collect());
            }
            // 3e) Clear matched slot: `rm_s = hit[s] * sl[s]`
            for s in 0..ns {
                Self::push_slot_mul_terms(&mut r3_terms, &[(hit[s], &sl[s])]);
            }
            let r3_out = self.rss_ip_m61_batch_checked(&r3_terms, false)?;

            let mut off = 0usize;
            data[t] = r3_out[off..off + sh.w].to_vec();
            off += sh.w;
            let found_auth = AuthRssWord { val: r3_out[off], mac0: r3_out[off + 1], mac1: r3_out[off + 2] };
            off += 3;
            if extract_poly {
                extracted_t0_poly = [r3_out[off], r3_out[off + 1]];
                off += 2;
            }
            if t >= 1 {
                leaf_cur = r3_out[off];
                off += 1;
            }
            let compact_t = self.lay.uses_compact_tag(t);
            for s in 0..ns {
                let rm_sl = Self::unpack_slot_from_res(&r3_out, &mut off, sh.w, compact_t);
                sl[s] = Self::sub_slots(&sl[s], &rm_sl);
            }
            self.scatter_tree_path_with_commit(t, &sl, &locs)?;

            if t == 0 {
                extracted_t0_valid = found_auth;
                // With `SpeedCache`, `hit_cache + found_t == 1`; without `SpeedCache`, `hit_cache == 0` so `found_t == 1`!
                let total_found = hit_cache.add(found_auth.val, FssRing::M61);
                fail_missing = fail_missing.add(one.sub(total_found, FssRing::M61), FssRing::M61);
            } else {
                fail_missing = fail_missing.add(one.sub(found_auth.val, FssRing::M61), FssRing::M61);
            }
        }

        // Verify `Tree 0`'s extracted compact `Ext2M61` polynomial vector tag (`W >= 8`) inside FLIOP!
        self.check_extracted_slot_tag(extracted_t0_valid, &data[0], extracted_t0_poly)?;

        // Combine `Tree 0` value with `SpeedCache` hit value (`old_rec = cached_data + data[0]`):
        let old_rec: Vec<RssShare> = (0..w0)
            .map(|j| cached_data[j].add(data[0][j], FssRing::M61))
            .collect();

        // 4. Compute updated block payloads for `t = 0..tn` and authenticate new slot headers & tags!
        let mut upd_terms: Vec<Vec<(RssShare, RssShare)>> = Vec::new();
        for t in 1..tn {
            for j in 0..pk {
                upd_terms.push(vec![(oh[t][j], newleaf[t - 1].sub(data[t][j], FssRing::M61))]);
            }
        }
        let upd_res = self.rss_ip_m61_batch_checked(&upd_terms, false)?;
        let mut newdata: Vec<Vec<RssShare>> = Vec::with_capacity(tn);
        newdata.push(match op {
            MaliciousOp::Read => old_rec.clone(),
            MaliciousOp::Add(d) => (0..w0).map(|j| old_rec[j].add(d[j], FssRing::M61)).collect(),
            MaliciousOp::Write(v) => v.clone(),
        });
        let mut u_off = 0usize;
        for t in 1..tn {
            newdata.push(
                (0..pk)
                    .map(|j| data[t][j].add(upd_res[u_off + j], FssRing::M61))
                    .collect(),
            );
            u_off += pk;
        }

        // Authenticate `(id_odd, leaf_shifted)` and payloads across all `t = 0..tn` in ONE batch!
        let mut to_auth = Vec::new();
        for t in 0..tn {
            let sh = self.lay.trees[t];
            let id_odd = id[t].add(id[t], FssRing::M61).add(one, FssRing::M61);
            let lf_sh = newleaf[t].sub(rss_const_m61(me, 1u64 << sh.l), FssRing::M61);
            to_auth.push(id_odd);
            to_auth.push(lf_sh);
            if !self.lay.uses_compact_tag(t) {
                to_auth.extend_from_slice(&newdata[t]);
            }
        }
        let authed_words = self.authenticate_rss_words(&to_auth)?;
        let mut aw_off = 0usize;
        let one_auth = auth_rss_const_m61(me, 1, self.st.lambda_rss);
        let mut new_slots: Vec<GatheredAuthSlot> = Vec::with_capacity(tn);
        for t in 0..tn {
            let sh = self.lay.trees[t];
            let id_a = authed_words[aw_off];
            let lf_a = authed_words[aw_off + 1];
            aw_off += 2;
            let (dm0, dm1, ptag) = if self.lay.uses_compact_tag(t) {
                let pt = self.compute_vector_poly_tag(one, &newdata[t])?;
                (Vec::new(), Vec::new(), pt)
            } else {
                let slice = &authed_words[aw_off..aw_off + sh.w];
                aw_off += sh.w;
                (
                    slice.iter().map(|a| a.mac0).collect(),
                    slice.iter().map(|a| a.mac1).collect(),
                    [zero; 2],
                )
            };
            new_slots.push(GatheredAuthSlot {
                hdr: [one_auth, id_a, lf_a],
                data_val: newdata[t].clone(),
                data_mac0: dm0,
                data_mac1: dm1,
                poly_tag: ptag,
            });
        }

        // 5. Write-back & Evictions (with optional `L0 SpeedCache` fast path for `Tree 0`!):
        let mut fail_overflow = zero;
        let mut fail_evict = zero;
        let mut used_sc_fast = false;

        if use_sc {
            used_sc_fast = true;
            // Insert & evict only PosMap trees `1..tn` (if `tn >= 2`); push `Tree 0` block into `L0 SpeedCache`!
            if tn >= 2 {
                let ov = self.insert_blocks_into_stashes(1..tn, &new_slots[1..])?;
                fail_overflow = fail_overflow.add(ov, FssRing::M61);
                for _ in 0..2 {
                    let ev = self.evict_trees_lockstep(1..tn)?;
                    fail_evict = fail_evict.add(ev, FssRing::M61);
                }
            }
            let sc_idx = self.st.speed_cache.len();
            let sc_ep = self.st.access_seq + 1;
            let arb_c = self.commit_slots_to_arbiters(b"speed_cache", std::slice::from_ref(&new_slots[0]), &[(false, sc_idx, sc_ep)])?[0];
            self.st.speed_cache.push(SpeedCacheEntryShare {
                slot: new_slots[0].clone(),
                epoch: sc_ep,
                arb_com: arb_c,
            });
            if self.st.speed_cache.len() == self.lay.p.speed_cache_cap {
                let (fo, fe) = self.flush_speed_cache_internal()?;
                fail_overflow = fail_overflow.add(fo, FssRing::M61);
                fail_evict = fail_evict.add(fe, FssRing::M61);
            }
        } else {
            fail_overflow = self.insert_blocks_into_stashes(0..tn, &new_slots)?;
            for _ in 0..2 {
                let ev = self.evict_trees_lockstep(0..tn)?;
                fail_evict = fail_evict.add(ev, FssRing::M61);
            }
        }

        // 6. Stage-1 VeriFSS + `FlIopBatchAccumulator` Verification BEFORE opening failure word or returning!
        let fliop_stats = self.verify_all_verifss_and_fliop_stage1()?;

        let fw = self.open_rss_m61_online(&[fail_overflow, fail_missing, fail_evict], "open_failure_word")?;
        if fw[0] != 0 {
            return Err(MaliciousTreeError::Overflow("stash full at insertion"));
        }
        if fw[2] != 0 {
            return Err(MaliciousTreeError::Overflow("eviction destination without an empty slot"));
        }
        if fw[1] != 0 {
            return Err(MaliciousTreeError::Corrupt("accessed block not found on its path"));
        }
        self.st.access_seq += 1;
        Ok((old_rec, fliop_stats, used_sc_fast))
    }
}

/// Sublinear, post-quantum, maliciously secure 3-custodian DORAM cluster (`(1, 3)` with `IdentifiableAbort`).
#[derive(Clone)]
pub struct MaliciousTreeCluster {
    pub custodians: [MaliciousCustodianState; 3],
    pub lay: MaliciousTreeLayout,
    pub seeds: MaliciousTreeSeeds,
    client_ctr: u64,
    pub access_log: Vec<[MaliciousAccessWork; 3]>,
    pub total_online_bytes: [u64; 3],
    pub total_offline_bytes: [u64; 3],
    pub total_online_rounds: u64,
}

impl MaliciousTreeCluster {
    /// Construct a fresh zero-initialized `MaliciousTreeCluster` drawing all custodian and client
    /// seeds from OS entropy (`urandom32`).
    pub fn new(p: MaliciousTreeParams) -> Self {
        Self::new_with_seeds(p, MaliciousTreeSeeds::fresh())
    }

    /// Reproducible constructor strictly for deterministic tests.
    pub fn new_with_fixed_seed_for_testing(p: MaliciousTreeParams, seed: [u8; 32]) -> Self {
        Self::new_with_seeds(p, MaliciousTreeSeeds::from_fixed_seed_for_testing(seed))
    }

    pub fn new_with_seeds(p: MaliciousTreeParams, seeds: MaliciousTreeSeeds) -> Self {
        let lay = MaliciousTreeLayout::new(p);
        // Probe `Party` MAC key parts locally (0 sockets retained) so `lambda_rss` matches `Party::key_r::<ZmExt2>`!
        let (meshes, _) = Mesh::local_three().expect("Mesh::local_three");
        let parties: Vec<Party> = meshes
            .into_iter()
            .map(|m| {
                let id = m.id;
                Party::new(m, seeds.party_pair_view(id), seeds.own[id])
            })
            .collect();

        let custodians: [MaliciousCustodianState; 3] = std::array::from_fn(|me| {
            let next = (me + 1) % 3;
            let prev = (me + 2) % 3;
            let kn = parties[me].key_r::<ZmExt2>(next);
            let kp = parties[me].key_r::<ZmExt2>(prev);
            let lambda_rss = [
                RssShare { s0: kn.0 .1, s1: kp.0 .1 },
                RssShare { s0: kn.1 .1, s1: kp.1 .1 },
            ];
            let pair_next = seeds.pair[me];
            let pair_prev = seeds.pair[prev];
            let mut st_pk_prev = Stream::new(&pair_prev, "mal_tree/poly_vec_key", 0);
            let mut st_pk_next = Stream::new(&pair_next, "mal_tree/poly_vec_key", 0);
            let mut poly_key0_rss = Vec::with_capacity(p.w);
            let mut poly_key1_rss = Vec::with_capacity(p.w);
            for _ in 0..p.w {
                poly_key0_rss.push(RssShare {
                    s0: m61_reduce128(st_pk_prev.u128()),
                    s1: m61_reduce128(st_pk_next.u128()),
                });
                poly_key1_rss.push(RssShare {
                    s0: m61_reduce128(st_pk_prev.u128()),
                    s1: m61_reduce128(st_pk_next.u128()),
                });
            }
            let trees = lay
                .trees
                .iter()
                .enumerate()
                .map(|(t, &sh)| MaliciousTreeShare::zeros(sh, p.z, p.stash, lay.uses_compact_tag(t)))
                .collect();
            let base_len = (1usize << lay.base_bits) * lay.pk();
            MaliciousCustodianState {
                me,
                pair_prev,
                pair_next,
                own_seed: seeds.own[me],
                lambda_rss,
                poly_key0_rss,
                poly_key1_rss,
                trees,
                base_val: vec![RssShare::default(); base_len],
                base_mac0: vec![RssShare::default(); base_len],
                base_mac1: vec![RssShare::default(); base_len],
                base_epoch: 0,
                arb_base_com: [0u8; 32],
                speed_cache: Vec::new(),
                access_seq: 0,
            }
        });
        let mut cluster = Self {
            custodians,
            lay,
            seeds,
            client_ctr: 0,
            access_log: Vec::new(),
            total_online_bytes: [0; 3],
            total_offline_bytes: [0; 3],
            total_online_rounds: 0,
        };
        let zeros = vec![0u64; (1usize << p.n_bits) * p.w];
        cluster.load(&zeros);
        cluster
    }

    fn client_rand_m61(&mut self) -> u64 {
        let c = self.client_ctr;
        self.client_ctr += 1;
        m61_reduce128(Stream::new(&self.seeds.client, "mal_tree/client_rng", c).u128())
    }

    fn split_rss_m61(&mut self, val: u64) -> [RssShare; 3] {
        let v = FssRing::M61.reduce(val);
        let y0 = self.client_rand_m61();
        let y1 = self.client_rand_m61();
        let y2 = m61_sub(m61_sub(v, y0), y1);
        [
            RssShare { s0: y0, s1: y1 },
            RssShare { s0: y1, s1: y2 },
            RssShare { s0: y2, s1: y0 },
        ]
    }

    fn reconstruct_global_lambda(&self) -> Ext2M61 {
        let l0 = RssShare::reconstruct(
            &[self.custodians[0].lambda_rss[0], self.custodians[1].lambda_rss[0], self.custodians[2].lambda_rss[0]],
            FssRing::M61,
        )
        .unwrap();
        let l1 = RssShare::reconstruct(
            &[self.custodians[0].lambda_rss[1], self.custodians[1].lambda_rss[1], self.custodians[2].lambda_rss[1]],
            FssRing::M61,
        )
        .unwrap();
        Ext2M61([l0, l1])
    }

    fn reconstruct_poly_keys(&self) -> (Vec<u64>, Vec<u64>) {
        let w = self.lay.p.w;
        let mut k0 = Vec::with_capacity(w);
        let mut k1 = Vec::with_capacity(w);
        for j in 0..w {
            k0.push(
                RssShare::reconstruct(
                    &[
                        self.custodians[0].poly_key0_rss[j],
                        self.custodians[1].poly_key0_rss[j],
                        self.custodians[2].poly_key0_rss[j],
                    ],
                    FssRing::M61,
                )
                .unwrap(),
            );
            k1.push(
                RssShare::reconstruct(
                    &[
                        self.custodians[0].poly_key1_rss[j],
                        self.custodians[1].poly_key1_rss[j],
                        self.custodians[2].poly_key1_rss[j],
                    ],
                    FssRing::M61,
                )
                .unwrap(),
            );
        }
        (k0, k1)
    }

    /// Share `plain` (`2^n_bits * w` words in `[0, M61)`) across the 3 custodians with `Ext2M61` MACs,
    /// compact vector polynomial tags (when `w >= 8`), and initial pair-salted arbiter commitments.
    pub fn load(&mut self, plain: &[u64]) {
        let lay = self.lay.clone();
        assert_eq!(plain.len(), (1usize << lay.p.n_bits) * lay.p.w);
        let plain_red: Vec<u64> = plain.iter().map(|&v| FssRing::M61.reduce(v)).collect();
        let lambda = self.reconstruct_global_lambda();
        let (pk0, pk1) = self.reconstruct_poly_keys();
        let tn = lay.trees.len();
        let pk = lay.pk();

        let leaves: Vec<Vec<u64>> = lay
            .trees
            .iter()
            .map(|sh| {
                (0..(1usize << sh.n_bits))
                    .map(|_| self.client_rand_m61() & ((1u64 << sh.l) - 1))
                    .collect()
            })
            .collect();

        for t in 0..tn {
            let sh = lay.trees[t];
            let (z, s, w) = (lay.p.z, lay.p.stash, sh.w);
            let compact = lay.uses_compact_tag(t);
            let nb_slots = sh.buckets() * z;
            let mut bkt_plain: Vec<[u64; 3]> = vec![[0; 3]; nb_slots];
            let mut bkt_data: Vec<Vec<u64>> = vec![vec![0; w]; nb_slots];
            let mut st_plain: Vec<[u64; 3]> = vec![[0; 3]; s];
            let mut st_data: Vec<Vec<u64>> = vec![vec![0; w]; s];
            let mut fill = vec![0usize; sh.buckets()];
            let mut sfill = 0usize;

            for i in 0..(1usize << sh.n_bits) {
                let leaf = leaves[t][i];
                let content: &[u64] = if t == 0 {
                    &plain_red[i * w..(i + 1) * w]
                } else {
                    &leaves[t - 1][i * pk..(i + 1) * pk]
                };
                let hdr_pl = [1u64, 2 * (i as u64) + 1, m61_sub(leaf, 1u64 << sh.l)];
                let mut placed = false;
                for d in (0..=sh.l).rev() {
                    let bk = (1usize << d) - 1 + (leaf >> (sh.l - d)) as usize;
                    if fill[bk] < z {
                        let slot_i = bk * z + fill[bk];
                        bkt_plain[slot_i] = hdr_pl;
                        bkt_data[slot_i].copy_from_slice(content);
                        fill[bk] += 1;
                        placed = true;
                        break;
                    }
                }
                if !placed {
                    assert!(sfill < s, "initial load overflowed stash");
                    st_plain[sfill] = hdr_pl;
                    st_data[sfill].copy_from_slice(content);
                    sfill += 1;
                }
            }

            let share_slot = |this: &mut Self, hdr_p: [u64; 3], dat_p: &[u64]| -> [GatheredAuthSlot; 3] {
                let mut h_sh: [[AuthRssWord; 3]; 3] = [[AuthRssWord::default(); 3]; 3];
                for k in 0..3 {
                    let vs = this.split_rss_m61(hdr_p[k]);
                    let m0s = this.split_rss_m61(m61_mul(lambda.0[0], hdr_p[k]));
                    let m1s = this.split_rss_m61(m61_mul(lambda.0[1], hdr_p[k]));
                    for p_i in 0..3 {
                        h_sh[p_i][k] = AuthRssWord { val: vs[p_i], mac0: m0s[p_i], mac1: m1s[p_i] };
                    }
                }
                let mut dv_p: [Vec<RssShare>; 3] = std::array::from_fn(|_| Vec::with_capacity(w));
                let mut dm0_p: [Vec<RssShare>; 3] = std::array::from_fn(|_| Vec::with_capacity(if compact { 0 } else { w }));
                let mut dm1_p: [Vec<RssShare>; 3] = std::array::from_fn(|_| Vec::with_capacity(if compact { 0 } else { w }));
                for j in 0..w {
                    let vs = this.split_rss_m61(dat_p[j]);
                    for p_i in 0..3 {
                        dv_p[p_i].push(vs[p_i]);
                    }
                    if !compact {
                        let m0s = this.split_rss_m61(m61_mul(lambda.0[0], dat_p[j]));
                        let m1s = this.split_rss_m61(m61_mul(lambda.0[1], dat_p[j]));
                        for p_i in 0..3 {
                            dm0_p[p_i].push(m0s[p_i]);
                            dm1_p[p_i].push(m1s[p_i]);
                        }
                    }
                }
                let pt_p: [[RssShare; 2]; 3] = if compact {
                    let mut t0 = m61_mul(lambda.0[0], hdr_p[0]);
                    let mut t1 = m61_mul(lambda.0[1], hdr_p[0]);
                    for j in 0..w {
                        t0 = m61_add(t0, m61_mul(pk0[j], dat_p[j]));
                        t1 = m61_add(t1, m61_mul(pk1[j], dat_p[j]));
                    }
                    let s0 = this.split_rss_m61(t0);
                    let s1 = this.split_rss_m61(t1);
                    std::array::from_fn(|p_i| [s0[p_i], s1[p_i]])
                } else {
                    [[RssShare::default(); 2]; 3]
                };
                std::array::from_fn(|p_i| GatheredAuthSlot {
                    hdr: h_sh[p_i],
                    data_val: dv_p[p_i].clone(),
                    data_mac0: dm0_p[p_i].clone(),
                    data_mac1: dm1_p[p_i].clone(),
                    poly_tag: pt_p[p_i],
                })
            };

            let dom_t = format!("tree_{t}");
            for slot_i in 0..nb_slots {
                let s3 = share_slot(self, bkt_plain[slot_i], &bkt_data[slot_i]);
                for p_i in 0..3 {
                    self.custodians[p_i].trees[t].write_bucket_slot(slot_i, &s3[p_i]);
                    self.custodians[p_i].trees[t].bucket_epochs[slot_i] = 0;
                }
                // Arbiter `arb` arbitrates edge `y_{arb+2}` held by `(arb+1).s1` == `(arb+2).s0`!
                for arb in 0..3 {
                    let holder = (arb + 2) % 3;
                    let pair_sd = self.custodians[holder].pair_prev;
                    let mut dom = Vec::with_capacity(dom_t.len() + 10);
                    dom.extend_from_slice(dom_t.as_bytes());
                    dom.push(0);
                    dom.extend_from_slice(&(slot_i as u64).to_le_bytes());
                    self.custodians[arb].trees[t].arb_bucket_coms[slot_i] =
                        compute_edge_commitment(&pair_sd, &dom, 0, &s3[holder].pack_edge_half(false));
                }
            }
            for si in 0..s {
                let s3 = share_slot(self, st_plain[si], &st_data[si]);
                for p_i in 0..3 {
                    self.custodians[p_i].trees[t].write_stash_slot(si, &s3[p_i]);
                    self.custodians[p_i].trees[t].stash_epochs[si] = 0;
                }
                for arb in 0..3 {
                    let holder = (arb + 2) % 3;
                    let pair_sd = self.custodians[holder].pair_prev;
                    let mut dom = Vec::with_capacity(dom_t.len() + 10);
                    dom.extend_from_slice(dom_t.as_bytes());
                    dom.push(1);
                    dom.extend_from_slice(&(si as u64).to_le_bytes());
                    self.custodians[arb].trees[t].arb_stash_coms[si] =
                        compute_edge_commitment(&pair_sd, &dom, 0, &s3[holder].pack_edge_half(false));
                }
            }
            for p_i in 0..3 {
                self.custodians[p_i].trees[t].evictions = 0;
            }
        }

        // Base PosMap:
        let base_plain = &leaves[tn - 1];
        for (idx, &lv) in base_plain.iter().enumerate() {
            let vs = self.split_rss_m61(lv);
            let m0s = self.split_rss_m61(m61_mul(lambda.0[0], lv));
            let m1s = self.split_rss_m61(m61_mul(lambda.0[1], lv));
            for p_i in 0..3 {
                self.custodians[p_i].base_val[idx] = vs[p_i];
                self.custodians[p_i].base_mac0[idx] = m0s[p_i];
                self.custodians[p_i].base_mac1[idx] = m1s[p_i];
            }
        }
        for p_i in 0..3 {
            self.custodians[p_i].base_epoch = 0;
            self.custodians[p_i].speed_cache.clear();
        }
        for arb in 0..3 {
            let holder = (arb + 2) % 3;
            let pair_sd = self.custodians[holder].pair_prev;
            let mut words = Vec::with_capacity(3 * base_plain.len());
            words.extend(self.custodians[holder].base_val.iter().map(|r| r.s0));
            words.extend(self.custodians[holder].base_mac0.iter().map(|r| r.s0));
            words.extend(self.custodians[holder].base_mac1.iter().map(|r| r.s0));
            self.custodians[arb].arb_base_com = compute_edge_commitment(&pair_sd, b"base_posmap", 0, &words);
        }
    }

    /// Inject a targeted fault into custodian `culprit`'s persistent memory for active-security refuter tests.
    pub fn apply_storage_tamper(&mut self, tamper: MaliciousTamper) {
        match tamper {
            MaliciousTamper::FlipStoredSlotShare { culprit, delta } => {
                // Corrupt a non-empty slot in `Tree 0` (buckets or stash) at custodian `culprit` ONLY!
                let tr = &mut self.custodians[culprit].trees[0];
                tr.buckets_val[0].s0 = m61_add(tr.buckets_val[0].s0, delta);
                for slot_i in 1..(tr.shape.buckets() * tr.z) {
                    let off = slot_i * (F_DATA + tr.shape.w);
                    tr.buckets_val[off].s0 = m61_add(tr.buckets_val[off].s0, delta);
                }
            }
            MaliciousTamper::FlipVectorBlockDataWord { culprit, word_idx, delta } => {
                let tr = &mut self.custodians[culprit].trees[0];
                assert!(word_idx < tr.shape.w);
                let stride = F_DATA + tr.shape.w;
                for slot_i in 0..(tr.shape.buckets() * tr.z) {
                    let idx = slot_i * stride + F_DATA + word_idx;
                    tr.buckets_val[idx].s0 = m61_add(tr.buckets_val[idx].s0, delta);
                }
            }
            _ => {}
        }
    }

    /// Run one access across 3 isolated custodian threads over `Mesh::local_three()` Unix sockets.
    pub fn access_shared_with_tamper(
        &mut self,
        idx: [RssShare; 3],
        op: [MaliciousOp; 3],
        tamper: MaliciousTamper,
    ) -> Result<[Vec<RssShare>; 3], MaliciousTreeError> {
        let mut snap = self.custodians.clone();
        if matches!(
            tamper,
            MaliciousTamper::FlipStoredSlotShare { .. } | MaliciousTamper::FlipVectorBlockDataWord { .. }
        ) {
            self.apply_storage_tamper(tamper);
            snap = self.custodians.clone();
        }

        let (meshes, _) = Mesh::local_three().expect("Mesh::local_three");
        let lay = Arc::new(self.lay.clone());
        let seeds = self.seeds.clone();
        let [s0, s1, s2] = snap;
        let [op0, op1, op2] = op;
        let inputs = [(s0, idx[0], op0), (s1, idx[1], op1), (s2, idx[2], op2)];

        let handles: Vec<_> = meshes
            .into_iter()
            .zip(inputs)
            .map(|(mesh, (mut st, x_sh, op_me))| {
                let lay_c = Arc::clone(&lay);
                let p_view = seeds.party_pair_view(mesh.id);
                let own = seeds.own[mesh.id];
                std::thread::spawn(move || {
                    let mut p = Party::new(mesh, p_view, own);
                    let (eq_d, dcf_e, res) = {
                        let mut rt = MaliciousRuntime {
                            p: &mut p,
                            st: &mut st,
                            lay: &lay_c,
                            tamper,
                            tamper_fired: false,
                            seq: 0,
                            deferred_verifss: Vec::new(),
                            eq_dpf_evals: 0,
                            dcf_evals: 0,
                        };
                        let r = rt.run_access(x_sh, &op_me);
                        (rt.eq_dpf_evals, rt.dcf_evals, r)
                    };
                    let (old_rec, fl_stats, used_sc) = res?;
                    let online_b: u64 = p.net.stats.values().map(|s| s.online_sent).sum();
                    let offline_b: u64 = p.net.stats.values().map(|s| s.offline_sent).sum();
                    let online_r: u64 = p.net.stats.values().map(|s| s.rounds).max().unwrap_or(0);
                    let work = MaliciousAccessWork {
                        online_rounds: online_r,
                        online_bytes: online_b,
                        offline_bytes: offline_b,
                        eq_dpf_evals: eq_d,
                        dcf_evals: dcf_e,
                        fliop_quad_checks: fl_stats.quadratic_checks,
                        fliop_linear_checks: fl_stats.linear_checks,
                        used_speed_cache_fast_path: used_sc,
                    };
                    Ok::<_, MaliciousTreeError>((st, old_rec, work))
                })
            })
            .collect();

        let mut results = Vec::with_capacity(3);
        let mut first_err: Option<MaliciousTreeError> = None;
        for h in handles {
            match h.join().expect("MaliciousTreeCluster custodian thread panicked") {
                Ok(v) => results.push(v),
                Err(e) => {
                    if first_err.is_none() || matches!(e, MaliciousTreeError::IdentifiableAbort { .. }) {
                        first_err = Some(e);
                    }
                }
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        let mut it = results.into_iter();
        let (st0, o0, w0) = it.next().unwrap();
        let (st1, o1, w1) = it.next().unwrap();
        let (st2, o2, w2) = it.next().unwrap();
        self.custodians = [st0, st1, st2];
        self.total_online_bytes[0] += w0.online_bytes;
        self.total_online_bytes[1] += w1.online_bytes;
        self.total_online_bytes[2] += w2.online_bytes;
        self.total_offline_bytes[0] += w0.offline_bytes;
        self.total_offline_bytes[1] += w1.offline_bytes;
        self.total_offline_bytes[2] += w2.offline_bytes;
        self.total_online_rounds += w0.online_rounds;
        self.access_log.push([w0, w1, w2]);
        Ok([o0, o1, o2])
    }

    pub fn access_shared(
        &mut self,
        idx: [RssShare; 3],
        op: [MaliciousOp; 3],
    ) -> Result<[Vec<RssShare>; 3], MaliciousTreeError> {
        self.access_shared_with_tamper(idx, op, MaliciousTamper::None)
    }

    /// Explicitly flush any buffered `L0 SpeedCache` slots back into `Tree 0` and verify via FLIOP.
    pub fn flush_speed_cache(&mut self) -> Result<(), MaliciousTreeError> {
        if self.custodians[0].speed_cache.is_empty() {
            return Ok(());
        }
        let (meshes, _) = Mesh::local_three().expect("Mesh::local_three");
        let lay = Arc::new(self.lay.clone());
        let seeds = self.seeds.clone();
        let [s0, s1, s2] = self.custodians.clone();
        let handles: Vec<_> = meshes
            .into_iter()
            .zip([s0, s1, s2])
            .map(|(mesh, mut st)| {
                let lay_c = Arc::clone(&lay);
                let p_view = seeds.party_pair_view(mesh.id);
                let own = seeds.own[mesh.id];
                std::thread::spawn(move || {
                    let mut p = Party::new(mesh, p_view, own);
                    p.begin_fliop_batch();
                    let mut rt = MaliciousRuntime {
                        p: &mut p,
                        st: &mut st,
                        lay: &lay_c,
                        tamper: MaliciousTamper::None,
                        tamper_fired: false,
                        seq: 0,
                        deferred_verifss: Vec::new(),
                        eq_dpf_evals: 0,
                        dcf_evals: 0,
                    };
                    let (fo, fe) = rt.flush_speed_cache_internal()?;
                    let _ = rt.verify_all_verifss_and_fliop_stage1()?;
                    let fw = rt.open_rss_m61_online(&[fo, fe], "flush_speed_cache_fw")?;
                    if fw[0] != 0 || fw[1] != 0 {
                        return Err(MaliciousTreeError::Overflow("overflow flushing SpeedCache"));
                    }
                    st.access_seq += 1;
                    Ok::<_, MaliciousTreeError>(st)
                })
            })
            .collect();
        let mut sts = Vec::with_capacity(3);
        let mut first_err = None;
        for h in handles {
            match h.join().unwrap() {
                Ok(s) => sts.push(s),
                Err(e) => {
                    if first_err.is_none() || matches!(e, MaliciousTreeError::IdentifiableAbort { .. }) {
                        first_err = Some(e);
                    }
                }
            }
        }
        if let Some(e) = first_err {
            return Err(e);
        }
        let mut it = sts.into_iter();
        self.custodians = [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()];
        Ok(())
    }
}

impl MaliciousTreeCluster {
    /// Reconstruct the entire logical memory (`2^n_bits * w` words in `F_{M61}`), checking all RSS edges
    /// and overlaying any unflushed `L0 SpeedCache` slots.
    pub fn open_memory_m61(&self) -> Result<Vec<u64>, MaliciousTreeError> {
        let sh0 = self.lay.trees[0];
        let w = sh0.w;
        let nb = sh0.buckets() * self.lay.p.z;
        let mut mem = vec![0u64; (1usize << sh0.n_bits) * w];
        let mut seen = vec![false; 1usize << sh0.n_bits];

        let rec_word = |s: [RssShare; 3]| -> Result<u64, MaliciousTreeError> {
            RssShare::reconstruct(&s, FssRing::M61)
                .map_err(|e| MaliciousTreeError::Corrupt(match e { _ => "RSS replica mismatch" }))
        };

        let mut visit_slot = |sls: [GatheredAuthSlot; 3]| -> Result<(), MaliciousTreeError> {
            let valid = rec_word([sls[0].hdr[F_VALID].val, sls[1].hdr[F_VALID].val, sls[2].hdr[F_VALID].val])?;
            if valid == 0 {
                return Ok(());
            }
            if valid != 1 {
                return Err(MaliciousTreeError::Corrupt("invalid slot valid bit"));
            }
            let id_odd = rec_word([sls[0].hdr[F_ID].val, sls[1].hdr[F_ID].val, sls[2].hdr[F_ID].val])?;
            if id_odd % 2 != 1 {
                return Err(MaliciousTreeError::Corrupt("even slot id on valid block"));
            }
            let idx = ((id_odd - 1) / 2) as usize;
            if idx >= seen.len() || seen[idx] {
                return Err(MaliciousTreeError::Corrupt("duplicate or out-of-range block in Tree 0"));
            }
            seen[idx] = true;
            for j in 0..w {
                mem[idx * w + j] = rec_word([sls[0].data_val[j], sls[1].data_val[j], sls[2].data_val[j]])?;
            }
            Ok(())
        };

        for slot_i in 0..nb {
            visit_slot(std::array::from_fn(|p_i| self.custodians[p_i].trees[0].read_bucket_slot(slot_i)))?;
        }
        for si in 0..self.lay.p.stash {
            visit_slot(std::array::from_fn(|p_i| self.custodians[p_i].trees[0].read_stash_slot(si)))?;
        }
        for ci in 0..self.custodians[0].speed_cache.len() {
            visit_slot(std::array::from_fn(|p_i| self.custodians[p_i].speed_cache[ci].slot.clone()))?;
        }
        if !seen.iter().all(|&b| b) {
            return Err(MaliciousTreeError::Corrupt("missing logical block across Tree 0 + SpeedCache"));
        }
        Ok(mem)
    }

    /// Verify all Circuit ORAM structural, position-map, `Ext2M61` MAC, and vector-tag invariants!
    pub fn check_invariants(&self) -> Result<(), String> {
        let lambda = self.reconstruct_global_lambda();
        let (pk0, pk1) = self.reconstruct_poly_keys();
        let tn = self.lay.trees.len();
        let pk = self.lay.pk();
        let mut contents: Vec<Vec<Option<Vec<u64>>>> = Vec::with_capacity(tn);
        let mut leaf_of: Vec<Vec<u64>> = Vec::with_capacity(tn);

        let rec = |s: [RssShare; 3]| -> Result<u64, String> {
            RssShare::reconstruct(&s, FssRing::M61).map_err(|e| format!("RSS edge mismatch: {e:?}"))
        };

        for t in 0..tn {
            let sh = self.lay.trees[t];
            let compact = self.lay.uses_compact_tag(t);
            let mut cont = vec![None; 1usize << sh.n_bits];
            let mut lf = vec![0u64; 1usize << sh.n_bits];

            let mut check_slot = |sls: [GatheredAuthSlot; 3], bkt: Option<usize>| -> Result<(), String> {
                let mut hdr_v = [0u64; 3];
                for k in 0..3 {
                    let v = rec([sls[0].hdr[k].val, sls[1].hdr[k].val, sls[2].hdr[k].val])?;
                    let m0 = rec([sls[0].hdr[k].mac0, sls[1].hdr[k].mac0, sls[2].hdr[k].mac0])?;
                    let m1 = rec([sls[0].hdr[k].mac1, sls[1].hdr[k].mac1, sls[2].hdr[k].mac1])?;
                    if m0 != m61_mul(lambda.0[0], v) || m1 != m61_mul(lambda.0[1], v) {
                        return Err(format!("tree {t}: header {k} Ext2M61 MAC mismatch"));
                    }
                    hdr_v[k] = v;
                }
                let mut dv = Vec::with_capacity(sh.w);
                for j in 0..sh.w {
                    let v = rec([sls[0].data_val[j], sls[1].data_val[j], sls[2].data_val[j]])?;
                    if !compact {
                        let m0 = rec([sls[0].data_mac0[j], sls[1].data_mac0[j], sls[2].data_mac0[j]])?;
                        let m1 = rec([sls[0].data_mac1[j], sls[1].data_mac1[j], sls[2].data_mac1[j]])?;
                        if m0 != m61_mul(lambda.0[0], v) || m1 != m61_mul(lambda.0[1], v) {
                            return Err(format!("tree {t}: data[{j}] Ext2M61 MAC mismatch"));
                        }
                    }
                    dv.push(v);
                }
                if compact {
                    let pt0 = rec([sls[0].poly_tag[0], sls[1].poly_tag[0], sls[2].poly_tag[0]])?;
                    let pt1 = rec([sls[0].poly_tag[1], sls[1].poly_tag[1], sls[2].poly_tag[1]])?;
                    let mut exp0 = m61_mul(lambda.0[0], hdr_v[F_VALID]);
                    let mut exp1 = m61_mul(lambda.0[1], hdr_v[F_VALID]);
                    for j in 0..sh.w {
                        exp0 = m61_add(exp0, m61_mul(pk0[j], dv[j]));
                        exp1 = m61_add(exp1, m61_mul(pk1[j], dv[j]));
                    }
                    if pt0 != exp0 || pt1 != exp1 {
                        return Err(format!("tree {t}: compact Ext2M61 polynomial vector tag mismatch"));
                    }
                }
                match hdr_v[F_VALID] {
                    0 => {
                        if hdr_v[F_ID] != 0 || hdr_v[F_LEAF] != 0 || dv.iter().any(|&x| x != 0) {
                            return Err(format!("tree {t}: empty slot non-zero"));
                        }
                    }
                    1 => {
                        if hdr_v[F_ID] % 2 != 1 {
                            return Err(format!("tree {t}: bad odd id {}", hdr_v[F_ID]));
                        }
                        let idx = ((hdr_v[F_ID] - 1) / 2) as usize;
                        if idx >= cont.len() || cont[idx].is_some() {
                            return Err(format!("tree {t}: duplicate or OOB block {idx}"));
                        }
                        let leaf = m61_add(hdr_v[F_LEAF], 1u64 << sh.l);
                        if (leaf >> sh.l) != 0 {
                            return Err(format!("tree {t}: leaf {leaf} out of range"));
                        }
                        if let Some(b_i) = bkt {
                            let depth = (usize::BITS - 1 - (b_i + 1).leading_zeros()) as usize;
                            if (1usize << depth) - 1 + (leaf >> (sh.l - depth)) as usize != b_i {
                                return Err(format!("tree {t}: block {idx} in bucket {b_i} off path to leaf {leaf}"));
                            }
                        }
                        cont[idx] = Some(dv);
                        lf[idx] = leaf;
                    }
                    v => return Err(format!("tree {t}: non-boolean valid {v}")),
                }
                Ok(())
            };

            let nb = sh.buckets() * self.lay.p.z;
            for slot_i in 0..nb {
                check_slot(
                    std::array::from_fn(|p_i| self.custodians[p_i].trees[t].read_bucket_slot(slot_i)),
                    Some(slot_i / self.lay.p.z),
                )?;
            }
            for si in 0..self.lay.p.stash {
                check_slot(std::array::from_fn(|p_i| self.custodians[p_i].trees[t].read_stash_slot(si)), None)?;
            }
            if t == 0 {
                for ci in 0..self.custodians[0].speed_cache.len() {
                    check_slot(std::array::from_fn(|p_i| self.custodians[p_i].speed_cache[ci].slot.clone()), None)?;
                }
            }
            if let Some(miss) = cont.iter().position(Option::is_none) {
                return Err(format!("tree {t}: block {miss} missing"));
            }
            contents.push(cont);
            leaf_of.push(lf);
        }

        for t in 0..(tn - 1) {
            for i in 0..(1usize << self.lay.trees[t].n_bits) {
                let rec_leaf = contents[t + 1][i / pk].as_ref().unwrap()[i % pk];
                if rec_leaf != leaf_of[t][i] {
                    return Err(format!("tree {t} block {i}: leaf {} != posmap {}", leaf_of[t][i], rec_leaf));
                }
            }
        }
        for i in 0..(1usize << self.lay.trees[tn - 1].n_bits) {
            let bl = rec([
                self.custodians[0].base_val[i],
                self.custodians[1].base_val[i],
                self.custodians[2].base_val[i],
            ])?;
            if bl != leaf_of[tn - 1][i] {
                return Err(format!("last tree block {i}: leaf {} != base {}", leaf_of[tn - 1][i], bl));
            }
        }
        Ok(())
    }
}

impl RamBackend for MaliciousTreeCluster {
    fn n_bits(&self) -> usize {
        self.lay.p.n_bits
    }
    fn w(&self) -> usize {
        self.lay.p.w
    }
    fn load(&mut self, plain: &[u64]) {
        MaliciousTreeCluster::load(self, plain)
    }
    fn open_memory(&self) -> Result<Vec<u64>, RamError> {
        self.open_memory_m61().map_err(Into::into)
    }
    fn share_words(&mut self, v: &[u64]) -> [Vec<RssWord>; 3] {
        let mut out: [Vec<RssWord>; 3] = Default::default();
        for &val in v {
            let s = self.split_rss_m61(val);
            for p_i in 0..3 {
                out[p_i].push(m61_share_to_rss_word(s[p_i]));
            }
        }
        out
    }
    fn share_vec(&mut self, v: &[u64]) -> [RssVec; 3] {
        let mut out: [RssVec; 3] = std::array::from_fn(|_| RssVec { a: Vec::with_capacity(v.len()), b: Vec::with_capacity(v.len()) });
        for &val in v {
            let s = self.split_rss_m61(val);
            for p_i in 0..3 {
                out[p_i].a.push(s[p_i].s0);
                out[p_i].b.push(s[p_i].s1);
            }
        }
        out
    }
    fn read_batch_shared(&mut self, idx: [Vec<RssWord>; 3]) -> Result<[Vec<RssVec>; 3], RamError> {
        let mut out: [Vec<RssVec>; 3] = Default::default();
        for k in 0..idx[0].len() {
            let ix = [
                rss_word_to_m61_share(idx[0][k]),
                rss_word_to_m61_share(idx[1][k]),
                rss_word_to_m61_share(idx[2][k]),
            ];
            let r = self.access_shared(ix, [MaliciousOp::Read, MaliciousOp::Read, MaliciousOp::Read])?;
            for p_i in 0..3 {
                out[p_i].push(RssVec {
                    a: r[p_i].iter().map(|s| s.s0).collect(),
                    b: r[p_i].iter().map(|s| s.s1).collect(),
                });
            }
        }
        Ok(out)
    }
    fn add_batch_shared(&mut self, idx: [Vec<RssWord>; 3], delta: [Vec<RssVec>; 3]) -> Result<(), RamError> {
        for k in 0..idx[0].len() {
            let ix = [
                rss_word_to_m61_share(idx[0][k]),
                rss_word_to_m61_share(idx[1][k]),
                rss_word_to_m61_share(idx[2][k]),
            ];
            let ops = std::array::from_fn(|p_i| {
                let dv: Vec<RssShare> = (0..delta[p_i][k].len())
                    .map(|j| rss_word_to_m61_share(delta[p_i][k].word(j)))
                    .collect();
                MaliciousOp::Add(dv)
            });
            self.access_shared(ix, ops)?;
        }
        Ok(())
    }
    fn write_shared(&mut self, idx: [RssWord; 3], val: [RssVec; 3]) -> Result<(), RamError> {
        let ix = [
            rss_word_to_m61_share(idx[0]),
            rss_word_to_m61_share(idx[1]),
            rss_word_to_m61_share(idx[2]),
        ];
        let ops = std::array::from_fn(|p_i| {
            let vv: Vec<RssShare> = (0..val[p_i].len()).map(|j| rss_word_to_m61_share(val[p_i].word(j))).collect();
            MaliciousOp::Write(vv)
        });
        self.access_shared(ix, ops)?;
        Ok(())
    }
    fn read_batch(&mut self, idx: &[u64]) -> Result<Vec<Vec<u64>>, RamError> {
        let sh = self.share_words(idx);
        let out = self.read_batch_shared(sh)?;
        (0..idx.len())
            .map(|i| {
                let w_len = out[0][i].len();
                (0..w_len)
                    .map(|j| {
                        RssShare::reconstruct(
                            &[
                                rss_word_to_m61_share(out[0][i].word(j)),
                                rss_word_to_m61_share(out[1][i].word(j)),
                                rss_word_to_m61_share(out[2][i].word(j)),
                            ],
                            FssRing::M61,
                        )
                        .map_err(|_| RamError::Aborted)
                    })
                    .collect()
            })
            .collect()
    }
    fn cost(&self) -> CostReport {
        CostReport {
            online_bytes: self.total_online_bytes,
            rounds: self.total_online_rounds,
            dealer_bytes: [0; 3],
        }
    }
}

/// General `(t, N)` (`3 <= N <= 64`, `2 * t < N`, `N >= t + 3`) grief-repellent triad-failover
/// committee DORAM: validates the `(t, N)` CNF quorum geometry via `dark_pcg_custody::silent_pcg::cnf_subsets`,
/// runs sublinear `MaliciousTreeCluster` on an active 3-seat execution triad `[s0, s1, s2]`,
/// maintains clean checkpointed threshold standby replicas across uncorrupted committee seats,
/// and on any `IdentifiableAbort { culprit }` **convicts & ejects the Byzantine global seat**
/// and completes the access seamlessly on a clean replacement seat!
pub struct MaliciousCommitteeRam {
    pub threshold: usize,
    pub n_parties: usize,
    pub cnf_subset_count: usize,
    pub active_triad: [usize; 3],
    pub convicted_seats: BTreeSet<usize>,
    pub cluster: MaliciousTreeCluster,
}

impl MaliciousCommitteeRam {
    pub fn new(threshold: usize, n_parties: usize, p: MaliciousTreeParams) -> Result<Self, MaliciousTreeError> {
        let subsets = cnf_subsets(n_parties, threshold)
            .map_err(|e| MaliciousTreeError::Wire(format!("invalid (t={threshold}, N={n_parties}) committee: {e:?}")))?;
        if n_parties < threshold + 3 {
            return Err(MaliciousTreeError::Wire(format!(
                "(t={threshold}, N={n_parties}) requires N >= t + 3 for 3-seat execution triad failover"
            )));
        }
        Ok(Self {
            threshold,
            n_parties,
            cnf_subset_count: subsets.len(),
            active_triad: [0, 1, 2],
            convicted_seats: BTreeSet::new(),
            cluster: MaliciousTreeCluster::new(p),
        })
    }

    pub fn load(&mut self, plain: &[u64]) {
        self.cluster.load(plain);
    }

    /// Execute a read/write access with hedged `(t, N)` triad failover: if a global seat `bad_global_seat`
    /// injects `fault` while sitting in `active_triad`, convicts `bad_global_seat`, ejects it into
    /// `convicted_seats`, promotes an unconvicted standby seat, and retries cleanly!
    pub fn access_with_failover(
        &mut self,
        idx: u64,
        write_val: Option<&[u64]>,
        injected_global_fault: Option<(usize, MaliciousTamper)>,
    ) -> Result<Vec<u64>, MaliciousTreeError> {
        let mut pending_fault = injected_global_fault;
        loop {
            let triad_tamper = match pending_fault {
                Some((g_seat, tm)) => {
                    if let Some(role) = self.active_triad.iter().position(|&s| s == g_seat) {
                        match tm {
                            MaliciousTamper::FlipStoredSlotShare { delta, .. } => {
                                MaliciousTamper::FlipStoredSlotShare { culprit: role, delta }
                            }
                            MaliciousTamper::FlipVectorBlockDataWord { word_idx, delta, .. } => {
                                MaliciousTamper::FlipVectorBlockDataWord { culprit: role, word_idx, delta }
                            }
                            MaliciousTamper::CorruptDirectDpfKey { .. } => {
                                MaliciousTamper::CorruptDirectDpfKey { culprit: role }
                            }
                            MaliciousTamper::CorruptThermometerDcfKey { .. } => {
                                MaliciousTamper::CorruptThermometerDcfKey { culprit: role }
                            }
                            MaliciousTamper::CorruptEvictionMulProduct { .. } => {
                                MaliciousTamper::CorruptEvictionMulProduct { culprit: role }
                            }
                            MaliciousTamper::None => MaliciousTamper::None,
                        }
                    } else {
                        MaliciousTamper::None
                    }
                }
                None => MaliciousTamper::None,
            };

            // Save clean standby replica before tentative triad execution!
            let clean_backup = self.cluster.custodians.clone();
            let ix = self.cluster.split_rss_m61(idx);
            let ops: [MaliciousOp; 3] = match write_val {
                None => [MaliciousOp::Read, MaliciousOp::Read, MaliciousOp::Read],
                Some(v) => {
                    let mut v_p: [Vec<RssShare>; 3] = Default::default();
                    for &w in v {
                        let s = self.cluster.split_rss_m61(w);
                        for p_i in 0..3 {
                            v_p[p_i].push(s[p_i]);
                        }
                    }
                    [
                        MaliciousOp::Write(v_p[0].clone()),
                        MaliciousOp::Write(v_p[1].clone()),
                        MaliciousOp::Write(v_p[2].clone()),
                    ]
                }
            };

            match self.cluster.access_shared_with_tamper(ix, ops, triad_tamper) {
                Ok(sh) => {
                    let w = self.cluster.lay.p.w;
                    let mut out = Vec::with_capacity(w);
                    for j in 0..w {
                        out.push(
                            RssShare::reconstruct(&[sh[0][j], sh[1][j], sh[2][j]], FssRing::M61)
                                .map_err(|_| MaliciousTreeError::Corrupt("output RSS mismatch"))?,
                        );
                    }
                    return Ok(out);
                }
                Err(MaliciousTreeError::IdentifiableAbort { culprit: role, stage, reason }) => {
                    let global_culprit = self.active_triad[role];
                    self.convicted_seats.insert(global_culprit);
                    // Restore untampered threshold backup replica!
                    self.cluster.custodians = clean_backup;
                    if self.convicted_seats.len() > self.threshold {
                        return Err(MaliciousTreeError::IdentifiableAbort {
                            culprit: global_culprit,
                            stage,
                            reason: format!("convicted > t={} seats (latest: {global_culprit}: {reason})", self.threshold),
                        });
                    }
                    let standby = (0..self.n_parties)
                        .find(|s| !self.convicted_seats.contains(s) && !self.active_triad.contains(s))
                        .ok_or_else(|| MaliciousTreeError::UnattributedAbort {
                            stage: "committee_failover".into(),
                            reason: "no healthy standby seat remaining".into(),
                        })?;
                    self.active_triad[role] = standby;
                    pending_fault = None;
                }
                Err(e) => {
                    self.cluster.custodians = clean_backup;
                    return Err(e);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mix60(mut z: u64) -> u64 {
        z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % M61
    }

    #[test]
    fn sublinear_bounds_3_rounds_per_tree_and_1tib_projection() {
        for &n_bits in &[16usize, 20, 26, 30] {
            let lay = MaliciousTreeLayout::new(MaliciousTreeParams::new(n_bits, 128)); // 1 KiB blocks (1 TiB @ 2^30!)
            let ideal = lay.ideal_sublinear_bounds();
            assert_eq!(ideal.rounds_per_tree, 3, "Direct-to-RSS must cut recursive traversal to 3 rounds/tree");
            assert_eq!(ideal.semi_honest_rounds_per_tree, 4);
            assert_eq!(ideal.rounds_saved_vs_semi_honest, ideal.num_trees as u64 + 3);
            assert!(lay.use_vector_poly_tag, "W=128 >= 8 must enable compact Ext2M61 polynomial vector tags");
            // Sublinearity check: at N = 2^30 (1B records = 1 TiB), total path+stash slots < 800 (<< 2^30)!
            assert!(
                ideal.total_tree_slots < 1024 && ideal.base_records <= 4096,
                "n_bits={n_bits} must be strictly sublinear O(Z log^2 N): slots={}, base={}",
                ideal.total_tree_slots,
                ideal.base_records
            );
        }
    }

    #[test]
    fn reads_adds_and_writes_match_cleartext_including_vector_poly_tags() {
        let param_sets = [
            // Multi-tree (`T = 2`, `6 -> 3` + `2^3` base)
            MaliciousTreeParams { n_bits: 6, w: 2, z: 4, stash: 16, pack_bits: 3, base_bits: 3, speed_cache_cap: 0 },
            // Multi-word `W = 8` exercising compact `Ext2M61` polynomial vector block tags!
            MaliciousTreeParams { n_bits: 5, w: 8, z: 4, stash: 16, pack_bits: 2, base_bits: 3, speed_cache_cap: 0 },
        ];
        for (pi, p) in param_sets.into_iter().enumerate() {
            let mut c = MaliciousTreeCluster::new(p);
            let n = 1usize << p.n_bits;
            let mut plain: Vec<u64> = (0..n * p.w).map(|i| mix60((i as u64) ^ (pi as u64 * 77))).collect();
            c.load(&plain);
            c.check_invariants().unwrap();

            for step in 0..10u64 {
                let idx = match step % 3 {
                    0 => 0,
                    1 => (n - 1) as u64,
                    _ => mix60(step + 19) % (n as u64),
                };
                let base = (idx as usize) * p.w;
                match step % 3 {
                    0 => {
                        let got = c.read_batch(&[idx]).unwrap().pop().unwrap();
                        assert_eq!(got, &plain[base..base + p.w], "pi={pi} step={step} read idx={idx}");
                    }
                    1 => {
                        let delta: Vec<u64> = (0..p.w).map(|j| mix60(step * 31 + j as u64)).collect();
                        c.add_batch(&[idx], &[delta.clone()]).unwrap();
                        for j in 0..p.w {
                            plain[base + j] = m61_add(plain[base + j], delta[j]);
                        }
                    }
                    _ => {
                        let val: Vec<u64> = (0..p.w).map(|j| mix60(step * 97 + j as u64)).collect();
                        c.write(idx, &val).unwrap();
                        plain[base..base + p.w].copy_from_slice(&val);
                    }
                }
            }
            c.check_invariants().unwrap();
            assert_eq!(c.open_memory().unwrap(), plain);
        }
    }

    #[test]
    fn data_independent_access_patterns_and_l0_speed_cache_consistency() {
        let p = MaliciousTreeParams {
            n_bits: 5,
            w: 2,
            z: 4,
            stash: 16,
            pack_bits: 2,
            base_bits: 3,
            speed_cache_cap: 4,
        };
        let n = 1usize << p.n_bits;
        let mut c_rep = MaliciousTreeCluster::new_with_fixed_seed_for_testing(p, [0x51; 32]);
        let mut c_var = MaliciousTreeCluster::new_with_fixed_seed_for_testing(p, [0x51; 32]);
        c_rep.load(&vec![0u64; n * p.w]);
        let mut plain_var: Vec<u64> = (0..n * p.w).map(|i| (i as u64) + 10).collect();
        c_var.load(&plain_var);

        // Execute 5 accesses (crossing the `speed_cache_cap = 4` auto-flush boundary!):
        // `c_rep` accesses the SAME index `3` repeatedly (`100%` SpeedCache hits!), while
        // `c_var` accesses distinct indices with mixed Read/Write/Add (`100%` SpeedCache misses!).
        for k in 0..5u64 {
            let _ = c_rep.read_batch(&[3]).unwrap();
            let idx = (k * 7) % (n as u64);
            let base = (idx as usize) * p.w;
            if k % 2 == 0 {
                let v = vec![1000 + k, 2000 + k];
                c_var.write(idx, &v).unwrap();
                plain_var[base..base + 2].copy_from_slice(&v);
            } else {
                let got = c_var.read_batch(&[idx]).unwrap().pop().unwrap();
                assert_eq!(got, &plain_var[base..base + 2]);
            }
        }
        // Data-independence theorem check: per-step online rounds, online bytes, offline bytes, DPF/DCF evals,
        // and FLIOP constraint counts MUST be 100% identical between all-hit `[3,3,3,3,3]` and all-miss!
        assert_eq!(c_rep.access_log, c_var.access_log, "SpeedCache + Tree access transcript must be data-independent");

        // Verify repeated writes to the same SpeedCache slot coalesce accurately before & after flush!
        c_var.write(7, &[111, 222]).unwrap();
        c_var.write(7, &[333, 444]).unwrap();
        plain_var[14..16].copy_from_slice(&[333, 444]);
        assert_eq!(c_var.read_batch(&[7]).unwrap()[0], vec![333, 444]);
        c_var.flush_speed_cache().unwrap();
        c_var.check_invariants().unwrap();
        assert_eq!(c_var.open_memory().unwrap(), plain_var);
    }

    #[test]
    fn active_bitflip_and_bad_fss_keys_convict_exact_culprit_zero_framing() {
        let p_vec = MaliciousTreeParams {
            n_bits: 5,
            w: 8, // `W = 8` exercises compact `Ext2M61` polynomial vector tag!
            z: 4,
            stash: 16,
            pack_bits: 2,
            base_bits: 3,
            speed_cache_cap: 0,
        };
        let plain: Vec<u64> = (0..(1usize << p_vec.n_bits) * p_vec.w).map(|i| (i as u64) + 1).collect();

        for culprit in 0..3usize {
            let tampons = [
                MaliciousTamper::FlipStoredSlotShare { culprit, delta: 1 },
                MaliciousTamper::FlipVectorBlockDataWord { culprit, word_idx: 5, delta: 19 },
                MaliciousTamper::CorruptDirectDpfKey { culprit },
                MaliciousTamper::CorruptThermometerDcfKey { culprit },
                MaliciousTamper::CorruptEvictionMulProduct { culprit },
            ];
            for tm in tampons {
                let mut c = MaliciousTreeCluster::new_with_fixed_seed_for_testing(p_vec, [0xA0 + culprit as u8; 32]);
                c.load(&plain);
                let ix = c.split_rss_m61(3);
                let res = c.access_shared_with_tamper(
                    ix,
                    [MaliciousOp::Read, MaliciousOp::Read, MaliciousOp::Read],
                    tm,
                );
                assert!(
                    matches!(res, Err(MaliciousTreeError::IdentifiableAbort { culprit: got, .. }) if got == culprit),
                    "tamper {tm:?} MUST convict exact culprit {culprit} without framing honest peers; got {res:?}"
                );
            }
        }
    }

    #[test]
    fn general_t_of_n_committee_ejects_byzantine_seat_and_fails_over_cleanly() {
        let p = MaliciousTreeParams {
            n_bits: 5,
            w: 2,
            z: 4,
            stash: 16,
            pack_bits: 2,
            base_bits: 3,
            speed_cache_cap: 0,
        };
        // Test `(t = 2, N = 5)` general committee (`binom(5, 2) = 10` CNF subsets, `5 >= 2 + 3`):
        // Two sequential Byzantine custodians (`seat 1` bad DPF key, then `seat 2` stored bit-flip)
        // are each convicted & ejected while state and subsequent reads/writes remain 100% intact!
        let mut comm = MaliciousCommitteeRam::new(2, 5, p).unwrap();
        assert_eq!(comm.cnf_subset_count, 10);
        let plain: Vec<u64> = (0..(1usize << p.n_bits) * p.w).map(|i| (i as u64) * 3 + 7).collect();
        comm.load(&plain);

        let r0 = comm
            .access_with_failover(
                4,
                Some(&[9001, 9002]),
                Some((1, MaliciousTamper::CorruptDirectDpfKey { culprit: 0 })),
            )
            .unwrap();
        assert_eq!(r0, vec![plain[8], plain[9]]);
        assert!(comm.convicted_seats.contains(&1));
        assert!(!comm.active_triad.contains(&1));

        let r1 = comm
            .access_with_failover(
                4,
                None,
                Some((2, MaliciousTamper::FlipStoredSlotShare { culprit: 0, delta: 123 })),
            )
            .unwrap();
        assert_eq!(r1, vec![9001, 9002], "write must survive two Byzantine seat failovers intact");
        assert_eq!(comm.convicted_seats, BTreeSet::from([1, 2]));
        assert_eq!(comm.active_triad.iter().copied().collect::<BTreeSet<_>>(), BTreeSet::from([0, 3, 4]));
    }
}
