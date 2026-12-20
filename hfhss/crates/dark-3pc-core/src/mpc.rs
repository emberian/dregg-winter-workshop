//! Three-custodian primitives over authenticated additive `Fp61` shares, run SPMD by each custodian process.
//!
//! Threat model: at most one corrupt custodian, actively malicious, security with abort. One custodian per call
//! acts as dealer `d` for the other two (`a = d + 1`, `b = d + 2`). Correlations come from pairwise seeds
//! (`d`-`a`, `d`-`b`) and the dealer's private seed; the dealer sends only the corrections the receivers cannot
//! expand themselves (offline traffic). Openings happen between `a` and `b` only, never towards `d`. Outputs of
//! every two-party primitive are shares held by `a` and `b` (`d` holds `0`, value and MAC).
//!
//! ## Authentication
//! A wire carries value shares `v_p` and MAC shares `m_p` with `sum_p m_p = Delta sum_p v_p`. The key
//! `Delta = Delta_0 + Delta_1 + Delta_2` is replicated: `Delta_i` is drawn from the pair seed of `i + 1` and
//! `i + 2`, so custodian `p` knows every `Delta_i` except `Delta_p`, and no custodian knows `Delta`.
//! - Linear maps act on `v` and `m` alike; a public constant `c` is added by custodian `0` to `v` and by every
//!   custodian `p` as `c Delta_{p+1}` to `m` ([`Party::add_const`]).
//! - Dealt correlations `alpha` get MACs without the dealer knowing `Delta`: the dealer, who knows `alpha`,
//!   `Delta_a` and `Delta_b`, shares `(Delta_a + Delta_b) alpha`; `a` and `b`, who know `Delta_d`, add
//!   `Delta_d alpha_a`, `Delta_d alpha_b`.
//! - An opening of `w` between `a` and `b` is checked with the pair key split `k_a = Delta_d + Delta_b`,
//!   `k_b = Delta_a`: each side appends `m_w - k w` (`a`) or its negation (`b`) to a per-pair stream. At every
//!   stage boundary ([`Party::stage`]) each pair exchanges `TurboSHAKE128` digests of its streams and aborts on
//!   mismatch (one round per stage). Passing requires the corrupt side to supply `E = eps' - Delta eps` for its
//!   value error `eps != 0`, i.e. to guess `Delta_p`, which it does not know: probability `<= 1 / p61` per
//!   corrupted element (`mac_stream_forgery_fp61` in `lean/Hfhss/AuthenticatedShares.lean`).
//! - Beaver correlations from a corrupt dealer are additionally sacrificed: each product tuple `(alpha, beta,
//!   gamma)` comes with `(alpha', gamma' = alpha' beta)`, the pair opens `rho = t alpha - alpha'` with `t` and the
//!   weights `tau` from the `a`-`b` seed the dealer never sees, and `sum tau (t gamma - gamma' - rho beta)` joins
//!   the digest stream; a bad `gamma` survives with probability `<= 2 / p61`.
//! - Outputs of the nonlinear gates (truncation, spline) are re-authenticated as 2-of-2 shares
//!   ([`Party::auth_open_pair`]); their input opening `z = x + u` is MAC-checked, their ring-side internals are
//!   not (see "Open issues" in `notes/dark-pouw-real-qwen35-e2e.md`).
//!
//! ## Primitives
//! - [`Party::trunc_mod_core`]: shares mod `q` of `V in [0, (q-1)/2)` -> exact integer shares of
//!   `floor((V + half) / 2^s)` up to `-c, c in {0, 1}`, via the dealer pad `u = r_lo + bit (H + 1)` that makes
//!   the opening `z = V + u` uniform and the wrap `z >= H` a public bit (see `dark_nonlin::convert`), then a
//!   statistically masked (`2^-40`) re-share from `Z_{2^m}` to `Fp61`.
//! - [`Party::spline`]: the same conversion straight into the ring `Z_{2^R}` of a vector-payload `DPF` spline
//!   ([`dark_nonlin::vec_spline3pc`]), the masked opening of `hat`, local evaluation, and the one-hot check.
//! - [`Party::mul_map`] / [`Party::square`] / [`Party::matmul_pair`] / [`Party::gdn_forward_sub`]: dealer-triple
//!   Beaver products with dealt MACs and sacrifice.

use crate::net::*;
use crate::par::par_map;
use dark_nonlin::aes_ggm::{AesGgm, VdpfKey};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use dark_nonlin::turboshake::turboshake128;
use dark_nonlin::vec_spline3pc::{blend_adjacent_leaf_slots, VecSplineTable};

mod dealerfree;
pub mod fliop;
pub mod gemm_m61;
pub mod vgates;
pub mod rnsgates;
pub mod rnsspline;
pub mod modconv;
pub mod ring;
pub mod ringmpc;
pub use fliop::{FlIopBatchAccumulator, FlIopVerifyStats};
pub use ringmpc::{client_masked_input_r, client_verify_output_macs_r};
#[allow(unused_imports)]
pub use vgates::interp_coeffs;
mod pcgcorr;
mod dfgates;
pub mod rss;

/// Grief-repellent abort classification when a protocol deviation is detected without
/// first-hand non-repudiable cryptographic evidence pinpointing a single culprit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbortKind {
    /// Conflicting pairwise messages from `(a, b)` received by a third custodian who did not author
    /// the shared secret (cannot convict either `a` or `b` without non-repudiable signatures).
    DisputedPair(usize, usize),
    /// A peer reported an abort on a synchronization channel without self-proving cryptographic evidence.
    PeerSyncAbort { reporter: usize },
}

/// Structured active-malicious abort / verification error for `dark-3pc-core`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MpcError {
    /// Identifiable abort pinpointing the deviating custodian from first-hand cryptographic evidence
    /// (e.g., FLIOP prover/dealer whose quadratic bit, carry, one-hot, payload, or proof-polynomial
    /// check failed with valid `Ext2` MACs).
    IdentifiableAbort {
        culprit: usize,
        stage: String,
        reason: String,
    },
    /// Grief-repellent abort where a deviation is detected without non-repudiable evidence
    /// implicating a single custodian (never accuses or convicts an honest party).
    UnattributedAbort {
        kind: AbortKind,
        stage: String,
        reason: String,
    },
    /// Pairwise `Ext2(p61) x Ext2(m61)` MAC digest mismatch between two custodians.
    MacCheckFailed {
        me: usize,
        peer: usize,
        stage: String,
        flush: u64,
    },
    /// Unreduced field element, invalid length, or authenticated transport error.
    Wire(WireError),
}

impl std::fmt::Display for MpcError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MpcError::IdentifiableAbort { culprit, stage, reason } => {
                write!(f, "identifiable abort (culprit custodian {culprit}, stage {stage}): {reason}")
            }
            MpcError::UnattributedAbort { kind, stage, reason } => {
                write!(f, "unattributed abort ({kind:?}, stage {stage}): {reason}")
            }
            MpcError::MacCheckFailed { me, peer, stage, flush } => {
                write!(f, "custodian {me}: MAC check with custodian {peer} failed (stage {stage}, flush {flush})")
            }
            MpcError::Wire(e) => write!(f, "wire error: {e:?}"),
        }
    }
}

impl std::error::Error for MpcError {}

impl From<WireError> for MpcError {
    fn from(e: WireError) -> Self {
        MpcError::Wire(e)
    }
}

pub const STAT_BITS: u32 = 40;

/// Additive error a deviating custodian injects in the malicious-custodian suite.
pub const TAMPER_DELTA: u64 = 1 << 8;

#[inline]
pub fn fp_from_i128(v: i128) -> u64 {
    let r = fp61_reduce128(v.unsigned_abs());
    if v < 0 { fp61_sub(0, r) } else { r }
}

#[inline]
pub fn fp_signed(v: u64) -> i128 {
    if v > P61 / 2 { v as i128 - P61 as i128 } else { v as i128 }
}

#[inline]
fn madd(a: u64, b: u64) -> u64 {
    fp61_add(a, b)
}

pub fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_add(x, y)).collect()
}

pub fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_sub(x, y)).collect()
}

fn is_zero(v: &[u64]) -> bool {
    v.iter().all(|&x| x == 0)
}

/// Authenticated additive share: value share `v` and MAC share `m`, `sum_p m_p = Delta sum_p v_p`.
#[derive(Clone, Debug, Default)]
pub struct Au {
    pub v: Vec<u64>,
    pub m: Vec<u64>,
}

impl Au {
    pub fn zeros(n: usize) -> Self {
        Self { v: vec![0; n], m: vec![0; n] }
    }
    pub fn len(&self) -> usize {
        self.v.len()
    }
    /// The same linear map on value and MAC shares.
    pub fn lin(&self, f: impl Fn(&[u64]) -> Vec<u64>) -> Self {
        Self { v: f(&self.v), m: f(&self.m) }
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Self {
        Self { v: self.v[r.clone()].to_vec(), m: self.m[r].to_vec() }
    }
    pub fn gather(&self, idx: &[usize]) -> Self {
        Self { v: idx.iter().map(|&i| self.v[i]).collect(), m: idx.iter().map(|&i| self.m[i]).collect() }
    }
    pub fn add(&self, o: &Au) -> Self {
        Self { v: vadd(&self.v, &o.v), m: vadd(&self.m, &o.m) }
    }
    pub fn extend(&mut self, o: &Au) {
        self.v.extend_from_slice(&o.v);
        self.m.extend_from_slice(&o.m);
    }
    pub fn is_zero(&self) -> bool {
        is_zero(&self.v) && is_zero(&self.m)
    }
}

/// Spline call description: tables sharing one ring layout, input scale and per-element table index.
pub struct SplineSpec<'a> {
    pub tables: &'a [VecSplineTable],
    pub tab_of: Option<&'a [u16]>,
    /// The input is `v / 2^in_frac`; the table tick must be `2^-tick_frac` with `tick_frac <= in_frac`.
    pub in_frac: u32,
    /// `|v| < 2^val_bits`.
    pub val_bits: u32,
}

/// Which checks run. Clearing a flag gives the weakened checker the malicious-custodian suite compares against.
#[derive(Clone, Copy, Debug)]
pub struct Checks {
    pub mac: bool,
    pub sacrifice: bool,
    /// Second-dealer comparison of every verified spline, and of every truncation under the old dual construction
    /// ([`Party::trunc_dual`]).
    pub dual: bool,
    /// Bit check `b^2 = b` of the dealt mask bits of every bit-dealt truncation and spline ([`vgates`]).
    pub bits: bool,
    /// Bit-dealt spline: the MAC-half check, the one-hot, support, point and payload zero tests ([`vgates`]).
    pub bind: bool,
    /// Range check of every verified truncation's output (and hence its input precondition).
    pub range: bool,
    /// Freivalds check of the Mode B decrypted product against its authenticated input, and the batched Freivalds
    /// check of the secret-weight products ([`rss::RssBatch::verify`]).
    pub freivalds: bool,
    /// Mode B: fingerprint checks of body shares and partial decryptions ([`coheld5`]).
    pub fingerprint: bool,
    /// Mode B: public settlement of the miner's product by every custodian before decryption.
    pub settle: bool,
    /// Mode B: the `Z_Q5` message components sum to the authenticated activation limbs.
    pub msg: bool,
    /// Sender/receiver-labelled MAC-check digests (off: the old unlabelled digest, which a rushing peer can echo).
    pub digest_labels: bool,
    /// Sacrifice of PCG products under a coin fixed after the shares (off: the old PCG construction, in which the
    /// primitive's own pair-seed coin is the only sacrifice).
    pub pcg_verify: bool,
    /// Zero-shared re-randomization of the value and MAC shares the secret-weight check hands to a pair
    /// ([`rss::RssBatch::verify`]; off: the e525f8d hand-off, in which custodian 1 reads custodian 0's MAC share of
    /// `W^T r` and solves it for its own missing key part).
    pub rss_mask: bool,
    /// `b` reveals its coin contribution only after `d` releases it (off: the 3ffa278 order, in which `a` could read
    /// the coin before sending its re-share).
    pub pcg_order: bool,
}

pub struct Party {
    pub id: usize,
    pub net: Mesh,
    pair: [[u8; 32]; 3],
    own: [u8; 32],
    call: u64,
    /// `Delta_{i,p,0}` for `i != id` (real limb of `Ext2(p61)`, entry `id` is unused and zero).
    dk: [u64; 3],
    /// Plane-`q` (`m61 = 2^61 - 1`) real key parts `Delta_{i,q,0}` for `i != id`, for two-plane wires ([`rnsgates`]).
    dk_q: [u64; 3],
    /// Imaginary `u`-limb key parts `Delta_{i,p,1}` of `Ext2(p61) = F_p61[u]/(u^2 - 3)` for `i != id`.
    dk1: [u64; 3],
    /// Imaginary `i`-limb key parts `Delta_{i,q,1}` of `Ext2(m61) = F_m61[i]/(i^2 + 1)` for `i != id`.
    dk1_q: [u64; 3],
    /// Per-peer MAC-check stream for the pair `{id, j}`.
    sig: [Vec<u64>; 3],
    flushes: u64,
    pub checks: Checks,
    pub ggm: AesGgm,
    pub one_hot_gates: u64,
    pub spline_gates: u64,
    pub mac_checked: u64,
    pub sacrificed: u64,
    pub reauthed: u64,
    pub range_checked: u64,
    /// Malicious-dealer test: blend the first key of this custodian's first dealt spline call.
    pub tamper_onehot: bool,
    /// Spline masks and `DPF` keys come from the preprocessing phase ([`dealerfree`]) instead of the dealer.
    pub dealer_free: bool,
    /// Preprocessed spline calls, consumed in schedule order.
    pre_spline: std::collections::VecDeque<dealerfree::PreSpline>,
    /// `dpf_dkg3` runs this custodian has taken part in. Every run takes the next index as the high half of its gate
    /// base, so no two runs of a session share a gate index (and with it commodity, trees, masks and challenges).
    dkg_slots: u64,
    /// PCG state for dealer-free product correlations (built on first use).
    pcg: Option<pcgcorr::Pcg>,
    /// Wall-clock spent in dealer-free correlation generation (ms).
    pub dkg_ms: f64,
    /// Malicious-custodian test: deviate once at the first opportunity of this step class.
    pub tamper: Option<String>,
    /// Malicious-custodian suite: wait for the peers' MAC-check digests and send them back (a rushing custodian).
    pub echo_digests: bool,
    /// Malicious-custodian suite (`bias_and_hide`): shift to add to this custodian's share of the next carry-check opening.
    pub hide_shift: Option<u64>,
    /// Truncations use the old construction: `trunc_lin` under two dealers and a carry check on the difference, whose
    /// abort can depend on the discarded low bits (selective failure). Off (default): one run of `trunc_x` on a
    /// bit-dealt mask, whose only checks are MAC checks and a data-independent bit check.
    pub trunc_dual: bool,
    /// Elements whose dealt mask bits were bit-checked.
    pub bit_checked: u64,
    /// Elements truncated by the two-plane pair-seeded truncation ([`Party::trunc_rns`]).
    pub rns_truncated: u64,
    /// Union bound on the statistical distance of this run's `trunc_rns` openings, `sum n 2^(vb + 1 - K)`.
    pub rns_stat_dist: f64,
    /// Elements of dealt (dealer-MAC'd) correlations this custodian produced as a dealer: every dealt correlation
    /// passes through [`Party::mac_corr`]. Zero under `--dealer-free` (deleted-path counter).
    pub dealt_elements: std::sync::atomic::AtomicU64,
    /// Inclusive wall time per dealer-free component (`df_mask_bits`, `df_poly_roots`, `df_poly_eval`, `pcg_corr`);
    /// nested components are counted in each (a `pcg_corr` inside `df_mask_bits` adds to both).
    pub comp_ms: std::collections::BTreeMap<&'static str, f64>,
    /// Dealer-free truncation masks generated in preprocessing, per dealer: 61 bits per mask (empty at the dealer
    /// itself, whose shares are zeros), the next unused mask, and the number of masks in the pool.
    pub mask_pool: [(Au, usize, usize); 3],
    /// Masks `trunc_x` consumed per dealer, and how many of them were generated inline (pool empty).
    pub masks_used: [u64; 3],
    pub masks_inline: [u64; 3],
    /// Measurement-only stubs (`--features measure_stubs`, env `BONSAI3P_STUBS`): `df_bits` (mask bits known to `a`
    /// and `b`), `df_poly` (no root check). Insecure; only for the Amdahl gate of the dealer-free study.
    pub stubs: Vec<String>,
    /// Splines use the old construction: two dealers and a tolerance check on the difference, whose abort can depend
    /// on the input against each mask. Off (default, and not with `dealer_free`): one bit-dealt run, `Party::spline_x`.
    pub spline_dual: bool,
    /// Spline elements evaluated by the bit-dealt construction.
    pub spline_bound: u64,
    /// Counter of masked hand-overs of a dealer's input shares ([`Party::next_hand`]), advanced by every custodian.
    hand: u64,
    /// Test only: the old raw hand-over in `open_masked` (the dealer's share in the clear), for the privacy falsifier.
    #[cfg(test)]
    pub raw_handover: bool,
    /// Test only: the old opening check, without the opened values in the stream (for the equivocation falsifier).
    #[cfg(test)]
    pub no_open_echo: bool,
    /// Test only: per `open_masked` this custodian evaluated, its own share of `x` plus `d`'s message to it.
    #[cfg(test)]
    pub views: Vec<Vec<u64>>,
    /// Test only: per `unwrap_core` with `mx = Some(...)` this custodian evaluated as `a`,
    /// `(x_a + fd_val, mx_a + fd_mac)` — used by the unpadded-handover privacy falsifier.
    #[cfg(test)]
    pub unwrap_views: Vec<(Vec<u64>, Vec<u64>)>,
    /// Test only: per [`Party::zero_test`] this custodian took as `a`, the dealer's MAC-share message to it.
    #[cfg(test)]
    pub zero_test_seen: Vec<Vec<u64>>,
    tamper_fired: bool,
    /// Test only: every sacrifice-mask opening this custodian saw as an evaluator, `(coefficient t, t X - X_2)`.
    #[cfg(test)]
    pub sac_views: Vec<(u64, Vec<u64>)>,
    /// Test only: the input-minus-mask openings `x - X` of `mul_map`.
    #[cfg(test)]
    pub e_views: Vec<Vec<u64>>,
    /// Test only: run each primitive's own sacrifice on PCG products too (the c44aea3 construction).
    #[cfg(test)]
    pub force_prim_sac: bool,
    /// Test only: take dealer-free truncation masks without rejecting `u >= p - 1` (the deedb20 construction).
    #[cfg(test)]
    pub no_mask_reject: bool,
    /// `pcg_rush` exploit: the coin contributions `a` already used.
    rush_coin: Option<([u8; 32], Option<Vec<u8>>)>,
    /// Optional active deferred degree-2 FLIOP accumulator ([`FlIopBatchAccumulator`]) for
    /// layer-end or token-end compressed spline & quadratic verification.
    pub fliop: Option<fliop::FlIopBatchAccumulator>,
}

impl Party {
    pub fn new(net: Mesh, pair: [[u8; 32]; 3], own: [u8; 32]) -> Self {
        let id = net.id;
        let mut dk = [0u64; 3];
        for (i, k) in dk.iter_mut().enumerate() {
            if i != id {
                *k = Stream::new(&pair[3 - i - id], "mac/delta", i as u64).fp();
            }
        }
        let dk_q = std::array::from_fn(|i| if i == id { 0 } else { rnsgates::plane_q_key_part(&pair, id, i) });
        let dk1 = std::array::from_fn(|i| if i == id { 0 } else { rnsgates::plane_p_key1_part(&pair, id, i) });
        let dk1_q = std::array::from_fn(|i| if i == id { 0 } else { rnsgates::plane_q_key1_part(&pair, id, i) });
        Self {
            id,
            net,
            pair,
            own,
            call: 0,
            dk,
            dk_q,
            dk1,
            dk1_q,
            sig: [Vec::new(), Vec::new(), Vec::new()],
            flushes: 0,
            checks: Checks { mac: true, sacrifice: true, dual: true, bits: true, bind: true, range: true, freivalds: true, fingerprint: true, settle: true, msg: true, digest_labels: true, pcg_verify: true, rss_mask: true, pcg_order: true },
            ggm: AesGgm::new(),
            one_hot_gates: 0,
            spline_gates: 0,
            mac_checked: 0,
            sacrificed: 0,
            reauthed: 0,
            range_checked: 0,
            tamper_onehot: false,
            dealer_free: false,
            pre_spline: std::collections::VecDeque::new(),
            dkg_slots: 0,
            pcg: None,
            dkg_ms: 0.0,
            tamper: None,
            tamper_fired: false,
            rush_coin: None,
            fliop: None,
            #[cfg(test)]
            sac_views: Vec::new(),
            #[cfg(test)]
            e_views: Vec::new(),
            #[cfg(test)]
            force_prim_sac: false,
            #[cfg(test)]
            no_mask_reject: false,
            echo_digests: false,
            hide_shift: None,
            trunc_dual: false,
            bit_checked: 0,
            rns_truncated: 0,
            rns_stat_dist: 0.0,
            dealt_elements: std::sync::atomic::AtomicU64::new(0),
            comp_ms: std::collections::BTreeMap::new(),
            mask_pool: [(Au::zeros(0), 0, 0), (Au::zeros(0), 0, 0), (Au::zeros(0), 0, 0)],
            masks_used: [0; 3],
            masks_inline: [0; 3],
            stubs: if cfg!(feature = "measure_stubs") {
                std::env::var("BONSAI3P_STUBS").map(|v| v.split(',').filter(|s| !s.is_empty()).map(String::from).collect()).unwrap_or_default()
            } else {
                Vec::new()
            },
            spline_dual: false,
            spline_bound: 0,
            hand: 0,
            #[cfg(test)]
            raw_handover: false,
            #[cfg(test)]
            views: Vec::new(),
            #[cfg(test)]
            unwrap_views: Vec::new(),
            #[cfg(test)]
            zero_test_seen: Vec::new(),
            #[cfg(test)]
            no_open_echo: false,
        }
    }

    pub fn fire(&mut self, class: &str) -> bool {
        #[cfg(not(any(test, feature = "fault-injection")))]
        {
            let _ = class;
            false
        }
        #[cfg(any(test, feature = "fault-injection"))]
        if !self.tamper_fired && self.tamper.as_deref() == Some(class) {
            self.tamper_fired = true;
            eprintln!("custodian {}: TAMPER {class} (call {})", self.id, self.call);
            true
        } else {
            false
        }
    }

    pub fn tamper_fired(&self) -> bool {
        self.tamper_fired
    }

    /// Current monotonic protocol call index.
    pub fn call_counter(&self) -> u64 {
        self.call
    }

    /// Pairwise 32-byte seed shared with custodian `j` (`j != self.id`).
    pub fn pair_seed(&self, j: usize) -> [u8; 32] {
        assert_ne!(j, self.id);
        self.pair[j]
    }

    /// Authenticated sharing of a value both `holders` know, without communication: `holders[0]` takes the value
    /// as its share with MAC share `(Delta_j + Delta_k) v`, `holders[1]` takes MAC share `Delta_i v`, the third
    /// custodian zero.
    pub fn auth_known(&self, holders: [usize; 2], v: Option<&[u64]>, n: usize) -> Au {
        let (i, j) = (holders[0], holders[1]);
        assert!(i != j && i < 3 && j < 3);
        let k = 3 - i - j;
        let me = self.id;
        assert_eq!(v.is_some(), me != k, "custodian {me}: pair-known value held by the wrong custodians");
        if me == k {
            return Au::zeros(n);
        }
        let v = v.unwrap();
        assert_eq!(v.len(), n);
        if me == i {
            let kij = fp61_add(self.dk[j], self.dk[k]);
            Au { v: v.to_vec(), m: v.iter().map(|&x| fp61_mul(kij, x)).collect() }
        } else {
            Au { v: vec![0; n], m: v.iter().map(|&x| fp61_mul(self.dk[i], x)).collect() }
        }
    }

    fn next_call(&mut self) -> u64 {
        let call = self.call;
        self.call = call.checked_add(1).expect("custodian call counter exhausted");
        call
    }

    /// Next call index and its dealer (rotating unless forced).
    fn begin(&mut self, dealer: Option<usize>) -> (u64, usize, usize, usize) {
        let c = self.next_call();
        let d = dealer.unwrap_or((c % 3) as usize);
        (c, d, (d + 1) % 3, (d + 2) % 3)
    }

    /// Index of the next masked hand-over; every custodian calls this once per hand-over, so the pads line up.
    pub(super) fn next_hand(&mut self) -> u64 {
        let hand = self.hand;
        self.hand = hand.checked_add(1).expect("handover counter exhausted");
        hand
    }

    /// Dealer `d`'s shares `parts` (value, MAC, ...) as the message to `a`, each minus a pad from `seed(d, b)`; `b` adds
    /// the same pads to its own shares ([`Party::hand_recv_b`]). The pair's sums are kept, and `a` never sees `d`'s raw
    /// share, which for an input pair-held by `d` and `a` (the previous call's output) would be the value.
    fn hand_msg(&self, b: usize, hc: u64, parts: &[&[u64]]) -> Vec<u8> {
        let mut s = Stream::new(&self.pair[b], "hand/pad", hc);
        let mut msg = Vec::new();
        for p in parts {
            msg.extend(enc_u64(&vsub(p, &s.fps(p.len()))));
        }
        msg
    }

    /// `b`'s side of [`Party::hand_msg`]: add the pads to its shares, in the same order.
    fn hand_recv_b(&self, d: usize, hc: u64, parts: &mut [&mut Vec<u64>]) {
        let mut s = Stream::new(&self.pair[d], "hand/pad", hc);
        for p in parts.iter_mut() {
            let k = s.fps(p.len());
            **p = vadd(p, &k);
        }
    }

    fn ps(&self, j: usize, label: &str, call: u64) -> Stream {
        assert_ne!(j, self.id);
        Stream::new(&self.pair[j], label, call)
    }

    /// This custodian's contribution `rho_p` to the client-input mask: private randomness from its own seed, drawn
    /// once per run outside the call sequence.
    pub fn input_mask_share(&self, n: usize) -> Vec<u64> {
        Stream::new(&self.own, "client-input/rho", u64::MAX).fps(n)
    }

    fn os(&self, label: &str, call: u64) -> Stream {
        Stream::new(&self.own, label, call)
    }

    // --------------------------------------------------------------------------------------------------
    // MAC bookkeeping
    // --------------------------------------------------------------------------------------------------

    /// This custodian's half of the pair key for dealer `d`: `Delta_d + Delta_b` at `a`, `Delta_a` at `b`.
    fn kp(&self, d: usize) -> u64 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            fp61_add(self.dk[d], self.dk[b])
        } else {
            assert_eq!(self.id, b);
            self.dk[a]
        }
    }

    /// This custodian's term of the global additive key split `Delta = sum_p Delta_{p+1}`.
    pub fn kappa(&self) -> u64 {
        self.dk[(self.id + 1) % 3]
    }

    /// `Delta_i` for `i != id`: the MAC key parts this custodian holds. A gate outside this module that receives a dealt
    /// payload `(Delta_a + Delta_b) alpha` completes its MAC share with `Delta_d alpha` (`sarvam_moe_3proc/pir.rs`).
    pub fn key_part(&self, i: usize) -> u64 {
        assert_ne!(i, self.id, "custodian {} does not hold Delta_{i}", self.id);
        self.dk[i]
    }

    /// `x + c` elementwise for a public vector `c`.
    pub fn add_public_vec(&self, x: &Au, c: &[u64]) -> Au {
        let k = self.kappa();
        Au { v: x.v.iter().zip(c).map(|(&v, &ci)| if self.id == 0 { fp61_add(v, ci) } else { v }).collect(), m: x.m.iter().zip(c).map(|(&m, &ci)| fp61_add(m, fp61_mul(k, ci))).collect() }
    }

    /// `x + c` for a public `c`.
    pub fn add_const(&self, x: &Au, c: u64) -> Au {
        let kc = fp61_mul(self.kappa(), c);
        Au { v: x.v.iter().map(|&v| if self.id == 0 { fp61_add(v, c) } else { v }).collect(), m: x.m.iter().map(|&m| fp61_add(m, kc)).collect() }
    }

    /// Record an opening `w` (public to `a`, `b` of dealer `d`) with this side's MAC shares `mw`.
    fn record(&mut self, d: usize, w: &[u64], mw: &[u64]) {
        assert_eq!(w.len(), mw.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let k = self.kp(d);
        let neg = self.id == b;
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        let s = &mut self.sig[other];
        s.reserve(2 * w.len());
        for (&x, &m) in w.iter().zip(mw) {
            let v = fp61_sub(m, fp61_mul(k, x));
            s.push(if neg { fp61_sub(0, v) } else { v });
        }
        // The opened values themselves, on both sides: the stream comparison then also requires both evaluators to
        // have opened the same value. Without it a dealer that messages them separately (`open_masked`) can make `b`
        // open `z + delta` and add `Delta_a delta` to `a`'s MAC share, which cancels in the residuals above.
        if echo {
            s.extend_from_slice(w);
        }
    }

    /// Record a value that must be zero (a polynomial check, a Freivalds row, a sacrifice relation) by its MAC shares.
    /// Unlike [`Party::record`] it is not switched off by `--weaken mac`: each such check has its own flag, tested by
    /// its caller, so weakening the MAC check of openings leaves the semantic checks in force.
    pub(super) fn record_test(&mut self, d: usize, mw: &[u64]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let neg = self.id == b;
        self.sig[other].extend(mw.iter().map(|&m| if neg { fp61_sub(0, m) } else { m }));
    }

    /// Record this side's share of a sacrifice residual that must sum to zero over `a`, `b`.
    fn record_zero(&mut self, d: usize, z: u64) {
        self.sacrificed += 1;
        if !self.checks.sacrifice {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        self.sig[other].push(if self.id == b { fp61_sub(0, z) } else { z });
    }

    /// Start deferred layer-end / token-end batched degree-2 FLIOP verification on this [`Party`].
    /// Subsequent `spline_v2_ext2` calls execute in 1 wide vectorized round (`0` inline square
    /// openings) and accumulate checks until [`Party::verify_fliop_batch`].
    pub fn begin_fliop_batch(&mut self) {
        self.fliop = Some(fliop::FlIopBatchAccumulator::new());
    }

    /// Verify and drain the active [`FlIopBatchAccumulator`] in one constant-round `< 2^-121` check.
    pub fn verify_fliop_batch(&mut self) -> Result<fliop::FlIopVerifyStats, MpcError> {
        match self.fliop.take() {
            Some(mut acc) => acc.verify(self),
            None => Ok(fliop::FlIopVerifyStats {
                soundness_error_log2: fliop::fliop_soundness_error_log2(0),
                ..Default::default()
            }),
        }
    }

    /// Checked batched check of every opening and sacrifice since the last flush: each pair compares
    /// stream digests and returns [`MpcError::MacCheckFailed`] on any mismatch without panicking.
    pub fn try_flush(&mut self) -> Result<(), MpcError> {
        let me = self.id;
        let f = self.flushes;
        self.flushes += 1;
        // v2 names sender and receiver, so the two sides of a pair send different digests of the same honest stream:
        // a rushing peer that waits for this custodian's digest and echoes it back sends the wrong one, and producing
        // the expected one needs this custodian's stream, which depends on the key part the peer lacks. v1 (both
        // sides hash the same bytes) is kept only as the weakened checker the suite compares against.
        let labelled = self.checks.digest_labels;
        let digest = |from_id: usize, to_id: usize, stream: &[u64]| -> [u8; 32] {
            let mut inp = Vec::with_capacity(48 + 8 * stream.len());
            if labelled {
                inp.extend_from_slice(b"bonsai3proc/mac-check/v2");
                inp.extend_from_slice(&[from_id as u8, to_id as u8]);
            } else {
                inp.extend_from_slice(b"bonsai3proc/mac-check/v1");
                inp.extend_from_slice(&[from_id.min(to_id) as u8, from_id.max(to_id) as u8]);
            }
            inp.extend_from_slice(&f.to_le_bytes());
            inp.extend_from_slice(&(stream.len() as u64).to_le_bytes());
            inp.extend_from_slice(&enc_u64(stream));
            let mut h = [0u8; 32];
            turboshake128(&inp, 0x1F, &mut h);
            h
        };
        let mut sends = Vec::new();
        let mut from = Vec::new();
        let mut expect = Vec::new();
        for j in 0..3 {
            if j == me || self.sig[j].is_empty() {
                continue;
            }
            sends.push((j, digest(me, j, &self.sig[j]).to_vec()));
            from.push(j);
            expect.push(digest(j, me, &self.sig[j]));
            self.sig[j].clear();
        }
        if sends.is_empty() {
            return Ok(());
        }
        let theirs = if self.echo_digests {
            // Rushing custodian (malicious-custodian suite): receive the peers' digests first and send them back.
            let got = self.net.exchange(Vec::new(), &from, Traffic::Online);
            self.net.exchange(from.iter().zip(&got).map(|(&j, g)| (j, g.clone())).collect(), &[], Traffic::Online);
            got
        } else {
            self.net.exchange(sends, &from, Traffic::Online)
        };
        if self.echo_digests {
            // The rushing custodian does not abort itself.
            return Ok(());
        }
        for ((&j, h), t) in from.iter().zip(&expect).zip(&theirs) {
            if h[..] != t[..] {
                return Err(MpcError::MacCheckFailed {
                    me,
                    peer: j,
                    stage: self.net.stage.clone(),
                    flush: f,
                });
            }
        }
        Ok(())
    }

    /// Batched check of every opening and sacrifice since the last flush: each pair compares stream digests.
    pub fn flush(&mut self) {
        if let Err(err) = self.try_flush() {
            panic!("{err}");
        }
    }

    /// Flush the MAC checks of the finished stage, then start stage `s`.
    pub fn stage(&mut self, s: &str) {
        self.flush();
        self.net.set_stage(s);
    }

    /// Dealer side: shares of `(Delta_a + Delta_b) full` for `b`, given `a`'s mask `mu`.
    fn mac_corr(&self, a: usize, b: usize, full: &[u64], mu: &[u64]) -> Vec<u64> {
        self.dealt_elements.fetch_add(full.len() as u64, std::sync::atomic::Ordering::Relaxed);
        let kd = fp61_add(self.dk[a], self.dk[b]);
        full.iter().zip(mu).map(|(&x, &u)| fp61_sub(fp61_mul(kd, x), u)).collect()
    }

    /// Evaluator side: MAC share of a dealt correlation from its dealt base (`mu` at `a`, correction at `b`).
    fn mac_of(&self, d: usize, base: &[u64], share: &[u64]) -> Vec<u64> {
        let k = self.dk[d];
        base.iter().zip(share).map(|(&u, &s)| fp61_add(u, fp61_mul(k, s))).collect()
    }

    // --------------------------------------------------------------------------------------------------
    // Authentication of fresh shares
    // --------------------------------------------------------------------------------------------------

    /// Authenticate arbitrary 3-way additive shares (client input, Mode B output). One round, each custodian
    /// sends `n` masked elements to its successor: `p` sends `x_p - rho_p` (`rho_p` from the `p`-`(p+2)` seed) to
    /// `p + 1`, who knows `Delta_p`; `p + 2` adds `Delta_p rho_p`.
    pub fn auth3(&mut self, x: &[u64]) -> Au {
        let n = x.len();
        let c = self.next_call();
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let rho_me = Stream::new(&self.pair[pv], "auth3/rho", c).fps(n);
        let rho_nx = Stream::new(&self.pair[nx], "auth3/rho", c).fps(n);
        let mut send = vsub(x, &rho_me);
        if self.fire("input_auth") {
            send[0] = fp61_add(send[0], TAMPER_DELTA);
        }
        let u = wire_value(dec_u64(&self.net.exchange(vec![(nx, enc_u64(&send))], &[pv], Traffic::Online).pop().unwrap()));
        let (kn, kp) = (self.dk[nx], self.dk[pv]);
        let kx = fp61_add(kn, kp);
        let m = (0..n).map(|i| fp61_add(fp61_add(fp61_mul(kx, x[i]), fp61_mul(kp, u[i])), fp61_mul(kn, rho_nx[i]))).collect();
        self.reauthed += n as u64;
        Au { v: x.to_vec(), m }
    }

    // --------------------------------------------------------------------------------------------------
    // Conversion core: shares mod q of V in [0, H_q) -> 2-of-2 shares mod 2^128 of V (held by a, b)
    // --------------------------------------------------------------------------------------------------

    /// Returns `(call, d, a, b, Some(shares mod 2^128 of V))` for `a`/`b`, `None` for `d`. `offset` is added to
    /// the reconstructed value before unwrapping. With MAC shares `mx` (`q = p61`), the dealer hands its share
    /// and MAC share over with pairwise pads (`unwrap/k`, `unwrap/kappa`) so neither evaluator learns `x` even
    /// when `x` is 2-of-2 held by `(d, a)`; both `a` and `b` reconstruct `z = x + u` in one online round, check
    /// the MAC against the dealt MAC of `u`, and derive the wrap bit locally.
    fn unwrap_core(&mut self, x: &[u64], mx: Option<&[u64]>, q: u64, offset: u64, dealer: Option<usize>) -> (u64, usize, usize, usize, Option<Vec<u128>>) {
        let n = x.len();
        let mac = mx.is_some();
        assert!(!mac || q == P61);
        let (c, d, a, b) = self.begin(dealer);
        let hc = if mac { self.next_hand() } else { 0 };
        let hq = (q - 1) / 2;
        let me = self.id;
        #[cfg(test)]
        let raw = self.raw_handover;
        #[cfg(not(test))]
        let raw = false;
        if me == d {
            let mut own = self.os("unwrap/u", c);
            let mut sa = self.ps(a, "unwrap/a", c);
            let mut corr = Vec::with_capacity(48 * n);
            let mut zd = Vec::with_capacity(if mac { 0 } else { n });
            let mut us = Vec::with_capacity(if mac { n } else { 0 });
            for i in 0..n {
                let u = own.below(q);
                let pad_d = if mac { 0 } else { own.below(q) };
                let pad_a = sa.below(q);
                let (ra, ba) = (sa.u128(), sa.u128());
                let pad_b = ((u as u128 + 2 * q as u128 - pad_d as u128 - pad_a as u128) % q as u128) as u64;
                let bit = (u > hq) as u128;
                let r_lo = if u > hq { u - (hq + 1) } else { u } as u128;
                let rb = r_lo.wrapping_sub(ra);
                let bb = bit.wrapping_sub(ba);
                corr.extend_from_slice(&pad_b.to_le_bytes());
                corr.extend_from_slice(&rb.to_le_bytes());
                corr.extend_from_slice(&bb.to_le_bytes());
                if mac {
                    us.push(u);
                } else {
                    zd.push(((x[i] as u128 + pad_d as u128) % q as u128) as u64);
                }
            }
            if mac {
                let mu = self.ps(a, "unwrap/mac", c).fps(n);
                corr.extend(enc_u64(&self.mac_corr(a, b, &us, &mu)));
                self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
                let mut xd = x.to_vec();
                if self.fire("unwrap_open") && !xd.is_empty() {
                    xd[0] = fp61_add(xd[0], TAMPER_DELTA);
                }
                let ka = if raw { vec![0u64; n] } else { Stream::new(&self.pair[a], "unwrap/k", hc).fps(n) };
                let kb = if raw { vec![0u64; n] } else { Stream::new(&self.pair[b], "unwrap/k", hc).fps(n) };
                let kappa = if raw { vec![0u64; n] } else { Stream::new(&self.pair[b], "unwrap/kappa", hc).fps(n) };
                let mut to_a = enc_u64(&vsub(&xd, &kb));
                to_a.extend(enc_u64(&vsub(mx.unwrap(), &kappa)));
                let to_b = enc_u64(&vsub(&xd, &ka));
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            } else {
                self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
                self.net.exchange(vec![(a, enc_u64(&zd))], &[], Traffic::Online);
            }
            (c, d, a, b, None)
        } else if me == a {
            let mut sd = self.ps(d, "unwrap/a", c);
            if mac {
                let mut pads = Vec::with_capacity(n);
                let mut ras = Vec::with_capacity(n);
                let mut bas = Vec::with_capacity(n);
                let mut mine = Vec::with_capacity(n);
                for &xi in x {
                    let pad_a = sd.below(P61);
                    let (ra, ba) = (sd.u128(), sd.u128());
                    pads.push(pad_a);
                    ras.push(ra);
                    bas.push(ba);
                    mine.push(fp61_add(xi, pad_a));
                }
                let ka = if raw { vec![0u64; n] } else { Stream::new(&self.pair[d], "unwrap/k", hc).fps(n) };
                let send_a = vadd(&mine, &ka);
                let r = self.net.exchange(vec![(b, enc_u64(&send_a))], &[d, b], Traffic::Online);
                let (fd, th) = (wire_value(dec_u64(&r[0])), wire_value(dec_u64(&r[1])));
                if fd.len() != 2 * n || th.len() != n {
                    wire_value(Err::<(), _>(WireError::InvalidLength));
                }
                let mxv = mx.unwrap();
                #[cfg(test)]
                self.unwrap_views.push((vadd(x, &fd[..n]), vadd(mxv, &fd[n..2 * n])));
                let mut zraw = Vec::with_capacity(n);
                let mut out = Vec::with_capacity(n);
                for i in 0..n {
                    let zr = fp61_add(fp61_add(mine[i], th[i]), fd[i]);
                    zraw.push(zr);
                    let z = fp61_add(zr, offset);
                    let wrap = z >= hq;
                    let k: u128 = if wrap { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                    out.push((z as u128).wrapping_sub(ras[i]).wrapping_add(bas[i].wrapping_mul(k)));
                }
                let mu = self.ps(d, "unwrap/mac", c).fps(n);
                let mux = self.mac_of(d, &mu, &pads);
                let mz: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mxv[i], fd[n + i]), mux[i])).collect();
                self.record(d, &zraw, &mz);
                (c, d, a, b, Some(out))
            } else {
                let r = self.net.exchange(Vec::new(), &[d, b], Traffic::Online);
                let (rd, zb) = (wire_value(dec_words(&r[0])), wire_value(dec_words(&r[1])));
                if rd.len() != n || zb.len() != n {
                    wire_value(Err::<(), _>(WireError::InvalidLength));
                }
                if rd.iter().any(|&v| v >= q) || zb.iter().any(|&v| v >= q) {
                    wire_value(Err::<(), _>(WireError::UnreducedElement));
                }
                let mut kz = Vec::with_capacity(n);
                let mut out = Vec::with_capacity(n);
                for i in 0..n {
                    let pad_a = sd.below(q);
                    let (ra, ba) = (sd.u128(), sd.u128());
                    let mine = (x[i] as u128 + pad_a as u128 + rd[i] as u128) % q as u128;
                    let zr = ((mine + zb[i] as u128) % q as u128) as u64;
                    let z = ((zr as u128 + offset as u128) % q as u128) as u64;
                    let wrap = z >= hq;
                    let k: u128 = if wrap { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                    kz.push(wrap);
                    out.push((z as u128).wrapping_sub(ra).wrapping_add(ba.wrapping_mul(k)));
                }
                self.net.exchange(vec![(b, enc_bits(&kz))], &[], Traffic::Online);
                (c, d, a, b, Some(out))
            }
        } else {
            let corr = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            let expected_corr = if mac { 48 * n } else { 40 * n };
            if corr.len() != expected_corr {
                wire_value(Err::<(), _>(WireError::InvalidLength));
            }
            let mut zb = Vec::with_capacity(n);
            let mut rb = Vec::with_capacity(n);
            let mut bb = Vec::with_capacity(n);
            let mut pads = Vec::with_capacity(n);
            for i in 0..n {
                let o = 40 * i;
                let pad_b = wire_value(dec_words(&corr[o..o + 8]))[0];
                if pad_b >= q {
                    wire_value(Err::<(), _>(WireError::UnreducedElement));
                }
                rb.push(u128::from_le_bytes(corr[o + 8..o + 24].try_into().unwrap()));
                bb.push(u128::from_le_bytes(corr[o + 24..o + 40].try_into().unwrap()));
                zb.push(((x[i] as u128 + pad_b as u128) % q as u128) as u64);
                pads.push(pad_b);
            }
            if mac {
                let kb = if raw { vec![0u64; n] } else { Stream::new(&self.pair[d], "unwrap/k", hc).fps(n) };
                let kappa = if raw { vec![0u64; n] } else { Stream::new(&self.pair[d], "unwrap/kappa", hc).fps(n) };
                let send_b = vadd(&zb, &kb);
                let r = self.net.exchange(vec![(a, enc_u64(&send_b))], &[d, a], Traffic::Online);
                let (fd, th) = (wire_value(dec_u64(&r[0])), wire_value(dec_u64(&r[1])));
                if fd.len() != n || th.len() != n {
                    wire_value(Err::<(), _>(WireError::InvalidLength));
                }
                let cmu = wire_value(dec_u64(&corr[40 * n..]));
                let mux = self.mac_of(d, &cmu, &pads);
                let mxv = mx.unwrap();
                let mut zraw = Vec::with_capacity(n);
                let mut mz = Vec::with_capacity(n);
                let mut out = Vec::with_capacity(n);
                for i in 0..n {
                    let zr = fp61_add(fp61_add(zb[i], th[i]), fd[i]);
                    zraw.push(zr);
                    mz.push(fp61_add(fp61_add(mxv[i], kappa[i]), mux[i]));
                    let z = fp61_add(zr, offset);
                    let wrap = z >= hq;
                    let k: u128 = if wrap { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                    out.push(rb[i].wrapping_neg().wrapping_add(bb[i].wrapping_mul(k)));
                }
                self.record(d, &zraw, &mz);
                (c, d, a, b, Some(out))
            } else {
                self.net.exchange(vec![(a, enc_u64(&zb))], &[], Traffic::Online);
                let msg = self.net.exchange(Vec::new(), &[a], Traffic::Online).pop().unwrap();
                let nb = n.div_ceil(8);
                let kz = dec_bits(wire_value(msg.get(..nb).ok_or(WireError::InvalidLength)), n);
                let out = (0..n)
                    .map(|i| {
                        let k: u128 = if kz[i] { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                        rb[i].wrapping_neg().wrapping_add(bb[i].wrapping_mul(k))
                    })
                    .collect();
                (c, d, a, b, Some(out))
            }
        }
    }

    /// Shares mod `q` of `V = x + offset in [0, (q-1)/2)` -> 2-of-2 shares (and the call's dealer) of
    /// `floor((V + half)/2^shift) - sub_after` (error `-1` with small probability per entry), `V >> shift < 2^out_bits`.
    #[allow(clippy::too_many_arguments)]
    pub fn trunc_mod_core(&mut self, x: &[u64], mx: Option<&[u64]>, q: u64, offset: u64, shift: u32, round_half: bool, out_bits: u32, sub_after: u64, dealer: Option<usize>, out_mod: u64) -> (Vec<u64>, usize) {
        let n = x.len();
        let (c, d, a, b, sh) = self.unwrap_core(x, mx, q, offset, dealer);
        let Some(sh) = sh else {
            return (vec![0u64; n], d);
        };
        let half: u128 = if round_half && shift > 0 { 1u128 << (shift - 1) } else { 0 };
        let m = 128 - shift;
        let mmask: u128 = if m >= 128 { u128::MAX } else { (1u128 << m) - 1 };
        let mask_bits = out_bits + 1 + STAT_BITS;
        assert!(mask_bits + 2 <= m, "trunc ring too small");
        let me = self.id;
        if me == a {
            let tr: Vec<u128> = sh.iter().map(|&s| (s.wrapping_add(half) >> shift) & mmask).collect();
            let w = dec_u128(&self.net.exchange(Vec::new(), &[b], Traffic::Online).pop().unwrap());
            wire_value((w.len() == n).then_some(()).ok_or(WireError::InvalidLength));
            let out = (0..n)
                .map(|i| {
                    let wv = tr[i].wrapping_add(w[i]) & mmask;
                    if out_mod == P61 {
                        fp61_sub(fp61_reduce128(wv), fp61_reduce128(sub_after as u128))
                    } else {
                        ((wv % out_mod as u128 + out_mod as u128 - (sub_after as u128 % out_mod as u128)) % out_mod as u128) as u64
                    }
                })
                .collect();
            (out, d)
        } else {
            let mut own = self.os("trunc/R", c);
            let rmask = (1u128 << mask_bits) - 1;
            let mut wv = Vec::with_capacity(n);
            let mut out = Vec::with_capacity(n);
            for &s in &sh {
                let r = own.u128() & rmask;
                wv.push(((s >> shift).wrapping_add(r)) & mmask);
                out.push(if out_mod == P61 { fp61_sub(0, fp61_reduce128(r)) } else { ((out_mod as u128 - r % out_mod as u128) % out_mod as u128) as u64 });
            }
            if self.fire("trunc_w") {
                wv[0] = wv[0].wrapping_add(TAMPER_DELTA as u128) & mmask;
            }
            self.net.exchange(vec![(a, enc_u128(&wv))], &[], Traffic::Online);
            (out, d)
        }
    }

    /// Unauthenticated truncation mod `q` (Mode B encryption/decryption path).
    #[allow(clippy::too_many_arguments)]
    pub fn trunc_mod(&mut self, x: &[u64], q: u64, offset: u64, shift: u32, round_half: bool, out_bits: u32, sub_after: u64, dealer: Option<usize>, out_mod: u64) -> Vec<u64> {
        self.trunc_mod_core(x, None, q, offset, shift, round_half, out_bits, sub_after, dealer, out_mod).0
    }

    // --------------------------------------------------------------------------------------------------
    // Vector-payload DPF spline
    // --------------------------------------------------------------------------------------------------

    // --------------------------------------------------------------------------------------------------
    // Beaver products (dealt MACs + sacrifice)
    // --------------------------------------------------------------------------------------------------

    /// `z_i = x_i * y_{map(i)}` (no truncation; output scale is the sum of the input scales).
    pub fn mul_map(&mut self, x: &Au, y: &Au, map: &[u32]) -> Au {
        self.mul_map_at(x, y, map, None)
    }

    /// [`Party::mul_map`] with dealer `dealer` (default: rotating); the product is pair-held by its evaluators.
    pub(super) fn mul_map_at(&mut self, x: &Au, y: &Au, map: &[u32], dealer: Option<usize>) -> Au {
        let (n, m) = (x.len(), y.len());
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(dealer);
        let me = self.id;
        let hc = self.next_hand();
        // --dealer-free: the correlation comes from the PCG, verified by `pcg_corr`, and `d` only hands over its input
        // shares below.
        let pcg = if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> { (0..x.len()).map(|i| fp61_mul(x[i], y[map[i] as usize])).collect() };
            let specs = [pcgcorr::ProdSpec { nx: n, nz: n, checks: None, f: &f }, pcgcorr::ProdSpec { nx: n, nz: n, checks: Some(0), f: &f }];
            self.pcg_corr(c, d, Some(m), &specs, "mul/coin")
        } else {
            None
        };
        if me == d && self.dealer_free {
            let msg = self.hand_msg(b, hc, &[&x.v, &x.m, &y.v, &y.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        if me == d {
            let mut sa = self.ps(a, "mul/a", c);
            let mut sb = self.ps(b, "mul/b", c);
            let (aa, ba, ga) = (sa.fps(n), sa.fps(m), sa.fps(n));
            let (ab, bbv) = (sb.fps(n), sb.fps(m));
            let al = vadd(&aa, &ab);
            let be = vadd(&ba, &bbv);
            let gam: Vec<u64> = (0..n).map(|i| fp61_mul(al[i], be[map[i] as usize])).collect();
            let mut gb = vsub(&gam, &ga);
            let mut s2a = self.ps(a, "mul/s", c);
            let (a2a, g2a) = (s2a.fps(n), s2a.fps(n));
            let a2b = self.ps(b, "mul/s", c).fps(n);
            let g2b: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(fp61_add(a2a[i], a2b[i]), be[map[i] as usize]), g2a[i])).collect();
            let mut mu = self.ps(a, "mul/mac", c);
            let mut cm = self.mac_corr(a, b, &al, &mu.fps(n));
            cm.extend(self.mac_corr(a, b, &be, &mu.fps(m)));
            cm.extend(self.mac_corr(a, b, &gam, &mu.fps(n)));
            if self.fire("mul_triple") {
                // gamma + delta with a consistent MAC: only the sacrifice can see it.
                gb[0] = fp61_add(gb[0], TAMPER_DELTA);
                cm[n + m] = fp61_add(cm[n + m], fp61_mul(fp61_add(self.dk[a], self.dk[b]), TAMPER_DELTA));
            }
            if self.fire("mac_corr") {
                cm[0] = fp61_add(cm[0], 1);
            }
            let mut off = enc_u64(&gb);
            off.extend(enc_u64(&cm));
            off.extend(enc_u64(&g2b));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let msg = self.hand_msg(b, hc, &[&x.v, &x.m, &y.v, &y.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        // A PCG product is already sacrificed by `pcg_corr` (post-commitment coin, MAC-only test). Opening its
        // sacrifice mask a second time under this call's pair coin would give the evaluators `(t - t') X`, i.e. the mask
        // `X` and with it the input, so this call's own sacrifice is skipped.
        let sac = pcg.is_none();
        #[cfg(test)]
        let sac = sac || self.force_prim_sac;
        let (al, be, ga, a2, g2, mal, mbe, mga) = if let Some(pc) = pcg {
            let [p0, p1]: [pcgcorr::PairProd; 2] = pc.prods.try_into().ok().expect("two products");
            (p0.x, pc.y, p0.z, p1.x, p1.z, p0.mx, pc.my, p0.mz)
        } else {
            let mut s = self.ps(d, if lead { "mul/a" } else { "mul/b" }, c);
            let (al, be) = (s.fps(n), s.fps(m));
            let mut s2 = self.ps(d, "mul/s", c);
            let a2 = s2.fps(n);
            let (ga, ua, ub, ug, g2) = if lead {
                let ga = s.fps(n);
                let g2 = s2.fps(n);
                let mut mu = self.ps(d, "mul/mac", c);
                (ga, mu.fps(n), mu.fps(m), mu.fps(n), g2)
            } else {
                let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
                assert_eq!(v.len(), 4 * n + m);
                (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..2 * n + m].to_vec(), v[2 * n + m..3 * n + m].to_vec(), v[3 * n + m..].to_vec())
            };
            let (mal, mbe, mga) = (self.mac_of(d, &ua, &al), self.mac_of(d, &ub, &be), self.mac_of(d, &ug, &ga));
            (al, be, ga, a2, g2, mal, mbe, mga)
        };
        let (mut xv, mut xm, mut yv, mut ym) = (x.v.clone(), x.m.clone(), y.v.clone(), y.m.clone());
        if !lead {
            self.hand_recv_b(d, hc, &mut [&mut xv, &mut xm, &mut yv, &mut ym]);
        }
        if lead {
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            for i in 0..n {
                xv[i] = madd(xv[i], v[i]);
                xm[i] = madd(xm[i], v[n + i]);
            }
            for j in 0..m {
                yv[j] = madd(yv[j], v[2 * n + j]);
                ym[j] = madd(ym[j], v[2 * n + m + j]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "mul/coin", c);
        let tch = coin.fp();
        let tau = coin.fps(n);
        let mut ef: Vec<u64> = vsub(&xv, &al);
        ef.extend(vsub(&yv, &be));
        if sac {
            ef.extend((0..n).map(|i| fp61_sub(fp61_mul(tch, al[i]), a2[i])));
        }
        if lead && self.fire("mul_open") {
            ef[0] = fp61_add(ef[0], TAMPER_DELTA);
        }
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&ef))], &[other], Traffic::Online).pop().unwrap()));
        let e: Vec<u64> = (0..n).map(|i| fp61_add(ef[i], th[i])).collect();
        let f: Vec<u64> = (0..m).map(|j| fp61_add(ef[n + j], th[n + j])).collect();
        self.record(d, &e, &vsub(&xm, &mal));
        self.record(d, &f, &vsub(&ym, &mbe));
        #[cfg(test)]
        self.e_views.push(e.clone());
        if sac {
            let rho: Vec<u64> = (0..n).map(|i| fp61_add(ef[n + m + i], th[n + m + i])).collect();
            #[cfg(test)]
            self.sac_views.push((tch, rho.clone()));
            let mut sres = 0u64;
            for i in 0..n {
                let r = fp61_sub(fp61_sub(fp61_mul(tch, ga[i]), g2[i]), fp61_mul(rho[i], be[map[i] as usize]));
                sres = fp61_add(sres, fp61_mul(tau[i], r));
            }
            self.record_zero(d, sres);
        }
        let k = self.kp(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let j = map[i] as usize;
            let ee = fp61_mul(e[i], f[j]);
            let mut zv = fp61_add(ga[i], fp61_add(fp61_mul(e[i], be[j]), fp61_mul(f[j], al[i])));
            if lead {
                zv = fp61_add(zv, ee);
            }
            z.push(zv);
            mz.push(fp61_add(fp61_add(mga[i], fp61_mul(k, ee)), fp61_add(fp61_mul(e[i], mbe[j]), fp61_mul(f[j], mal[i]))));
        }
        if lead && self.fire("mul_out") {
            z[0] = fp61_add(z[0], TAMPER_DELTA);
        }
        Au { v: z, m: mz }
    }

    pub fn mul(&mut self, x: &Au, y: &Au) -> Au {
        let map: Vec<u32> = (0..x.len() as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i * y_{i / group}` (row broadcast).
    pub fn mul_rows(&mut self, x: &Au, y: &Au, group: usize) -> Au {
        let map: Vec<u32> = (0..x.len()).map(|i| (i / group) as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i^2` from a dealer square tuple `(alpha, alpha^2)`, sacrificed against `(alpha', alpha alpha')`.
    pub fn square(&mut self, x: &Au) -> Au {
        let n = x.len();
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let hc = self.next_hand();
        // --dealer-free: (alpha, alpha^2) and (alpha', alpha' alpha) from the PCG (Y = X).
        let pcg = if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> { x.iter().zip(y).map(|(&u, &v)| fp61_mul(u, v)).collect() };
            let specs = [pcgcorr::ProdSpec { nx: n, nz: n, checks: None, f: &f }, pcgcorr::ProdSpec { nx: n, nz: n, checks: Some(0), f: &f }];
            self.pcg_corr(c, d, None, &specs, "sq/coin")
        } else {
            None
        };
        if me == d && self.dealer_free {
            let msg = self.hand_msg(b, hc, &[&x.v, &x.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        if me == d {
            let mut sa = self.ps(a, "sq/a", c);
            let mut sb = self.ps(b, "sq/b", c);
            let aa = sa.fps(n);
            let qa = sa.fps(n);
            let ab = sb.fps(n);
            let al = vadd(&aa, &ab);
            let q: Vec<u64> = al.iter().map(|&v| fp61_mul(v, v)).collect();
            let qb = vsub(&q, &qa);
            let mut s2a = self.ps(a, "sq/s", c);
            let (a2a, wa) = (s2a.fps(n), s2a.fps(n));
            let a2b = self.ps(b, "sq/s", c).fps(n);
            let wb: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(al[i], fp61_add(a2a[i], a2b[i])), wa[i])).collect();
            let mut mu = self.ps(a, "sq/mac", c);
            let mut cm = self.mac_corr(a, b, &al, &mu.fps(n));
            cm.extend(self.mac_corr(a, b, &q, &mu.fps(n)));
            let mut off = enc_u64(&qb);
            off.extend(enc_u64(&cm));
            off.extend(enc_u64(&wb));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let msg = self.hand_msg(b, hc, &[&x.v, &x.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        // A PCG product is already sacrificed by `pcg_corr` (post-commitment coin, MAC-only test). Opening its
        // sacrifice mask a second time under this call's pair coin would give the evaluators `(t - t') X`, i.e. the mask
        // `X` and with it the input, so this call's own sacrifice is skipped.
        let sac = pcg.is_none();
        let (al, a2, qs, w, mal, mq) = if let Some(pc) = pcg {
            let [p0, p1]: [pcgcorr::PairProd; 2] = pc.prods.try_into().ok().expect("two products");
            (p0.x, p1.x, p0.z, p1.z, p0.mx, p0.mz)
        } else {
            let mut s = self.ps(d, if lead { "sq/a" } else { "sq/b" }, c);
            let al = s.fps(n);
            let mut s2 = self.ps(d, "sq/s", c);
            let a2 = s2.fps(n);
            let (qs, ua, uq, w) = if lead {
                let q = s.fps(n);
                let w = s2.fps(n);
                let mut mu = self.ps(d, "sq/mac", c);
                (q, mu.fps(n), mu.fps(n), w)
            } else {
                let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
                assert_eq!(v.len(), 4 * n);
                (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..3 * n].to_vec(), v[3 * n..].to_vec())
            };
            let (mal, mq) = (self.mac_of(d, &ua, &al), self.mac_of(d, &uq, &qs));
            (al, a2, qs, w, mal, mq)
        };
        let (mut xs, mut xm) = (x.v.clone(), x.m.clone());
        if !lead {
            self.hand_recv_b(d, hc, &mut [&mut xs, &mut xm]);
        }
        if lead {
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            for i in 0..n {
                xs[i] = madd(xs[i], v[i]);
                xm[i] = madd(xm[i], v[n + i]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "sq/coin", c);
        let tch = coin.fp();
        let tau = coin.fps(n);
        let mut em: Vec<u64> = vsub(&xs, &al);
        if sac {
            em.extend((0..n).map(|i| fp61_sub(fp61_mul(tch, al[i]), a2[i])));
        }
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&em))], &[other], Traffic::Online).pop().unwrap()));
        let e: Vec<u64> = (0..n).map(|i| fp61_add(em[i], th[i])).collect();
        self.record(d, &e, &vsub(&xm, &mal));
        if sac {
            let rho: Vec<u64> = (0..n).map(|i| fp61_add(em[n + i], th[n + i])).collect();
            let mut sres = 0u64;
            for i in 0..n {
                let r = fp61_sub(fp61_sub(fp61_mul(tch, qs[i]), w[i]), fp61_mul(rho[i], al[i]));
                sres = fp61_add(sres, fp61_mul(tau[i], r));
            }
            self.record_zero(d, sres);
        }
        let k = self.kp(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let e2 = fp61_mul(e[i], e[i]);
            let mut zv = fp61_add(qs[i], fp61_mul(fp61_add(e[i], e[i]), al[i]));
            if lead {
                zv = fp61_add(zv, e2);
            }
            z.push(zv);
            mz.push(fp61_add(fp61_add(mq[i], fp61_mul(fp61_add(e[i], e[i]), mal[i])), fp61_mul(k, e2)));
        }
        if lead && self.fire("square_out") {
            z[0] = fp61_add(z[0], TAMPER_DELTA);
        }
        Au { v: z, m: mz }
    }

    /// Hand `d`'s value and MAC shares to `a`, masked by pads `b` adds ([`Party::hand_msg`]), so the pair holds 2-of-2
    /// shares (one online message `d -> a`).
    pub fn to_pair(&mut self, x: &Au, d: usize) -> Au {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let n = x.len();
        let hc = self.next_hand();
        if me == d {
            let mut v = x.v.clone();
            if self.fire("to_pair") {
                v[0] = fp61_add(v[0], TAMPER_DELTA);
            }
            let msg = self.hand_msg(b, hc, &[&v, &x.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            Au::zeros(n)
        } else if me == a {
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            Au { v: vadd(&x.v, &v[..n]), m: vadd(&x.m, &v[n..]) }
        } else {
            let (mut v, mut m) = (x.v.clone(), x.m.clone());
            self.hand_recv_b(d, hc, &mut [&mut v, &mut m]);
            Au { v, m }
        }
    }

    /// Batched matrix Beaver products `X_h (m x k) * Y_h (k x n)` with a fixed dealer `d`; inputs must already
    /// be 2-of-2 between `a = d+1`, `b = d+2` (`d` passes zeros). `gram` reuses `X`'s mask for `Y = X^T`
    /// (`Y` ignored). Each `(A, B, C)` is sacrificed against `(A', B, A' B)`.
    pub fn matmul_pair(&mut self, d: usize, xs: &[Au], ys: &[Au], m: usize, k: usize, n: usize, gram: bool) -> Vec<Au> {
        let h = xs.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let me = self.id;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am: Vec<Vec<u64>> = (0..h).map(|_| s.fps(m * k)).collect();
            let bm: Vec<Vec<u64>> = if gram { Vec::new() } else { (0..h).map(|_| s.fps(k * n)).collect() };
            (am, bm)
        };
        let matmul = |x: &[u64], y: &[u64], ytrans: bool| -> Vec<u64> {
            ring::linear::matmul_plane::<ring::Fp61>(x, y, m, k, n, ytrans)
        };
        // --dealer-free: (A, B, C = A B) and (A_2, A_2 B) from the PCG, flattened over heads.
        let pcg = if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> {
                let yk = if gram { m * k } else { k * n };
                (0..h).flat_map(|hh| matmul(&x[hh * m * k..(hh + 1) * m * k], &y[hh * yk..(hh + 1) * yk], gram)).collect()
            };
            let specs = [pcgcorr::ProdSpec { nx: h * m * k, nz: h * m * n, checks: None, f: &f }, pcgcorr::ProdSpec { nx: h * m * k, nz: h * m * n, checks: Some(0), f: &f }];
            self.pcg_corr(c, d, if gram { None } else { Some(h * k * n) }, &specs, "mm/coin")
        } else {
            None
        };
        if me == d && self.dealer_free {
            assert!(xs.iter().chain(ys.iter()).all(Au::is_zero), "matmul_pair: inputs not pair-held");
            return (0..h).map(|_| Au::zeros(m * n)).collect();
        }
        if me == d {
            assert!(xs.iter().chain(ys.iter()).all(Au::is_zero), "matmul_pair: inputs not pair-held");
            let mut sa = self.ps(a, "mm/a", c);
            let mut sb = self.ps(b, "mm/b", c);
            let (aa, ba) = gen(&mut sa);
            let ca: Vec<Vec<u64>> = (0..h).map(|_| sa.fps(m * n)).collect();
            let (ab, bb) = gen(&mut sb);
            let mut s2a = self.ps(a, "mm/s", c);
            let a2a: Vec<Vec<u64>> = (0..h).map(|_| s2a.fps(m * k)).collect();
            let c2a: Vec<Vec<u64>> = (0..h).map(|_| s2a.fps(m * n)).collect();
            let mut s2b = self.ps(b, "mm/s", c);
            let a2b: Vec<Vec<u64>> = (0..h).map(|_| s2b.fps(m * k)).collect();
            let mut mu = self.ps(a, "mm/mac", c);
            let mut corr = Vec::new();
            let mut macs = Vec::new();
            let mut sac = Vec::new();
            for hh in 0..h {
                let am = vadd(&aa[hh], &ab[hh]);
                let bm: Vec<u64> = if gram { Vec::new() } else { vadd(&ba[hh], &bb[hh]) };
                let cfull = if gram { matmul(&am, &am, true) } else { matmul(&am, &bm, false) };
                corr.extend_from_slice(&enc_u64(&vsub(&cfull, &ca[hh])));
                macs.extend(self.mac_corr(a, b, &am, &mu.fps(m * k)));
                if !gram {
                    macs.extend(self.mac_corr(a, b, &bm, &mu.fps(k * n)));
                }
                macs.extend(self.mac_corr(a, b, &cfull, &mu.fps(m * n)));
                let a2 = vadd(&a2a[hh], &a2b[hh]);
                let c2 = if gram { matmul(&a2, &am, true) } else { matmul(&a2, &bm, false) };
                sac.extend(vsub(&c2, &c2a[hh]));
            }
            corr.extend(enc_u64(&macs));
            corr.extend(enc_u64(&sac));
            self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
            return (0..h).map(|_| Au::zeros(m * n)).collect();
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let split = |v: Vec<u64>, w: usize| -> Vec<Vec<u64>> { v.chunks(w).map(|c| c.to_vec()).collect() };
        // A PCG product is already sacrificed by `pcg_corr` (post-commitment coin, MAC-only test). Opening its
        // sacrifice mask a second time under this call's pair coin would give the evaluators `(t - t') X`, i.e. the mask
        // `X` and with it the input, so this call's own sacrifice is skipped.
        let sac = pcg.is_none();
        let (am, bm, a2, cm, c2, mam, mbm, mcm) = if let Some(pc) = pcg {
            let [p0, p1]: [pcgcorr::PairProd; 2] = pc.prods.try_into().ok().expect("two products");
            let (bm, mbm) = if gram { (Vec::new(), vec![Vec::new(); h]) } else { (split(pc.y, k * n), split(pc.my, k * n)) };
            (split(p0.x, m * k), bm, split(p1.x, m * k), split(p0.z, m * n), split(p1.z, m * n), split(p0.mx, m * k), mbm, split(p0.mz, m * n))
        } else {
            let mut s = self.ps(d, if lead { "mm/a" } else { "mm/b" }, c);
            let (am, bm) = gen(&mut s);
            let mut s2 = self.ps(d, "mm/s", c);
            let a2: Vec<Vec<u64>> = (0..h).map(|_| s2.fps(m * k)).collect();
            let per_mac = m * k + if gram { 0 } else { k * n } + m * n;
            let (cm, macb, c2) = if lead {
                let cm: Vec<Vec<u64>> = (0..h).map(|_| s.fps(m * n)).collect();
                let c2: Vec<Vec<u64>> = (0..h).map(|_| s2.fps(m * n)).collect();
                let mut mu = self.ps(d, "mm/mac", c);
                let macb: Vec<u64> = mu.fps(h * per_mac);
                (cm, macb, c2)
            } else {
                let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
                assert_eq!(v.len(), h * (2 * m * n + per_mac));
                let cm = (0..h).map(|hh| v[hh * m * n..(hh + 1) * m * n].to_vec()).collect();
                let o = h * m * n;
                let macb = v[o..o + h * per_mac].to_vec();
                let o2 = o + h * per_mac;
                let c2 = (0..h).map(|hh| v[o2 + hh * m * n..o2 + (hh + 1) * m * n].to_vec()).collect();
                (cm, macb, c2)
            };
            // MAC shares per head: A, B (unless gram), C.
            let mut mam = Vec::with_capacity(h);
            let mut mbm = Vec::with_capacity(h);
            let mut mcm = Vec::with_capacity(h);
            for hh in 0..h {
                let o = hh * per_mac;
                mam.push(self.mac_of(d, &macb[o..o + m * k], &am[hh]));
                let o = o + m * k;
                let o = if gram {
                    mbm.push(Vec::new());
                    o
                } else {
                    mbm.push(self.mac_of(d, &macb[o..o + k * n], &bm[hh]));
                    o + k * n
                };
                mcm.push(self.mac_of(d, &macb[o..o + m * n], &cm[hh]));
            }
            (am, bm, a2, cm, c2, mam, mbm, mcm)
        };
        let mut coin = Stream::new(&self.pair[other], "mm/coin", c);
        let tch = coin.fp();
        let tau: Vec<Vec<u64>> = (0..h).map(|_| coin.fps(m * n)).collect();
        let mut msg = Vec::new();
        for hh in 0..h {
            msg.extend((0..m * k).map(|i| fp61_sub(xs[hh].v[i], am[hh][i])));
            if !gram {
                msg.extend((0..k * n).map(|i| fp61_sub(ys[hh].v[i], bm[hh][i])));
            }
            if sac {
                msg.extend((0..m * k).map(|i| fp61_sub(fp61_mul(tch, am[hh][i]), a2[hh][i])));
            }
        }
        if lead && self.fire("matmul_open") {
            msg[0] = fp61_add(msg[0], TAMPER_DELTA);
        }
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap()));
        let per = if gram { m * k } else { m * k + k * n } + if sac { m * k } else { 0 };
        let kk = self.kp(d);
        let mut opened_e = Vec::with_capacity(h);
        let mut opened_f = Vec::with_capacity(h);
        let mut sres = 0u64;
        for hh in 0..h {
            let o = hh * per;
            let e: Vec<u64> = (0..m * k).map(|i| fp61_add(msg[o + i], th[o + i])).collect();
            let (f, ro) = if gram { (e.clone(), o + m * k) } else { ((0..k * n).map(|i| fp61_add(msg[o + m * k + i], th[o + m * k + i])).collect::<Vec<u64>>(), o + m * k + k * n) };
            self.record(d, &e, &vsub(&xs[hh].m, &mam[hh]));
            if !gram {
                self.record(d, &f, &vsub(&ys[hh].m, &mbm[hh]));
            }
            if sac {
                let rho: Vec<u64> = (0..m * k).map(|i| fp61_add(msg[ro + i], th[ro + i])).collect();
                let rb = if gram { matmul(&rho, &am[hh], true) } else { matmul(&rho, &bm[hh], false) };
                for i in 0..m * n {
                    let r = fp61_sub(fp61_sub(fp61_mul(tch, cm[hh][i]), c2[hh][i]), rb[i]);
                    sres = fp61_add(sres, fp61_mul(tau[hh][i], r));
                }
            }
            opened_e.push(e);
            opened_f.push(f);
        }
        if sac {
            self.record_zero(d, sres);
        }
        let outs: Vec<Au> = par_map(h, |hh| {
            let (e, f) = (&opened_e[hh], &opened_f[hh]);
            let (ytrans, bmat, mbmat) = if gram { (true, &am[hh], &mam[hh]) } else { (false, &bm[hh], &mbm[hh]) };
            // z = [a] E F + E B_p + A_p F + C_p ; MAC: k E F + E mB + mA F + mC
            let eb = matmul(e, bmat, ytrans);
            let af = matmul(&am[hh], f, ytrans);
            let ef = matmul(e, f, ytrans);
            let meb = matmul(e, mbmat, ytrans);
            let maf = matmul(&mam[hh], f, ytrans);
            let mut z: Vec<u64> = (0..m * n).map(|i| fp61_add(fp61_add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..m * n {
                    z[i] = fp61_add(z[i], ef[i]);
                }
            }
            let mz: Vec<u64> = (0..m * n).map(|i| fp61_add(fp61_add(fp61_add(meb[i], maf[i]), mcm[hh][i]), fp61_mul(kk, ef[i]))).collect();
            Au { v: z, m: mz }
        });
        outs
    }

    /// Gated-delta-rule core in chunked form with dealer `d` fixed (inputs 2-of-2 between `a`, `b`):
    /// `delta_t = bv_t - sum_{s<t} L_ts delta_s` (forward substitution), then `core_t = sum_{s<=t} P_ts delta_s`.
    /// `l`/`p` are per-head `t x t` matrices (row-major, `L` strictly lower at `2^fl`, `P` lower at `2^fp`), `bv` per-head
    /// `t x hd` at `2^fd`. One matrix-Beaver mask `B` on `Delta` serves both products: `F_s = delta_s - B_s` is opened
    /// once, right after `delta_s` exists (in the same round as its re-authentication), and `E = L - A`, `E' = P - A'`
    /// once at the start. Both triangular products are sacrificed.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub(&mut self, d: usize, l: &[Au], p: &[Au], bv: &[Au], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<Au> {
        let h = l.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let me = self.id;
        let tt = t * t;
        let thd = t * hd;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am = (0..h).map(|_| s.fps(tt)).collect();
            let ap = (0..h).map(|_| s.fps(tt)).collect();
            let bm = (0..h).map(|_| s.fps(thd)).collect();
            (am, ap, bm)
        };
        // C_t = sum_{s<t} A_ts B_s ; C'_t = sum_{s<=t} A'_ts B_s
        let cprod = |am: &[u64], bm: &[u64], incl: bool| -> Vec<u64> {
            let mut out = vec![0u64; thd];
            for ti in 0..t {
                let lim = if incl { ti + 1 } else { ti };
                for si in 0..lim {
                    let av = am[ti * t + si];
                    for j in 0..hd {
                        out[ti * hd + j] = fp61_add(out[ti * hd + j], fp61_mul(av, bm[si * hd + j]));
                    }
                }
            }
            out
        };
        let vb_delta = fl + fd + delta_int_bits;
        let vb_core = fp + fd + core_int_bits;
        let sh_core = fp + fd - core_frac;
        // --dealer-free: (A, P, B, C = A.B, C' = P.B), (A_2, A_2.B), (A_3, A_3.B) from the PCG,
        // flattened over heads; Y = B is shared by all four products.
        let pcg = if self.dealer_free {
            let f1 = |x: &[u64], y: &[u64]| -> Vec<u64> { (0..h).flat_map(|hh| cprod(&x[hh * tt..(hh + 1) * tt], &y[hh * thd..(hh + 1) * thd], false)).collect() };
            let f2 = |x: &[u64], y: &[u64]| -> Vec<u64> { (0..h).flat_map(|hh| cprod(&x[hh * tt..(hh + 1) * tt], &y[hh * thd..(hh + 1) * thd], true)).collect() };
            let specs = [
                pcgcorr::ProdSpec { nx: h * tt, nz: h * thd, checks: None, f: &f1 },
                pcgcorr::ProdSpec { nx: h * tt, nz: h * thd, checks: None, f: &f2 },
                pcgcorr::ProdSpec { nx: h * tt, nz: h * thd, checks: Some(0), f: &f1 },
                pcgcorr::ProdSpec { nx: h * tt, nz: h * thd, checks: Some(1), f: &f2 },
            ];
            self.pcg_corr(c, d, Some(h * thd), &specs, "fs/coin")
        } else {
            None
        };
        if me == d {
            assert!(l.iter().chain(p).chain(bv).all(Au::is_zero), "gdn_forward_sub: inputs not pair-held");
            if !(self.dealer_free) {
                let mut sa = self.ps(a, "fs/a", c);
                let mut sb = self.ps(b, "fs/b", c);
                let (aa, apa, ba) = gen(&mut sa);
                let (ca, cpa): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| sa.fps(thd)).collect(), (0..h).map(|_| sa.fps(thd)).collect());
                let (ab, apb, bb) = gen(&mut sb);
                let mut s2a = self.ps(a, "fs/s", c);
                let (a2a, a3a): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2a.fps(tt)).collect(), (0..h).map(|_| s2a.fps(tt)).collect());
                let (c2a, c3a): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2a.fps(thd)).collect(), (0..h).map(|_| s2a.fps(thd)).collect());
                let mut s2b = self.ps(b, "fs/s", c);
                let (a2b, a3b): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2b.fps(tt)).collect(), (0..h).map(|_| s2b.fps(tt)).collect());
                let mut mu = self.ps(a, "fs/mac", c);
                let mut corr = Vec::new();
                let mut macs = Vec::new();
                let mut sac = Vec::new();
                for hh in 0..h {
                    let am = vadd(&aa[hh], &ab[hh]);
                    let ap = vadd(&apa[hh], &apb[hh]);
                    let bm = vadd(&ba[hh], &bb[hh]);
                    let cf = cprod(&am, &bm, false);
                    let cpf = cprod(&ap, &bm, true);
                    corr.extend(vsub(&cf, &ca[hh]));
                    corr.extend(vsub(&cpf, &cpa[hh]));
                    for (full, len) in [(&am, tt), (&ap, tt), (&bm, thd), (&cf, thd), (&cpf, thd)] {
                        macs.extend(self.mac_corr(a, b, full, &mu.fps(len)));
                    }
                    let c2 = cprod(&vadd(&a2a[hh], &a2b[hh]), &bm, false);
                    let c3 = cprod(&vadd(&a3a[hh], &a3b[hh]), &bm, true);
                    sac.extend(vsub(&c2, &c2a[hh]));
                    sac.extend(vsub(&c3, &c3a[hh]));
                }
                let mut off = enc_u64(&corr);
                off.extend(enc_u64(&macs));
                off.extend(enc_u64(&sac));
                self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            }
            let z = vec![0u64; h * hd];
            let zm = Au::zeros(h * hd);
            let _ = &z;
            for _ in 0..t {
                let y = self.trunc_v(&zm, vb_delta, fl, true, Some(d));
                self.open_pair(d, &y, "gdn_open");
            }
            self.trunc_v(&Au::zeros(h * thd), vb_core, sh_core, true, Some(d));
            return (0..h).map(|_| Au::zeros(thd)).collect();
        }
        let other = if me == a { b } else { a };
        let lead = me == a;
        let split = |v: Vec<u64>, w: usize| -> Vec<Vec<u64>> { v.chunks(w).map(|c| c.to_vec()).collect() };
        // A PCG product is already sacrificed by `pcg_corr` (post-commitment coin, MAC-only test). Opening its
        // sacrifice mask a second time under this call's pair coin would give the evaluators `(t - t') X`, i.e. the mask
        // `X` and with it the input, so this call's own sacrifice is skipped.
        let sac = pcg.is_none();
        let (am, ap, bm, a2, a3, cm, cpm, c2, c3, mam, map_, mbm, mcm, mcp) = if let Some(pc) = pcg {
            let [pa, pp, p2, p3]: [pcgcorr::PairProd; 4] = pc.prods.try_into().ok().expect("four products");
            (split(pa.x, tt), split(pp.x, tt), split(pc.y, thd), split(p2.x, tt), split(p3.x, tt), split(pa.z, thd), split(pp.z, thd), split(p2.z, thd), split(p3.z, thd), split(pa.mx, tt), split(pp.mx, tt), split(pc.my, thd), split(pa.mz, thd), split(pp.mz, thd))
        } else {
            let mut s = self.ps(d, if lead { "fs/a" } else { "fs/b" }, c);
            let (am, ap, bm) = gen(&mut s);
            let mut s2 = self.ps(d, "fs/s", c);
            let (a2, a3): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2.fps(tt)).collect(), (0..h).map(|_| s2.fps(tt)).collect());
            let per_mac = 2 * tt + 3 * thd;
            let (cm, cpm, macb, c2, c3): (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<u64>, Vec<Vec<u64>>, Vec<Vec<u64>>) = if lead {
                let cm = (0..h).map(|_| s.fps(thd)).collect();
                let cpm = (0..h).map(|_| s.fps(thd)).collect();
                let c2 = (0..h).map(|_| s2.fps(thd)).collect();
                let c3 = (0..h).map(|_| s2.fps(thd)).collect();
                let macb = self.ps(d, "fs/mac", c).fps(h * per_mac);
                (cm, cpm, macb, c2, c3)
            } else {
                let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
                assert_eq!(v.len(), h * (4 * thd + per_mac));
                let cm = (0..h).map(|hh| v[2 * hh * thd..(2 * hh + 1) * thd].to_vec()).collect();
                let cpm = (0..h).map(|hh| v[(2 * hh + 1) * thd..(2 * hh + 2) * thd].to_vec()).collect();
                let o = 2 * h * thd;
                let macb = v[o..o + h * per_mac].to_vec();
                let o2 = o + h * per_mac;
                let c2 = (0..h).map(|hh| v[o2 + 2 * hh * thd..o2 + (2 * hh + 1) * thd].to_vec()).collect();
                let c3 = (0..h).map(|hh| v[o2 + (2 * hh + 1) * thd..o2 + (2 * hh + 2) * thd].to_vec()).collect();
                (cm, cpm, macb, c2, c3)
            };
            let (mut mam, mut map_, mut mbm, mut mcm, mut mcp) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
            for hh in 0..h {
                let o = hh * per_mac;
                mam.push(self.mac_of(d, &macb[o..o + tt], &am[hh]));
                map_.push(self.mac_of(d, &macb[o + tt..o + 2 * tt], &ap[hh]));
                mbm.push(self.mac_of(d, &macb[o + 2 * tt..o + 2 * tt + thd], &bm[hh]));
                mcm.push(self.mac_of(d, &macb[o + 2 * tt + thd..o + 2 * tt + 2 * thd], &cm[hh]));
                mcp.push(self.mac_of(d, &macb[o + 2 * tt + 2 * thd..o + per_mac], &cpm[hh]));
            }
            (am, ap, bm, a2, a3, cm, cpm, c2, c3, mam, map_, mbm, mcm, mcp)
        };
        let mut coin = Stream::new(&self.pair[other], "fs/coin", c);
        let tch = coin.fp();
        let (tau2, tau3): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| coin.fps(thd)).collect(), (0..h).map(|_| coin.fps(thd)).collect());
        // Open E = L - A (s < t), E' = P - A' (s <= t), and the sacrifice masks t A - A2, t A' - A3.
        let mut msg = Vec::with_capacity(4 * h * tt);
        for hh in 0..h {
            msg.extend((0..tt).map(|i| fp61_sub(l[hh].v[i], am[hh][i])));
            msg.extend((0..tt).map(|i| fp61_sub(p[hh].v[i], ap[hh][i])));
            if sac {
                msg.extend((0..tt).map(|i| fp61_sub(fp61_mul(tch, am[hh][i]), a2[hh][i])));
                msg.extend((0..tt).map(|i| fp61_sub(fp61_mul(tch, ap[hh][i]), a3[hh][i])));
            }
        }
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap()));
        let nblk = if sac { 4 } else { 2 };
        let opened = |blk: usize, hh: usize| -> Vec<u64> { (0..tt).map(|i| fp61_add(msg[(nblk * hh + blk) * tt + i], th[(nblk * hh + blk) * tt + i])).collect() };
        let e: Vec<Vec<u64>> = (0..h).map(|hh| opened(0, hh)).collect();
        let ep: Vec<Vec<u64>> = (0..h).map(|hh| opened(1, hh)).collect();
        let mut sres = 0u64;
        for hh in 0..h {
            self.record(d, &e[hh], &vsub(&l[hh].m, &mam[hh]));
            self.record(d, &ep[hh], &vsub(&p[hh].m, &map_[hh]));
            if !sac {
                continue;
            }
            let (r2, r3) = (opened(2, hh), opened(3, hh));
            let rb2 = cprod(&r2, &bm[hh], false);
            let rb3 = cprod(&r3, &bm[hh], true);
            for i in 0..thd {
                let z2 = fp61_sub(fp61_sub(fp61_mul(tch, cm[hh][i]), c2[hh][i]), rb2[i]);
                let z3 = fp61_sub(fp61_sub(fp61_mul(tch, cpm[hh][i]), c3[hh][i]), rb3[i]);
                sres = fp61_add(sres, fp61_add(fp61_mul(tau2[hh][i], z2), fp61_mul(tau3[hh][i], z3)));
            }
        }
        if sac {
            self.record_zero(d, sres);
        }
        let kk = self.kp(d);
        let mut f: Vec<Vec<u64>> = (0..h).map(|_| vec![0u64; thd]).collect();
        let up = 1u64 << fl;
        for ti in 0..t {
            let pre: Vec<(u64, u64)> = (0..h * hd)
                .map(|ij| {
                    let (hh, j) = (ij / hd, ij % hd);
                    let mut acc = cm[hh][ti * hd + j];
                    let mut macc = mcm[hh][ti * hd + j];
                    for si in 0..ti {
                        let (ev, av, fv, bv_) = (e[hh][ti * t + si], am[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                        let (mav, mbv) = (mam[hh][ti * t + si], mbm[hh][si * hd + j]);
                        let efv = fp61_mul(ev, fv);
                        acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                        macc = fp61_add(macc, fp61_add(fp61_add(fp61_mul(ev, mbv), fp61_mul(mav, fv)), fp61_mul(kk, efv)));
                        if lead {
                            acc = fp61_add(acc, efv);
                        }
                    }
                    (fp61_sub(fp61_mul(bv[hh].v[ti * hd + j], up), acc), fp61_sub(fp61_mul(bv[hh].m[ti * hd + j], up), macc))
                })
                .collect();
            let (pv, pm): (Vec<u64>, Vec<u64>) = pre.into_iter().unzip();
            let dt = self.trunc_v(&Au { v: pv, m: pm }, vb_delta, fl, true, Some(d));
            let mask = Au { v: (0..h * hd).map(|ij| bm[ij / hd][ti * hd + ij % hd]).collect(), m: (0..h * hd).map(|ij| mbm[ij / hd][ti * hd + ij % hd]).collect() };
            let fo = self.open_pair(d, &Au { v: vsub(&dt.v, &mask.v), m: vsub(&dt.m, &mask.m) }, "gdn_open");
            for ij in 0..h * hd {
                f[ij / hd][ti * hd + ij % hd] = fo[ij];
            }
        }
        let pre: Vec<(u64, u64)> = (0..h * thd)
            .map(|idx| {
                let (hh, r) = (idx / thd, idx % thd);
                let (ti, j) = (r / hd, r % hd);
                let mut acc = cpm[hh][r];
                let mut macc = mcp[hh][r];
                for si in 0..=ti {
                    let (ev, av, fv, bv_) = (ep[hh][ti * t + si], ap[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                    let (mav, mbv) = (map_[hh][ti * t + si], mbm[hh][si * hd + j]);
                    let efv = fp61_mul(ev, fv);
                    acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                    macc = fp61_add(macc, fp61_add(fp61_add(fp61_mul(ev, mbv), fp61_mul(mav, fv)), fp61_mul(kk, efv)));
                    if lead {
                        acc = fp61_add(acc, efv);
                    }
                }
                (acc, macc)
            })
            .collect();
        let (pv, pm): (Vec<u64>, Vec<u64>) = pre.into_iter().unzip();
        let out = self.trunc_v(&Au { v: pv, m: pm }, vb_core, sh_core, true, Some(d));
        (0..h).map(|hh| out.range(hh * thd..(hh + 1) * thd)).collect()
    }

    /// Send my share to the client.
    pub fn open_to_client(&mut self, tag: &str, frac: u32, x: &[u64]) {
        let mut msg = Vec::with_capacity(16 + tag.len() + 8 * x.len());
        msg.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        msg.extend_from_slice(tag.as_bytes());
        msg.extend_from_slice(&frac.to_le_bytes());
        msg.extend_from_slice(&enc_u64(x));
        self.net.client.send(&msg).expect("client send");
    }

    /// Custodian side of pair-seeded masked client input (`RHOS`) over `Fp61` (delegates to [`Party::recv_masked_input_r`]).
    pub fn recv_masked_input(&mut self, n: usize, tag: &str) -> Result<Au, String> {
        self.recv_masked_input_r::<ring::Fp61>(n, tag).map(Into::into)
    }

    /// After the last flush: authenticate `y` to the client via per-opening pair-seeded masks and custodian MAC
    /// verification ([`Party::send_output_macs_r`]) so global `(Delta_0, Delta_1, Delta_2)` stays 100% secret forever.
    pub fn send_output_macs(&mut self, y: &Au) {
        self.send_output_macs_r::<ring::Fp61>(&y.clone().into());
    }
}

#[cfg(test)]
mod unwrap_tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    /// Privacy falsifier for `unwrap_core` with `mx = Some(...)`:
    /// Feed a fresh `Party::mul` output (which is 2-of-2 held by the previous call's evaluators `(d_next, a_next)`,
    /// with `b_next` holding zero!) straight into `Party::trunc_mod_core(..., Some(&prod.m), P61, ..., None, P61)`
    /// under the rotating dealer.
    /// - Under the old raw handover (`raw_handover = true`), evaluator `a` recovers BOTH plaintext `prod` AND
    ///   `Delta * prod` (leaking both the secret activation and the global MAC key `Delta`).
    /// - Under the fixed padded handover (`raw_handover = false`), evaluator `a` sees uniformly masked value and
    ///   MAC shares revealing zero information about `prod` or `Delta`, while the truncated output is exact.
    #[test]
    fn falsifier_unwrap_core_mac_handover_privacy() {
        const XS: [i64; 4] = [13_579, -24_680, 99_991, 4_096];
        const YS: [i64; 4] = [8_192, 16_384, -7_777, 12_345];
        const SHIFT: u32 = 8;
        const VB: u32 = 36;
        const OFFSET: u64 = 1u64 << VB;
        const SUB_AFTER: u64 = OFFSET >> SHIFT;

        let expected_prod: Vec<u64> = XS.iter().zip(YS.iter()).map(|(&x, &y)| fp_from_i128(x as i128 * y as i128)).collect();
        let expected_trunc: Vec<i128> = XS.iter().zip(YS.iter()).map(|(&x, &y)| (x as i128 * y as i128 + (1 << (SHIFT - 1))) >> SHIFT).collect();

        for raw in [true, false] {
            let (meshes, _clients) = Mesh::local_three().expect("local_three");
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 5 + id.max(j)) as u8 + 19; 32] });
                        let own = [id as u8 + 73; 32];
                        let mut p = Party::new(mesh, pair, own);
                        p.raw_handover = raw;
                        let xv: Vec<u64> = XS.iter().map(|&v| if id == 0 { fp_from_i128(v as i128) } else { 0 }).collect();
                        let yv: Vec<u64> = YS.iter().map(|&v| if id == 1 { fp_from_i128(v as i128) } else { 0 }).collect();
                        let xa = p.auth3(&xv);
                        let xb = p.auth3(&yv);
                        // Rotating dealer: `mul` output is pair-held by `(d_trunc, a_trunc)` so `b_trunc` holds 0!
                        let prod = p.mul(&xa, &xb);
                        let prod_zero = prod.is_zero();
                        let (out, d_trunc) = p.trunc_mod_core(&prod.v, Some(&prod.m), P61, OFFSET, SHIFT, true, VB - SHIFT + 1, SUB_AFTER, None, P61);
                        p.flush();
                        (id, d_trunc, prod_zero, out, p.dk, std::mem::take(&mut p.unwrap_views))
                    })
                })
                .collect();

            let res: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            let d_trunc = res[0].1;
            let a_trunc = (d_trunc + 1) % 3;
            let b_trunc = (d_trunc + 2) % 3;
            assert!(res[b_trunc].2, "precondition: fresh mul output must be zero at b_trunc={b_trunc} (2-of-2 held by d={d_trunc}, a={a_trunc})");

            // Reconstruct global MAC key Delta = Delta_0 + Delta_1 + Delta_2 (only in test oracle).
            let delta_part = |i: usize| res[(i + 1) % 3].4[i];
            let delta = fp61_add(fp61_add(delta_part(0), delta_part(1)), delta_part(2));
            let expected_mac: Vec<u64> = expected_prod.iter().map(|&v| fp61_mul(delta, v)).collect();

            // Check evaluator `a`'s view of `d`'s handover.
            assert_eq!(res[a_trunc].5.len(), 1, "evaluator a={a_trunc} must record exactly one unwrap view");
            let (seen_v, seen_m) = &res[a_trunc].5[0];
            let leaks_x = seen_v == &expected_prod;
            let leaks_mac = seen_m == &expected_mac;
            assert_eq!(leaks_x, raw, "raw={raw}: evaluator a leaks plaintext mul output x: {leaks_x}");
            assert_eq!(leaks_mac, raw, "raw={raw}: evaluator a leaks Delta * x: {leaks_mac}");
            if !raw {
                // Verify zero elements accidentally match plaintext or MAC.
                for i in 0..XS.len() {
                    assert_ne!(seen_v[i], expected_prod[i], "padded view element {i} leaked plaintext");
                    assert_ne!(seen_m[i], expected_mac[i], "padded view element {i} leaked MAC");
                }
            }

            // Reconstruct truncated output shares and verify exactness (within 1 ULP probabilistic truncation).
            for i in 0..XS.len() {
                let sum = fp61_add(fp61_add(res[0].3[i], res[1].3[i]), res[2].3[i]);
                let got = fp_signed(sum);
                assert!((got - expected_trunc[i]).abs() <= 1, "raw={raw} elem {i}: got {got}, expected {}", expected_trunc[i]);
            }
        }
    }

    /// Tampering with the dealer's share in `unwrap_core` (`unwrap_open`) must be caught by the MAC check at `flush()`.
    #[test]
    fn unwrap_core_mac_rejects_tamper() {
        const SHIFT: u32 = 8;
        const VB: u32 = 30;
        const OFFSET: u64 = 1u64 << VB;
        const SUB_AFTER: u64 = OFFSET >> SHIFT;
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 7 + id.max(j)) as u8 + 31; 32] });
                    let own = [id as u8 + 91; 32];
                    let mut p = Party::new(mesh, pair, own);
                    if id == 0 {
                        p.tamper = Some("unwrap_open".into());
                    }
                    catch_unwind(AssertUnwindSafe(|| {
                        let xv = if id == 0 { vec![fp_from_i128(123_456)] } else { vec![0] };
                        let yv = if id == 1 { vec![fp_from_i128(65_432)] } else { vec![0] };
                        let xa = p.auth3(&xv);
                        let xb = p.auth3(&yv);
                        let prod = p.mul(&xa, &xb);
                        // call 3 -> dealer 0 fires `unwrap_open`
                        let _ = p.trunc_mod_core(&prod.v, Some(&prod.m), P61, OFFSET, SHIFT, true, VB - SHIFT + 1, SUB_AFTER, None, P61);
                        p.flush();
                    }))
                    .is_err()
                })
            })
            .collect();
        let aborted: Vec<bool> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        // Both honest evaluators (1 and 2) MUST abort!
        assert!(aborted[1] && aborted[2], "honest evaluators must abort on unwrap_open tamper: {aborted:?}");
    }
}
