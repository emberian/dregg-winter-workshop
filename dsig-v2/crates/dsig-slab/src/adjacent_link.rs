//! Adjacent link ([`AdjacentLinkCo`]): a port of a lane equals the record of the lane `shift` rows
//! later in the same segment (the *next* lane for `shift = 1`), with nothing committed beside the
//! table. A static link: the target row is a fixed function of the port's own row.
//!
//! A *host* ([`AdjacentHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words
//! (`(lane << stride_vars) | (word << 6) | b`), with a *record*: `C` word indices of a lane. A port
//! ([`LinkPort`] with no address) has an `en` word and `C` value words. It is enabled when bit 0 of
//! its `en` word is 1, and then claims that its values are the record of the next lane: for lane
//! `u`, the words `record_c` of lane `u + s` (`s = shift`; below, `s = 1` unless said). Past the
//! last lane there is no lane, so an enabled port there is false (its values would have to be the
//! empty record, the zero tuple, and the semantic zkVM's call record has `en = !0`). Where a port
//! is disabled the next lane is anything: it starts another chain, or it is padding. This is the
//! semantic zkVM's adjacent call: a self-call answered by the next row of the same region, one
//! chain of rows per loop.
//!
//! **Ports as rows.** A host of `P` ports (`pv = ceil(log2 P)` port variables) and `2^m` lanes is
//! treated as a virtual table of `2^(pv + m)` *rows*, row `x = p | (u << pv)` holding port `p` of
//! lane `u` (`en = 0, P = 0` on padding rows `p >= P`). The shift check runs over `(port, lane)` so
//! it ends at `(pi, rho)` with constant-size finals (`3` values, or `4` with `chain`), regardless of
//! `P` and `C`, and the word batch reduces the host's port columns through factored gathers
//! ([`BilinearGather`], implementing [`crate::pointer_link::Weight`]) instead of `P (1 + C)`
//! separate point claims.
//!
//! Protocol, after the commitment. Challenges `tau_b` (6 bit variables) and `gamma_c` compress a
//! tuple of words to `V = sum_c gamma_c x_c,tau` with `x_tau = sum_b eq(tau_b, b) x_b`; per host
//! a row point `tau = (tau_pi, tau_u)` of `pv + m` coordinates, and when `chain` is set a single
//! scalar `mu_c`. Write `en(p, u)` for bit 0 of port `p`'s `en` word (`0` for `p >= P`),
//! `P(p, u)` for port `p`'s compressed value words (`0` for `p >= P`), `A(u)` for lane `u`'s
//! compressed record, and `N(p, u) = N_lane(u) = A(u + s)` (`0` past the last lane, broadcast
//! across `p` so `N~(pi, rho) = N_lane~(rho)`).
//!
//! 1. *Shift check*, degree 3 over the `pv + m` row variables `(p, u)`:
//!    `sum_{p, u} eq(tau_pi, p) eq(tau_u, u) en(p, u) (P(p, u) + N(p, u)) = 0`.
//!    It ends at `(pi, rho)`; the prover sends `[en~(pi, rho), P~(pi, rho), N~(rho)]` (and `E~(rho)`
//!    for a chain host): `3 + chain` field elements total, independent of `P` and `C`.
//! 2. *Lane batch* (local shift hosts), degree 2 over the `m` lane variables: with `beta` and
//!    `g_i = beta^i`, `en~(pi, rho) = sum_u eq(rho, u) (sum_{p < P} eq(pi, p) en_p(u))`,
//!    `P~(pi, rho) = sum_u eq(rho, u) (sum_{p < P} eq(pi, p) P_p(u))`, and
//!    `N~(rho) = sum_v S_s(rho, v) A(v)` with `S_s(rho, v) = eq(rho, v - s)`, so
//!    `sum_u [eq(rho, u) X(u) + S_s(rho, u) Y(u)] = sum_i g_i v_i`.
//!    It ends at `rho2`; the prover sends `[en~(pi, rho2), P~(pi, rho2), A~(rho2)]` (plus `a~(rho2)`
//!    for a chain host), and the verifier checks the last round against
//!    `eq(rho, rho2) X + S_s~(rho, rho2) Y` ([`shift_eval`], a carry automaton, `O(lane_vars)`).
//! 3. *Word batch*: the gathered claims at `rho2` share the lane point, so one degree-2 sum-check
//!    over the lane's bit and word variables reduces them to one claim on the host
//!    ([`PointerLinkCo::prove_batch_in`]).
//!
//! *One chain* ([`AdjacentHost::chain`], the local successor link only): the host's active lanes
//! are one chain from lane `0`. With `a(v)` bit 0 of the record's first word in lane `v` (its
//! `en`), `E(u) = a(u + 1)` (`0` at the last lane), `delta_0(p) = [p = 0]` and
//! `e(u) = sum_{p < P} en_p(u) = sum_{p < 2^pv} en(p, u)`, the shift check's summand gains
//! `mu_c eq(tau_u, u) E(u) (delta_0(p) + en(p, u))`, whose sum over `(p, u)` is
//! `mu_c sum_u eq(tau_u, u) E(u) (1 + e(u))` in characteristic 2 (degree 1 in `p`, degree 3 in `u`).
//! At `(pi, rho)` the verifier evaluates `eq(tau_u, rho)` and `delta_0~(pi) = eq(pi, 0)` directly
//! and reuses the single sent `en~(pi, rho)` alongside `E~(rho)`. A table with zero or two ports
//! enabled in one lane before an active lane is refused. Lean
//! `PanZk.Zkvm.PortChecks.adjacent_ports_as_rows_rejects`.
//!
//! *Static links* in general ([`StaticTarget`], [`StaticSource`]): the record may be read in another
//! segment (another region, of `2^mB` lanes), and the target row may be lane `u + s` there or one
//! fixed row `r` for every lane (a broadcast). The shift check runs over `(p, u)` and ends at
//! `(pi, rho)` with `[en~(pi, rho), P~(pi, rho), N~(rho)]`; the host's two gathered claims share
//! `rho` and take one word batch with no lane batch. `N~(rho)` is reduced on the source: for
//! `Row(r)`, directly by one gathered word batch at the Boolean point `r`; for `Shift(s)`, one
//! degree-2 sum-check over the source's lanes `sum_v S_s(rho, v) A(v) = N~(rho)` (both points
//! padded with zeros to `max(m, mB)` bits), ending at `rho2` with one value `A~(rho2)` and one
//! gathered word batch on the source.
//!
//! *Public tables* ([`RecordSource::Public`]): the records are the rows of a constant of the
//! program, which nothing commits and the verifier knows. The shift check is the same; the target
//! may also be lane `u` itself (`Shift(0)`). `N~(rho)` is checked directly against
//! `sum_v S_s(rho, v) Y(v)` (or `Y(r)`).
//!
//! If the claim is true, every enabled port holds the target lane's record, up to the
//! Schwartz-Zippel errors: of the compression (`6 + C` over `tau_b, gamma`), of the row point and
//! optional chain weight (`pv + m + chain`), and of the sum-checks (`3 (pv + m)`, `2 m`,
//! `2 stride_vars` over `|BinExt| = 2^320`). Lean `PanZk.Zkvm.PortChecks`.

use std::collections::HashMap;

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::poly::{eq_at_index, eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::prove_multivariate_with;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, LinkPort, PointerLinkCo, SegClaims, Weight, bits_point, fold_shared, scaled_lut};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/adjacent-link/v2";
const LABEL_SHIFT: &[u8] = b"dsig-spine/adjacent-link/shift";
const LABEL_SHIFT_FINALS: &[u8] = b"dsig-spine/adjacent-link/shift-finals";
const LABEL_LANE: &[u8] = b"dsig-spine/adjacent-link/lane";
const LABEL_LANE_FINALS: &[u8] = b"dsig-spine/adjacent-link/lane-finals";
/// Lanes a worker takes at a time when the prover fills its per-lane tables.
const LANE_RUN: usize = 1 << 10;

/// Factored bilinear gather weight over the `(bit, word)` free variables of a host lane:
/// `L(b, w) = eq(low, b) * sum_{p < P} row_w[p] * sum_{c < C} col_w[c] * [w = words[p * C + c]]`.
///
/// Factoring the double sum cuts verifier evaluation from `2 * P * C` multiplications to
/// `P * C + min(P, C)` (and `C` when `P = 1, row_w = [1]`), while merging duplicate word indices
/// in `add_to` avoids repeated 64-entry `eq(low, .)` passes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BilinearGather {
    pub(crate) low: Vec<BinExt>,
    pub(crate) row_w: Vec<BinExt>,
    pub(crate) col_w: Vec<BinExt>,
    pub(crate) words: Vec<usize>,
}

impl BilinearGather {
    /// Single-column gather (`C = 1`, `col_w = [1]`): `eq(low, b) * sum_{p < P} row_w[p] * [w = words[p]]`.
    pub(crate) fn single_col(low: Vec<BinExt>, row_w: Vec<BinExt>, words: Vec<usize>) -> Self {
        Self { low, row_w, col_w: vec![BinExt::ONE], words }
    }

    /// Single-row gather (`P = 1`, `row_w = [1]`): `eq(low, b) * sum_{c < C} col_w[c] * [w = words[c]]`.
    pub(crate) fn single_row(low: Vec<BinExt>, col_w: Vec<BinExt>, words: Vec<usize>) -> Self {
        Self { low, row_w: vec![BinExt::ONE], col_w, words }
    }
}

impl Weight for BilinearGather {
    fn add_to(&self, scale: BinExt, w: &mut [BinExt]) {
        let k = self.low.len();
        let (np, nc) = (self.row_w.len(), self.col_w.len());
        debug_assert_eq!(self.words.len(), np * nc);
        let mut by_word: Vec<(usize, BinExt)> = Vec::with_capacity(self.words.len());
        for p in 0..np {
            let sr = scale * self.row_w[p];
            if sr == BinExt::ZERO {
                continue;
            }
            for c in 0..nc {
                let cw = self.col_w[c];
                let coef = if cw == BinExt::ONE {
                    sr
                } else if cw == BinExt::ZERO {
                    continue;
                } else {
                    sr * cw
                };
                by_word.push((self.words[p * nc + c], coef));
            }
        }
        if by_word.is_empty() {
            return;
        }
        by_word.sort_unstable_by_key(|&(wd, _)| wd);
        let mut merged: Vec<(usize, BinExt)> = Vec::with_capacity(by_word.len());
        for (wd, coef) in by_word {
            if let Some(last) = merged.last_mut()
                && last.0 == wd
            {
                last.1 ^= coef;
            } else {
                merged.push((wd, coef));
            }
        }
        let eq_low: Vec<(usize, BinExt)> =
            eq_table(&self.low).into_iter().enumerate().filter(|&(_, e)| e != BinExt::ZERO).collect();
        for (wd, coef) in merged {
            if coef == BinExt::ZERO {
                continue;
            }
            for &(x, e) in &eq_low {
                w[(wd << k) | x] ^= coef * e;
            }
        }
    }

    fn eval(&self, x: &[BinExt], high: &mut HashMap<usize, Vec<BinExt>>) -> BinExt {
        let k = self.low.len();
        let hv = x.len() - k;
        let (np, nc) = (self.row_w.len(), self.col_w.len());
        debug_assert_eq!(self.words.len(), np * nc);
        let hi = &x[k..];
        let use_table = high.contains_key(&k) || (np * nc * hv > (1usize << hv));
        let tab: Option<&[BinExt]> = if use_table {
            Some(high.entry(k).or_insert_with(|| eq_table(hi)).as_slice())
        } else {
            None
        };
        let eq_word = |wd: usize| -> BinExt {
            match tab {
                Some(t) => t[wd],
                None => eq_at_index(hi, wd),
            }
        };
        let mul_opt = |coef: BinExt, v: BinExt| -> BinExt {
            if coef == BinExt::ONE {
                v
            } else if coef == BinExt::ZERO {
                BinExt::ZERO
            } else {
                coef * v
            }
        };
        let sum = if np <= nc {
            let mut outer = BinExt::ZERO;
            for p in 0..np {
                let rw = self.row_w[p];
                if rw == BinExt::ZERO {
                    continue;
                }
                let mut inner = BinExt::ZERO;
                for c in 0..nc {
                    inner ^= mul_opt(self.col_w[c], eq_word(self.words[p * nc + c]));
                }
                outer ^= mul_opt(rw, inner);
            }
            outer
        } else {
            let mut outer = BinExt::ZERO;
            for c in 0..nc {
                let cw = self.col_w[c];
                if cw == BinExt::ZERO {
                    continue;
                }
                let mut inner = BinExt::ZERO;
                for p in 0..np {
                    inner ^= mul_opt(self.row_w[p], eq_word(self.words[p * nc + c]));
                }
                outer ^= mul_opt(cw, inner);
            }
            outer
        };
        eq_eval(&self.low, &x[..k]) * sum
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdjacentLinkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    /// Invalid port configuration (for example, `chain: true` with `ports.len() > 2`, where
    /// characteristic-2 `1 + sum_p en_p` collapses for odd counts `>= 3`).
    Port,
    ProofShape,
    /// The shift check does not end at its summand of the sent values.
    ShiftFinal,
    /// The lane batch does not end at `eq(rho, rho2) X + S~(rho, rho2) Y`.
    LaneFinal,
    /// The word batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// Where a port's record is read, as a function of the port's own lane `u`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StaticTarget {
    /// Lane `u + s` (`s >= 1`) of the source; past its last lane the zero tuple.
    Shift(usize),
    /// Row `r` of the source, for every lane `u`: a broadcast.
    Row(usize),
}

/// The segment a link's records are read in, when it is not the host's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticSource {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one of its lanes.
    pub stride_vars: usize,
}

/// A constant table of the program: rows of `cols` words (the record's columns, in order), the
/// zero tuple past the last row up to `2^lane_vars`. Nothing commits it; the verifier knows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicTable {
    pub lane_vars: usize,
    pub rows: Vec<Vec<u64>>,
}

/// Where a host's records are read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordSource {
    /// The host's own segment.
    Host,
    /// Another segment.
    Segment(StaticSource),
    /// A public table; the record's words are its columns `0..cols`.
    Public(std::sync::Arc<PublicTable>),
}

/// A host segment, the record its next lane is read at, and its ports. A port's first value word
/// is its own `en` word, so an enabled port's tuple is never the zero tuple: that is what refuses an
/// enabled port at the last lane, whose next record is the zero tuple (Lean
/// `PanZk.Zkvm.PortChecks.tooth_last_zero_tuple` is the call this rules out).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentHost {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    /// Lane `u`'s ports are checked against the record of the target row.
    pub target: StaticTarget,
    /// Where the records are read.
    pub source: RecordSource,
    /// The record's words (one per column), in a lane of the source (a public table's columns).
    pub record: Vec<usize>,
    /// Ports: an `en` word and one value word per record column, no address.
    pub ports: Vec<LinkPort>,
    /// The active lanes (bit 0 of the record's first word) are one chain from lane `0`: an active
    /// lane past the first follows a lane with an enabled port. The local successor link only.
    pub chain: bool,
}

impl AdjacentHost {
    fn cols(&self) -> usize {
        self.record.len()
    }

    /// Port variables `ceil(log2 P)` of the virtual `(port, lane)` row table (`0` when `P = 1`).
    pub fn port_vars(&self) -> usize {
        self.ports.len().max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// Row variables `port_vars + lane_vars`: port index low, lane index high.
    pub fn row_vars(&self) -> usize {
        self.port_vars() + self.lane_vars
    }

    /// The stride of the local shift link (`source = Host`, `Shift(s)`), which keeps one lane batch
    /// for the host and its record.
    fn local_shift(&self) -> Option<usize> {
        match (&self.source, self.target) {
            (RecordSource::Host, StaticTarget::Shift(s)) => Some(s),
            _ => None,
        }
    }

    /// The source's segment, lane variables and stride (a public table has none).
    fn src(&self) -> Option<StaticSource> {
        match &self.source {
            RecordSource::Host => Some(StaticSource { seg: self.seg, lane_vars: self.lane_vars, stride_vars: self.stride_vars }),
            RecordSource::Segment(s) => Some(*s),
            RecordSource::Public(_) => None,
        }
    }

    /// The source's lane variables.
    fn src_lane_vars(&self) -> usize {
        match &self.source {
            RecordSource::Public(t) => t.lane_vars,
            _ => self.src().map_or(0, |s| s.lane_vars),
        }
    }

    /// Values a static (non-local) host's shift check ends with: `[en~(pi, rho), P~(pi, rho), N~(rho)]`.
    fn static_values(&self) -> usize {
        3
    }

    /// Values a local shift host's shift check ends with (and the lane batch weighs):
    /// `[en~(pi, rho), P~(pi, rho), N~(rho)]`, plus `E~(rho)` for a chain host.
    fn values(&self) -> usize {
        3 + usize::from(self.chain)
    }

    /// Values a local shift host's lane batch ends with at `rho2`:
    /// `[en~(pi, rho2), P~(pi, rho2), A~(rho2)]`, plus `a~(rho2)` for a chain host.
    fn lane_values(&self) -> usize {
        3 + usize::from(self.chain)
    }
}

/// Adjacent links of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkCo {
    pub hosts: Vec<AdjacentHost>,
    /// Whether `bind` absorbs the description of the hosts and ports.
    described: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentHostProof {
    pub shift_rounds: Vec<Vec<BinExt>>,
    /// At `rho`: `en` per port, the compressed coordinates per port, the compressed next record.
    pub shift_vals: Vec<BinExt>,
    pub lane_rounds: Vec<Vec<BinExt>>,
    /// At `rho2`, per column: `en` per port, the coordinates per port, the record.
    pub lane_vals: Vec<BinExt>,
    pub batch: ClaimBatchProof,
    /// A static host's word batch on its source.
    pub src_batch: Option<ClaimBatchProof>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkProof {
    pub hosts: Vec<AdjacentHostProof>,
}

impl AdjacentLinkProof {
    /// Bytes of all field elements carried by this proof.
    pub fn byte_len(&self) -> usize {
        let batch = |b: &ClaimBatchProof| b.rounds.iter().map(Vec::len).sum::<usize>() + 1;
        let elems: usize = self
            .hosts
            .iter()
            .map(|h| {
                h.shift_rounds.iter().map(Vec::len).sum::<usize>()
                    + h.shift_vals.len()
                    + h.lane_rounds.iter().map(Vec::len).sum::<usize>()
                    + h.lane_vals.len()
                    + batch(&h.batch)
                    + h.src_batch.as_ref().map_or(0, batch)
            })
            .sum();
        dsig_binfield::BIN_EXT_BYTES * elems
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.hosts.len());
        for h in &self.hosts {
            w.rounds(&h.shift_rounds);
            w.count(h.shift_vals.len());
            w.exts(&h.shift_vals);
            w.rounds(&h.lane_rounds);
            w.count(h.lane_vals.len());
            w.exts(&h.lane_vals);
            w.rounds(&h.batch.rounds);
            w.ext(h.batch.value);
            match &h.src_batch {
                None => w.count(0),
                Some(b) => {
                    w.count(1);
                    w.rounds(&b.rounds);
                    w.ext(b.value);
                }
            }
        }
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let shift_rounds = r.rounds()?;
            let k = r.count()?;
            let shift_vals = r.exts(k)?;
            let lane_rounds = r.rounds()?;
            let k = r.count()?;
            let lane_vals = r.exts(k)?;
            let batch = ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? };
            let src_batch = match r.count()? {
                0 => None,
                1 => Some(ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? }),
                _ => return None,
            };
            hosts.push(AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch });
        }
        r.finish()?;
        Some(Self { hosts })
    }
}

/// `eq(a, b)` of one variable in characteristic 2: `(1 + a)(1 + b) + ab = 1 + a + b`.
#[inline]
fn eq1(a: BinExt, b: BinExt) -> BinExt {
    BinExt::ONE ^ a ^ b
}

/// `S_s~(x, y)`, the multilinear extension of the shift relation `[y = x + s]` on `n`-bit integers
/// (low bit first, no wrap at `2^n`): a two-state carry automaton over the bits, the transition at
/// bit `i` from carry `c` to `c'` weighing `[y_i = x_i + s_i + c mod 2, c' = carry]` extended
/// multilinearly in `(x_i, y_i)`; the value is the weight of the runs from carry `0` to carry `0`.
/// `s = 1` is the successor. `O(n)`.
pub fn shift_eval(x: &[BinExt], y: &[BinExt], s: usize) -> BinExt {
    assert_eq!(x.len(), y.len());
    let n = x.len();
    if n < usize::BITS as usize && s >> n != 0 {
        return BinExt::ZERO;
    }
    // Weights of carry 0 and carry 1 after the bits so far.
    let (mut c0, mut c1) = (BinExt::ONE, BinExt::ZERO);
    for i in 0..n {
        let (xi, yi) = (x[i], y[i]);
        let same = eq1(xi, yi);
        // `x + 1` at this bit: from `x = 0` to `y = 1` without carry, from `x = 1` to `y = 0` with.
        let up_stay = (BinExt::ONE ^ xi) * yi;
        let up_carry = xi * (BinExt::ONE ^ yi);
        (c0, c1) = if s >> i & 1 == 0 {
            (c0 * same ^ c1 * up_stay, c1 * up_carry)
        } else {
            (c0 * up_stay, c0 * up_carry ^ c1 * same)
        };
    }
    c0
}

/// `S_s(x, v) = eq(x, v - s)` over `v` (zero for `v < s`): the shift relation at a fixed `x`.
pub fn shift_table(x: &[BinExt], s: usize) -> Vec<BinExt> {
    let e = eq_table(x);
    let mut t = vec![BinExt::ZERO; e.len()];
    if s < e.len() {
        t[s..].copy_from_slice(&e[..e.len() - s]);
    }
    t
}

struct Coins {
    tau_b: Vec<BinExt>,
    gamma: Vec<BinExt>,
    /// Per host: row point `tau = (tau_pi, tau_u)` of length `port_vars + lane_vars`.
    tau: Vec<Vec<BinExt>>,
    /// Per host: optional chain-defect mixing coin `mu_c` (present iff `h.chain`).
    mu_chain: Vec<Option<BinExt>>,
}

impl AdjacentLinkCo {
    pub fn new(layout: &Layout, hosts: Vec<AdjacentHost>) -> Result<Self, AdjacentLinkError> {
        let co = Self { hosts, described: true };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), AdjacentLinkError> {
        if self.hosts.iter().any(|h| h.chain && h.ports.len() > 2) {
            return Err(AdjacentLinkError::Port);
        }
        let ok = !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << h.stride_vars.saturating_sub(BIT_VARS);
                let slv = h.src_lane_vars();
                let public = matches!(h.source, RecordSource::Public(_));
                let source_ok = match (&h.source, h.src()) {
                    (RecordSource::Public(t), _) => {
                        t.lane_vars < usize::BITS as usize
                            && t.rows.len() <= 1usize << t.lane_vars
                            && h.record.iter().copied().eq(0..h.record.len())
                            && t.rows.iter().all(|r| r.len() == h.record.len())
                    }
                    (_, Some(src)) => {
                        let src_words = 1usize << src.stride_vars.saturating_sub(BIT_VARS);
                        src.stride_vars >= BIT_VARS
                            && h.record.iter().all(|&w| w < src_words)
                            && layout.segments().get(src.seg.0).is_some_and(|s| s.vars == src.lane_vars + src.stride_vars)
                    }
                    _ => false,
                };
                h.stride_vars >= BIT_VARS
                    && source_ok
                    && match h.target {
                        StaticTarget::Shift(s) => s >= 1 || public,
                        StaticTarget::Row(r) => slv < usize::BITS as usize && r < 1usize << slv,
                    }
                    && !h.record.is_empty()
                    && !h.ports.is_empty()
                    && (!h.chain || h.local_shift() == Some(1))
                    && h.ports.iter().all(|p| {
                        p.addr_word.is_none()
                            && p.val_words.len() == h.record.len()
                            && p.val_words.first() == Some(&p.en_word)
                            && p.en_word < words
                            && p.val_words.iter().all(|&x| x < words)
                    })
                    && layout.segments().get(h.seg.0).is_some_and(|s| s.vars == h.lane_vars + h.stride_vars)
            });
        if ok { Ok(()) } else { Err(AdjacentLinkError::Segment) }
    }

    /// For hosts and ports the caller's transcript has already bound (a statement that names the
    /// whole program by one digest and carries the trace's shape): `bind` absorbs its label and
    /// no description.
    pub fn bound(mut self) -> Self {
        self.described = false;
        self
    }

    /// The shape a transparent verifier of this link reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentFlow.parse` takes; `None` for a link whose `bind` absorbs its
    /// description (not [`Self::bound`]). A segment is `vars sel`, with `sel = offset >> vars`
    /// the bits [`Layout::lift`] appends:
    ///
    /// ```text
    /// bit_vars hosts
    ///   per host: seg lane_vars stride_vars target(0 shift, 1 row) offset chain
    ///             source(0 host, 1 segment, 2 public) [segment: seg lane_vars stride_vars]
    ///             [public: lane_vars rows] cols record_word.. ports (en_word val_word..)..
    ///             [public: the rows' words, row-major]
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.described {
            return None;
        }
        let seg = |id: SegId| {
            let s = &layout.segments()[id.0];
            [s.vars as u64, (s.offset >> s.vars) as u64]
        };
        let mut out = vec![layout.bit_vars() as u64, self.hosts.len() as u64];
        for h in &self.hosts {
            let (kind, at) = match h.target {
                StaticTarget::Shift(s) => (0u64, s as u64),
                StaticTarget::Row(r) => (1u64, r as u64),
            };
            out.extend(seg(h.seg));
            out.extend([h.lane_vars as u64, h.stride_vars as u64, kind, at, u64::from(h.chain)]);
            match &h.source {
                RecordSource::Host => out.push(0),
                RecordSource::Segment(s) => {
                    out.push(1);
                    out.extend(seg(s.seg));
                    out.extend([s.lane_vars as u64, s.stride_vars as u64]);
                }
                RecordSource::Public(t) => out.extend([2, t.lane_vars as u64, t.rows.len() as u64]),
            }
            out.push(h.record.len() as u64);
            out.extend(h.record.iter().map(|&w| w as u64));
            out.push(h.ports.len() as u64);
            for p in &h.ports {
                out.push(p.en_word as u64);
                out.extend(p.val_words.iter().map(|&w| w as u64));
            }
            if let RecordSource::Public(t) = &h.source {
                out.extend(t.rows.iter().flatten());
            }
        }
        Some(out)
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<Coins, AdjacentLinkError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = if self.described { vec![self.hosts.len() as u64] } else { Vec::new() };
        for h in self.hosts.iter().filter(|_| self.described) {
            let (kind, at) = match h.target {
                StaticTarget::Shift(s) => (if h.chain { 2u64 } else { 0u64 }, s as u64),
                StaticTarget::Row(r) => (1u64, r as u64),
            };
            let (src_kind, src_desc) = match (&h.source, h.src()) {
                (RecordSource::Public(t), _) => (2u64, [t.rows.len() as u64, t.lane_vars as u64, 0]),
                (RecordSource::Segment(_), Some(s)) => (1, [s.seg.0 as u64, s.lane_vars as u64, s.stride_vars as u64]),
                (_, s) => (0, s.map_or([0; 3], |s| [s.seg.0 as u64, s.lane_vars as u64, s.stride_vars as u64])),
            };
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, kind, at, src_kind]);
            desc.extend(src_desc);
            desc.extend([h.record.len() as u64, h.ports.len() as u64]);
            desc.extend(h.record.iter().map(|&w| w as u64));
            for p in &h.ports {
                desc.push(p.en_word as u64);
                desc.extend(p.val_words.iter().map(|&w| w as u64));
            }
        }
        t.absorb_words(LABEL, &desc);
        let tau_b = t.draw_challenges(BIT_VARS);
        let gamma = t.draw_challenges(self.hosts.iter().map(AdjacentHost::cols).max().unwrap_or(0));
        let mut coins = Coins { tau_b, gamma, tau: Vec::with_capacity(self.hosts.len()), mu_chain: Vec::with_capacity(self.hosts.len()) };
        for h in &self.hosts {
            coins.tau.push(t.draw_challenges(h.row_vars()));
            coins.mu_chain.push(if h.chain { Some(t.draw_challenge()) } else { None });
        }
        Ok(coins)
    }

    /// The shift check's final summand at `(pi, rho)` on the sent values
    /// `v = [en~(pi, rho), P~(pi, rho), N~(rho), (E~(rho) if chain)]`:
    /// `eq(tau, point) * en * (P + N) + mu_c * eq(tau_u, rho) * E * (delta_0(pi) + en)`.
    fn shift_final_eval<A: Algebra>(a: &mut A, h: &AdjacentHost, coins: &Coins, k: usize, point: &[BinExt], v: &[A::V]) -> A::V {
        let eq_tau = eq_eval(&coins.tau[k], point);
        let shift_term = a.mul(v[0].clone(), v[1].clone() + v[2].clone()) * eq_tau;
        let Some(mu_c) = coins.mu_chain[k] else {
            return shift_term;
        };
        let pv = h.port_vars();
        let (pi, rho) = point.split_at(pv);
        let eq_tau_u = eq_eval(&coins.tau[k][pv..], rho);
        let delta0_pi = eq_at_index(pi, 0);
        let chain_term = a.mul(v[3].clone(), v[0].clone() + A::V::from(delta0_pi)) * (mu_c * eq_tau_u);
        shift_term + chain_term
    }

    /// `[g_0, g_1, ..]` with `g_i = beta^i`.
    fn powers(beta: BinExt, n: usize) -> Vec<BinExt> {
        let mut g = Vec::with_capacity(n);
        let mut x = BinExt::ONE;
        for _ in 0..n {
            g.push(x);
            x *= beta;
        }
        g
    }

    /// `(X, Y)` of the lane batch from the gathered values `v = [en~(pi, rho2), P~(pi, rho2), A~(rho2), (a~(rho2))]`.
    fn lane_xy<V: Val>(h: &AdjacentHost, g: &[BinExt], v: &[V]) -> (V, V) {
        let x = v[0].clone() * g[0] + v[1].clone() * g[1];
        let y = v[2].clone() * g[2];
        if !h.chain {
            return (x, y);
        }
        (x, y + v[3].clone() * g[3])
    }

    /// Gathered `en` weight over the host's ports at port point `pi`:
    /// `eq(0^6, b) * sum_{p < P} eq(pi, p) * [w = port_p.en_word]`.
    fn en_gather(h: &AdjacentHost, eq_pi: &[BinExt]) -> BilinearGather {
        BilinearGather::single_col(
            vec![BinExt::ZERO; BIT_VARS],
            eq_pi[..h.ports.len()].to_vec(),
            h.ports.iter().map(|p| p.en_word).collect(),
        )
    }

    /// Gathered compressed port-value weight over the host's ports and columns at `pi`:
    /// `eq(tau_b, b) * sum_{p < P} eq(pi, p) * sum_{c < C} gamma_c * [w = port_p.val_words[c]]`.
    fn port_gather(h: &AdjacentHost, coins: &Coins, eq_pi: &[BinExt]) -> BilinearGather {
        let nc = h.cols();
        let mut words = Vec::with_capacity(h.ports.len() * nc);
        for p in &h.ports {
            words.extend_from_slice(&p.val_words);
        }
        BilinearGather {
            low: coins.tau_b.clone(),
            row_w: eq_pi[..h.ports.len()].to_vec(),
            col_w: coins.gamma[..nc].to_vec(),
            words,
        }
    }

    /// Gathered compressed record weight on a segment:
    /// `eq(tau_b, b) * sum_{c < C} gamma_c * [w = record[c]]`.
    fn record_gather(h: &AdjacentHost, coins: &Coins) -> BilinearGather {
        BilinearGather::single_row(coins.tau_b.clone(), coins.gamma[..h.cols()].to_vec(), h.record.clone())
    }

    /// The local shift host's word-batch claims at `(pi, rho2)`: gathered `en`, gathered `P`,
    /// gathered `A`, and (for a chain host) bit 0 of `record[0]`.
    fn word_claims<V: Val>(h: &AdjacentHost, coins: &Coins, pi: &[BinExt], rho2: &[BinExt], vals: &[V]) -> SegClaims<V, BilinearGather> {
        let eq_pi = eq_table(pi);
        let mut claims = Vec::with_capacity(3 + usize::from(h.chain));
        claims.push((Self::en_gather(h, &eq_pi), vals[0].clone()));
        claims.push((Self::port_gather(h, coins, &eq_pi), vals[1].clone()));
        claims.push((Self::record_gather(h, coins), vals[2].clone()));
        if h.chain {
            claims.push((BilinearGather::single_col(vec![BinExt::ZERO; BIT_VARS], vec![BinExt::ONE], vec![h.record[0]]), vals[3].clone()));
        }
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho2.to_vec(), claims }
    }
}

/// `x` padded with zeros to `n` coordinates.
fn pad(x: &[BinExt], n: usize) -> Vec<BinExt> {
    x.iter().copied().chain(core::iter::repeat(BinExt::ZERO)).take(n).collect()
}

/// `sum_b eq(bits, b) m~(word, b)` of a lane's folded bits `m`.
fn word_val(m: &[BinExt], bits: &[BinExt], word: usize) -> BinExt {
    bits.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &e)| acc ^ (e * m[(word << BIT_VARS) | b]))
}

/// Merge `(word, coef)` pairs by XORing duplicate word indices and dropping zero entries.
fn merge_word_coefs(mut pairs: Vec<(usize, BinExt)>) -> Vec<(usize, BinExt)> {
    pairs.sort_unstable_by_key(|&(wd, _)| wd);
    let mut out: Vec<(usize, BinExt)> = Vec::with_capacity(pairs.len());
    for (wd, c) in pairs {
        if let Some(last) = out.last_mut()
            && last.0 == wd
        {
            last.1 ^= c;
        } else {
            out.push((wd, c));
        }
    }
    out.retain(|&(_, c)| c != BinExt::ZERO);
    out
}

impl AdjacentLinkCo {
    /// A static host's gathered claims on itself at `(pi, rho)`: gathered `en` and gathered `P`.
    fn host_claims<V: Val>(h: &AdjacentHost, coins: &Coins, pi: &[BinExt], rho: &[BinExt], vals: &[V]) -> SegClaims<V, BilinearGather> {
        let eq_pi = eq_table(pi);
        let claims = vec![
            (Self::en_gather(h, &eq_pi), vals[0].clone()),
            (Self::port_gather(h, coins, &eq_pi), vals[1].clone()),
        ];
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims }
    }

    /// A static host's single gathered claim on its source at lane point `point`: compressed `A`.
    fn record_claims<V: Val>(h: &AdjacentHost, coins: &Coins, point: &[BinExt], val: V) -> SegClaims<V, BilinearGather> {
        let src = h.src().expect("a segment source");
        SegClaims {
            seg: src.seg,
            vars: src.lane_vars + src.stride_vars,
            lo: src.stride_vars,
            shared: point.to_vec(),
            claims: vec![(Self::record_gather(h, coins), val)],
        }
    }

    /// `Y(v) = sum_c gamma_c T_c,tau(v)` of a public table over its `2^lane_vars` lanes.
    fn public_y(h: &AdjacentHost, tbl: &PublicTable, coins: &Coins, eq_b: &[BinExt]) -> Vec<BinExt> {
        let gamma_luts: Vec<_> = coins.gamma[..h.cols()].iter().map(|&g| scaled_lut(eq_b, g)).collect();
        let mut y = vec![BinExt::ZERO; 1usize << tbl.lane_vars];
        for (v, row) in tbl.rows.iter().enumerate() {
            y[v] = row.iter().zip(&gamma_luts).fold(BinExt::ZERO, |acc, (&x, l)| acc ^ l.eval(x));
        }
        y
    }

    /// `N(rho)` of a public table: `sum_v S_s(rho, v) Y(v)` (both points padded to
    /// `max(m, mB)` bits), or `Y(r)`.
    fn public_n(h: &AdjacentHost, tbl: &PublicTable, rho: &[BinExt], y: &[BinExt]) -> BinExt {
        match h.target {
            StaticTarget::Shift(s) => {
                let n = h.lane_vars.max(tbl.lane_vars);
                let st = shift_table(&pad(rho, n), s);
                y.iter().zip(&st).take(tbl.rows.len()).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b))
            }
            StaticTarget::Row(r) => y[r],
        }
    }

    fn prove_static(&self, table: &Bits<'_>, coins: &Coins, eq_b: &[BinExt], k: usize, tx: &mut Tx<'_>) -> (AdjacentHostProof, Vec<Claim>) {
        let h = &self.hosts[k];
        let seg = table.segment(h.seg);
        let (lanes, lw) = (1usize << h.lane_vars, 1usize << (h.stride_vars - BIT_VARS));
        let (pv, nc) = (h.port_vars(), h.cols());
        let rows = 1usize << h.row_vars();
        let port_stride = 1usize << pv;
        let mut phase = crate::slab::PhaseTimer::start();
        let gamma_luts: Vec<_> = coins.gamma[..nc].iter().map(|&g| scaled_lut(eq_b, g)).collect();
        let compressed = |w: &[u64], words: &[usize]| -> BinExt {
            words.iter().zip(&gamma_luts).fold(BinExt::ZERO, |acc, (&x, l)| acc ^ l.eval(w[x]))
        };
        let y: Vec<BinExt> = match (&h.source, h.src()) {
            (RecordSource::Public(tbl), _) => Self::public_y(h, tbl, coins, eq_b),
            (_, Some(src)) => {
                let (sseg, slw) = (table.segment(src.seg), 1usize << (src.stride_vars - BIT_VARS));
                par::map_range(1usize << src.lane_vars, LANE_RUN, |v| compressed(&sseg[v * slw..(v + 1) * slw], &h.record))
            }
            _ => unreachable!("a source"),
        };

        // 1. The shift check over `(port, lane)`, `N(p, u) = N_lane(u)` broadcast across `p`.
        let mut tabs: Vec<Vec<BinExt>> =
            (0..4).map(|i| if i == 0 { eq_table(&coins.tau[k]) } else { par::fill_vec(rows, BinExt::ZERO, 1 << 14, |_, _| {}) }).collect();
        let run = LANE_RUN.min(lanes);
        let mut jobs: Vec<(usize, Vec<&mut [BinExt]>)> = (0..lanes.div_ceil(run)).map(|j| (j * run, Vec::with_capacity(3))).collect();
        for t in &mut tabs[1..] {
            for (job, part) in jobs.iter_mut().zip(t.chunks_mut(run << pv)) {
                job.1.push(part);
            }
        }
        par::for_each_chunk_mut(&mut jobs, 1, |_, part| {
            for (u0, t) in part.iter_mut() {
                for u in *u0..(*u0 + run).min(lanes) {
                    let w = &seg[u * lw..(u + 1) * lw];
                    let base = (u - *u0) << pv;
                    for (p, port) in h.ports.iter().enumerate() {
                        t[0][base | p] = BinExt::from_bit(w[port.en_word] & 1 == 1);
                        t[1][base | p] = compressed(w, &port.val_words);
                    }
                    let n_u = match h.target {
                        StaticTarget::Shift(s) => y.get(u + s).copied().unwrap_or(BinExt::ZERO),
                        StaticTarget::Row(r) => y[r],
                    };
                    t[2][base..base + port_stride].fill(n_u);
                }
            }
        });
        drop(jobs);
        phase.lap("adjacent static: shift tables");
        let mut shift_rounds = Vec::with_capacity(h.row_vars());
        let (point, fin) = prove_multivariate_with(
            tabs,
            3,
            |v: &[BinExt]| v[0] * v[1] * (v[2] ^ v[3]),
            tx.rounds(LABEL_SHIFT, &mut shift_rounds),
        );
        let (pi, rho) = point.split_at(pv);
        // `[en~(pi, rho), P~(pi, rho), N~(rho)]` — 3 values regardless of `P` and `C`.
        let shift_at = [fin[1], fin[2], fin[3]];
        let shift_vals = tx.send(LABEL_SHIFT_FINALS, &shift_at);
        phase.lap("adjacent static: shift sum-check");
        let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, rho);
        phase.lap("adjacent static: host folded at the lane point");
        let (batch, claim) = PointerLinkCo::prove_batch_in(table, &Self::host_claims(h, coins, pi, rho, &shift_at), Some(m), tx);
        phase.lap("adjacent static: host word batch");
        let Some(src) = h.src() else {
            // A public table: the verifier computes `N(rho)` itself.
            let hp = AdjacentHostProof { shift_rounds, shift_vals, lane_rounds: vec![], lane_vals: vec![], batch, src_batch: None };
            return (hp, vec![claim]);
        };
        let (sseg, slanes, slw) = (table.segment(src.seg), 1usize << src.lane_vars, 1usize << (src.stride_vars - BIT_VARS));

        // 2. `N(rho)` on the source.
        match h.target {
            StaticTarget::Shift(s) => {
                let n = h.lane_vars.max(src.lane_vars);
                let mut st = shift_table(&pad(rho, n), s);
                st.truncate(slanes);
                let mut lane_rounds = Vec::with_capacity(src.lane_vars);
                let (rho2, fin_lane) = prove_multivariate_with(vec![st, y], 2, |v: &[BinExt]| v[0] * v[1], tx.rounds(LABEL_LANE, &mut lane_rounds));
                let a_rho2 = fin_lane[1];
                let lane_vals = tx.send(LABEL_LANE_FINALS, &[a_rho2]);
                let ms = fold_shared(sseg, src.lane_vars + src.stride_vars, src.stride_vars, &rho2);
                let (src_batch, sclaim) = PointerLinkCo::prove_batch_in(table, &Self::record_claims(h, coins, &rho2, a_rho2), Some(ms), tx);
                phase.lap("adjacent static: source lane sum-check, fold and batch");
                (AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch: Some(src_batch) }, vec![claim, sclaim])
            }
            StaticTarget::Row(r) => {
                let w = &sseg[r * slw..(r + 1) * slw];
                let ms = (0..slw << BIT_VARS).map(|i| BinExt::from_bit(w[i >> BIT_VARS] >> (i & 63) & 1 == 1)).collect();
                let pt = bits_point(r, src.lane_vars);
                let (src_batch, sclaim) = PointerLinkCo::prove_batch_in(table, &Self::record_claims(h, coins, &pt, shift_at[2]), Some(ms), tx);
                (AdjacentHostProof { shift_rounds, shift_vals, lane_rounds: Vec::new(), lane_vals: Vec::new(), batch, src_batch: Some(src_batch) }, vec![claim, sclaim])
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn verify_static<A: Algebra>(
        &self,
        layout: &Layout,
        coins: &Coins,
        k: usize,
        hp: &AdjacentHostProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, AdjacentLinkError> {
        let h = &self.hosts[k];
        let row = matches!(h.target, StaticTarget::Row(_));
        let public = matches!(h.source, RecordSource::Public(_));
        let want_lane_vals = if public || row { 0 } else { 1 };
        if hp.shift_vals.len() != h.static_values()
            || hp.lane_vals.len() != want_lane_vals
            || ((row || public) && !hp.lane_rounds.is_empty())
            || hp.src_batch.is_some() == public
        {
            return Err(AdjacentLinkError::ProofShape);
        }
        let pv = h.port_vars();
        let (point, reduced) = hidden::verify_rounds(a, t, LABEL_SHIFT, A::V::from(BinExt::ZERO), &hp.shift_rounds, h.row_vars(), 3)
            .ok_or(AdjacentLinkError::ProofShape)?;
        let (pi, rho) = point.split_at(pv);
        let sv = a.recv(t, LABEL_SHIFT_FINALS, &hp.shift_vals);
        let summand = Self::shift_final_eval(a, h, coins, k, &point, &sv);
        if !a.zero(reduced + summand) {
            return Err(AdjacentLinkError::ShiftFinal);
        }
        let claim = PointerLinkCo::verify_batch_in(a, layout, &Self::host_claims(h, coins, pi, rho, &sv), &hp.batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        let n_rho = sv[2].clone();
        let (src, src_batch) = match (&h.source, h.src(), &hp.src_batch) {
            (RecordSource::Public(tbl), _, _) => {
                let y = Self::public_y(h, tbl, coins, &eq_table(&coins.tau_b));
                if !a.zero(n_rho + A::V::from(Self::public_n(h, tbl, rho, &y))) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                return Ok(vec![claim]);
            }
            (_, Some(src), Some(b)) => (src, b),
            _ => return Err(AdjacentLinkError::ProofShape),
        };
        let (src_pt, a_val) = match h.target {
            StaticTarget::Shift(s) => {
                let (rho2, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, n_rho, &hp.lane_rounds, src.lane_vars, 2)
                    .ok_or(AdjacentLinkError::ProofShape)?;
                let lv = a.recv(t, LABEL_LANE_FINALS, &hp.lane_vals);
                let n = h.lane_vars.max(src.lane_vars);
                if !a.zero(reduced + lv[0].clone() * shift_eval(&pad(rho, n), &pad(&rho2, n), s)) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                (rho2, lv[0].clone())
            }
            StaticTarget::Row(r) => (bits_point(r, src.lane_vars), n_rho),
        };
        let sclaim = PointerLinkCo::verify_batch_in(a, layout, &Self::record_claims(h, coins, &src_pt, a_val), src_batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        Ok(vec![claim, sclaim])
    }
}

impl CoProver for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(AdjacentLinkProof, Vec<Claim>), AdjacentLinkError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn verify(&self, layout: &Layout, proof: &AdjacentLinkProof, t: &mut BinTranscript) -> Result<Vec<Claim>, AdjacentLinkError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]): the prover
/// sends its rounds and values through the channel, and the verifier's checks are stated on the
/// mode's values. Because ports are rows, each host pays `1` hidden product for the shift check
/// (`en (P + N)`) plus `1` when `chain` is set (`E (delta_0 + en)`), independent of the number of
/// ports or record columns.
impl Coprocessor for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let mut shape = HiddenShape { sends: 0, products: 0 };
        for h in &self.hosts {
            // A word batch: two values a round over the lane's bit and word variables, and its value.
            let batch = |stride_vars: usize| 2 * stride_vars + 1;
            shape.products += 1 + usize::from(h.chain);
            shape.sends += 3 * h.row_vars() + batch(h.stride_vars);
            shape.sends += match (h.local_shift(), h.src()) {
                (Some(_), _) => h.values() + 2 * h.lane_vars + h.lane_values(),
                (None, None) => h.static_values(),
                (None, Some(src)) => {
                    let (lane, lvals) = if matches!(h.target, StaticTarget::Shift(_)) { (2 * src.lane_vars, 1) } else { (0, 0) };
                    h.static_values() + lane + lvals + batch(src.stride_vars)
                }
            };
        }
        shape
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(AdjacentLinkProof, Vec<Claim>), AdjacentLinkError> {
        let coins = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let eq_b = eq_table(&coins.tau_b);
        let mut hosts = Vec::with_capacity(self.hosts.len());
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, h) in self.hosts.iter().enumerate() {
            let Some(shift) = h.local_shift() else {
                let (hp, cs) = self.prove_static(table, &coins, &eq_b, k, tx);
                hosts.push(hp);
                claims.extend(cs);
                continue;
            };
            let mut phase = crate::slab::PhaseTimer::start();
            let seg = table.segment(h.seg);
            let (lanes, lw) = (1usize << h.lane_vars, 1usize << (h.stride_vars - BIT_VARS));
            let (pv, nc) = (h.port_vars(), h.cols());
            let rows = 1usize << h.row_vars();
            let port_stride = 1usize << pv;
            let lane = |u: usize| &seg[u * lw..(u + 1) * lw];

            // 1. The shift check over `(port, lane)`, on columns compressed with `gamma`.
            let gamma_luts: Vec<_> = coins.gamma[..nc].iter().map(|&g| scaled_lut(&eq_b, g)).collect();
            let compressed = |w: &[u64], words: &[usize]| -> BinExt {
                words.iter().zip(&gamma_luts).fold(BinExt::ZERO, |acc, (&x, l)| acc ^ l.eval(w[x]))
            };
            let n_tabs = if h.chain { 7 } else { 4 };
            let eq_tau_u = if h.chain { eq_table(&coins.tau[k][pv..]) } else { Vec::new() };
            // Tables 1.. are written lane by lane, each job a run of lanes of every table.
            let mut tabs: Vec<Vec<BinExt>> = (0..n_tabs)
                .map(|i| if i == 0 { eq_table(&coins.tau[k]) } else { par::fill_vec(rows, BinExt::ZERO, 1 << 14, |_, _| {}) })
                .collect();
            let run = LANE_RUN.min(lanes);
            let mut jobs: Vec<(usize, Vec<&mut [BinExt]>)> = (0..lanes.div_ceil(run)).map(|j| (j * run, Vec::with_capacity(n_tabs - 1))).collect();
            for t in &mut tabs[1..] {
                for (job, part) in jobs.iter_mut().zip(t.chunks_mut(run << pv)) {
                    job.1.push(part);
                }
            }
            par::for_each_chunk_mut(&mut jobs, 1, |_, part| {
                for (u0, t) in part.iter_mut() {
                    for u in *u0..(*u0 + run).min(lanes) {
                        let w = lane(u);
                        let base = (u - *u0) << pv;
                        for (p, port) in h.ports.iter().enumerate() {
                            t[0][base | p] = BinExt::from_bit(w[port.en_word] & 1 == 1);
                            t[1][base | p] = compressed(w, &port.val_words);
                        }
                        if u + shift < lanes {
                            let next_w = lane(u + shift);
                            let n_u = compressed(next_w, &h.record);
                            t[2][base..base + port_stride].fill(n_u);
                            if h.chain {
                                let e_u = BinExt::from_bit(next_w[h.record[0]] & 1 == 1);
                                t[3][base..base + port_stride].fill(e_u);
                            }
                        }
                        if h.chain {
                            t[4][base..base + port_stride].fill(eq_tau_u[u]);
                            t[5][base] = BinExt::ONE;
                        }
                    }
                }
            });
            drop(jobs);
            phase.lap("adjacent: shift tables");
            let mu_c = coins.mu_chain[k];
            let mut shift_rounds = Vec::with_capacity(h.row_vars());
            let (point, fin) = prove_multivariate_with(
                tabs,
                3,
                |v: &[BinExt]| {
                    let s = v[0] * v[1] * (v[2] ^ v[3]);
                    match mu_c {
                        None => s,
                        Some(mc) => s ^ (mc * v[5] * v[4] * (v[6] ^ v[1])),
                    }
                },
                tx.rounds(LABEL_SHIFT, &mut shift_rounds),
            );
            let (pi, rho) = point.split_at(pv);
            let shift_at = &fin[1..1 + h.values()];
            let shift_vals = tx.send(LABEL_SHIFT_FINALS, shift_at);
            phase.lap("adjacent: shift sum-check");

            // 2. The lane batch: `X(u)` combines gathered `en` and gathered `P` at `pi`; `Y(u)`
            // combines `A(u)` (and `a(u)` for a chain host).
            let g = Self::powers(tx.draw_challenge(), h.values());
            let eq_pi = eq_table(pi);
            let en_coefs = merge_word_coefs(
                h.ports.iter().enumerate().map(|(p, port)| (port.en_word, g[0] * eq_pi[p])).collect(),
            );
            let mut p_raw = Vec::with_capacity(h.ports.len() * nc);
            for (p, port) in h.ports.iter().enumerate() {
                let s = g[1] * eq_pi[p];
                for (c, &wd) in port.val_words.iter().enumerate() {
                    p_raw.push((wd, s * coins.gamma[c]));
                }
            }
            let p_luts: Vec<(usize, _)> = merge_word_coefs(p_raw).into_iter().map(|(wd, coef)| (wd, scaled_lut(&eq_b, coef))).collect();
            let rec_luts: Vec<(usize, _)> = merge_word_coefs(
                h.record.iter().enumerate().map(|(c, &wd)| (wd, g[2] * coins.gamma[c])).collect(),
            )
            .into_iter()
            .map(|(wd, coef)| (wd, scaled_lut(&eq_b, coef)))
            .collect();
            let x_tab = par::map_range(lanes, LANE_RUN, |u| {
                let w = lane(u);
                let mut x = BinExt::ZERO;
                for &(wd, coef) in &en_coefs {
                    if w[wd] & 1 == 1 {
                        x ^= coef;
                    }
                }
                for (wd, lut) in &p_luts {
                    x ^= lut.eval(w[*wd]);
                }
                x
            });
            let y_tab = par::map_range(lanes, LANE_RUN, |u| {
                let w = lane(u);
                let mut y = rec_luts.iter().fold(BinExt::ZERO, |acc, (wd, lut)| acc ^ lut.eval(w[*wd]));
                if h.chain && w[h.record[0]] & 1 == 1 {
                    y ^= g[3];
                }
                y
            });
            phase.lap("adjacent: lane tables");
            let mut lane_rounds = Vec::with_capacity(h.lane_vars);
            let (rho2, _) = prove_multivariate_with(
                vec![eq_table(rho), x_tab, shift_table(rho, shift), y_tab],
                2,
                |v: &[BinExt]| (v[0] * v[1]) ^ (v[2] * v[3]),
                tx.rounds(LABEL_LANE, &mut lane_rounds),
            );
            phase.lap("adjacent: lane sum-check");
            // Gathered values at `(pi, rho2)`, from the segment folded at `rho2`.
            let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho2);
            phase.lap("adjacent: host folded at the lane point");
            let en_val = h.ports.iter().enumerate().fold(BinExt::ZERO, |acc, (p, port)| acc ^ (eq_pi[p] * m[port.en_word << BIT_VARS]));
            let p_val = h.ports.iter().enumerate().fold(BinExt::ZERO, |acc, (p, port)| {
                let pv_p = port.val_words.iter().zip(&coins.gamma[..nc]).fold(BinExt::ZERO, |s, (&wd, &gc)| {
                    s ^ (gc * word_val(&m, &eq_b, wd))
                });
                acc ^ (eq_pi[p] * pv_p)
            });
            let a_val = h.record.iter().zip(&coins.gamma[..nc]).fold(BinExt::ZERO, |acc, (&wd, &gc)| acc ^ (gc * word_val(&m, &eq_b, wd)));
            let mut lane_at = vec![en_val, p_val, a_val];
            if h.chain {
                lane_at.push(m[h.record[0] << BIT_VARS]);
            }
            let lane_vals = tx.send(LABEL_LANE_FINALS, &lane_at);

            // 3. The word batch over gathered claims.
            let g_claims = Self::word_claims(h, &coins, pi, &rho2, &lane_at);
            let (batch, claim) = PointerLinkCo::prove_batch_in(table, &g_claims, Some(m), tx);
            phase.lap("adjacent: word batch");
            claims.push(claim);
            hosts.push(AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch: None });
        }
        Ok((AdjacentLinkProof { hosts }, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &AdjacentLinkProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, AdjacentLinkError> {
        let coins = self.bind(layout, &mut PublicHeader::new(t))?;
        if proof.hosts.len() != self.hosts.len() {
            return Err(AdjacentLinkError::ProofShape);
        }
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, (h, hp)) in self.hosts.iter().zip(&proof.hosts).enumerate() {
            let Some(shift) = h.local_shift() else {
                claims.extend(self.verify_static(layout, &coins, k, hp, a, t)?);
                continue;
            };
            if hp.shift_vals.len() != h.values() || hp.lane_vals.len() != h.lane_values() || hp.src_batch.is_some() {
                return Err(AdjacentLinkError::ProofShape);
            }
            let pv = h.port_vars();
            let (point, reduced) = hidden::verify_rounds(a, t, LABEL_SHIFT, A::V::from(BinExt::ZERO), &hp.shift_rounds, h.row_vars(), 3)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let (pi, rho) = point.split_at(pv);
            let sv = a.recv(t, LABEL_SHIFT_FINALS, &hp.shift_vals);
            let summand = Self::shift_final_eval(a, h, &coins, k, &point, &sv);
            if !a.zero(reduced + summand) {
                return Err(AdjacentLinkError::ShiftFinal);
            }
            let g = Self::powers(t.challenge_ext(), h.values());
            let claimed = g.iter().zip(&sv).fold(A::V::from(BinExt::ZERO), |acc, (&gi, v)| acc + v.clone() * gi);
            let (rho2, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, claimed, &hp.lane_rounds, h.lane_vars, 2)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let lv = a.recv(t, LABEL_LANE_FINALS, &hp.lane_vals);
            let (x, y) = Self::lane_xy(h, &g, &lv);
            if !a.zero(reduced + x * eq_eval(rho, &rho2) + y * shift_eval(rho, &rho2, shift)) {
                return Err(AdjacentLinkError::LaneFinal);
            }
            let g_claims = Self::word_claims(h, &coins, pi, &rho2, &lv);
            let claim = PointerLinkCo::verify_batch_in(a, layout, &g_claims, &hp.batch, t).map_err(|_| AdjacentLinkError::BatchFinal)?;
            claims.push(claim);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use crate::slab::{SlabProver, SlabVerifier};

    #[test]
    fn shift_eval_is_the_extension_of_the_shift() {
        let n = 4;
        let pt = |v: usize| -> Vec<BinExt> { bits_point(v, n) };
        let mut rng = XofRng::from_seed([3; 32]);
        let mut t = BinTranscript::new(b"shift");
        t.absorb_word(b"seed", rng.next_u64());
        for s in [1usize, 2, 3, 5, 7, 11, 15, 16, 40] {
            for x in 0..1usize << n {
                for y in 0..1usize << n {
                    let want = BinExt::from_bit(y == x + s);
                    assert_eq!(shift_eval(&pt(x), &pt(y), s), want, "{x} + {s} -> {y}");
                }
            }
            // At a random point it is the table's extension in the second argument.
            let (x, y) = (t.challenge_exts(n), t.challenge_exts(n));
            let tab = shift_table(&x, s);
            let ey = eq_table(&y);
            let direct = tab.iter().zip(&ey).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
            assert_eq!(shift_eval(&x, &y, s), direct, "shift {s}");
        }
    }

    /// A host of `2^lv` lanes of 8 words: record `(en, a, b)` at words `0, 1, 2`; port `(en 3, 4,
    /// 5, 6)`. Chains of the given lengths; the rest padding (zero lanes).
    fn chains(lv: usize, lens: &[usize]) -> Vec<u64> {
        let mut words = vec![0u64; 8 << lv];
        let mut u = 0;
        for (ci, &len) in lens.iter().enumerate() {
            for i in 0..len {
                let w = &mut words[8 * u..8 * u + 8];
                w[0] = u64::MAX;
                w[1] = 100 * ci as u64 + i as u64;
                w[2] = 7 * i as u64 + 1;
                if i + 1 < len {
                    // The next lane's record.
                    w[3] = u64::MAX;
                    w[4] = u64::MAX;
                    w[5] = 100 * ci as u64 + i as u64 + 1;
                    w[6] = 7 * (i as u64 + 1) + 1;
                }
                u += 1;
            }
        }
        words
    }

    fn run(lv: usize, words: Vec<u64>, check: bool) -> Result<(), String> {
        run_shift(lv, 1, words, check)
    }

    fn run_shift(lv: usize, shift: usize, words: Vec<u64>, check: bool) -> Result<(), String> {
        run_host(lv, shift, false, words, check)
    }

    fn run_host(lv: usize, shift: usize, chain: bool, words: Vec<u64>, check: bool) -> Result<(), String> {
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&words);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target: StaticTarget::Shift(shift), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port], chain }]).unwrap();
        // One true claim of the table's first bit, so the opening has a claim with the link off.
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"adj");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        // `check = false` is the mutation: the adjacent link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"adj");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor], &mut t).unwrap();
        if let Some(proof) = &proof {
            sv.run(&co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn adjacent_link_accepts_chains_and_refuses_lies() {
        // Several chains, the last ending at the last live lane, then padding.
        run(4, chains(4, &[3, 5, 1, 4]), true).unwrap();
        // A full table whose last chain ends at the last lane.
        run(3, chains(3, &[3, 5]), true).unwrap();

        // A chain whose second row disagrees with the first row's port.
        let mut lie = chains(4, &[3, 5]);
        lie[8 + 2] ^= 1 << 9;
        let err = run(4, lie.clone(), true).unwrap_err();
        assert!(err.contains("ShiftFinal") || err.contains("LaneFinal") || err.contains("BatchFinal") || err.contains("Pcs"), "{err}");
        // Mutation check: without the adjacent check the forged table opens.
        run(4, lie, false).unwrap();

        // An enabled port at the last lane (its next row does not exist).
        let mut last = chains(3, &[3, 5]);
        let u = 7;
        last[8 * u + 3] = u64::MAX;
        last[8 * u + 4] = u64::MAX;
        assert!(run(3, last.clone(), true).is_err());
        run(3, last, false).unwrap();

        // A port pointing at a padding row: the record there is the zero tuple.
        let mut pad = chains(4, &[3]);
        pad[8 * 2 + 3] = u64::MAX;
        pad[8 * 2 + 4] = u64::MAX;
        assert!(run(4, pad, true).is_err());
    }

    /// A chain host: its active lanes are one chain from lane `0`. One chain is accepted, to the
    /// last lane too, and so is an empty table. A second chain after the first, a chain that
    /// starts past lane `0` and an active lane that nothing calls are refused by the shift check;
    /// each is a table the link without `chain` accepts (the mutation), since every enabled port
    /// holds its next record.
    #[test]
    fn a_chain_host_refuses_a_second_chain() {
        run_host(4, 1, true, chains(4, &[9]), true).unwrap();
        run_host(3, 1, true, chains(3, &[8]), true).unwrap();
        run_host(3, 1, true, chains(3, &[1]), true).unwrap();
        run_host(3, 1, true, chains(3, &[]), true).unwrap();

        let second = chains(4, &[3, 5]);
        let mut late = vec![0u64; 8 << 3];
        late[8..].copy_from_slice(&chains(3, &[4])[..8 * 7]);
        // Lane 3 is active and lane 2, the chain's last, has its port off.
        let mut lone = chains(4, &[3]);
        lone[8 * 3] = u64::MAX;
        for (what, lv, words) in [("a second chain", 4, second), ("a chain from lane 1", 3, late), ("an active lane nothing calls", 4, lone)] {
            let err = run_host(lv, 1, true, words.clone(), true).expect_err(what);
            assert!(err.contains("ShiftFinal"), "{what}: {err}");
            run_host(lv, 1, false, words, true).unwrap_or_else(|e| panic!("{what}: the link without the chain term accepts it: {e}"));
        }
        // The chain term is the successor link's alone.
        let layout = Layout::new(&[("host", 4 + 9)]).unwrap();
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let stride2 = AdjacentHost { seg: SegId(0), lane_vars: 4, stride_vars: 9, target: StaticTarget::Shift(2), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port.clone()], chain: true };
        assert_eq!(AdjacentLinkCo::new(&layout, vec![stride2]).unwrap_err(), AdjacentLinkError::Segment);

        // H-03: In characteristic 2, `1 + sum_p sel_p == 0` accepts 3 active ports (`1 + 1 + 1 = 1`),
        // so `chain: true` with `ports.len() > 2` MUST be rejected with `AdjacentLinkError::Port`!
        let p2 = LinkPort { en_word: 4, addr_word: None, val_words: vec![4, 5, 6] };
        let p3 = LinkPort { en_word: 7, addr_word: None, val_words: vec![7, 5, 6] };
        let chain2 = AdjacentHost {
            seg: SegId(0),
            lane_vars: 4,
            stride_vars: 9,
            target: StaticTarget::Shift(1),
            source: RecordSource::Host,
            record: vec![0, 1, 2],
            ports: vec![port.clone(), p2.clone()],
            chain: true,
        };
        assert!(AdjacentLinkCo::new(&layout, vec![chain2]).is_ok());
        let chain3 = AdjacentHost {
            seg: SegId(0),
            lane_vars: 4,
            stride_vars: 9,
            target: StaticTarget::Shift(1),
            source: RecordSource::Host,
            record: vec![0, 1, 2],
            ports: vec![port.clone(), p2.clone(), p3.clone()],
            chain: true,
        };
        assert_eq!(AdjacentLinkCo::new(&layout, vec![chain3]).unwrap_err(), AdjacentLinkError::Port);
        // Non-chain (`chain: false`) with 3 ports remains allowed.
        let non_chain3 = AdjacentHost {
            seg: SegId(0),
            lane_vars: 4,
            stride_vars: 9,
            target: StaticTarget::Shift(1),
            source: RecordSource::Host,
            record: vec![0, 1, 2],
            ports: vec![port, p2, p3],
            chain: false,
        };
        assert!(AdjacentLinkCo::new(&layout, vec![non_chain3]).is_ok());
    }

    /// Lane `u` names the record of lane `u + s`: the chains of [`chains`] with their ports moved
    /// `s - 1` lanes earlier (the first `s - 1` lanes' ports off).
    fn strided(lv: usize, s: usize) -> Vec<u64> {
        let mut words = chains(lv, &[1 << lv]);
        for u in 0..1usize << lv {
            for x in 3..7 {
                words[8 * u + x] = 0;
            }
            if u + s < 1 << lv {
                words[8 * u + 3] = u64::MAX;
                words[8 * u + 4] = u64::MAX;
                words[8 * u + 5] = words[8 * (u + s) + 1];
                words[8 * u + 6] = words[8 * (u + s) + 2];
            }
        }
        words
    }

    /// A source of `2^lvb` lanes of 8 words, record `(en, a, b)` at words `0, 1, 2`, every lane
    /// live.
    fn source(lvb: usize) -> Vec<u64> {
        let mut words = vec![0u64; 8 << lvb];
        for v in 0..1usize << lvb {
            words[8 * v] = u64::MAX;
            words[8 * v + 1] = 0x1000 + 3 * v as u64;
            words[8 * v + 2] = 0xabcd_0000 ^ (v as u64) << 40;
        }
        words
    }

    /// A host of `2^lva` lanes whose port `(en 3, 5, 6)` holds the target record of the source:
    /// lane `u + s` (`Shift(s)`, enabled where it exists) or row `r` (`Row(r)`, every lane).
    fn reader(lva: usize, target: StaticTarget, src: &[u64]) -> Vec<u64> {
        let slanes = src.len() / 8;
        let mut words = vec![0u64; 8 << lva];
        for u in 0..1usize << lva {
            let v = match target {
                StaticTarget::Shift(s) => u + s,
                StaticTarget::Row(r) => r,
            };
            if v < slanes {
                words[8 * u + 3] = u64::MAX;
                words[8 * u + 5] = src[8 * v + 1];
                words[8 * u + 6] = src[8 * v + 2];
            }
        }
        words
    }

    /// The static link of a host segment to a source segment, run as in [`run_shift`].
    fn run_static(lva: usize, lvb: usize, target: StaticTarget, host: Vec<u64>, src: Vec<u64>, check: bool) -> Result<(), String> {
        let source = RecordSource::Segment(StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: 9 });
        run_source(lva, lvb, target, host, src, source, check)
    }

    /// [`run_static`] with the records read in `source`.
    fn run_source(lva: usize, lvb: usize, target: StaticTarget, host: Vec<u64>, src: Vec<u64>, source: RecordSource, check: bool) -> Result<(), String> {
        let layout = Layout::new(&[("host", lva + 9), ("src", lvb + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&host);
        table[layout.word_range(SegId(1))].copy_from_slice(&src);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(
            &layout,
            vec![AdjacentHost { seg: SegId(0), lane_vars: lva, stride_vars: 9, target, source, record: vec![0, 1, 2], ports: vec![port], chain: false }],
        )
        .unwrap();
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"static");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"static");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor], &mut t).unwrap();
        if let Some(proof) = &proof {
            sv.run(&co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    /// Lane `u` of one region reads lane `u + s` of another, of fewer or more lanes; and every lane
    /// reads one fixed row (a broadcast). A lie in one coordinate is refused and, with the link run
    /// by neither side, opens; a broadcast read at another row and a shift read at another stride
    /// are refused.
    #[test]
    fn static_links_across_segments_and_to_one_row() {
        for (lva, lvb, target) in [
            (3, 4, StaticTarget::Shift(5)),
            (4, 3, StaticTarget::Shift(2)),
            (3, 3, StaticTarget::Shift(1)),
            (4, 3, StaticTarget::Row(6)),
            (2, 5, StaticTarget::Row(17)),
        ] {
            let src = source(lvb);
            let host = reader(lva, target, &src);
            run_static(lva, lvb, target, host.clone(), src.clone(), true).unwrap_or_else(|e| panic!("{target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert!(run_static(lva, lvb, target, lie.clone(), src.clone(), true).is_err(), "{target:?}: a lie");
            run_static(lva, lvb, target, lie, src.clone(), false).unwrap();
            let other = match target {
                StaticTarget::Shift(s) => StaticTarget::Shift(s + 1),
                StaticTarget::Row(r) => StaticTarget::Row(r - 1),
            };
            assert!(run_static(lva, lvb, other, host, src, true).is_err(), "{target:?} read as {other:?}");
        }
    }

    /// The records are the rows of a public table of `rows < 2^lvb` rows (the source's first
    /// `rows` lanes' records, nothing committed): lane `u` reads row `u` itself, `u + s` or one row.
    /// A lie is refused and opens without the link; a read of the next row, or of a row past the
    /// table's end, is refused.
    #[test]
    fn static_links_to_a_public_table() {
        for (lva, lvb, rows, target) in [
            (3, 3, 8, StaticTarget::Shift(0)),
            (4, 3, 5, StaticTarget::Shift(0)),
            (3, 4, 13, StaticTarget::Shift(2)),
            (3, 4, 9, StaticTarget::Shift(1)),
            (4, 3, 7, StaticTarget::Row(6)),
        ] {
            let mut src = source(lvb);
            src[8 * rows..].iter_mut().for_each(|w| *w = 0);
            let tbl = PublicTable { lane_vars: lvb, rows: (0..rows).map(|v| src[8 * v..8 * v + 3].to_vec()).collect() };
            let public = RecordSource::Public(std::sync::Arc::new(tbl.clone()));
            let host = reader(lva, target, &src[..8 * rows]);
            run_source(lva, lvb, target, host.clone(), src.clone(), public.clone(), true).unwrap_or_else(|e| panic!("{target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert!(run_source(lva, lvb, target, lie.clone(), src.clone(), public.clone(), true).is_err(), "{target:?}: a lie");
            run_source(lva, lvb, target, lie, src.clone(), public.clone(), false).unwrap();
            let other = match target {
                StaticTarget::Shift(s) => StaticTarget::Shift(s + 1),
                StaticTarget::Row(r) => StaticTarget::Row(r - 1),
            };
            assert!(run_source(lva, lvb, other, host, src.clone(), public.clone(), true).is_err(), "{target:?} read as {other:?}");
            // The last row read past the table's end: the zero tuple there.
            let reads_last = match target {
                StaticTarget::Shift(s) => rows - 1 >= s && rows - 1 - s < 1 << lva,
                StaticTarget::Row(r) => r == rows - 1,
            };
            if !reads_last {
                continue;
            }
            let short = RecordSource::Public(std::sync::Arc::new(PublicTable { lane_vars: lvb, rows: tbl.rows[..rows - 1].to_vec() }));
            let host = reader(lva, target, &src[..8 * rows]);
            assert!(run_source(lva, lvb, target, host, src, short, true).is_err(), "{target:?}: past the end");
        }
    }

    #[test]
    fn shift_link_accepts_strides_and_refuses_lies() {
        for s in [2usize, 3, 7] {
            run_shift(4, s, strided(4, s), true).unwrap();
            // One coordinate of one port off by a bit.
            let mut lie = strided(4, s);
            lie[8 * 5 + 6] ^= 1 << 33;
            assert!(run_shift(4, s, lie.clone(), true).is_err(), "shift {s}");
            // Mutation check: without the link the forged table opens.
            run_shift(4, s, lie, false).unwrap();
            // The stride's ports read with another stride.
            assert!(run_shift(4, s + 1, strided(4, s), true).is_err(), "shift {s} read at {}", s + 1);
        }
    }

    // --- The hiding mode: this coprocessor has no hiding twin; `crate::hidden` runs it hidden. ---

    use crate::hidden::harness::{self, Variant};

    fn local_link(layout: &Layout, lv: usize, shift: usize) -> AdjacentLinkCo {
        host_link(layout, lv, shift, false)
    }

    fn host_link(layout: &Layout, lv: usize, shift: usize, chain: bool) -> AdjacentLinkCo {
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let host = AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target: StaticTarget::Shift(shift), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port], chain };
        AdjacentLinkCo::new(layout, vec![host]).unwrap()
    }

    /// Prove `co` on `table` with the hiding slab and verify; `Err("prove: ..")`, `Err("run: ..")`
    /// (the coprocessor's verifier) or `Err("finish: ..")` (the opening). `Ok` is the bytes of the
    /// link's proof and of what the hiding run added. `drop` is the check each party skips
    /// (prover, verifier): a prover that skips a check is one that ignores it, since the honest
    /// prover refuses a witness that fails a check.
    fn hidden_run_dropping(layout: &Layout, table: &[u64], co: &AdjacentLinkCo, drop: (Option<usize>, Option<usize>)) -> Result<(usize, usize), String> {
        let variant = Variant { prover_drops: drop.0, verifier_drops: drop.1, keeps_false: false };
        let proof = harness::run(layout, table, co, variant)?;
        Ok((proof.inner.to_bytes().len(), dsig_binfield::BIN_EXT_BYTES * (proof.products.len() + proof.cross.len() + proof.opened.len())))
    }

    fn hidden_run(layout: &Layout, table: &[u64], co: &AdjacentLinkCo) -> Result<(usize, usize), String> {
        hidden_run_dropping(layout, table, co, (None, None))
    }

    /// The one-segment table of a host of `2^lv` lanes.
    fn host_table(lv: usize, words: &[u64]) -> (Layout, Vec<u64>) {
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(words);
        (layout, table)
    }

    fn hidden_local_dropping(lv: usize, shift: usize, words: &[u64], drop: (Option<usize>, Option<usize>)) -> Result<(usize, usize), String> {
        let (layout, table) = host_table(lv, words);
        hidden_run_dropping(&layout, &table, &local_link(&layout, lv, shift), drop)
    }

    fn hidden_local(lv: usize, shift: usize, words: &[u64]) -> Result<(usize, usize), String> {
        hidden_local_dropping(lv, shift, words, (None, None))
    }

    /// The link, hiding, on both openings: chains and strides are accepted; the transparent
    /// proof's bytes are the hiding proof's bytes plus three field elements per port.
    #[test]
    fn the_hiding_link_accepts_what_the_transparent_link_accepts() {
        {
            let (inner, added) = hidden_local(4, 1, &chains(4, &[3, 5, 1, 4])).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(added, 3 * dsig_binfield::BIN_EXT_BYTES, "one product, for the one port");
            // The transparent proof of the same table has the same shape.
            let (layout, words) = host_table(4, &chains(4, &[3, 5, 1, 4]));
            let bits = Bits { layout: &layout, words: &words };
            let (plain, _) = local_link(&layout, 4, 1).prove(&bits, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"p")).unwrap();
            assert_eq!(plain.to_bytes().len(), inner);
            hidden_local(3, 1, &chains(3, &[3, 5])).unwrap();
            hidden_local(4, 3, &strided(4, 3)).unwrap();
        }
    }

    /// A chain host, hiding: one chain is accepted with one more product than the link's (the
    /// chain term's); a second chain is refused by the honest prover, at the opening when the
    /// prover ignores the shift check, and accepted when both parties drop that check.
    #[test]
    fn the_hiding_chain_host_refuses_a_second_chain() {
        {
            let (layout, table) = host_table(4, &chains(4, &[9]));
            let (_, added) = hidden_run(&layout, &table, &host_link(&layout, 4, 1, true)).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(added, 6 * dsig_binfield::BIN_EXT_BYTES, "two products: the port's and the chain term's");
            let (layout, table) = host_table(4, &chains(4, &[3, 5]));
            let co = host_link(&layout, 4, 1, true);
            assert_eq!(hidden_run(&layout, &table, &co).unwrap_err(), "prove: Masks");
            let variant = hidden_run_dropping(&layout, &table, &co, (Some(0), None)).unwrap_err();
            assert!(variant.starts_with("finish: "), "{variant}");
            hidden_run_dropping(&layout, &table, &co, (Some(0), Some(0))).unwrap_or_else(|e| panic!("without the shift check: {e}"));
            hidden_run(&layout, &table, &host_link(&layout, 4, 1, false)).unwrap_or_else(|e| panic!("without the chain term: {e}"));
        }
    }

    /// A false table, three ways. The honest prover refuses it (the shift check fails of its
    /// pads). A prover that ignores the shift check is refused by the verifier, and at the
    /// opening: the coprocessor's verifier on hidden values accepts any proof of the right shape,
    /// since its checks are queries the opening discharges. With the shift check dropped by both
    /// parties the false table is accepted: that query is what carries the relation.
    #[test]
    fn the_hiding_link_refuses_lies_at_the_opening_and_accepts_them_without_the_shift_check() {
        let mut lie = chains(4, &[3, 5]);
        lie[8 + 2] ^= 1 << 9;
        let mut last = chains(3, &[3, 5]);
        last[8 * 7 + 3] = u64::MAX;
        last[8 * 7 + 4] = u64::MAX;
        // Check 0 is the shift check's (`ShiftFinal`); 1 and 2 are the lane and word batches'.
        let shift_check = Some(0);
        {
            for (lv, shift, words) in [(4, 1, &lie), (3, 1, &last), (4, 4, &strided(4, 3))] {
                let honest = hidden_local(lv, shift, words).unwrap_err();
                assert_eq!(honest, "prove: Masks");
                let variant = hidden_local_dropping(lv, shift, words, (shift_check, None)).unwrap_err();
                assert!(variant.starts_with("finish: "), "{variant}");
                hidden_local_dropping(lv, shift, words, (shift_check, shift_check))
                    .unwrap_or_else(|e| panic!("the lie without the shift check: {e}"));
                // A prover that makes every check on the false table and goes on: the verifier refuses.
                let (layout, table) = host_table(lv, words);
                harness::false_table_rejected(&layout, &table, &local_link(&layout, lv, shift))
                    .unwrap_or_else(|e| panic!("{e}"));
            }
        }
        // A true table: a prover that drops a check the verifier makes is refused whichever check
        // it is (the two parties' queries differ), and accepted when both drop it.
        for i in 0..5 {
            let words = chains(3, &[3, 5]);
            let one_sided = hidden_local_dropping(3, 1, &words, (Some(i), None)).unwrap_err();
            assert!(one_sided.starts_with("finish: "), "check {i}: {one_sided}");
            hidden_local_dropping(3, 1, &words, (Some(i), Some(i))).unwrap();
        }
    }

    /// Static links hiding: to another segment by a shift and by a broadcast row, and to a public
    /// table; each accepted when true and refused at the opening when one coordinate lies. These
    /// are the declared shapes of every branch of `hidden_shape`.
    #[test]
    fn the_hiding_link_runs_static_links_and_public_tables() {
        let run = |lva: usize, lvb: usize, target: StaticTarget, host: &[u64], src: &[u64], source: RecordSource| {
            let layout = Layout::new(&[("host", lva + 9), ("src", lvb + 9)]).unwrap();
            let mut table = vec![0u64; layout.words()];
            table[layout.word_range(SegId(0))].copy_from_slice(host);
            table[layout.word_range(SegId(1))].copy_from_slice(src);
            let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
            let h = AdjacentHost { seg: SegId(0), lane_vars: lva, stride_vars: 9, target, source, record: vec![0, 1, 2], ports: vec![port], chain: false };
            hidden_run(&layout, &table, &AdjacentLinkCo::new(&layout, vec![h]).unwrap())
        };
        for (lva, lvb, target) in [(3, 4, StaticTarget::Shift(5)), (4, 3, StaticTarget::Shift(2)), (4, 3, StaticTarget::Row(6))] {
            let src = source(lvb);
            let host = reader(lva, target, &src);
            let seg = RecordSource::Segment(StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: 9 });
            run(lva, lvb, target, &host, &src, seg.clone()).unwrap_or_else(|e| panic!("{target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert_eq!(run(lva, lvb, target, &lie, &src, seg).unwrap_err(), "prove: Masks", "{target:?}: a lie");
        }
        for (lva, lvb, rows, target) in [(3, 3, 8, StaticTarget::Shift(0)), (3, 4, 13, StaticTarget::Shift(2)), (4, 3, 7, StaticTarget::Row(6))] {
            let mut src = source(lvb);
            src[8 * rows..].iter_mut().for_each(|w| *w = 0);
            let tbl = PublicTable { lane_vars: lvb, rows: (0..rows).map(|v| src[8 * v..8 * v + 3].to_vec()).collect() };
            let public = RecordSource::Public(std::sync::Arc::new(tbl));
            let host = reader(lva, target, &src[..8 * rows]);
            run(lva, lvb, target, &host, &src, public.clone()).unwrap_or_else(|e| panic!("public {target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert_eq!(run(lva, lvb, target, &lie, &src, public).unwrap_err(), "prove: Masks", "public {target:?}: a lie");
        }
    }

    /// The field elements of a proof in the order the prover sent them.
    fn sent_in_order(proof: &AdjacentLinkProof) -> Vec<BinExt> {
        let mut log = Vec::new();
        for h in &proof.hosts {
            log.extend(h.shift_rounds.iter().flatten().copied());
            log.extend(&h.shift_vals);
            log.extend(h.lane_rounds.iter().flatten().copied());
            log.extend(&h.lane_vals);
            log.extend(h.batch.rounds.iter().flatten().copied());
            log.push(h.batch.value);
        }
        log
    }

    /// Zero knowledge of the run, as a statement about pads ([`harness::one_view_two_witnesses`]):
    /// the pads of one witness, shifted, explain the view of another, with every query true.
    #[test]
    fn the_pads_of_one_witness_explain_the_view_of_another() {
        let lv = 4;
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let co = local_link(&layout, lv, 1);
        harness::one_view_two_witnesses(&layout, &co, &chains(lv, &[3, 5, 1, 4]), &chains(lv, &[9, 2, 2]), &sent_in_order);
    }

    /// Multi-port (`P = 3` for `chain = false`; `P = 2` for `chain = true`, while `P = 3` with
    /// `chain = true` is rejected with `AdjacentLinkError::Port` because `1 + 1 + 1 = 1` in GF(2))
    /// ports-as-rows tests: local shift, `ZKU1` hiding mode, char-2 two-ports-enabled
    /// chain rejection, and second-chain rejection.
    #[test]
    fn multi_port_ports_as_rows_and_char2_chain() {
        // 3 ports in 4 port slots (`pv = 2`, 1 padding port row), 8 lanes (`lv = 3`), 16 words/lane (`stride = 10`).
        // Record: words `0, 1, 2`. Ports `p = 0, 1, 2` at words `3 + 3*p .. 6 + 3*p` (`en` = `3 + 3*p`).
        let (lv, stride, lw, np) = (3usize, 10usize, 16usize, 3usize);
        let layout = Layout::new(&[("host", lv + stride)]).unwrap();
        let ports: Vec<LinkPort> = (0..np)
            .map(|p| LinkPort { en_word: 3 + 3 * p, addr_word: None, val_words: vec![3 + 3 * p, 4 + 3 * p, 5 + 3 * p] })
            .collect();
        let make_co = |host_ports: Vec<LinkPort>, chain: bool| {
            AdjacentLinkCo::new(
                &layout,
                vec![AdjacentHost {
                    seg: SegId(0),
                    lane_vars: lv,
                    stride_vars: stride,
                    target: StaticTarget::Shift(1),
                    source: RecordSource::Host,
                    record: vec![0, 1, 2],
                    ports: host_ports,
                    chain,
                }],
            )
        };
        // 3 ports with `chain = true` MUST be rejected (`1 + 1 + 1 = 1` in GF(2) breaks uniqueness).
        assert_eq!(make_co(ports.clone(), true).unwrap_err(), AdjacentLinkError::Port);
        let co_plain = make_co(ports.clone(), false).unwrap();
        let co_chain = make_co(ports[..2].to_vec(), true).unwrap();

        let make_words = |n_ports: usize| {
            let mut words = vec![0u64; lw << lv];
            for u in 0..6 {
                let w = &mut words[u * lw..(u + 1) * lw];
                w[0] = u64::MAX;
                w[1] = 10 + u as u64;
                w[2] = 100 + 7 * u as u64;
            }
            for u in 0..5 {
                let p = u % n_ports;
                let (nr1, nr2) = (words[(u + 1) * lw + 1], words[(u + 1) * lw + 2]);
                let w = &mut words[u * lw..(u + 1) * lw];
                w[3 + 3 * p] = u64::MAX;
                w[4 + 3 * p] = nr1;
                w[5 + 3 * p] = nr2;
            }
            words
        };
        // Honest 6-lane chains exercising all 3 ports (`words`) and 2 ports (`words2`).
        let words = make_words(np);
        let words2 = make_words(2);
        let prove_verify = |co: &AdjacentLinkCo, tbl: &[u64]| -> Result<usize, String> {
            let mut t = BinTranscript::new(b"mp-adj");
            let mut sp = SlabProver::commit(layout.clone(), tbl.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
            let pf = sp.run(co, &mut XofRng::from_seed([7; 32]), &mut t).map_err(|e| format!("{e:?}"))?;
            let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
            let bytes = pf.to_bytes();
            let pf = AdjacentLinkProof::from_bytes(&bytes).unwrap();
            let mut t = BinTranscript::new(b"mp-adj");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
            sv.run(co, &pf, &mut t).map_err(|e| format!("{e:?}"))?;
            sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))?;
            Ok(bytes.len())
        };
        prove_verify(&co_plain, &words).expect("honest 3-port chain passes without chain flag");
        prove_verify(&co_chain, &words2).expect("honest 2-port chain passes with chain flag");
        // Hiding mode under `ZKU1` for multi-port host (3-port `chain = false`, 2-port `chain = true`)!
        let (_, added_plain) = hidden_run(&layout, &words, &co_plain).expect("Uniform 3-port plain");
        assert_eq!(added_plain, 3 * dsig_binfield::BIN_EXT_BYTES, "still 1 hidden product for 3 ports");
        let (_, added_chain) = hidden_run(&layout, &words2, &co_chain).expect("Uniform 2-port chain");
        assert_eq!(added_chain, 6 * dsig_binfield::BIN_EXT_BYTES, "2 hidden products for 2-port chain");

        // Lie in port 2 (non-zero port index) of lane 2 is refused!
        let mut lie = words.clone();
        lie[2 * lw + 5 + 3 * 2] ^= 1 << 17;
        assert!(prove_verify(&co_plain, &lie).is_err(), "lie in port 2 must be rejected");
        assert_eq!(hidden_run(&layout, &lie, &co_plain).unwrap_err(), "prove: Masks");

        // Characteristic-2 two-ports-enabled check: in lane 1 (before active lane 2), enable BOTH
        // port 0 and port 1 holding the honest next record (`1 + 1 = 0 != 1` in GF(2)).
        // Must PASS `co_plain` (both ports honestly match lane 2's record) and FAIL `co_chain`!
        let mut two_enabled = words2.clone();
        let (nr1, nr2) = (two_enabled[2 * lw + 1], two_enabled[2 * lw + 2]);
        two_enabled[lw + 3] = u64::MAX;
        two_enabled[lw + 4] = nr1;
        two_enabled[lw + 5] = nr2;
        prove_verify(&co_plain, &two_enabled).expect("two honest enabled ports satisfy shift check");
        let err = prove_verify(&co_chain, &two_enabled).expect_err("char-2 sum 1+1=0 must fail chain check");
        assert!(err.contains("ShiftFinal"), "expected ShiftFinal, got {err}");
        assert_eq!(hidden_run(&layout, &two_enabled, &co_chain).unwrap_err(), "prove: Masks");

        // Zero ports enabled before active lane 3 (second chain) fails `co_chain` and passes `co_plain`.
        let mut gap = words2.clone();
        for x in 3..12 {
            gap[2 * lw + x] = 0;
        }
        prove_verify(&co_plain, &gap).expect("two disjoint chains pass without chain flag");
        let err = prove_verify(&co_chain, &gap).expect_err("second chain must fail chain check");
        assert!(err.contains("ShiftFinal"), "expected ShiftFinal, got {err}");
    }

    /// Multi-port static links (cross-segment `Shift`, cross-segment `Row`, and `RecordSource::Public`)
    /// with 5 ports (`pv = 3`, 3 padding port rows) and wide 10-word records, plus proof-size scaling
    /// from `P = 1` to `P = 32` ports confirming `O(log P)` proof size.
    #[test]
    fn multi_port_static_and_log_p_proof_scaling() {
        let (lva, lvb, stride, lw, nc) = (3usize, 3usize, 12usize, 64usize, 6usize);
        let layout = Layout::new(&[("host", lva + stride), ("src", lvb + stride)]).unwrap();
        let mut src = vec![0u64; lw << lvb];
        for v in 0..1usize << lvb {
            src[v * lw] = u64::MAX;
            for c in 1..nc {
                src[v * lw + c] = 0x5500 + (v * 17 + c * 31) as u64;
            }
        }
        let ports: Vec<LinkPort> = (0..5)
            .map(|p| {
                let base = 8 + p * nc;
                LinkPort { en_word: base, addr_word: None, val_words: (base..base + nc).collect() }
            })
            .collect();
        for target in [StaticTarget::Shift(1), StaticTarget::Row(5)] {
            let mut host = vec![0u64; lw << lva];
            for u in 0..1usize << lva {
                let v = match target {
                    StaticTarget::Shift(s) => u + s,
                    StaticTarget::Row(r) => r,
                };
                if v < (1usize << lvb) {
                    // Enable ports `(u % 5)` and `((u + 2) % 5)` with exact target record.
                    for p in [u % 5, (u + 2) % 5] {
                        let base = 8 + p * nc;
                        host[u * lw + base..u * lw + base + nc].copy_from_slice(&src[v * lw..v * lw + nc]);
                    }
                }
            }
            let mut table = vec![0u64; layout.words()];
            table[layout.word_range(SegId(0))].copy_from_slice(&host);
            table[layout.word_range(SegId(1))].copy_from_slice(&src);
            let seg_src = RecordSource::Segment(StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: stride });
            let tbl = PublicTable {
                lane_vars: lvb,
                rows: (0..1usize << lvb).map(|v| src[v * lw..v * lw + nc].to_vec()).collect(),
            };
            let pub_src = RecordSource::Public(std::sync::Arc::new(tbl));
            for source in [seg_src, pub_src] {
                let co = AdjacentLinkCo::new(
                    &layout,
                    vec![AdjacentHost {
                        seg: SegId(0),
                        lane_vars: lva,
                        stride_vars: stride,
                        target,
                        source: source.clone(),
                        record: (0..nc).collect(),
                        ports: ports.clone(),
                        chain: false,
                    }],
                )
                .unwrap();
                hidden_run(&layout, &table, &co)
                    .unwrap_or_else(|e| panic!("5-port static {target:?}: {e}"));
                let mut lie = table.clone();
                let off = layout.word_range(SegId(0)).start + 8 + 4 * nc + (nc - 1);
                // Lane 2 enables port 4 (`(2 + 2) % 5 == 4`).
                lie[off + 2 * lw] ^= 1 << 9;
                assert_eq!(
                    hidden_run(&layout, &lie, &co).unwrap_err(),
                    "prove: Masks",
                    "5-port static lie {target:?}"
                );
            }
        }

        // Scaling check: `P = 1` vs `P = 32` ports (`pv = 0` vs `pv = 5`) on the same lane geometry
        // adds ONLY `3 * 5 = 15` field elements (600 B) for the 5 extra degree-3 port rounds!
        let (lv, stride_big, lw_big, cols) = (3usize, 14usize, 256usize, 8usize);
        let lay_big = Layout::new(&[("host", lv + stride_big)]).unwrap();
        let bytes_for = |np: usize| -> usize {
            let mut tbl = vec![0u64; lay_big.words()];
            for u in 0..1usize << lv {
                tbl[u * lw_big] = u64::MAX;
                for c in 1..cols {
                    tbl[u * lw_big + c] = (u * 13 + c) as u64;
                }
            }
            let ps: Vec<LinkPort> = (0..np)
                .map(|p| {
                    let base = cols + (p % 30) * cols;
                    LinkPort { en_word: base, addr_word: None, val_words: (base..base + cols).collect() }
                })
                .collect();
            for u in 0..(1usize << lv) - 1 {
                let p = u % np;
                let base = ps[p].en_word;
                for c in 0..cols {
                    tbl[u * lw_big + base + c] = tbl[(u + 1) * lw_big + c];
                }
            }
            let co = AdjacentLinkCo::new(
                &lay_big,
                vec![AdjacentHost {
                    seg: SegId(0),
                    lane_vars: lv,
                    stride_vars: stride_big,
                    target: StaticTarget::Shift(1),
                    source: RecordSource::Host,
                    record: (0..cols).collect(),
                    ports: ps,
                    chain: false,
                }],
            )
            .unwrap();
            let bits = Bits { layout: &lay_big, words: &tbl };
            let (pf, _) = co.prove(&bits, &mut XofRng::from_seed([9; 32]), &mut BinTranscript::new(b"scale")).unwrap();
            pf.byte_len()
        };
        let b1 = bytes_for(1);
        let b32 = bytes_for(32);
        assert_eq!(b32 - b1, 3 * 5 * dsig_binfield::BIN_EXT_BYTES, "32 ports adds only 5 degree-3 port rounds (600 B)");
    }
}
