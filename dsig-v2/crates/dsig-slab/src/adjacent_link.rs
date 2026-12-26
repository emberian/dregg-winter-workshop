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
//! **Groups.** The hosts of one segment read with one geometry (`lane_vars`, `stride_vars`) form a
//! *group*: one shift check over the group's rows (every host's ports padded to the group's
//! largest `pv`), one lane batch, one fold of the segment and one claim, however many hosts read
//! it (the svmexec lanes: a local chain, a public instruction table and two public rows).
//!
//! Protocol, after the commitment. Challenges `tau_b` (6 bit variables) and `gamma_c` (as many as
//! the widest record; a host of `C` columns reads the first `C`) compress a tuple of words to
//! `V = sum_c gamma_c x_c,tau` with `x_tau = sum_b eq(tau_b, b) x_b`; per group a row point
//! `tau = (tau_pi, tau_u)` of `pv + m` coordinates, then per host of the group a weight `mu_k`
//! (and `mu_c,k` for a chain host). Write `en_k(p, u)` for bit 0 of port `p`'s `en` word (`0` for
//! `p >= P_k`), `P_k(p, u)` for port `p`'s compressed value words, `A_k(v)` for lane `v`'s
//! compressed record in the host's source, and `N_k(p, u) = A_k(u + s)` or `A_k(r)` (`0` past the
//! source's last lane, broadcast across `p` so `N~(pi, rho) = N_lane~(rho)`).
//!
//! 1. *Shift check*, degree 3 over the `pv + m` row variables `(p, u)`:
//!    `sum_{p, u} eq(tau, (p, u)) sum_k mu_k en_k(p, u) (P_k(p, u) + N_k(p, u)) = 0` (plus the chain
//!    terms). It ends at `(pi, rho)`; the prover sends per host `[en~, P~, N~]` (and `E~(rho)` for a
//!    chain host), independent of `P` and `C`.
//! 2. *Public tables*: the verifier computes `N~(rho)` from the rows.
//! 3. *Lane batch*, degree 2 over the `m` lane variables: every value read on the group's own
//!    segment is `sum_u W(rho, u) L(lane u)`, `W` one of `eq(rho, u)` (`en`, `P`: the lane itself),
//!    `S_s(rho, u) = eq(rho, u - s)` (a record `s` lanes on, a chain host's `E`) or `eq(r, u)` (one
//!    row), and `L` a gather of the lane's words ([`BilinearGather`]). With `beta`, the claim
//!    `sum_i beta^i v_i = sum_u sum_W W(rho, u) T_W(u)` runs to `rho2`, and its reduced claim is
//!    the ONE claim of the word batch on the segment folded at `rho2`, of weight
//!    `sum_i beta^i W_i~(rho, rho2) L_i` ([`GatherSum`]; `W~` by [`shift_eval`], a carry automaton,
//!    `O(lane_vars)`): no values are sent at `rho2`. The lane batch and the word batch are one
//!    degree-2 sum-check of one batch of linear claims on the segment, lane variables first.
//! 4. A host whose records are read in *another segment* reduces `N~(rho)` there: for `Row(r)`, a
//!    word batch on the source at the Boolean point `r`; for `Shift(s)`, a degree-2 sum-check over
//!    the source's lanes `sum_v S_s(rho, v) A(v) = N~(rho)` (both points padded with zeros to
//!    `max(m, mB)` bits) whose reduced claim is the source's word batch's one claim, of weight
//!    `S_s~(rho, rho2') L`.
//!
//! *One chain* ([`AdjacentHost::chain`], the local successor link only): the host's active lanes
//! are one chain from lane `0`. With `a(v)` bit 0 of the record's first word in lane `v` (its
//! `en`), `E(u) = a(u + 1)` (`0` at the last lane), `delta_0(p) = [p = 0]` and
//! `e(u) = sum_{p < P} en_p(u) = sum_{p < 2^pv} en(p, u)`, the shift check's summand gains
//! `mu_c eq(tau_u, u) E(u) (delta_0(p) + en(p, u))`, whose sum over `(p, u)` is
//! `mu_c sum_u eq(tau_u, u) E(u) (1 + e(u))` in characteristic 2 (degree 1 in `p`, degree 3 in `u`).
//! At `(pi, rho)` the verifier evaluates `eq(tau_u, rho)` and `delta_0~(pi) = eq(pi, 0)` directly
//! and reuses the single sent `en~(pi, rho)` alongside `E~(rho)`. A table with zero or two ports
//! enabled in one lane before an active lane is refused (Lean `PanZk.Zkvm.PortChecks.GHost.Broken`,
//! its second case, in `group_defect_rejects`).
//!
//! *Static links* in general ([`StaticTarget`], [`StaticSource`]): the record may be read in another
//! segment (another region, of `2^mB` lanes), and the target row may be lane `u + s` there or one
//! fixed row `r` for every lane (a broadcast). *Public tables* ([`RecordSource::Public`]): the
//! records are the rows of a constant of the program, which nothing commits and the verifier knows;
//! the target may also be lane `u` itself (`Shift(0)`).
//!
//! If the claim is true, every enabled port holds the target lane's record, up to the
//! Schwartz-Zippel errors over `|BinExt| = 2^320`: per group, of the compression and the row point
//! (`6 + C + pv + m`), of the hosts' weights (`1`), of the shift check (`3 (pv + m)`), of the lane
//! batch's `beta` (`K - 1` for `K` values) and of the lane and word rounds (`2 (m + stride_vars)`).
//! Lean `PanZk.Zkvm.PortChecks.group_check_sound` (the shift check of a group, any pointers, padded
//! ports and records) and `PanZk.Zkvm.PortChecks.LaneBatch.adjacent_lane_batch_sound` (the lane and
//! word batch as one linear batch on the segment).

use std::collections::HashMap;

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::par;
use dsig_field::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{bind, multivariate_message, prove_multivariate_with};

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, LinkPort, PointerLinkCo, SegClaims, Weight, bits_point, fold_shared, scaled_lut};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/adjacent-link/v3";
const LABEL_SHIFT: &[u8] = b"dsig-spine/adjacent-link/shift";
const LABEL_SHIFT_FINALS: &[u8] = b"dsig-spine/adjacent-link/shift-finals";
const LABEL_LANE: &[u8] = b"dsig-spine/adjacent-link/lane";
/// Lanes a worker takes at a time when the prover fills its per-lane tables.
const LANE_RUN: usize = 1 << 10;

/// Factored bilinear gather weight over the `(bit, word)` free variables of a host lane:
/// `L(b, w) = eq(low, b) * sum_{p < P} row_w[p] * sum_{c < C} col_w[c] * [w = words[p * C + c]]`.
///
/// Factoring the double sum cuts verifier evaluation from `2 * P * C` multiplications to
/// `P * C + min(P, C)` (and `C` when `P = 1, row_w = [1]`), while merging duplicate word indices
/// in `add_to` avoids repeated 64-entry `eq(low, .)` passes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BilinearGather<E: ChallengeField = BinExt> {
    pub(crate) low: Vec<E>,
    pub(crate) row_w: Vec<E>,
    pub(crate) col_w: Vec<E>,
    pub(crate) words: Vec<usize>,
}

impl<E: ChallengeField> BilinearGather<E> {
    /// Single-column gather (`C = 1`, `col_w = [1]`): `eq(low, b) * sum_{p < P} row_w[p] * [w = words[p]]`.
    pub(crate) fn single_col(low: Vec<E>, row_w: Vec<E>, words: Vec<usize>) -> Self {
        Self { low, row_w, col_w: vec![E::ONE], words }
    }

    /// Single-row gather (`P = 1`, `row_w = [1]`): `eq(low, b) * sum_{c < C} col_w[c] * [w = words[c]]`.
    pub(crate) fn single_row(low: Vec<E>, col_w: Vec<E>, words: Vec<usize>) -> Self {
        Self { low, row_w: vec![E::ONE], col_w, words }
    }
}

impl<E: ChallengeField> Weight<E> for BilinearGather<E> {
    fn add_to(&self, scale: E, w: &mut [E]) {
        let k = self.low.len();
        let (np, nc) = (self.row_w.len(), self.col_w.len());
        debug_assert_eq!(self.words.len(), np * nc);
        let mut by_word: Vec<(usize, E)> = Vec::with_capacity(self.words.len());
        for p in 0..np {
            let sr = scale * self.row_w[p];
            if sr == E::ZERO {
                continue;
            }
            for c in 0..nc {
                let cw = self.col_w[c];
                let coef = if cw == E::ONE {
                    sr
                } else if cw == E::ZERO {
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
        let mut merged: Vec<(usize, E)> = Vec::with_capacity(by_word.len());
        for (wd, coef) in by_word {
            if let Some(last) = merged.last_mut()
                && last.0 == wd
            {
                last.1 ^= coef;
            } else {
                merged.push((wd, coef));
            }
        }
        let eq_low: Vec<(usize, E)> =
            eq_table(&self.low).into_iter().enumerate().filter(|&(_, e)| e != E::ZERO).collect();
        for (wd, coef) in merged {
            if coef == E::ZERO {
                continue;
            }
            for &(x, e) in &eq_low {
                w[(wd << k) | x] ^= coef * e;
            }
        }
    }

    fn eval(&self, x: &[E], high: &mut HashMap<usize, Vec<E>>) -> E {
        let k = self.low.len();
        let hv = x.len() - k;
        let (np, nc) = (self.row_w.len(), self.col_w.len());
        debug_assert_eq!(self.words.len(), np * nc);
        let hi = &x[k..];
        let use_table = high.contains_key(&k) || (np * nc * hv > (1usize << hv));
        let tab: Option<&[E]> = if use_table {
            Some(high.entry(k).or_insert_with(|| eq_table(hi)).as_slice())
        } else {
            None
        };
        let eq_word = |wd: usize| -> E {
            match tab {
                Some(t) => t[wd],
                None => eq_at_index(hi, wd),
            }
        };
        let mul_opt = |coef: E, v: E| -> E {
            if coef == E::ONE {
                v
            } else if coef == E::ZERO {
                E::ZERO
            } else {
                coef * v
            }
        };
        let sum = if np <= nc {
            let mut outer = E::ZERO;
            for p in 0..np {
                let rw = self.row_w[p];
                if rw == E::ZERO {
                    continue;
                }
                let mut inner = E::ZERO;
                for c in 0..nc {
                    inner ^= mul_opt(self.col_w[c], eq_word(self.words[p * nc + c]));
                }
                outer ^= mul_opt(rw, inner);
            }
            outer
        } else {
            let mut outer = E::ZERO;
            for c in 0..nc {
                let cw = self.col_w[c];
                if cw == E::ZERO {
                    continue;
                }
                let mut inner = E::ZERO;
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
    /// A public table's `N~(rho)` is not the one its rows give.
    TableFinal,
    /// A word batch does not end at `W~(x) m~(x)` (the lane batch ends in the group's word batch).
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
/// `PanZk.Zkvm.PortChecks.tooth_group_last_zero_tuple` is the call this rules out).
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

    /// Values the shift check ends with for this host (and the group's lane batch weighs):
    /// `[en~(pi, rho), P~(pi, rho), N~(rho)]`, plus `E~(rho)` for a chain host.
    fn values(&self) -> usize {
        3 + usize::from(self.chain)
    }

    /// The lane weight `N` is read through when the record is the host segment's own: lane
    /// `u + s` (`S_s(rho, .)`) or one row `r` (`eq(r, .)`). `None` when the record is read
    /// elsewhere (a public table, or another segment with its own reduction).
    fn local_n(&self) -> Option<LaneW> {
        match (&self.source, self.target) {
            (RecordSource::Host, StaticTarget::Shift(s)) => Some(LaneW::Shift(s)),
            (RecordSource::Host, StaticTarget::Row(r)) => Some(LaneW::Row(r)),
            _ => None,
        }
    }

    /// The source segment of a host whose records are read in another segment.
    fn other_source(&self) -> Option<StaticSource> {
        match &self.source {
            RecordSource::Segment(s) => Some(*s),
            _ => None,
        }
    }
}

/// The weight over the lanes a value of a group's lane batch is read through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LaneW {
    /// `eq(rho, u)`: a gather of the host's lane `u` itself (`en`, `P`).
    Eq,
    /// `S_s(rho, u) = eq(rho, u - s)`: the record of lane `u + s` (`N`, and `E` for `s = 1`).
    Shift(usize),
    /// `eq(r, u)`: the record of row `r`, for every lane.
    Row(usize),
}

impl LaneW {
    /// `W~(rho, rho2)`, what the verifier evaluates at the lane batch's end.
    fn eval<E: ChallengeField>(self, rho: &[E], rho2: &[E]) -> E {
        match self {
            LaneW::Eq => eq_eval(rho, rho2),
            LaneW::Shift(s) => shift_eval(rho, rho2, s),
            LaneW::Row(r) => eq_at_index(rho2, r),
        }
    }

    /// `W(rho, u)` over the `2^rho.len()` lanes.
    fn table<E: ChallengeField>(self, rho: &[E]) -> Vec<E> {
        match self {
            LaneW::Eq => eq_table(rho),
            LaneW::Shift(s) => shift_table(rho, s),
            LaneW::Row(r) => {
                let mut t = vec![E::ZERO; 1usize << rho.len()];
                t[r] = E::ONE;
                t
            }
        }
    }
}

/// Where the prover reads a lane-batch value of lane `u`: a table over the lanes (`en` and `P` with
/// their port variables bound to `pi`, or `A`), or bit 0 of a word (a chain host's `a`).
enum LaneSrc<'a, E> {
    Lanes(&'a [E]),
    Bit(usize),
}

/// The hosts of one segment read with one geometry: one shift check over their rows, one lane
/// batch, one fold, one claim.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Group {
    seg: SegId,
    lane_vars: usize,
    stride_vars: usize,
    /// The largest of the hosts' port variables: every host's ports are padded to it.
    port_vars: usize,
    /// Indices into [`AdjacentLinkCo::hosts`], in order.
    hosts: Vec<usize>,
}

impl Group {
    fn row_vars(&self) -> usize {
        self.port_vars + self.lane_vars
    }
}

/// A linear combination of gathers: the one weight of a group's word batch,
/// `sum_i c_i L_i(b, w)` with `c_i = beta^i W_i~(rho, rho2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct GatherSum<E: ChallengeField = BinExt>(Vec<(E, BilinearGather<E>)>);

impl<E: ChallengeField> Weight<E> for GatherSum<E> {
    fn add_to(&self, scale: E, w: &mut [E]) {
        for (c, g) in &self.0 {
            g.add_to(scale * *c, w);
        }
    }

    fn eval(&self, x: &[E], high: &mut HashMap<usize, Vec<E>>) -> E {
        self.0.iter().fold(E::ZERO, |acc, (c, g)| acc ^ (*c * g.eval(x, high)))
    }
}

/// Adjacent links of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkCo<E: ChallengeField = BinExt> {
    pub hosts: Vec<AdjacentHost>,
    /// Whether `bind` absorbs the description of the hosts and ports.
    described: bool,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
}

/// The reduction of `N~(rho)` on another segment, for a host whose records are read there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentSourceProof<E: ChallengeField = BinExt> {
    /// `Shift(s)`: the source's lane sum-check `sum_v S_s(rho, v) A(v) = N~(rho)`; empty for
    /// `Row(r)`.
    pub lane_rounds: Vec<Vec<E>>,
    /// The word batch on the source.
    pub batch: ClaimBatchProof<E>,
}

/// One group's proof: the shift check, the lane batch, the word batch, and the reductions on
/// other segments of the group's hosts that read there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentGroupProof<E: ChallengeField = BinExt> {
    pub shift_rounds: Vec<Vec<E>>,
    /// At `(pi, rho)`, per host of the group in order: `[en~, P~, N~]`, and `E~` for a chain host.
    pub shift_vals: Vec<E>,
    pub lane_rounds: Vec<Vec<E>>,
    pub batch: ClaimBatchProof<E>,
    /// One per host of the group whose records are read in another segment, in order.
    pub sources: Vec<AdjacentSourceProof<E>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkProof<E: ChallengeField = BinExt> {
    pub groups: Vec<AdjacentGroupProof<E>>,
}

impl<E: ChallengeField> AdjacentLinkProof<E> {
    /// Bytes of all field elements carried by this proof.
    pub fn byte_len(&self) -> usize {
        let rounds = |r: &[Vec<E>]| r.iter().map(Vec::len).sum::<usize>();
        let batch = |b: &ClaimBatchProof<E>| rounds(&b.rounds) + 1;
        let elems: usize = self
            .groups
            .iter()
            .map(|g| {
                rounds(&g.shift_rounds)
                    + g.shift_vals.len()
                    + rounds(&g.lane_rounds)
                    + batch(&g.batch)
                    + g.sources.iter().map(|s| rounds(&s.lane_rounds) + batch(&s.batch)).sum::<usize>()
            })
            .sum();
        E::BYTES * elems
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.groups.len());
        for g in &self.groups {
            w.rounds(&g.shift_rounds);
            w.count(g.shift_vals.len());
            w.exts(&g.shift_vals);
            w.rounds(&g.lane_rounds);
            w.rounds(&g.batch.rounds);
            w.ext(g.batch.value);
            w.count(g.sources.len());
            for s in &g.sources {
                w.rounds(&s.lane_rounds);
                w.rounds(&s.batch.rounds);
                w.ext(s.batch.value);
            }
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`AdjacentLinkProof::from_bytes`] is its form at
    /// `GF(2^320)`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count()?;
        let mut groups = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let shift_rounds = r.field_rounds()?;
            let k = r.count()?;
            let shift_vals = r.fields(k)?;
            let lane_rounds = r.field_rounds()?;
            let batch = ClaimBatchProof { rounds: r.field_rounds()?, value: r.field()? };
            let ns = r.count()?;
            let mut sources = Vec::with_capacity(ns.min(64));
            for _ in 0..ns {
                let lane_rounds = r.field_rounds()?;
                sources.push(AdjacentSourceProof { lane_rounds, batch: ClaimBatchProof { rounds: r.field_rounds()?, value: r.field()? } });
            }
            groups.push(AdjacentGroupProof { shift_rounds, shift_vals, lane_rounds, batch, sources });
        }
        r.finish()?;
        Some(Self { groups })
    }
}

impl AdjacentLinkProof {
    /// [`AdjacentLinkProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// `1` or `0` in `E`.
#[inline]
fn bit<E: ChallengeField>(b: bool) -> E {
    if b { E::ONE } else { E::ZERO }
}

/// `eq(a, b)` of one variable in characteristic 2: `(1 + a)(1 + b) + ab = 1 + a + b`.
#[inline]
fn eq1<E: ChallengeField>(a: E, b: E) -> E {
    E::ONE ^ a ^ b
}

/// `S_s~(x, y)`, the multilinear extension of the shift relation `[y = x + s]` on `n`-bit integers
/// (low bit first, no wrap at `2^n`): a two-state carry automaton over the bits, the transition at
/// bit `i` from carry `c` to `c'` weighing `[y_i = x_i + s_i + c mod 2, c' = carry]` extended
/// multilinearly in `(x_i, y_i)`; the value is the weight of the runs from carry `0` to carry `0`.
/// `s = 1` is the successor. `O(n)`.
pub fn shift_eval<E: ChallengeField>(x: &[E], y: &[E], s: usize) -> E {
    assert_eq!(x.len(), y.len());
    let n = x.len();
    if n < usize::BITS as usize && s >> n != 0 {
        return E::ZERO;
    }
    // Weights of carry 0 and carry 1 after the bits so far.
    let (mut c0, mut c1) = (E::ONE, E::ZERO);
    for i in 0..n {
        let (xi, yi) = (x[i], y[i]);
        let same = eq1(xi, yi);
        // `x + 1` at this bit: from `x = 0` to `y = 1` without carry, from `x = 1` to `y = 0` with.
        let up_stay = (E::ONE ^ xi) * yi;
        let up_carry = xi * (E::ONE ^ yi);
        (c0, c1) = if s >> i & 1 == 0 {
            (c0 * same ^ c1 * up_stay, c1 * up_carry)
        } else {
            (c0 * up_stay, c0 * up_carry ^ c1 * same)
        };
    }
    c0
}

/// `S_s(x, v) = eq(x, v - s)` over `v` (zero for `v < s`): the shift relation at a fixed `x`.
pub fn shift_table<E: ChallengeField>(x: &[E], s: usize) -> Vec<E> {
    let e = eq_table(x);
    let mut t = vec![E::ZERO; e.len()];
    if s < e.len() {
        t[s..].copy_from_slice(&e[..e.len() - s]);
    }
    t
}

struct Coins<E: ChallengeField> {
    tau_b: Vec<E>,
    gamma: Vec<E>,
    /// Per group: the row point `tau = (tau_pi, tau_u)` of `port_vars + lane_vars` coordinates.
    tau: Vec<Vec<E>>,
    /// Per host: its weight `mu_k` in its group's shift check.
    mu: Vec<E>,
    /// Per host: the chain term's weight `mu_c` (present iff `h.chain`).
    mu_chain: Vec<Option<E>>,
}

impl AdjacentLinkCo {
    pub fn new(layout: &Layout, hosts: Vec<AdjacentHost>) -> Result<Self, AdjacentLinkError> {
        let co = Self { hosts, described: true, field: core::marker::PhantomData };
        co.check(layout)?;
        Ok(co)
    }
}

impl<E: ChallengeField> AdjacentLinkCo<E> {
    /// This link over the challenge field `F`: the same hosts and ports.
    pub fn over<F: ChallengeField>(self) -> AdjacentLinkCo<F> {
        AdjacentLinkCo { hosts: self.hosts, described: self.described, field: core::marker::PhantomData }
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

    /// For hosts, ports and public tables the caller's transcript has already bound (a statement
    /// that names the whole program by one digest, the rows of every public table among its
    /// constants, and carries the trace's shape): `bind` absorbs its label and no description.
    /// Without this, `bind` absorbs the description of every host, its ports and, for a public
    /// table, every row, before any challenge is drawn.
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

    /// The hosts by group: the hosts of one segment with one `(lane_vars, stride_vars)`, groups in
    /// the order of their first host.
    fn groups(&self) -> Vec<Group> {
        let mut out: Vec<Group> = Vec::new();
        for (k, h) in self.hosts.iter().enumerate() {
            match out.iter_mut().find(|g| g.seg == h.seg && g.lane_vars == h.lane_vars && g.stride_vars == h.stride_vars) {
                Some(g) => {
                    g.port_vars = g.port_vars.max(h.port_vars());
                    g.hosts.push(k);
                }
                None => out.push(Group { seg: h.seg, lane_vars: h.lane_vars, stride_vars: h.stride_vars, port_vars: h.port_vars(), hosts: vec![k] }),
            }
        }
        out
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(Vec<Group>, Coins<E>), AdjacentLinkError> {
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
            // A public table's rows are the verifier's input (it computes `N~(rho)` from them):
            // `rows.len()` rows of `record.len()` words each, both above.
            if let RecordSource::Public(tbl) = &h.source {
                desc.extend(tbl.rows.iter().flatten());
            }
        }
        t.absorb_words(LABEL, &desc);
        let tau_b = t.draw_fields(BIT_VARS);
        let gamma = t.draw_fields(self.hosts.iter().map(AdjacentHost::cols).max().unwrap_or(0));
        let groups = self.groups();
        let n = self.hosts.len();
        let mut coins = Coins { tau_b, gamma, tau: Vec::with_capacity(groups.len()), mu: vec![E::ZERO; n], mu_chain: vec![None; n] };
        for g in &groups {
            coins.tau.push(t.draw_fields(g.row_vars()));
            for &k in &g.hosts {
                coins.mu[k] = t.draw_field();
                if self.hosts[k].chain {
                    coins.mu_chain[k] = Some(t.draw_field());
                }
            }
        }
        Ok((groups, coins))
    }

    /// The shift check's final summand at `point = (pi, rho)` on the sent values `v` (per host
    /// `[en, P, N, (E)]`): `eq(tau, point) sum_k mu_k en_k (P_k + N_k)
    /// + eq(tau_u, rho) sum_chain mu_c,k E_k (delta_0(pi) + en_k)`.
    fn shift_final_eval<A: Algebra<E>>(&self, a: &mut A, g: &Group, coins: &Coins<E>, gi: usize, point: &[E], v: &[A::V]) -> A::V {
        let (pi, rho) = point.split_at(g.port_vars);
        let tau = &coins.tau[gi];
        // Record products in wire order before gathering their weighted sums.
        let mut main = Vec::with_capacity(g.hosts.len());
        let mut chain = Vec::new();
        let delta0 = eq_at_index(pi, 0);
        let mut off = 0;
        for &k in &g.hosts {
            let h = &self.hosts[k];
            let v = &v[off..off + h.values()];
            main.push(a.mul(v[0].clone(), v[1].clone() + v[2].clone()));
            if coins.mu_chain[k].is_some() {
                chain.push(a.mul(v[3].clone(), v[0].clone() + A::V::from(delta0)));
            }
            off += h.values();
        }
        let out = A::V::weighted_sum(main.iter(), g.hosts.iter().map(|&k| coins.mu[k])) * eq_eval(tau, point);
        if chain.is_empty() {
            return out;
        }
        let chain = A::V::weighted_sum(chain.iter(), g.hosts.iter().filter_map(|&k| coins.mu_chain[k]));
        out + chain * eq_eval(&tau[g.port_vars..], rho)
    }

    /// `[g_0, g_1, ..]` with `g_i = beta^i`.
    fn powers(beta: E, n: usize) -> Vec<E> {
        let mut g = Vec::with_capacity(n);
        let mut x = E::ONE;
        for _ in 0..n {
            g.push(x);
            x *= beta;
        }
        g
    }

    /// Gathered `en` weight over the host's ports at port point `pi`:
    /// `eq(0^6, b) * sum_{p < P} eq(pi, p) * [w = port_p.en_word]`.
    fn en_gather(h: &AdjacentHost, eq_pi: &[E]) -> BilinearGather<E> {
        BilinearGather::single_col(
            vec![E::ZERO; BIT_VARS],
            eq_pi[..h.ports.len()].to_vec(),
            h.ports.iter().map(|p| p.en_word).collect(),
        )
    }

    /// Gathered compressed port-value weight over the host's ports and columns at `pi`:
    /// `eq(tau_b, b) * sum_{p < P} eq(pi, p) * sum_{c < C} gamma_c * [w = port_p.val_words[c]]`.
    fn port_gather(h: &AdjacentHost, coins: &Coins<E>, eq_pi: &[E]) -> BilinearGather<E> {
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
    fn record_gather(h: &AdjacentHost, coins: &Coins<E>) -> BilinearGather<E> {
        BilinearGather::single_row(coins.tau_b.clone(), coins.gamma[..h.cols()].to_vec(), h.record.clone())
    }

    /// The group's lane batch: each value it reduces, as (its index among the sent values, its
    /// lane weight, its gather over a lane's words). Per host `en` and `P` through `eq(rho, .)`,
    /// `N` when the record is the host segment's own, and a chain host's `E` (bit 0 of
    /// `record[0]`) through `S_1`.
    fn lane_claims(&self, g: &Group, coins: &Coins<E>, pi: &[E]) -> Vec<(usize, LaneW, BilinearGather<E>)> {
        let eq_pi = eq_table(pi);
        let mut out = Vec::with_capacity(4 * g.hosts.len());
        let mut off = 0;
        for &k in &g.hosts {
            let h = &self.hosts[k];
            out.push((off, LaneW::Eq, Self::en_gather(h, &eq_pi)));
            out.push((off + 1, LaneW::Eq, Self::port_gather(h, coins, &eq_pi)));
            if let Some(w) = h.local_n() {
                out.push((off + 2, w, Self::record_gather(h, coins)));
            }
            if h.chain {
                let a = BilinearGather::single_col(vec![E::ZERO; BIT_VARS], vec![E::ONE], vec![h.record[0]]);
                out.push((off + 3, LaneW::Shift(1), a));
            }
            off += h.values();
        }
        out
    }

    /// The word batch on the group's segment folded at `rho2`: ONE claim, the lane batch's
    /// reduced claim `value`, of weight `sum_i beta^i W_i~(rho, rho2) L_i`.
    fn word_claims<V: Val<E>>(
        g: &Group,
        claims: &[(usize, LaneW, BilinearGather<E>)],
        pows: &[E],
        rho: &[E],
        rho2: &[E],
        value: V,
    ) -> SegClaims<V, GatherSum<E>, E> {
        let terms = claims.iter().zip(pows).map(|((_, w, l), &b)| (b * w.eval(rho, rho2), l.clone())).collect();
        SegClaims {
            seg: g.seg,
            vars: g.lane_vars + g.stride_vars,
            lo: g.stride_vars,
            shared: rho2.to_vec(),
            claims: vec![(GatherSum(terms), value)],
        }
    }

    /// The word batch on another segment's source of host `h`, at lane point `point`: one claim
    /// `scale A~(point) = value`.
    fn source_claims<V: Val<E>>(h: &AdjacentHost, coins: &Coins<E>, point: &[E], scale: E, value: V) -> SegClaims<V, GatherSum<E>, E> {
        let src = h.other_source().expect("a segment source");
        SegClaims {
            seg: src.seg,
            vars: src.lane_vars + src.stride_vars,
            lo: src.stride_vars,
            shared: point.to_vec(),
            claims: vec![(GatherSum(vec![(scale, Self::record_gather(h, coins))]), value)],
        }
    }

    /// `Y(v) = sum_c gamma_c T_c,tau(v)` of a public table over its `2^lane_vars` lanes.
    fn public_y(h: &AdjacentHost, tbl: &PublicTable, coins: &Coins<E>, eq_b: &[E]) -> Vec<E> {
        let gamma_luts: Vec<_> = coins.gamma[..h.cols()].iter().map(|&g| scaled_lut(eq_b, g)).collect();
        let mut y = vec![E::ZERO; 1usize << tbl.lane_vars];
        for (v, row) in tbl.rows.iter().enumerate() {
            y[v] = row.iter().zip(&gamma_luts).fold(E::ZERO, |acc, (&x, l)| acc ^ l.eval(x));
        }
        y
    }

    /// `N(rho)` of a public table: `sum_v S_s(rho, v) Y(v)` (both points padded to
    /// `max(m, mB)` bits), or `Y(r)`.
    fn public_n(h: &AdjacentHost, tbl: &PublicTable, rho: &[E], y: &[E]) -> E {
        match h.target {
            StaticTarget::Shift(s) => {
                let n = h.lane_vars.max(tbl.lane_vars);
                let st = shift_table(&pad(rho, n), s);
                y.iter().zip(&st).take(tbl.rows.len()).fold(E::ZERO, |acc, (&a, &b)| acc ^ (a * b))
            }
            StaticTarget::Row(r) => y[r],
        }
    }

    /// The group's proof and claims: the shift check over the group's rows, the lane batch, one
    /// fold and one word batch on the group's segment, then the other segments' sources.
    fn prove_group(&self, table: &Bits<'_>, g: &Group, gi: usize, coins: &Coins<E>, eq_b: &[E], tx: &mut Tx<'_, E>) -> (AdjacentGroupProof<E>, Vec<Claim<E>>) {
        let mut phase = crate::slab::PhaseTimer::start();
        let seg = table.segment(g.seg);
        let (lanes, lw) = (1usize << g.lane_vars, 1usize << (g.stride_vars - BIT_VARS));
        let pv = g.port_vars;
        let rows = 1usize << g.row_vars();
        let port_stride = 1usize << pv;
        let lane = |u: usize| &seg[u * lw..(u + 1) * lw];
        let gamma_luts: Vec<_> = coins.gamma.iter().map(|&c| scaled_lut(eq_b, c)).collect();
        let compressed = |w: &[u64], words: &[usize]| -> E {
            words.iter().zip(&gamma_luts).fold(E::ZERO, |acc, (&x, l)| acc ^ l.eval(w[x]))
        };
        let hosts: Vec<&AdjacentHost> = g.hosts.iter().map(|&k| &self.hosts[k]).collect();
        // Each host's compressed records `Y(v)` over its source's lanes.
        let ys: Vec<Vec<E>> = hosts
            .iter()
            .map(|h| match (&h.source, h.src()) {
                (RecordSource::Public(tbl), _) => Self::public_y(h, tbl, coins, eq_b),
                (_, Some(src)) => {
                    let (sseg, slw) = (table.segment(src.seg), 1usize << (src.stride_vars - BIT_VARS));
                    par::map_range(1usize << src.lane_vars, LANE_RUN, |v| compressed(&sseg[v * slw..(v + 1) * slw], &h.record))
                }
                _ => unreachable!("a source"),
            })
            .collect();

        // 1. The shift check over the group's `(port, lane)` rows. Tables: `eq(tau)`; per host
        // `en, P, N`; per chain host `E`; with a chain host, `eq(tau_u, u)` and `delta_0(p)`.
        let nh = hosts.len();
        let chains: Vec<usize> = (0..nh).filter(|&j| hosts[j].chain).collect();
        let has_chain = !chains.is_empty();
        let (e0, tu) = (1 + 3 * nh, 1 + 3 * nh + chains.len());
        let n_tabs = tu + if has_chain { 2 } else { 0 };
        let eq_tau_u = if has_chain { eq_table(&coins.tau[gi][pv..]) } else { Vec::new() };
        let mut tabs: Vec<Vec<E>> = (0..n_tabs)
            .map(|i| if i == 0 { eq_table(&coins.tau[gi]) } else { par::fill_vec(rows, E::ZERO, 1 << 14, |_, _| {}) })
            .collect();
        let run = LANE_RUN.min(lanes);
        let mut jobs: Vec<(usize, Vec<&mut [E]>)> = (0..lanes.div_ceil(run)).map(|j| (j * run, Vec::with_capacity(n_tabs - 1))).collect();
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
                    for (j, h) in hosts.iter().enumerate() {
                        for (p, port) in h.ports.iter().enumerate() {
                            t[3 * j][base | p] = bit(w[port.en_word] & 1 == 1);
                            t[3 * j + 1][base | p] = compressed(w, &port.val_words);
                        }
                        let n_u = match h.target {
                            StaticTarget::Shift(s) => ys[j].get(u + s).copied().unwrap_or(E::ZERO),
                            StaticTarget::Row(r) => ys[j][r],
                        };
                        t[3 * j + 2][base..base + port_stride].fill(n_u);
                    }
                    for (c, &j) in chains.iter().enumerate() {
                        let e_u = u + 1 < lanes && lane(u + 1)[hosts[j].record[0]] & 1 == 1;
                        t[e0 - 1 + c][base..base + port_stride].fill(bit(e_u));
                    }
                    if has_chain {
                        t[tu - 1][base..base + port_stride].fill(eq_tau_u[u]);
                        t[tu][base] = E::ONE;
                    }
                }
            }
        });
        drop(jobs);
        phase.lap("adjacent: shift tables");
        let mus: Vec<E> = g.hosts.iter().map(|&k| coins.mu[k]).collect();
        let chain_terms: Vec<(usize, usize, E)> =
            chains.iter().enumerate().map(|(c, &j)| (j, e0 + c, coins.mu_chain[g.hosts[j]].expect("a chain host's weight"))).collect();
        let summand = |v: &[E]| {
            let mut s = E::ZERO;
            for (j, &mu) in mus.iter().enumerate() {
                s ^= mu * v[1 + 3 * j] * (v[2 + 3 * j] ^ v[3 + 3 * j]);
            }
            s *= v[0];
            if has_chain {
                let mut c = E::ZERO;
                for &(j, e, mc) in &chain_terms {
                    c ^= mc * v[e] * (v[tu + 1] ^ v[1 + 3 * j]);
                }
                s ^= c * v[tu];
            }
            s
        };
        // The port variables are the lowest, so after `pv` rounds the ports' `en` and `P` are tables
        // over the lanes at `pi`: the lane batch reads them there, and they are moved out, not copied.
        let ports_at = || (0..nh).flat_map(|j| [1 + 3 * j, 2 + 3 * j]);
        let mut port_lanes: Vec<Vec<E>> = Vec::new();
        let mut shift_rounds = Vec::with_capacity(g.row_vars());
        let mut point = Vec::with_capacity(g.row_vars());
        {
            let mut send = tx.rounds(LABEL_SHIFT, &mut shift_rounds);
            for round in 0..g.row_vars() {
                let r = send(&multivariate_message(&tabs, 3, &summand));
                if round == pv {
                    port_lanes = ports_at().map(|i| core::mem::take(&mut tabs[i])).collect();
                }
                bind(&mut tabs, r);
                if round == pv {
                    ports_at().zip(&port_lanes).for_each(|(i, t)| tabs[i] = fold(t, r));
                }
                point.push(r);
            }
        }
        if g.lane_vars == 0 {
            port_lanes = ports_at().map(|i| tabs[i].clone()).collect();
        }
        let fin: Vec<E> = tabs.iter().map(|t| t[0]).collect();
        drop(tabs);
        let (pi, rho) = point.split_at(pv);
        let mut shift_at = Vec::with_capacity(4 * nh);
        for (j, h) in hosts.iter().enumerate() {
            shift_at.extend_from_slice(&fin[1 + 3 * j..4 + 3 * j]);
            if h.chain {
                let c = chains.iter().position(|&x| x == j).expect("a chain host");
                shift_at.push(fin[e0 + c]);
            }
        }
        let shift_vals = tx.send(LABEL_SHIFT_FINALS, &shift_at);
        phase.lap("adjacent: shift sum-check");

        // 2. The lane batch: per lane weight `W_t`, `T_t(u) = sum_{i of t} beta^i L_i(lane u)`. Each
        // gather's value on lane `u` is read off the shift check's tables: `en` and `P` at `pi`
        // (`port_lanes`), the record `A(u)` (`ys`), a chain host's active bit.
        let claims = self.lane_claims(g, coins, pi);
        let pows = Self::powers(tx.draw_challenge(), claims.len());
        let mut srcs: Vec<LaneSrc<'_, E>> = Vec::with_capacity(claims.len());
        for (j, h) in hosts.iter().enumerate() {
            srcs.push(LaneSrc::Lanes(&port_lanes[2 * j]));
            srcs.push(LaneSrc::Lanes(&port_lanes[2 * j + 1]));
            if h.local_n().is_some() {
                srcs.push(LaneSrc::Lanes(&ys[j]));
            }
            if h.chain {
                srcs.push(LaneSrc::Bit(h.record[0]));
            }
        }
        debug_assert_eq!(srcs.len(), claims.len());
        let mut kinds: Vec<LaneW> = Vec::new();
        for (_, w, _) in &claims {
            if !kinds.contains(w) {
                kinds.push(*w);
            }
        }
        let mut lane_tabs = Vec::with_capacity(2 * kinds.len());
        for &kind in &kinds {
            let mine: Vec<(E, &LaneSrc<'_, E>)> =
                claims.iter().zip(&pows).zip(&srcs).filter(|(((_, w, _), _), _)| *w == kind).map(|((_, &b), src)| (b, src)).collect();
            lane_tabs.push(kind.table(rho));
            lane_tabs.push(par::map_range(lanes, LANE_RUN, |u| {
                mine.iter().fold(E::ZERO, |acc, (b, src)| {
                    let v = match src {
                        LaneSrc::Lanes(y) => y[u],
                        LaneSrc::Bit(wd) => bit(lane(u)[*wd] & 1 == 1),
                    };
                    acc ^ (*b * v)
                })
            }));
        }
        phase.lap("adjacent: lane tables");
        let mut lane_rounds = Vec::with_capacity(g.lane_vars);
        let (rho2, lane_fin) = prove_multivariate_with(
            lane_tabs,
            2,
            |v: &[E]| v.chunks(2).fold(E::ZERO, |acc, wt| acc ^ (wt[0] * wt[1])),
            tx.rounds(LABEL_LANE, &mut lane_rounds),
        );
        let value = lane_fin.chunks(2).fold(E::ZERO, |acc, wt| acc ^ (wt[0] * wt[1]));
        phase.lap("adjacent: lane sum-check");

        // 3. One fold of the segment at `rho2` and one word batch.
        let m = fold_shared(seg, g.lane_vars + g.stride_vars, g.stride_vars, &rho2);
        phase.lap("adjacent: segment folded at the lane point");
        let (batch, claim) = PointerLinkCo::<E>::prove_batch_in(table, &Self::word_claims(g, &claims, &pows, rho, &rho2, value), Some(m), tx);
        phase.lap("adjacent: word batch");
        let mut out_claims = vec![claim];

        // 4. `N~(rho)` of each host that reads another segment, on that segment.
        let mut sources = Vec::new();
        let mut off = 0;
        for (j, h) in hosts.iter().enumerate() {
            let n_rho = shift_at[off + 2];
            off += h.values();
            let Some(src) = h.other_source() else { continue };
            let (sseg, slanes, slw) = (table.segment(src.seg), 1usize << src.lane_vars, 1usize << (src.stride_vars - BIT_VARS));
            let (lane_rounds, pt, scale, value, ms) = match h.target {
                StaticTarget::Shift(s) => {
                    let n = g.lane_vars.max(src.lane_vars);
                    let mut st = shift_table(&pad(rho, n), s);
                    st.truncate(slanes);
                    let mut lane_rounds = Vec::with_capacity(src.lane_vars);
                    let (rho2s, fin) = prove_multivariate_with(vec![st, ys[j].clone()], 2, |v: &[E]| v[0] * v[1], tx.rounds(LABEL_LANE, &mut lane_rounds));
                    let scale = shift_eval(&pad(rho, n), &pad(&rho2s, n), s);
                    let ms = fold_shared(sseg, src.lane_vars + src.stride_vars, src.stride_vars, &rho2s);
                    (lane_rounds, rho2s, scale, fin[0] * fin[1], ms)
                }
                StaticTarget::Row(r) => {
                    let w = &sseg[r * slw..(r + 1) * slw];
                    let ms = (0..slw << BIT_VARS).map(|i| bit(w[i >> BIT_VARS] >> (i & 63) & 1 == 1)).collect();
                    (Vec::new(), bits_point(r, src.lane_vars), E::ONE, n_rho, ms)
                }
            };
            let (batch, sclaim) = PointerLinkCo::<E>::prove_batch_in(table, &Self::source_claims(h, coins, &pt, scale, value), Some(ms), tx);
            phase.lap("adjacent: a source on another segment");
            sources.push(AdjacentSourceProof { lane_rounds, batch });
            out_claims.push(sclaim);
        }
        (AdjacentGroupProof { shift_rounds, shift_vals, lane_rounds, batch, sources }, out_claims)
    }

    #[allow(clippy::type_complexity)]
    fn verify_group<A: Algebra<E>>(
        &self,
        layout: &Layout,
        g: &Group,
        gi: usize,
        coins: &Coins<E>,
        gp: &AdjacentGroupProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, AdjacentLinkError> {
        let hosts: Vec<&AdjacentHost> = g.hosts.iter().map(|&k| &self.hosts[k]).collect();
        let n_vals: usize = hosts.iter().map(|h| h.values()).sum();
        let n_src = hosts.iter().filter(|h| h.other_source().is_some()).count();
        if gp.shift_vals.len() != n_vals || gp.sources.len() != n_src {
            return Err(AdjacentLinkError::ProofShape);
        }
        let (point, reduced) = hidden::verify_rounds(a, t, LABEL_SHIFT, A::V::from(E::ZERO), &gp.shift_rounds, g.row_vars(), 3)
            .ok_or(AdjacentLinkError::ProofShape)?;
        let (pi, rho) = point.split_at(g.port_vars);
        let sv = a.recv(t, LABEL_SHIFT_FINALS, &gp.shift_vals);
        let summand = self.shift_final_eval(a, g, coins, gi, &point, &sv);
        if !a.zero(reduced + summand) {
            return Err(AdjacentLinkError::ShiftFinal);
        }
        // A public table's `N~(rho)`, from its rows.
        let eq_b = eq_table(&coins.tau_b);
        let mut off = 0;
        for h in &hosts {
            if let RecordSource::Public(tbl) = &h.source {
                let y = Self::public_y(h, tbl, coins, &eq_b);
                if !a.zero(sv[off + 2].clone() + A::V::from(Self::public_n(h, tbl, rho, &y))) {
                    return Err(AdjacentLinkError::TableFinal);
                }
            }
            off += h.values();
        }
        let claims = self.lane_claims(g, coins, pi);
        let pows = Self::powers(t.challenge_field(), claims.len());
        let claimed = A::V::weighted_sum(claims.iter().map(|(i, _, _)| &sv[*i]), pows.iter().copied());
        let (rho2, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, claimed, &gp.lane_rounds, g.lane_vars, 2)
            .ok_or(AdjacentLinkError::ProofShape)?;
        let claim = PointerLinkCo::<E>::verify_batch_in(a, layout, &Self::word_claims(g, &claims, &pows, rho, &rho2, reduced), &gp.batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        let mut out = vec![claim];
        let mut sources = gp.sources.iter();
        let mut off = 0;
        for h in &hosts {
            let n_rho = sv[off + 2].clone();
            off += h.values();
            let Some(src) = h.other_source() else { continue };
            let sp = sources.next().ok_or(AdjacentLinkError::ProofShape)?;
            let (pt, scale, value) = match h.target {
                StaticTarget::Shift(s) => {
                    let (rho2s, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, n_rho, &sp.lane_rounds, src.lane_vars, 2)
                        .ok_or(AdjacentLinkError::ProofShape)?;
                    let n = g.lane_vars.max(src.lane_vars);
                    let scale = shift_eval(&pad(rho, n), &pad(&rho2s, n), s);
                    (rho2s, scale, reduced)
                }
                StaticTarget::Row(r) => {
                    if !sp.lane_rounds.is_empty() {
                        return Err(AdjacentLinkError::ProofShape);
                    }
                    (bits_point(r, src.lane_vars), E::ONE, n_rho)
                }
            };
            let sclaim = PointerLinkCo::<E>::verify_batch_in(a, layout, &Self::source_claims(h, coins, &pt, scale, value), &sp.batch, t)
                .map_err(|_| AdjacentLinkError::BatchFinal)?;
            out.push(sclaim);
        }
        Ok(out)
    }
}

/// `x` padded with zeros to `n` coordinates.
fn pad<E: ChallengeField>(x: &[E], n: usize) -> Vec<E> {
    x.iter().copied().chain(core::iter::repeat(E::ZERO)).take(n).collect()
}

impl<E: ChallengeField> CoProver<E> for AdjacentLinkCo<E> {
    type Proof = AdjacentLinkProof<E>;
    type Error = AdjacentLinkError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(AdjacentLinkProof<E>, Vec<Claim<E>>), AdjacentLinkError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for AdjacentLinkCo<E> {
    type Proof = AdjacentLinkProof<E>;
    type Error = AdjacentLinkError;

    fn verify(&self, layout: &Layout, proof: &AdjacentLinkProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, AdjacentLinkError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]): the prover
/// sends its rounds and values through the channel, and the verifier's checks are stated on the
/// mode's values. Because ports are rows, each host pays `1` hidden product for the shift check
/// (`en (P + N)`) plus `1` when `chain` is set (`E (delta_0 + en)`), independent of the number of
/// ports or record columns; the lane batch and the word batch end in no product.
impl<E: ChallengeField> Coprocessor<E> for AdjacentLinkCo<E> {
    type Proof = AdjacentLinkProof<E>;
    type Error = AdjacentLinkError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let mut shape = HiddenShape { sends: 0, products: 0 };
        // A word batch: two values a round over the lane's bit and word variables, and its value.
        let batch = |stride_vars: usize| 2 * stride_vars + 1;
        for g in self.groups() {
            shape.sends += 3 * g.row_vars() + 2 * g.lane_vars + batch(g.stride_vars);
            for &k in &g.hosts {
                let h = &self.hosts[k];
                shape.products += 1 + usize::from(h.chain);
                shape.sends += h.values();
                if let Some(src) = h.other_source() {
                    let lane = if matches!(h.target, StaticTarget::Shift(_)) { 2 * src.lane_vars } else { 0 };
                    shape.sends += lane + batch(src.stride_vars);
                }
            }
        }
        shape
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(AdjacentLinkProof<E>, Vec<Claim<E>>), AdjacentLinkError> {
        let (groups, coins) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let eq_b = eq_table(&coins.tau_b);
        let mut proofs = Vec::with_capacity(groups.len());
        let mut claims = Vec::with_capacity(groups.len());
        for (gi, g) in groups.iter().enumerate() {
            let (gp, cs) = self.prove_group(table, g, gi, &coins, &eq_b, tx);
            proofs.push(gp);
            claims.extend(cs);
        }
        Ok((AdjacentLinkProof { groups: proofs }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &AdjacentLinkProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, AdjacentLinkError> {
        let (groups, coins) = self.bind(layout, &mut PublicHeader::new(t))?;
        if proof.groups.len() != groups.len() {
            return Err(AdjacentLinkError::ProofShape);
        }
        let mut claims = Vec::with_capacity(groups.len());
        for (gi, (g, gp)) in groups.iter().zip(&proof.groups).enumerate() {
            claims.extend(self.verify_group(layout, g, gi, &coins, gp, a, t)?);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinExt192, BinTarget};
    use crate::intmul::MulField;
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
        run_host_in::<BinExt>(lv, shift, chain, words, check).map(|_| ())
    }

    /// [`run_host`] over the challenge field `E`; the link's proof bytes (zero without the link).
    fn run_host_in<E: MulField>(lv: usize, shift: usize, chain: bool, words: Vec<u64>, check: bool) -> Result<usize, String> {
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&words);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target: StaticTarget::Shift(shift), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port], chain }]).unwrap().over::<E>();
        // One true claim of the table's first bit, so the opening has a claim with the link off.
        let anchor = (vec![E::ZERO; layout.bit_vars()], bit::<E>(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"adj");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        // `check = false` is the mutation: the adjacent link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let bytes = proof.as_ref().map_or(0, |p| p.to_bytes().len());
        let proof = proof.map(|p| AdjacentLinkProof::<E>::decode(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"adj");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sv.push_claims([anchor], &mut t).unwrap();
        if let Some(proof) = &proof {
            sv.run(&co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))?;
        Ok(bytes)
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
        assert!(err.contains("ShiftFinal") || err.contains("BatchFinal") || err.contains("Pcs"), "{err}");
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

        // In characteristic 2, `1 + sum_p sel_p == 0` accepts three active ports (`1 + 1 + 1 = 1`),
        // so a chain host with more than two ports is an `AdjacentLinkError::Port`.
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
        run_source_in::<BinExt>(lva, lvb, target, host, src, source, check)
    }

    /// [`run_source`] over the challenge field `E`.
    fn run_source_in<E: MulField>(lva: usize, lvb: usize, target: StaticTarget, host: Vec<u64>, src: Vec<u64>, source: RecordSource, check: bool) -> Result<(), String> {
        let layout = Layout::new(&[("host", lva + 9), ("src", lvb + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&host);
        table[layout.word_range(SegId(1))].copy_from_slice(&src);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(
            &layout,
            vec![AdjacentHost { seg: SegId(0), lane_vars: lva, stride_vars: 9, target, source, record: vec![0, 1, 2], ports: vec![port], chain: false }],
        )
        .unwrap()
        .over::<E>();
        let anchor = (vec![E::ZERO; layout.bit_vars()], bit::<E>(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"static");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::<E>::decode(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"static");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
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

    /// The link over `GF(2^192)` as over `GF(2^320)`: chains, a chain host, strides, reads of
    /// another segment and of one row, public tables, and a group of four hosts are accepted; a lie
    /// in each is refused and opens with the link run by neither side. The proof at three words an
    /// element is three fifths of the one at five.
    #[test]
    fn the_link_runs_over_192_bits_as_over_320() {
        type F = BinExt192;
        let wide = run_host_in::<BinExt>(4, 1, false, chains(4, &[3, 5, 1, 4]), true).unwrap();
        let narrow = run_host_in::<F>(4, 1, false, chains(4, &[3, 5, 1, 4]), true).unwrap();
        // The same counts and shapes; three words an element where the other has five.
        assert!(narrow < wide && 5 * narrow > 3 * wide, "{narrow} against {wide}");
        run_host_in::<F>(3, 1, false, chains(3, &[3, 5]), true).unwrap();
        let mut lie = chains(4, &[3, 5]);
        lie[8 + 2] ^= 1 << 9;
        let err = run_host_in::<F>(4, 1, false, lie.clone(), true).unwrap_err();
        assert!(err.contains("ShiftFinal") || err.contains("BatchFinal") || err.contains("Pcs"), "{err}");
        run_host_in::<F>(4, 1, false, lie, false).unwrap();
        let mut last = chains(3, &[3, 5]);
        last[8 * 7 + 3] = u64::MAX;
        last[8 * 7 + 4] = u64::MAX;
        assert!(run_host_in::<F>(3, 1, false, last, true).is_err());

        // A chain host.
        run_host_in::<F>(4, 1, true, chains(4, &[9]), true).unwrap();
        run_host_in::<F>(3, 1, true, chains(3, &[]), true).unwrap();
        let err = run_host_in::<F>(4, 1, true, chains(4, &[3, 5]), true).expect_err("a second chain");
        assert!(err.contains("ShiftFinal"), "{err}");
        run_host_in::<F>(4, 1, false, chains(4, &[3, 5]), true).unwrap();

        // Strides.
        run_host_in::<F>(4, 3, false, strided(4, 3), true).unwrap();
        let mut lie = strided(4, 3);
        lie[8 * 5 + 6] ^= 1 << 33;
        assert!(run_host_in::<F>(4, 3, false, lie.clone(), true).is_err());
        run_host_in::<F>(4, 3, false, lie, false).unwrap();
        assert!(run_host_in::<F>(4, 4, false, strided(4, 3), true).is_err());

        // Another segment's records, and one row of them.
        for (lva, lvb, target) in [(3, 4, StaticTarget::Shift(5)), (4, 3, StaticTarget::Shift(2)), (4, 3, StaticTarget::Row(6))] {
            let segment = || RecordSource::Segment(StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: 9 });
            let src = source(lvb);
            let host = reader(lva, target, &src);
            run_source_in::<F>(lva, lvb, target, host.clone(), src.clone(), segment(), true).unwrap_or_else(|e| panic!("{target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert!(run_source_in::<F>(lva, lvb, target, lie.clone(), src.clone(), segment(), true).is_err(), "{target:?}: a lie");
            run_source_in::<F>(lva, lvb, target, lie, src.clone(), segment(), false).unwrap();
            let other = match target {
                StaticTarget::Shift(s) => StaticTarget::Shift(s + 1),
                StaticTarget::Row(r) => StaticTarget::Row(r - 1),
            };
            assert!(run_source_in::<F>(lva, lvb, other, host, src, segment(), true).is_err(), "{target:?} read as {other:?}");
        }

        // Public tables.
        for (lva, lvb, rows, target) in [(3, 3, 8, StaticTarget::Shift(0)), (3, 4, 13, StaticTarget::Shift(2)), (4, 3, 7, StaticTarget::Row(6))] {
            let mut src = source(lvb);
            src[8 * rows..].iter_mut().for_each(|w| *w = 0);
            let tbl = PublicTable { lane_vars: lvb, rows: (0..rows).map(|v| src[8 * v..8 * v + 3].to_vec()).collect() };
            let public = RecordSource::Public(std::sync::Arc::new(tbl.clone()));
            let host = reader(lva, target, &src[..8 * rows]);
            run_source_in::<F>(lva, lvb, target, host.clone(), src.clone(), public.clone(), true).unwrap_or_else(|e| panic!("{target:?}: {e}"));
            let mut lie = host.clone();
            lie[8 + 6] ^= 1 << 21;
            assert!(run_source_in::<F>(lva, lvb, target, lie.clone(), src.clone(), public.clone(), true).is_err(), "{target:?}: a lie");
            run_source_in::<F>(lva, lvb, target, lie, src.clone(), public.clone(), false).unwrap();
            // A row that is read, changed in the table: the verifier computes another `N~(rho)`.
            let read = match target {
                StaticTarget::Shift(s) => s,
                StaticTarget::Row(r) => r,
            };
            let mut other = tbl.clone();
            other.rows[read][1] ^= 1;
            let other = RecordSource::Public(std::sync::Arc::new(other));
            assert!(run_source_in::<F>(lva, lvb, target, host, src, other, true).is_err(), "{target:?}: another table");
        }

        // Four hosts of one segment: one group, one claim.
        let (layout, words, hosts) = svm_lanes(3);
        let co = AdjacentLinkCo::new(&layout, hosts).unwrap();
        assert_eq!(group_run_in::<F>(&layout, &words, &co, true).unwrap(), (1, 1));
        for (what, at) in [("chain", 2 * 16 + 5), ("table", 5 * 16 + 8), ("start", 2), ("end", 7 * 16 + 6)] {
            let mut lie = words.clone();
            lie[at] ^= 1 << 40;
            let err = group_run_in::<F>(&layout, &lie, &co, true).expect_err(what);
            assert!(err.contains("ShiftFinal") || err.contains("TableFinal") || err.contains("BatchFinal"), "{what}: {err}");
            group_run_in::<F>(&layout, &lie, &co, false).unwrap_or_else(|e| panic!("{what} without the link: {e}"));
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
        // Check 0 is the shift check's (`ShiftFinal`); 1 is the word batch's, where the lane
        // batch ends.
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
        for i in 0..4 {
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
        for g in &proof.groups {
            log.extend(g.shift_rounds.iter().flatten().copied());
            log.extend(&g.shift_vals);
            log.extend(g.lane_rounds.iter().flatten().copied());
            log.extend(g.batch.rounds.iter().flatten().copied());
            log.push(g.batch.value);
            for s in &g.sources {
                log.extend(s.lane_rounds.iter().flatten().copied());
                log.extend(s.batch.rounds.iter().flatten().copied());
                log.push(s.batch.value);
            }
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


    /// Prove `co` on `table` and verify it (the proof through its bytes); the proof's group count
    /// and the claims it hands the opening.
    fn group_run(layout: &Layout, table: &[u64], co: &AdjacentLinkCo, check: bool) -> Result<(usize, usize), String> {
        group_run_in::<BinExt>(layout, table, co, check)
    }

    /// [`group_run`] over the challenge field `E`.
    fn group_run_in<E: MulField>(layout: &Layout, table: &[u64], co: &AdjacentLinkCo, check: bool) -> Result<(usize, usize), String> {
        let co = &co.clone().over::<E>();
        let anchor = (vec![E::ZERO; layout.bit_vars()], bit::<E>(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"group");
        let mut sp = SlabProver::commit(layout.clone(), table.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        let proof = if check { Some(sp.run(co, &mut XofRng::from_seed([5; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::<E>::decode(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"group");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?.over::<E>();
        sv.push_claims([anchor], &mut t).unwrap();
        let mut out = (0, 0);
        if let Some(proof) = &proof {
            // One claim per group, and one per reduction on another segment.
            out = (proof.groups.len(), proof.groups.iter().map(|g| 1 + g.sources.len()).sum());
            sv.run(co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))?;
        Ok(out)
    }

    /// The svmexec lane's links on one segment of `2^lv` lanes of 16 words: a constant-one word
    /// (0), state in (1..4) and out (4..7), published words (7..10), enables NEXT, FIRST, LAST
    /// (13, 14, 15). Lane `u`'s state out is lane `u + 1`'s state in; its enables and published
    /// words are row `u` of a public instruction table; lane 0 starts in the start state and the
    /// last lane ends in the end state.
    fn svm_lanes(lv: usize) -> (Layout, Vec<u64>, Vec<AdjacentHost>) {
        let (stride, lw) = (10usize, 16usize);
        let layout = Layout::new(&[("lanes", lv + stride)]).unwrap();
        let lanes = 1usize << lv;
        let (one, next, first, last) = (0usize, 13usize, 14usize, 15usize);
        let state_in: Vec<usize> = (1..4).collect();
        let state_out: Vec<usize> = (4..7).collect();
        let public: Vec<usize> = (7..10).collect();
        let mut words = vec![0u64; layout.words()];
        let start = vec![11u64, 22, 33];
        let mut state = start.clone();
        let mut rows = Vec::new();
        for u in 0..lanes {
            let w = &mut words[u * lw..(u + 1) * lw];
            for (i, x) in w.iter_mut().enumerate() {
                *x = 0x9e37_79b9 * (u as u64 + 1) ^ (i as u64) << 17;
            }
            w[one] = 1;
            for (j, &k) in state_in.iter().enumerate() {
                w[k] = state[j];
            }
            state = state.iter().map(|x| x.wrapping_mul(3) ^ u as u64).collect();
            for (j, &k) in state_out.iter().enumerate() {
                w[k] = state[j];
            }
            w[next] = u64::from(u + 1 < lanes);
            w[first] = u64::from(u == 0);
            w[last] = u64::from(u + 1 == lanes);
            rows.push([1, w[next], w[first], w[last]].into_iter().chain(public.iter().map(|&k| w[k])).collect::<Vec<u64>>());
        }
        let seg = SegId(0);
        let host = |target, source, record: Vec<usize>, en: usize, values: &[usize]| AdjacentHost {
            seg,
            lane_vars: lv,
            stride_vars: stride,
            target,
            source,
            record,
            ports: vec![LinkPort { en_word: en, addr_word: None, val_words: [en].iter().chain(values).copied().collect() }],
            chain: false,
        };
        let row = |state: &[u64]| {
            let r: Vec<u64> = [1].into_iter().chain(state.iter().copied()).collect();
            RecordSource::Public(std::sync::Arc::new(PublicTable { lane_vars: 0, rows: vec![r] }))
        };
        let cols = |c: usize| (0..c).collect::<Vec<_>>();
        let own: Vec<usize> = [next, first, last].iter().chain(&public).copied().collect();
        let table = RecordSource::Public(std::sync::Arc::new(PublicTable { lane_vars: lv, rows }));
        let hosts = vec![
            host(StaticTarget::Shift(1), RecordSource::Host, [one].iter().chain(&state_in).copied().collect(), next, &state_out),
            host(StaticTarget::Shift(0), table, cols(1 + own.len()), one, &own),
            host(StaticTarget::Row(0), row(&start), cols(4), first, &state_in),
            host(StaticTarget::Row(0), row(&state), cols(4), last, &state_out),
        ];
        (layout, words, hosts)
    }

    /// The svmexec shape: four hosts on one segment take ONE group (one shift check, one lane
    /// batch, one fold, one claim). A lie in any host's port is refused, and opens with the link
    /// run by neither side; the hiding run accepts the true table and refuses each lie.
    #[test]
    fn four_hosts_on_one_segment_are_one_group() {
        let (layout, words, hosts) = svm_lanes(3);
        let co = AdjacentLinkCo::new(&layout, hosts).unwrap();
        assert_eq!(group_run(&layout, &words, &co, true).unwrap(), (1, 1));
        hidden_run(&layout, &words, &co).unwrap_or_else(|e| panic!("hiding: {e}"));
        // A state word out of lane 2 (the chain host), a published word of lane 5 (the table
        // host), the start state of lane 0 and the end state of the last lane.
        for (what, at) in [("chain", 2 * 16 + 5), ("table", 5 * 16 + 8), ("start", 2), ("end", 7 * 16 + 6)] {
            let mut lie = words.clone();
            lie[at] ^= 1 << 40;
            let err = group_run(&layout, &lie, &co, true).expect_err(what);
            assert!(err.contains("ShiftFinal") || err.contains("TableFinal") || err.contains("BatchFinal"), "{what}: {err}");
            group_run(&layout, &lie, &co, false).unwrap_or_else(|e| panic!("{what} without the link: {e}"));
            assert_eq!(hidden_run(&layout, &lie, &co).unwrap_err(), "prove: Masks", "{what}");
        }
    }

    /// One group of hosts with different port counts and records (`P = 3, 1, 1`, padded to the
    /// group's two port variables; records of 3, 3 and 1 columns read with the link's 3 `gamma`):
    /// a local successor link of three ports, a chain host and a read of one row of the segment
    /// itself, one claim. A lie in any of them is refused, and so is a second chain; the hiding
    /// run agrees. Then a group holding a read of another segment keeps that segment's reduction.
    #[test]
    fn a_group_pads_its_hosts_and_keeps_other_segments_sources() {
        let (lv, lvb, stride, lw) = (3usize, 4usize, 10usize, 16usize);
        let layout = Layout::new(&[("host", lv + stride), ("src", lvb + 9)]).unwrap();
        let lanes = 1usize << lv;
        let mut host = vec![0u64; lw << lv];
        // Record (en, a, b) at words 0, 1, 2; every lane active (one chain from lane 0).
        for u in 0..lanes {
            host[u * lw] = u64::MAX;
            host[u * lw + 1] = 0x100 + u as u64;
            host[u * lw + 2] = 0x5000 ^ (u as u64) << 33;
        }
        // Three successor ports at 3.., 6.., 9..: lane `u` enables port `u % 3`.
        let p3: Vec<LinkPort> = (0..3).map(|p| LinkPort { en_word: 3 + 3 * p, addr_word: None, val_words: vec![3 + 3 * p, 4 + 3 * p, 5 + 3 * p] }).collect();
        // A chain port at 12..: the same successor link, enabled on every lane but the last.
        let chain_port = LinkPort { en_word: 12, addr_word: None, val_words: vec![12, 13, 14] };
        for u in 0..lanes - 1 {
            let (a, b) = (host[(u + 1) * lw + 1], host[(u + 1) * lw + 2]);
            let p = u % 3;
            host[u * lw + 3 + 3 * p..u * lw + 6 + 3 * p].copy_from_slice(&[u64::MAX, a, b]);
            host[u * lw + 12..u * lw + 15].copy_from_slice(&[u64::MAX, a, b]);
        }
        // Row 5 of the host segment read by every lane at word 15 (its `a`), en at word 15 is
        // `a`'s own word: a one-column record `[a]` with the port `[15]`, en bit 0 of `a`.
        let row5 = host[5 * lw + 1];
        assert_eq!(row5 & 1, 1);
        for u in 0..lanes {
            host[u * lw + 15] = row5;
        }
        let src = source(lvb);
        let mut words = vec![0u64; layout.words()];
        let seg_src = StaticSource { seg: SegId(1), lane_vars: lvb, stride_vars: 9 };
        let hosts = vec![
            AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: stride, target: StaticTarget::Shift(1), source: RecordSource::Host, record: vec![0, 1, 2], ports: p3, chain: false },
            AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: stride, target: StaticTarget::Shift(1), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![chain_port], chain: true },
            AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: stride, target: StaticTarget::Row(5), source: RecordSource::Host, record: vec![1], ports: vec![LinkPort { en_word: 15, addr_word: None, val_words: vec![15] }], chain: false },
        ];
        words[layout.word_range(SegId(0))].copy_from_slice(&host);
        words[layout.word_range(SegId(1))].copy_from_slice(&src);
        let co = AdjacentLinkCo::new(&layout, hosts).unwrap();
        assert_eq!(group_run(&layout, &words, &co, true).unwrap(), (1, 1));
        hidden_run(&layout, &words, &co).unwrap_or_else(|e| panic!("hiding: {e}"));
        let base = layout.word_range(SegId(0)).start;
        for (what, at) in [("three ports", 2 * lw + 3 + 3 * 2 + 2), ("chain", 4 * lw + 13), ("row", 6 * lw + 15)] {
            let mut lie = words.clone();
            lie[base + at] ^= 1 << 22;
            let err = group_run(&layout, &lie, &co, true).expect_err(what);
            assert!(err.contains("ShiftFinal") || err.contains("BatchFinal"), "{what}: {err}");
            assert_eq!(hidden_run(&layout, &lie, &co).unwrap_err(), "prove: Masks", "{what}");
        }
        // A second chain (the chain port off at lane 3, before the active lane 4) is refused by the
        // chain host alone.
        let mut gap = words.clone();
        gap[base + 3 * lw + 12] = 0;
        let err = group_run(&layout, &gap, &co, true).expect_err("a second chain");
        assert!(err.contains("ShiftFinal"), "{err}");

        // A host segment whose group holds a read of another segment (lane `u + 2`, or row 9):
        // one group and the source's own reduction, two claims.
        let layout2 = Layout::new(&[("host", lv + 9), ("src", lvb + 9)]).unwrap();
        for target in [StaticTarget::Shift(2), StaticTarget::Row(9)] {
            let rd = reader(lv, target, &src);
            let mut w2 = vec![0u64; layout2.words()];
            w2[layout2.word_range(SegId(0))].copy_from_slice(&rd);
            w2[layout2.word_range(SegId(1))].copy_from_slice(&src);
            let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
            // With it, on the same host segment, the successor link of its record words (0..3
            // are zero: every port off, the zero tuple).
            let reads = vec![
                AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target, source: RecordSource::Segment(seg_src), record: vec![0, 1, 2], ports: vec![port.clone()], chain: false },
                AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target: StaticTarget::Shift(1), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![LinkPort { en_word: 7, addr_word: None, val_words: vec![7, 1, 2] }], chain: false },
            ];
            let co2 = AdjacentLinkCo::new(&layout2, reads).unwrap();
            assert_eq!(group_run(&layout2, &w2, &co2, true).unwrap(), (1, 2), "{target:?}");
            hidden_run(&layout2, &w2, &co2).unwrap_or_else(|e| panic!("{target:?} hiding: {e}"));
            let mut lie = w2.clone();
            lie[layout2.word_range(SegId(0)).start + 8 + 6] ^= 1 << 21;
            assert!(group_run(&layout2, &lie, &co2, true).is_err(), "{target:?}: a lie");
            assert_eq!(hidden_run(&layout2, &lie, &co2).unwrap_err(), "prove: Masks", "{target:?}");
        }
    }

    /// A described link binds its public tables' rows before any challenge: two links that
    /// differ in one word of one row draw different challenges. A bound link absorbs none (its
    /// caller's statement names them).
    #[test]
    fn a_described_link_binds_its_public_rows() {
        let layout = Layout::new(&[("host", 3 + 9)]).unwrap();
        let co = |word: u64, bound: bool| {
            let tbl = PublicTable { lane_vars: 3, rows: vec![vec![1, 2, word]] };
            let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
            let source = RecordSource::Public(std::sync::Arc::new(tbl));
            let h = AdjacentHost { seg: SegId(0), lane_vars: 3, stride_vars: 9, target: StaticTarget::Shift(0), source, record: vec![0, 1, 2], ports: vec![port], chain: false };
            let co = AdjacentLinkCo::new(&layout, vec![h]).unwrap();
            if bound { co.bound() } else { co }
        };
        let tau_b = |co: &AdjacentLinkCo| {
            let mut t = BinTranscript::new(b"bind");
            co.bind(&layout, &mut PublicHeader::new(&mut t)).unwrap().1.tau_b
        };
        assert_ne!(tau_b(&co(7, false)), tau_b(&co(8, false)));
        assert_eq!(tau_b(&co(7, false)), tau_b(&co(7, false)));
        assert_eq!(tau_b(&co(7, true)), tau_b(&co(8, true)));
    }
}
