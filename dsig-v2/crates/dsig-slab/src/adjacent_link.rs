//! Adjacent link ([`AdjacentLinkCo`]): a port of a lane equals the record of the lane `shift` rows
//! later in the same segment (the *next* lane for `shift = 1`), with nothing committed beside the
//! table. A static link: the target row is a fixed function of the port's own row.
//!
//! A *host* ([`AdjacentHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words
//! (`(lane << stride_vars) | (word << 6) | b`), with a *record*: `C` word indices of a lane. A port
//! ([`LinkPort`] with no address) has an `en` word and `C` value words. It is enabled when bit 0 of
//! its `en` word is 1, and then claims that its values are the record of the next lane: for lane
//! `u`, the words `record_c` of lane `u + s` (`s = shift`; below, `s = 1` unless said). Past the
//! last lane there is no lane, so an enabled port there is false (its values would have to be the empty record, the zero tuple, and the semantic
//! zkVM's call record has `en = !0`). Where a port is disabled the next lane is anything: it starts
//! another chain, or it is padding. This is the semantic zkVM's adjacent call: a self-call answered
//! by the next row of the same region, one chain of rows per loop.
//!
//! Protocol, after the commitment. Challenges `tau_b` (6 bit variables) and `gamma_c` compress a
//! tuple of words to `V = sum_c gamma_c x_c,tau` with `x_tau = sum_b eq(tau_b, b) x_b`; per host
//! a row point `tau` and per port a weight `mu_p`. Write `en_p(u)` for bit 0 of the port's `en`
//! word, `P_pc(u)` for its value words compressed, `A_c(u)` for the record compressed and
//! `N_c(u) = A_c(u + 1)` (`0` at the last lane).
//!
//! 1. *Shift check*, degree 3 over the lane variables:
//!    `sum_u eq(tau, u) sum_p mu_p en_p(u) (P_p(u) + N(u)) = 0`, with the columns compressed
//!    first: `P_p = sum_c gamma_c P_pc`, `N = sum_c gamma_c N_c` (`N_c(u) = A_c(u + s)`, `0` past
//!    the last lane). The summand is the per-column one (`sum_c gamma_c (P_pc + N_c)`), summed over
//!    `2 P + 2` tables instead of `1 + P + P C + C`. It ends at `rho`; the prover sends
//!    `en_p(rho)`, `P_p(rho)` and `N(rho)`.
//! 2. *Lane batch*, degree 2 over the lane variables. With `beta` and `g_i = beta^i` over those
//!    values in order, `N(rho) = sum_v S_s(rho, v) A(v)` with `S_s(rho, v) = eq(rho, v - s)` the
//!    shift relation, so
//!    `sum_u [eq(rho, u) (sum_p g en_p(u) + sum_p g P_p(u)) + S_s(rho, u) g A(u)] = sum_i g_i v_i`.
//!    It ends at `rho2`; the prover sends every column at `rho2`, and the verifier recombines them
//!    with `gamma` and checks the last round against `eq(rho, rho2) X + S_s~(rho, rho2) Y`
//!    ([`shift_eval`], a carry automaton, `O(lane_vars)`).
//! 3. *Word batch*: the column claims at `rho2` share the lane point, so one degree-2 sum-check
//!    over the lane's bit and word variables reduces them to one claim on the host
//!    ([`PointerLinkCo::prove_batch`]).
//!
//! *One chain* ([`AdjacentHost::chain`], the local successor link only): the host's active lanes
//! are one chain from lane `0`. With `a(v)` bit 0 of the record's first word in lane `v` (its
//! `en`), `E(u) = a(u + 1)` (`0` at the last lane) and `e(u) = sum_p en_p(u)`, the shift check's
//! summand gains `mu' E(u) (1 + e(u))`: an active lane past the first follows a lane with an
//! enabled port, so by the link it is that lane's adjacent callee, and lane `j` is the `j`-th
//! callee of lane `0`. A read of such a host by position is then a read by key (the semantic
//! zkVM's `SOp.peek`); without it a second chain laid out after the first is as valid as the
//! first. The shift check ends with one more value `E(rho)`, which the lane batch reduces with
//! the record (`E(rho) = sum_v S_1(rho, v) a(v)`: one more power of `beta`, one more value at
//! `rho2`, one more word claim). `e` is a sum in characteristic 2: a table with two ports enabled
//! in one lane before an active lane is refused. Lean `PanZk.Zkvm.PortChecks.chain_link_rejects`.
//!
//! *Static links* in general ([`StaticTarget`], [`StaticSource`]): the record may be read in another
//! segment (another region, of `2^mB` lanes), and the target row may be lane `u + s` there or one
//! fixed row `r` for every lane (a broadcast). The shift check is the same, its `N(u)` the
//! compressed target record. Then the prover sends the host's columns at `rho` (`en` per port, every
//! port coordinate) and the verifier compresses them itself, so the host's claims share `rho` and
//! take one word batch with no lane batch. `N(rho)` is reduced on the source: for `Row(r)`, `N` is
//! the record of row `r` (the prover sends its columns, one word batch at the Boolean point `r`); for
//! `Shift(s)`, one degree-2 sum-check over the source's lanes,
//! `sum_v S_s(rho, v) A(v) = N(rho)`, both points padded with zeros to `max(m, mB)` bits (the
//! extension restricted to the smaller cube), ending at `rho2` with
//! `S_s~(rho, rho2) sum_c gamma_c A_c(rho2)`, then one word batch on the source. Two claims per
//! such host instead of one. The local shift (`source = None`, `Shift(s)`) keeps the protocol above.
//!
//! *Public tables* ([`RecordSource::Public`]): the records are the rows of a constant of the
//! program, which nothing commits and the verifier knows. The shift check is the same; the
//! target may also be lane `u` itself (`Shift(0)`). `N(rho)` is then not reduced on a segment:
//! the verifier computes it, `N(rho) = sum_v S_s(rho, v) Y(v)` (or `Y(r)`) with
//! `Y(v) = sum_c gamma_c T_c,tau(v)` from the table's words (one byte-table read per word, the
//! shift relation's table over `max(m, mB)` bits). One claim per such host, on the host. A
//! verifier inside a program would carry `N(rho)` as a claim on a public matrix at a point instead
//! (`dsig-v2/notes/recursion.md`, route C).
//!
//! If the claim is true, every enabled port holds the next lane's record, up to the
//! Schwartz-Zippel errors: of the compression (`6 + C` over `tau_b, gamma`), of the row point and
//! port weights (`lane_vars + P`), and of the three sum-checks (`3 lane_vars`, `2 lane_vars`,
//! `2 (stride_vars)` over `|BinExt| = 2^320`), each per `|BinExt|`. The defect identity is the
//! pointer link's with the pointer `sigma(u) = u + 1` (Lean `PanZk.Zkvm.PortChecks`).

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::prove_multivariate_with;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, LinkPort, PointerLinkCo, SegClaims, bits_point, fold_shared, scaled_lut};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/adjacent-link/v1";
const LABEL_SHIFT: &[u8] = b"dsig-spine/adjacent-link/shift";
const LABEL_SHIFT_FINALS: &[u8] = b"dsig-spine/adjacent-link/shift-finals";
const LABEL_LANE: &[u8] = b"dsig-spine/adjacent-link/lane";
const LABEL_LANE_FINALS: &[u8] = b"dsig-spine/adjacent-link/lane-finals";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdjacentLinkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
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

    /// The stride of the local shift link (`source = None`, `Shift(s)`), which keeps one lane batch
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

    /// Values a static (non-local) host's shift check ends with: `en` per port, every port
    /// coordinate, the compressed target record `N(rho)`.
    fn static_values(&self) -> usize {
        let (np, nc) = (self.ports.len(), self.cols());
        np + np * nc + 1
    }

    /// Values the shift check ends with (and the lane batch weighs): `en` per port, the compressed
    /// coordinates per port, then the compressed next record; for a chain host, then whether the
    /// next lane is active.
    fn values(&self) -> usize {
        2 * self.ports.len() + 1 + usize::from(self.chain)
    }

    /// Values the lane batch ends with, per column: `en` per port, the coordinates per port, the
    /// record; for a chain host, then bit 0 of the record's first word.
    fn lane_values(&self) -> usize {
        let (np, nc) = (self.ports.len(), self.cols());
        np + np * nc + nc + usize::from(self.chain)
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

/// `eq(a, b)` of one variable.
#[inline]
fn eq1(a: BinExt, b: BinExt) -> BinExt {
    (a * b) ^ ((BinExt::ONE ^ a) * (BinExt::ONE ^ b))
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
    tau: Vec<Vec<BinExt>>,
    mu: Vec<Vec<BinExt>>,
}

impl AdjacentLinkCo {
    pub fn new(layout: &Layout, hosts: Vec<AdjacentHost>) -> Result<Self, AdjacentLinkError> {
        let co = Self { hosts, described: true };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), AdjacentLinkError> {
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
        let mut coins = Coins { tau_b, gamma, tau: vec![], mu: vec![] };
        for h in &self.hosts {
            coins.tau.push(t.draw_challenges(h.lane_vars));
            // A chain host's last weight is the chain term's.
            coins.mu.push(t.draw_challenges(h.ports.len() + usize::from(h.chain)));
        }
        Ok(coins)
    }

    /// The shift check's summand without `eq(tau, u)`, on the values in the order of
    /// [`AdjacentHost::values`]: one product of two of them per port, and for a chain host one
    /// more, `E (1 + sum_p en_p)`.
    fn shift_summand<A: Algebra>(a: &mut A, h: &AdjacentHost, coins: &Coins, k: usize, v: &[A::V]) -> A::V {
        let np = h.ports.len();
        let ports = (0..np).fold(A::V::from(BinExt::ZERO), |acc, p| {
            acc + a.mul(v[p].clone(), v[np + p].clone() + v[2 * np].clone()) * coins.mu[k][p]
        });
        if !h.chain {
            return ports;
        }
        let no_port = (0..np).fold(A::V::from(BinExt::ONE), |acc, p| acc + v[p].clone());
        ports + a.mul(v[2 * np + 1].clone(), no_port) * coins.mu[k][np]
    }

    /// `sum_c gamma_c x_c` of per-column values.
    fn compress<V: Val>(gamma: &[BinExt], xs: &[V]) -> V {
        xs.iter().zip(gamma).fold(V::from(BinExt::ZERO), |acc, (x, &g)| acc + x.clone() * g)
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

    /// `(X, Y)` of the lane batch from the per-column values `v` at `rho2` (in the order of
    /// [`AdjacentHost::lane_values`]), compressed with `gamma`.
    fn lane_xy<V: Val>(h: &AdjacentHost, coins: &Coins, g: &[BinExt], v: &[V]) -> (V, V) {
        let (np, nc) = (h.ports.len(), h.cols());
        let gamma = &coins.gamma[..nc];
        let x = (0..np).fold(V::from(BinExt::ZERO), |acc, p| {
            acc + v[p].clone() * g[p] + Self::compress(gamma, &v[np + p * nc..np + (p + 1) * nc]) * g[np + p]
        });
        let rec = np + np * nc;
        let y = Self::compress(gamma, &v[rec..rec + nc]) * g[2 * np];
        if !h.chain {
            return (x, y);
        }
        (x, y + v[rec + nc].clone() * g[2 * np + 1])
    }

    /// The word batch's claims at `rho2`: each column's point over the lane's bit and word
    /// variables, with its value.
    fn word_claims<V: Val>(h: &AdjacentHost, coins: &Coins, rho2: &[BinExt], vals: &[V]) -> SegClaims<V> {
        let wv = h.stride_vars - BIT_VARS;
        let at = |bits: Vec<BinExt>, word: usize| -> Vec<BinExt> { bits.into_iter().chain(bits_point(word, wv)).collect() };
        let zero_bits = vec![BinExt::ZERO; BIT_VARS];
        let mut words: Vec<(Vec<BinExt>, usize)> = h.ports.iter().map(|p| (zero_bits.clone(), p.en_word)).collect();
        for p in &h.ports {
            words.extend(p.val_words.iter().map(|&w| (coins.tau_b.clone(), w)));
        }
        words.extend(h.record.iter().map(|&w| (coins.tau_b.clone(), w)));
        if h.chain {
            words.push((zero_bits, h.record[0]));
        }
        let claims = words.into_iter().zip(vals).map(|((bits, w), v)| (at(bits, w), v.clone())).collect();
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

impl AdjacentLinkCo {
    /// A static host's claims on itself at `rho`: `en` per port (bit 0), then every port coordinate.
    fn host_claims<V: Val>(h: &AdjacentHost, coins: &Coins, rho: &[BinExt], vals: &[V]) -> SegClaims<V> {
        let wv = h.stride_vars - BIT_VARS;
        let at = |bits: Vec<BinExt>, word: usize| -> Vec<BinExt> { bits.into_iter().chain(bits_point(word, wv)).collect() };
        let mut words: Vec<(Vec<BinExt>, usize)> = h.ports.iter().map(|p| (vec![BinExt::ZERO; BIT_VARS], p.en_word)).collect();
        for p in &h.ports {
            words.extend(p.val_words.iter().map(|&w| (coins.tau_b.clone(), w)));
        }
        let claims = words.into_iter().zip(vals).map(|((bits, w), v)| (at(bits, w), v.clone())).collect();
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims }
    }

    /// A static host's claims on its source at the lane point `point`: every record column.
    fn record_claims<V: Val>(h: &AdjacentHost, coins: &Coins, point: &[BinExt], vals: &[V]) -> SegClaims<V> {
        let src = h.src().expect("a segment source");
        let wv = src.stride_vars - BIT_VARS;
        let claims = h
            .record
            .iter()
            .zip(vals)
            .map(|(&w, v)| (coins.tau_b.iter().copied().chain(bits_point(w, wv)).collect(), v.clone()))
            .collect();
        SegClaims { seg: src.seg, vars: src.lane_vars + src.stride_vars, lo: src.stride_vars, shared: point.to_vec(), claims }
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
        let (np, nc) = (h.ports.len(), h.cols());
        let gamma_luts: Vec<_> = coins.gamma[..nc].iter().map(|&g| scaled_lut(eq_b, g)).collect();
        let compressed = |w: &[u64], words: &[usize]| -> BinExt {
            words.iter().zip(&gamma_luts).fold(BinExt::ZERO, |acc, (&x, l)| acc ^ l.eval(w[x]))
        };
        let y: Vec<BinExt> = match (&h.source, h.src()) {
            (RecordSource::Public(tbl), _) => Self::public_y(h, tbl, coins, eq_b),
            (_, Some(src)) => {
                let (sseg, slw) = (table.segment(src.seg), 1usize << (src.stride_vars - BIT_VARS));
                (0..1usize << src.lane_vars).map(|v| compressed(&sseg[v * slw..(v + 1) * slw], &h.record)).collect()
            }
            _ => unreachable!("a source"),
        };

        // 1. The shift check, `N(u)` the compressed target record.
        let mut tabs = vec![vec![BinExt::ZERO; lanes]; 2 + 2 * np];
        tabs[0] = eq_table(&coins.tau[k]);
        for u in 0..lanes {
            let w = &seg[u * lw..(u + 1) * lw];
            for (p, port) in h.ports.iter().enumerate() {
                tabs[1 + p][u] = BinExt::from_bit(w[port.en_word] & 1 == 1);
                tabs[1 + np + p][u] = compressed(w, &port.val_words);
            }
            tabs[1 + 2 * np][u] = match h.target {
                StaticTarget::Shift(s) => y.get(u + s).copied().unwrap_or(BinExt::ZERO),
                StaticTarget::Row(r) => y[r],
            };
        }
        let mut shift_rounds = Vec::with_capacity(h.lane_vars);
        let (rho, fin) = prove_multivariate_with(
            tabs,
            3,
            |v: &[BinExt]| v[0] * Self::shift_summand(&mut Plain, h, coins, k, &v[1..]),
            tx.rounds(LABEL_SHIFT, &mut shift_rounds),
        );
        // The host's columns at `rho`, and `N(rho)`.
        let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho);
        let mut shift_at: Vec<BinExt> = h.ports.iter().map(|p| m[p.en_word << BIT_VARS]).collect();
        for p in &h.ports {
            shift_at.extend(p.val_words.iter().map(|&wd| word_val(&m, eq_b, wd)));
        }
        shift_at.push(fin[1 + 2 * np]);
        let shift_vals = tx.send(LABEL_SHIFT_FINALS, &shift_at);
        let (batch, claim) = PointerLinkCo::prove_batch_in(table, &Self::host_claims(h, coins, &rho, &shift_at), Some(m), tx);
        let Some(src) = h.src() else {
            // A public table: the verifier computes `N(rho)` itself.
            let hp = AdjacentHostProof { shift_rounds, shift_vals, lane_rounds: vec![], lane_vals: vec![], batch, src_batch: None };
            return (hp, vec![claim]);
        };
        let (sseg, slanes, slw) = (table.segment(src.seg), 1usize << src.lane_vars, 1usize << (src.stride_vars - BIT_VARS));

        // 2. `N(rho)` on the source.
        let (lane_rounds, point, ms) = match h.target {
            StaticTarget::Shift(s) => {
                let n = h.lane_vars.max(src.lane_vars);
                let mut st = shift_table(&pad(&rho, n), s);
                st.truncate(slanes);
                let mut rounds = Vec::with_capacity(src.lane_vars);
                let (rho2, _) = prove_multivariate_with(vec![st, y], 2, |v: &[BinExt]| v[0] * v[1], tx.rounds(LABEL_LANE, &mut rounds));
                let ms = fold_shared(sseg, src.lane_vars + src.stride_vars, src.stride_vars, &rho2);
                (rounds, rho2, ms)
            }
            StaticTarget::Row(r) => {
                let w = &sseg[r * slw..(r + 1) * slw];
                let ms = (0..slw << BIT_VARS).map(|i| BinExt::from_bit(w[i >> BIT_VARS] >> (i & 63) & 1 == 1)).collect();
                (Vec::new(), bits_point(r, src.lane_vars), ms)
            }
        };
        let lane_at: Vec<BinExt> = h.record.iter().map(|&wd| word_val(&ms, eq_b, wd)).collect();
        let lane_vals = tx.send(LABEL_LANE_FINALS, &lane_at);
        let (src_batch, sclaim) = PointerLinkCo::prove_batch_in(table, &Self::record_claims(h, coins, &point, &lane_at), Some(ms), tx);
        (AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch: Some(src_batch) }, vec![claim, sclaim])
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
        let (np, nc) = (h.ports.len(), h.cols());
        let row = matches!(h.target, StaticTarget::Row(_));
        let public = matches!(h.source, RecordSource::Public(_));
        let lane_vals = if public { 0 } else { nc };
        if hp.shift_vals.len() != h.static_values()
            || hp.lane_vals.len() != lane_vals
            || ((row || public) && !hp.lane_rounds.is_empty())
            || hp.src_batch.is_some() == public
        {
            return Err(AdjacentLinkError::ProofShape);
        }
        let gamma = &coins.gamma[..nc];
        let (rho, reduced) = hidden::verify_rounds(a, t, LABEL_SHIFT, A::V::from(BinExt::ZERO), &hp.shift_rounds, h.lane_vars, 3)
            .ok_or(AdjacentLinkError::ProofShape)?;
        let sv = a.recv(t, LABEL_SHIFT_FINALS, &hp.shift_vals);
        let n_rho = sv[np + np * nc].clone();
        let mut v = sv[..np].to_vec();
        v.extend((0..np).map(|p| Self::compress(gamma, &sv[np + p * nc..np + (p + 1) * nc])));
        v.push(n_rho.clone());
        let summand = Self::shift_summand(a, h, coins, k, &v);
        if !a.zero(reduced + summand * eq_eval(&coins.tau[k], &rho)) {
            return Err(AdjacentLinkError::ShiftFinal);
        }
        let claim = PointerLinkCo::verify_batch_in(a, layout, &Self::host_claims(h, coins, &rho, &sv), &hp.batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        let (src, src_batch) = match (&h.source, h.src(), &hp.src_batch) {
            (RecordSource::Public(tbl), _, _) => {
                let y = Self::public_y(h, tbl, coins, &eq_table(&coins.tau_b));
                if !a.zero(n_rho + A::V::from(Self::public_n(h, tbl, &rho, &y))) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                return Ok(vec![claim]);
            }
            (_, Some(src), Some(b)) => (src, b),
            _ => return Err(AdjacentLinkError::ProofShape),
        };
        let (point, lv) = match h.target {
            StaticTarget::Shift(s) => {
                let (rho2, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, n_rho, &hp.lane_rounds, src.lane_vars, 2)
                    .ok_or(AdjacentLinkError::ProofShape)?;
                let lv = a.recv(t, LABEL_LANE_FINALS, &hp.lane_vals);
                let n = h.lane_vars.max(src.lane_vars);
                if !a.zero(reduced + Self::compress(gamma, &lv) * shift_eval(&pad(&rho, n), &pad(&rho2, n), s)) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                (rho2, lv)
            }
            StaticTarget::Row(r) => {
                let lv = a.recv(t, LABEL_LANE_FINALS, &hp.lane_vals);
                if !a.zero(n_rho + Self::compress(gamma, &lv)) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                (bits_point(r, src.lane_vars), lv)
            }
        };
        let sclaim = PointerLinkCo::verify_batch_in(a, layout, &Self::record_claims(h, coins, &point, &lv), src_batch, t)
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
/// mode's values. In the hiding mode every round message and every value at `rho`, `rho2` and the
/// batch points is padded, and the one product per port of the shift check's summand
/// (`en_p (P_p + N)`) is a product of hidden values.
impl Coprocessor for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let mut shape = HiddenShape { sends: 0, products: 0 };
        for h in &self.hosts {
            let (np, nc) = (h.ports.len(), h.cols());
            // A word batch: two values a round over the lane's bit and word variables, and its value.
            let batch = |stride_vars: usize| 2 * stride_vars + 1;
            shape.products += np + usize::from(h.chain);
            shape.sends += 3 * h.lane_vars + batch(h.stride_vars);
            shape.sends += match (h.local_shift(), h.src()) {
                (Some(_), _) => h.values() + 2 * h.lane_vars + h.lane_values(),
                (None, None) => h.static_values(),
                (None, Some(src)) => {
                    let lane = if matches!(h.target, StaticTarget::Shift(_)) { 2 * src.lane_vars } else { 0 };
                    h.static_values() + lane + nc + batch(src.stride_vars)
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
            let seg = table.segment(h.seg);
            let (lanes, lw) = (1usize << h.lane_vars, 1usize << (h.stride_vars - BIT_VARS));
            let (np, nc) = (h.ports.len(), h.cols());
            let lane = |u: usize| &seg[u * lw..(u + 1) * lw];

            // 1. The shift check, on the columns compressed with `gamma`.
            let gamma_luts: Vec<_> = coins.gamma[..nc].iter().map(|&g| scaled_lut(&eq_b, g)).collect();
            let compressed = |w: &[u64], words: &[usize]| -> BinExt {
                words.iter().zip(&gamma_luts).fold(BinExt::ZERO, |acc, (&x, l)| acc ^ l.eval(w[x]))
            };
            let mut tabs = vec![vec![BinExt::ZERO; lanes]; 1 + h.values()];
            tabs[0] = eq_table(&coins.tau[k]);
            for u in 0..lanes {
                let w = lane(u);
                for (p, port) in h.ports.iter().enumerate() {
                    tabs[1 + p][u] = BinExt::from_bit(w[port.en_word] & 1 == 1);
                    tabs[1 + np + p][u] = compressed(w, &port.val_words);
                }
                if u + shift < lanes {
                    tabs[1 + 2 * np][u] = compressed(lane(u + shift), &h.record);
                    if h.chain {
                        tabs[2 + 2 * np][u] = BinExt::from_bit(lane(u + shift)[h.record[0]] & 1 == 1);
                    }
                }
            }
            let mut shift_rounds = Vec::with_capacity(h.lane_vars);
            let (rho, fin) = prove_multivariate_with(
                tabs,
                3,
                |v: &[BinExt]| v[0] * Self::shift_summand(&mut Plain, h, &coins, k, &v[1..]),
                tx.rounds(LABEL_SHIFT, &mut shift_rounds),
            );
            let shift_vals = tx.send(LABEL_SHIFT_FINALS, &fin[1..]);

            // 2. The lane batch: `X` from the words with one scaled byte table per column.
            let g = Self::powers(tx.draw_challenge(), h.values());
            let bit0 = |gi: BinExt, word: u64| if word & 1 == 1 { gi } else { BinExt::ZERO };
            let coord_luts: Vec<_> = (0..np * nc).map(|i| scaled_lut(&eq_b, g[np + i / nc] * coins.gamma[i % nc])).collect();
            let rec_luts: Vec<_> = (0..nc).map(|c| scaled_lut(&eq_b, g[2 * np] * coins.gamma[c])).collect();
            let mut x_tab = vec![BinExt::ZERO; lanes];
            let mut y_tab = vec![BinExt::ZERO; lanes];
            for u in 0..lanes {
                let w = lane(u);
                let mut x = BinExt::ZERO;
                for (p, port) in h.ports.iter().enumerate() {
                    x ^= bit0(g[p], w[port.en_word]);
                    for (c, &wd) in port.val_words.iter().enumerate() {
                        x ^= coord_luts[p * nc + c].eval(w[wd]);
                    }
                }
                x_tab[u] = x;
                y_tab[u] = h.record.iter().zip(&rec_luts).fold(BinExt::ZERO, |acc, (&wd, l)| acc ^ l.eval(w[wd]));
                if h.chain {
                    y_tab[u] ^= bit0(g[2 * np + 1], w[h.record[0]]);
                }
            }
            let mut lane_rounds = Vec::with_capacity(h.lane_vars);
            let (rho2, _) = prove_multivariate_with(
                vec![eq_table(&rho), x_tab, shift_table(&rho, shift), y_tab],
                2,
                |v: &[BinExt]| (v[0] * v[1]) ^ (v[2] * v[3]),
                tx.rounds(LABEL_LANE, &mut lane_rounds),
            );
            // Every column at `rho2`, from the segment folded at `rho2`.
            let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho2);
            let mut lane_at: Vec<BinExt> = h.ports.iter().map(|p| m[p.en_word << BIT_VARS]).collect();
            for p in &h.ports {
                lane_at.extend(p.val_words.iter().map(|&wd| word_val(&m, &eq_b, wd)));
            }
            lane_at.extend(h.record.iter().map(|&wd| word_val(&m, &eq_b, wd)));
            if h.chain {
                lane_at.push(m[h.record[0] << BIT_VARS]);
            }
            let lane_vals = tx.send(LABEL_LANE_FINALS, &lane_at);

            // 3. The word batch.
            let g_claims = Self::word_claims(h, &coins, &rho2, &lane_at);
            let (batch, claim) = PointerLinkCo::prove_batch_in(table, &g_claims, Some(m), tx);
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
            let (rho, reduced) = hidden::verify_rounds(a, t, LABEL_SHIFT, A::V::from(BinExt::ZERO), &hp.shift_rounds, h.lane_vars, 3)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let sv = a.recv(t, LABEL_SHIFT_FINALS, &hp.shift_vals);
            let summand = Self::shift_summand(a, h, &coins, k, &sv);
            if !a.zero(reduced + summand * eq_eval(&coins.tau[k], &rho)) {
                return Err(AdjacentLinkError::ShiftFinal);
            }
            let g = Self::powers(t.challenge_ext(), h.values());
            let claimed = g.iter().zip(&sv).fold(A::V::from(BinExt::ZERO), |acc, (&gi, v)| acc + v.clone() * gi);
            let (rho2, reduced) = hidden::verify_rounds(a, t, LABEL_LANE, claimed, &hp.lane_rounds, h.lane_vars, 2)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let lv = a.recv(t, LABEL_LANE_FINALS, &hp.lane_vals);
            let (x, y) = Self::lane_xy(h, &coins, &g, &lv);
            if !a.zero(reduced + x * eq_eval(&rho, &rho2) + y * shift_eval(&rho, &rho2, shift)) {
                return Err(AdjacentLinkError::LaneFinal);
            }
            let g_claims = Self::word_claims(h, &coins, &rho2, &lv);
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
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        // `check = false` is the mutation: the adjacent link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"adj");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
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
        let stride2 = AdjacentHost { seg: SegId(0), lane_vars: 4, stride_vars: 9, target: StaticTarget::Shift(2), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port], chain: true };
        assert_eq!(AdjacentLinkCo::new(&layout, vec![stride2]).unwrap_err(), AdjacentLinkError::Segment);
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
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"static");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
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

    use crate::hidden::harness::{self, Cheat};
    use crate::zk::ZkPcsMode;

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
    fn hidden_run_dropping(layout: &Layout, table: &[u64], co: &AdjacentLinkCo, mode: ZkPcsMode, drop: (Option<usize>, Option<usize>)) -> Result<(usize, usize), String> {
        let cheat = Cheat { prover_drops: drop.0, verifier_drops: drop.1, keeps_false: false };
        let proof = harness::run(layout, table, co, mode, cheat)?;
        Ok((proof.inner.to_bytes().len(), dsig_binfield::BIN_EXT_BYTES * (proof.products.len() + proof.cross.len() + proof.opened.len())))
    }

    fn hidden_run(layout: &Layout, table: &[u64], co: &AdjacentLinkCo, mode: ZkPcsMode) -> Result<(usize, usize), String> {
        hidden_run_dropping(layout, table, co, mode, (None, None))
    }

    /// The one-segment table of a host of `2^lv` lanes.
    fn host_table(lv: usize, words: &[u64]) -> (Layout, Vec<u64>) {
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(words);
        (layout, table)
    }

    fn hidden_local_dropping(lv: usize, shift: usize, words: &[u64], mode: ZkPcsMode, drop: (Option<usize>, Option<usize>)) -> Result<(usize, usize), String> {
        let (layout, table) = host_table(lv, words);
        hidden_run_dropping(&layout, &table, &local_link(&layout, lv, shift), mode, drop)
    }

    fn hidden_local(lv: usize, shift: usize, words: &[u64], mode: ZkPcsMode) -> Result<(usize, usize), String> {
        hidden_local_dropping(lv, shift, words, mode, (None, None))
    }

    /// The link, hiding, on both openings: chains and strides are accepted; the transparent
    /// proof's bytes are the hiding proof's bytes plus three field elements per port.
    #[test]
    fn the_hiding_link_accepts_what_the_transparent_link_accepts() {
        for mode in [ZkPcsMode::Ligero, ZkPcsMode::CosetBaseFold] {
            let (inner, added) = hidden_local(4, 1, &chains(4, &[3, 5, 1, 4]), mode).unwrap_or_else(|e| panic!("{mode:?}: {e}"));
            assert_eq!(added, 3 * dsig_binfield::BIN_EXT_BYTES, "one product, for the one port");
            // The transparent proof of the same table has the same shape.
            let (layout, words) = host_table(4, &chains(4, &[3, 5, 1, 4]));
            let bits = Bits { layout: &layout, words: &words };
            let (plain, _) = local_link(&layout, 4, 1).prove(&bits, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"p")).unwrap();
            assert_eq!(plain.to_bytes().len(), inner);
            hidden_local(3, 1, &chains(3, &[3, 5]), mode).unwrap();
            hidden_local(4, 3, &strided(4, 3), mode).unwrap();
        }
    }

    /// A chain host, hiding: one chain is accepted with one more product than the link's (the
    /// chain term's); a second chain is refused by the honest prover, at the opening when the
    /// prover ignores the shift check, and accepted when both parties drop that check.
    #[test]
    fn the_hiding_chain_host_refuses_a_second_chain() {
        for mode in [ZkPcsMode::Ligero, ZkPcsMode::CosetBaseFold] {
            let (layout, table) = host_table(4, &chains(4, &[9]));
            let (_, added) = hidden_run(&layout, &table, &host_link(&layout, 4, 1, true), mode).unwrap_or_else(|e| panic!("{mode:?}: {e}"));
            assert_eq!(added, 6 * dsig_binfield::BIN_EXT_BYTES, "two products: the port's and the chain term's");
            let (layout, table) = host_table(4, &chains(4, &[3, 5]));
            let co = host_link(&layout, 4, 1, true);
            assert_eq!(hidden_run(&layout, &table, &co, mode).unwrap_err(), "prove: Masks", "{mode:?}");
            let cheat = hidden_run_dropping(&layout, &table, &co, mode, (Some(0), None)).unwrap_err();
            assert!(cheat.starts_with("finish: "), "{mode:?}: {cheat}");
            hidden_run_dropping(&layout, &table, &co, mode, (Some(0), Some(0))).unwrap_or_else(|e| panic!("{mode:?}: without the shift check: {e}"));
            hidden_run(&layout, &table, &host_link(&layout, 4, 1, false), mode).unwrap_or_else(|e| panic!("{mode:?}: without the chain term: {e}"));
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
        for mode in [ZkPcsMode::Ligero, ZkPcsMode::CosetBaseFold] {
            for (lv, shift, words) in [(4, 1, &lie), (3, 1, &last), (4, 4, &strided(4, 3))] {
                let honest = hidden_local(lv, shift, words, mode).unwrap_err();
                assert_eq!(honest, "prove: Masks", "{mode:?}");
                let cheat = hidden_local_dropping(lv, shift, words, mode, (shift_check, None)).unwrap_err();
                assert!(cheat.starts_with("finish: "), "{mode:?}: {cheat}");
                hidden_local_dropping(lv, shift, words, mode, (shift_check, shift_check))
                    .unwrap_or_else(|e| panic!("{mode:?}: the lie without the shift check: {e}"));
                // A prover that makes every check on the false table and goes on: the verifier refuses.
                let (layout, table) = host_table(lv, words);
                harness::false_checks_are_refused(&layout, &table, &local_link(&layout, lv, shift), mode)
                    .unwrap_or_else(|e| panic!("{mode:?}: {e}"));
            }
        }
        // A true table: a prover that drops a check the verifier makes is refused whichever check
        // it is (the two parties' queries differ), and accepted when both drop it.
        for i in 0..5 {
            let words = chains(3, &[3, 5]);
            let one_sided = hidden_local_dropping(3, 1, &words, ZkPcsMode::Ligero, (Some(i), None)).unwrap_err();
            assert!(one_sided.starts_with("finish: "), "check {i}: {one_sided}");
            hidden_local_dropping(3, 1, &words, ZkPcsMode::Ligero, (Some(i), Some(i))).unwrap();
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
            hidden_run(&layout, &table, &AdjacentLinkCo::new(&layout, vec![h]).unwrap(), ZkPcsMode::Ligero)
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
}
