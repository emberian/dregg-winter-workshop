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
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, LinkPort, PointerLinkCo, SegClaims, bits_point, fold_shared, scaled_lut};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};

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
    /// coordinates per port, then the compressed next record.
    fn values(&self) -> usize {
        2 * self.ports.len() + 1
    }

    /// Values the lane batch ends with, per column: `en` per port, the coordinates per port, the
    /// record.
    fn lane_values(&self) -> usize {
        let (np, nc) = (self.ports.len(), self.cols());
        np + np * nc + nc
    }
}

/// Adjacent links of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkCo {
    pub hosts: Vec<AdjacentHost>,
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
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.u32(self.hosts.len());
        for h in &self.hosts {
            w.rounds(&h.shift_rounds);
            w.u32(h.shift_vals.len());
            w.exts(&h.shift_vals);
            w.rounds(&h.lane_rounds);
            w.u32(h.lane_vals.len());
            w.exts(&h.lane_vals);
            w.rounds(&h.batch.rounds);
            w.ext(h.batch.value);
            match &h.src_batch {
                None => w.u32(0),
                Some(b) => {
                    w.u32(1);
                    w.rounds(&b.rounds);
                    w.ext(b.value);
                }
            }
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let n = r.u32()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let shift_rounds = r.rounds()?;
            let k = r.u32()?;
            let shift_vals = r.exts(k)?;
            let lane_rounds = r.rounds()?;
            let k = r.u32()?;
            let lane_vals = r.exts(k)?;
            let batch = ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? };
            let src_batch = match r.u32()? {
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
        let co = Self { hosts };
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

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Coins, AdjacentLinkError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = vec![self.hosts.len() as u64];
        for h in &self.hosts {
            let (kind, at) = match h.target {
                StaticTarget::Shift(s) => (0u64, s as u64),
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
        let bytes: Vec<u8> = desc.iter().flat_map(|x| x.to_le_bytes()).collect();
        t.absorb(LABEL, &bytes);
        let tau_b = t.challenge_exts(BIT_VARS);
        let gamma = t.challenge_exts(self.hosts.iter().map(AdjacentHost::cols).max().unwrap_or(0));
        let mut coins = Coins { tau_b, gamma, tau: vec![], mu: vec![] };
        for h in &self.hosts {
            coins.tau.push(t.challenge_exts(h.lane_vars));
            coins.mu.push(t.challenge_exts(h.ports.len()));
        }
        Ok(coins)
    }

    /// The shift check's summand without `eq(tau, u)`, on the values in the order of
    /// [`AdjacentHost::values`].
    fn shift_summand(h: &AdjacentHost, coins: &Coins, k: usize, v: &[BinExt]) -> BinExt {
        let np = h.ports.len();
        (0..np).fold(BinExt::ZERO, |acc, p| acc ^ (coins.mu[k][p] * v[p] * (v[np + p] ^ v[2 * np])))
    }

    /// `sum_c gamma_c x_c` of per-column values.
    fn compress(gamma: &[BinExt], xs: &[BinExt]) -> BinExt {
        xs.iter().zip(gamma).fold(BinExt::ZERO, |acc, (&x, &g)| acc ^ (g * x))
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
    fn lane_xy(h: &AdjacentHost, coins: &Coins, g: &[BinExt], v: &[BinExt]) -> (BinExt, BinExt) {
        let (np, nc) = (h.ports.len(), h.cols());
        let gamma = &coins.gamma[..nc];
        let x = (0..np).fold(BinExt::ZERO, |acc, p| {
            acc ^ (g[p] * v[p]) ^ (g[np + p] * Self::compress(gamma, &v[np + p * nc..np + (p + 1) * nc]))
        });
        (x, g[2 * np] * Self::compress(gamma, &v[np + np * nc..]))
    }

    /// The word batch's claims at `rho2`: each column's point over the lane's bit and word
    /// variables, with its value.
    fn word_claims(h: &AdjacentHost, coins: &Coins, rho2: &[BinExt], vals: &[BinExt]) -> SegClaims {
        let wv = h.stride_vars - BIT_VARS;
        let at = |bits: Vec<BinExt>, word: usize| -> Vec<BinExt> { bits.into_iter().chain(bits_point(word, wv)).collect() };
        let zero_bits = vec![BinExt::ZERO; BIT_VARS];
        let mut words: Vec<(Vec<BinExt>, usize)> = h.ports.iter().map(|p| (zero_bits.clone(), p.en_word)).collect();
        for p in &h.ports {
            words.extend(p.val_words.iter().map(|&w| (coins.tau_b.clone(), w)));
        }
        words.extend(h.record.iter().map(|&w| (coins.tau_b.clone(), w)));
        let claims = words.into_iter().zip(vals).map(|((bits, w), &v)| (at(bits, w), v)).collect();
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
    fn host_claims(h: &AdjacentHost, coins: &Coins, rho: &[BinExt], vals: &[BinExt]) -> SegClaims {
        let wv = h.stride_vars - BIT_VARS;
        let at = |bits: Vec<BinExt>, word: usize| -> Vec<BinExt> { bits.into_iter().chain(bits_point(word, wv)).collect() };
        let mut words: Vec<(Vec<BinExt>, usize)> = h.ports.iter().map(|p| (vec![BinExt::ZERO; BIT_VARS], p.en_word)).collect();
        for p in &h.ports {
            words.extend(p.val_words.iter().map(|&w| (coins.tau_b.clone(), w)));
        }
        let claims = words.into_iter().zip(vals).map(|((bits, w), &v)| (at(bits, w), v)).collect();
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims }
    }

    /// A static host's claims on its source at the lane point `point`: every record column.
    fn record_claims(h: &AdjacentHost, coins: &Coins, point: &[BinExt], vals: &[BinExt]) -> SegClaims {
        let src = h.src().expect("a segment source");
        let wv = src.stride_vars - BIT_VARS;
        let claims = h
            .record
            .iter()
            .zip(vals)
            .map(|(&w, &v)| (coins.tau_b.iter().copied().chain(bits_point(w, wv)).collect(), v))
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

    fn prove_static(&self, table: &Bits<'_>, coins: &Coins, eq_b: &[BinExt], k: usize, t: &mut BinTranscript) -> (AdjacentHostProof, Vec<Claim>) {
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
            |v: &[BinExt]| v[0] * Self::shift_summand(h, coins, k, &v[1..]),
            transcript_channel(t.inner_mut(), LABEL_SHIFT, &mut shift_rounds),
        );
        // The host's columns at `rho`, and `N(rho)`.
        let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho);
        let mut shift_vals: Vec<BinExt> = h.ports.iter().map(|p| m[p.en_word << BIT_VARS]).collect();
        for p in &h.ports {
            shift_vals.extend(p.val_words.iter().map(|&wd| word_val(&m, eq_b, wd)));
        }
        let n_rho = fin[1 + 2 * np];
        shift_vals.push(n_rho);
        t.absorb_ext(LABEL_SHIFT_FINALS, &shift_vals);
        let (batch, claim) = PointerLinkCo::prove_batch(table, &Self::host_claims(h, coins, &rho, &shift_vals), Some(m), t);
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
                let (rho2, _) = prove_multivariate_with(
                    vec![st, y],
                    2,
                    |v: &[BinExt]| v[0] * v[1],
                    transcript_channel(t.inner_mut(), LABEL_LANE, &mut rounds),
                );
                let ms = fold_shared(sseg, src.lane_vars + src.stride_vars, src.stride_vars, &rho2);
                (rounds, rho2, ms)
            }
            StaticTarget::Row(r) => {
                let w = &sseg[r * slw..(r + 1) * slw];
                let ms = (0..slw << BIT_VARS).map(|i| BinExt::from_bit(w[i >> BIT_VARS] >> (i & 63) & 1 == 1)).collect();
                (Vec::new(), bits_point(r, src.lane_vars), ms)
            }
        };
        let lane_vals: Vec<BinExt> = h.record.iter().map(|&wd| word_val(&ms, eq_b, wd)).collect();
        t.absorb_ext(LABEL_LANE_FINALS, &lane_vals);
        let (src_batch, sclaim) = PointerLinkCo::prove_batch(table, &Self::record_claims(h, coins, &point, &lane_vals), Some(ms), t);
        (AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch: Some(src_batch) }, vec![claim, sclaim])
    }

    fn verify_static(&self, layout: &Layout, coins: &Coins, k: usize, hp: &AdjacentHostProof, t: &mut BinTranscript) -> Result<Vec<Claim>, AdjacentLinkError> {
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
        let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_SHIFT, BinExt::ZERO, &hp.shift_rounds, h.lane_vars, 3)
            .ok_or(AdjacentLinkError::ProofShape)?;
        let n_rho = hp.shift_vals[np + np * nc];
        let mut v = hp.shift_vals[..np].to_vec();
        v.extend((0..np).map(|p| Self::compress(gamma, &hp.shift_vals[np + p * nc..np + (p + 1) * nc])));
        v.push(n_rho);
        if reduced != eq_eval(&coins.tau[k], &rho) * Self::shift_summand(h, coins, k, &v) {
            return Err(AdjacentLinkError::ShiftFinal);
        }
        t.absorb_ext(LABEL_SHIFT_FINALS, &hp.shift_vals);
        let claim = PointerLinkCo::verify_batch(layout, &Self::host_claims(h, coins, &rho, &hp.shift_vals), &hp.batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        let (src, src_batch) = match (&h.source, h.src(), &hp.src_batch) {
            (RecordSource::Public(tbl), _, _) => {
                let y = Self::public_y(h, tbl, coins, &eq_table(&coins.tau_b));
                if n_rho != Self::public_n(h, tbl, &rho, &y) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                return Ok(vec![claim]);
            }
            (_, Some(src), Some(b)) => (src, b),
            _ => return Err(AdjacentLinkError::ProofShape),
        };
        let point = match h.target {
            StaticTarget::Shift(s) => {
                let (rho2, reduced) = verify_rounds(t.inner_mut(), LABEL_LANE, n_rho, &hp.lane_rounds, src.lane_vars, 2)
                    .ok_or(AdjacentLinkError::ProofShape)?;
                let n = h.lane_vars.max(src.lane_vars);
                if reduced != shift_eval(&pad(&rho, n), &pad(&rho2, n), s) * Self::compress(gamma, &hp.lane_vals) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                rho2
            }
            StaticTarget::Row(r) => {
                if n_rho != Self::compress(gamma, &hp.lane_vals) {
                    return Err(AdjacentLinkError::LaneFinal);
                }
                bits_point(r, src.lane_vars)
            }
        };
        t.absorb_ext(LABEL_LANE_FINALS, &hp.lane_vals);
        let sclaim = PointerLinkCo::verify_batch(layout, &Self::record_claims(h, coins, &point, &hp.lane_vals), src_batch, t)
            .map_err(|_| AdjacentLinkError::BatchFinal)?;
        Ok(vec![claim, sclaim])
    }
}

impl CoProver for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(AdjacentLinkProof, Vec<Claim>), AdjacentLinkError> {
        let coins = self.bind(table.layout, t)?;
        let eq_b = eq_table(&coins.tau_b);
        let mut hosts = Vec::with_capacity(self.hosts.len());
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, h) in self.hosts.iter().enumerate() {
            let Some(shift) = h.local_shift() else {
                let (hp, cs) = self.prove_static(table, &coins, &eq_b, k, t);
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
                }
            }
            let mut shift_rounds = Vec::with_capacity(h.lane_vars);
            let (rho, fin) = prove_multivariate_with(
                tabs,
                3,
                |v: &[BinExt]| v[0] * Self::shift_summand(h, &coins, k, &v[1..]),
                transcript_channel(t.inner_mut(), LABEL_SHIFT, &mut shift_rounds),
            );
            let shift_vals = fin[1..].to_vec();
            t.absorb_ext(LABEL_SHIFT_FINALS, &shift_vals);

            // 2. The lane batch: `X` from the words with one scaled byte table per column.
            let g = Self::powers(t.challenge_ext(), h.values());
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
            }
            let mut lane_rounds = Vec::with_capacity(h.lane_vars);
            let (rho2, _) = prove_multivariate_with(
                vec![eq_table(&rho), x_tab, shift_table(&rho, shift), y_tab],
                2,
                |v: &[BinExt]| (v[0] * v[1]) ^ (v[2] * v[3]),
                transcript_channel(t.inner_mut(), LABEL_LANE, &mut lane_rounds),
            );
            // Every column at `rho2`, from the segment folded at `rho2`.
            let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho2);
            let word_val = |bits: &[BinExt], word: usize| -> BinExt {
                bits.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &e)| acc ^ (e * m[(word << BIT_VARS) | b]))
            };
            let mut lane_vals: Vec<BinExt> = h.ports.iter().map(|p| m[p.en_word << BIT_VARS]).collect();
            for p in &h.ports {
                lane_vals.extend(p.val_words.iter().map(|&wd| word_val(&eq_b, wd)));
            }
            lane_vals.extend(h.record.iter().map(|&wd| word_val(&eq_b, wd)));
            t.absorb_ext(LABEL_LANE_FINALS, &lane_vals);

            // 3. The word batch.
            let g_claims = Self::word_claims(h, &coins, &rho2, &lane_vals);
            let (batch, claim) = PointerLinkCo::prove_batch(table, &g_claims, Some(m), t);
            claims.push(claim);
            hosts.push(AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch, src_batch: None });
        }
        Ok((AdjacentLinkProof { hosts }, claims))
    }
}

impl CoVerifier for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn verify(&self, layout: &Layout, proof: &AdjacentLinkProof, t: &mut BinTranscript) -> Result<Vec<Claim>, AdjacentLinkError> {
        let coins = self.bind(layout, t)?;
        if proof.hosts.len() != self.hosts.len() {
            return Err(AdjacentLinkError::ProofShape);
        }
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, (h, hp)) in self.hosts.iter().zip(&proof.hosts).enumerate() {
            let Some(shift) = h.local_shift() else {
                claims.extend(self.verify_static(layout, &coins, k, hp, t)?);
                continue;
            };
            if hp.shift_vals.len() != h.values() || hp.lane_vals.len() != h.lane_values() || hp.src_batch.is_some() {
                return Err(AdjacentLinkError::ProofShape);
            }
            let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_SHIFT, BinExt::ZERO, &hp.shift_rounds, h.lane_vars, 3)
                .ok_or(AdjacentLinkError::ProofShape)?;
            if reduced != eq_eval(&coins.tau[k], &rho) * Self::shift_summand(h, &coins, k, &hp.shift_vals) {
                return Err(AdjacentLinkError::ShiftFinal);
            }
            t.absorb_ext(LABEL_SHIFT_FINALS, &hp.shift_vals);
            let g = Self::powers(t.challenge_ext(), h.values());
            let claimed = g.iter().zip(&hp.shift_vals).fold(BinExt::ZERO, |acc, (&gi, &v)| acc ^ (gi * v));
            let (rho2, reduced) = verify_rounds(t.inner_mut(), LABEL_LANE, claimed, &hp.lane_rounds, h.lane_vars, 2)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let (x, y) = Self::lane_xy(h, &coins, &g, &hp.lane_vals);
            if reduced != (eq_eval(&rho, &rho2) * x) ^ (shift_eval(&rho, &rho2, shift) * y) {
                return Err(AdjacentLinkError::LaneFinal);
            }
            t.absorb_ext(LABEL_LANE_FINALS, &hp.lane_vals);
            let g_claims = Self::word_claims(h, &coins, &rho2, &hp.lane_vals);
            let claim = PointerLinkCo::verify_batch(layout, &g_claims, &hp.batch, t).map_err(|_| AdjacentLinkError::BatchFinal)?;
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
        t.absorb(b"seed", &rng.next_u64().to_le_bytes());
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
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&words);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, target: StaticTarget::Shift(shift), source: RecordSource::Host, record: vec![0, 1, 2], ports: vec![port] }]).unwrap();
        // One true claim of the table's first bit, so the opening has a claim with the link off.
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"adj");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()]).unwrap();
        // `check = false` is the mutation: the adjacent link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"adj");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor]).unwrap();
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
            vec![AdjacentHost { seg: SegId(0), lane_vars: lva, stride_vars: 9, target, source, record: vec![0, 1, 2], ports: vec![port] }],
        )
        .unwrap();
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"static");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()]).unwrap();
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"static");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor]).unwrap();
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
}
