//! The zero-knowledge variant of Twist for one-bit address digits (`notes/twist.md`, section 8).
//!
//! # Columns
//!
//! Every committed column `C` of section 3 gets one more variable, the blinding variable `b`,
//! as its **last** coordinate: `C'(x, 0) = C(x)` is the column, `C'(x, 1)` is uniform bits that
//! no relation reads ([`ZkWitness::blind`]). Every [`ColumnClaim`] this module returns is a claim
//! on `C'`, so its point has `params.column_vars(column) + 1` coordinates, the last one `b`.
//! Only one-bit digits (`d = log_k`) are supported: an address digit column is the address bit
//! column `ra_i'` or `wa_i'` (`log_t + 1` variables), and the word columns `rv'`, `wv'`, `inc'`
//! have `6 + log_t + 1`.
//!
//! # Protocol (section 8.2)
//!
//! 1. `r' in E^tau`, `g`. Nothing is sent.
//! 2. First masked sum-check over `(k, j, b)`, `log_k + log_t + 1` rounds, claimed sum 0, of
//!    `(1 + b) eq(r', j) [ (prod_i RA_i' + g prod_i WA_i') Val' + Z_0(k) (rv'^ + g (wv'^ + inc'^)) ]`
//!    with `RA_i'(k_i, j, b) = 1 + k_i + ra_i'(j, b)` and `Z_0(k) = prod_i (1 + k_i)`. The prover
//!    then sends `RA_i'`, `WA_i'`, the three words and `v = Val'~` at `(r_addr, r_cycle, b*)`.
//! 3. `Val'(k, j, 0) = Init(k) + sum_{j' < j} wa(k, j') inc(j')` is the memory, and
//!    `Val'(k, j, 1) = Init(k) + sum_{j' < j} inc'^(j', 1)` (the increment column's blinding word).
//! 4. Second masked sum-check over `(j', beta)`, claimed sum `v + Init~(r_addr)`, of
//!    `eq(b*, beta) LT~(j', r_cycle) inc'^(j', beta) [ (1 + beta) prod_i WA_i'(r_addr_i, j', beta) + beta ]`;
//!    the prover sends `WA_i'` and `inc'^` at `(r_2, beta*)`.
//! 5. Masked lane reduction of the four word claims to one lane point `l`.
//!
//! Each sum-check is [`zk_sumcheck`]'s, with the round degrees of [`mask_degrees`].
//!
//! # What the caller must do
//!
//! * Commit the three masks of [`mask_degrees`] (hiding, opened by linear queries, e.g.
//!   `dsig_binfield::zk_masks`) and the blinded columns, and absorb both commitments into the
//!   transcript **before** calling [`prove_zk`] / [`verify_zk`]: the masked sum-checks are sound
//!   only if the masks are bound before their `rho` is drawn.
//! * Discharge the three returned [`MaskQueries`] against the mask commitment. [`verify_zk`]
//!   alone is not sound: a prover that picks its mask values after the rounds passes it with any
//!   trace (test `regression_adaptive_mask_is_caught_only_by_the_mask_queries`).
//! * Open every returned [`ColumnClaim`] with a hiding opening (`dsig_binfield::zk_bitpcs`).
//!
//! # Hiding and the span check (section 8.3)
//!
//! The values this module reveals about a column's blinding bits beyond what the caller's
//! openings of its claims reveal are those in `v`: its blinding part is `b* N` with
//! `N = sum_j' inc'^(j', 1) LT~(j', r_cycle)`. For lane `u` of `inc`, the revealed functionals of
//! its `T` blinding bits are therefore `eq(r_cycle, .)` and `eq(r_2, .)` (the openings of the two
//! `inc` claims, and the words `inc'^` sent in steps 2 and 4, which are functions of the opened
//! lanes) and `LT~(., r_cycle)` (through `v`). The prover computes the `GF(2)`-rank of the `T`
//! vectors `(eq(r_cycle, j), eq(r_2, j), LT~(j, r_cycle))` of `GF(2)^960` and refuses with
//! [`TwistError::BlindingSpan`] unless it is 960 and `b*`, `beta*` are nonzero. Address bit
//! columns and `rv`, `wv` reveal nothing here beyond their opened lanes; their span condition is
//! the caller's opening's (for `wa`, which has two claims, jointly over both points).

use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::sumcheck::{bind, line_round_evals};

use crate::params::{ColumnClaim, ColumnId, Init, LANE_VARS, TwistError, TwistParams};
use crate::protocol::{AddressRound, WORD_CLAIMS, address_round_sums, bind_statement, lane_sums, scale_by_bit, word_of_lanes};
use crate::sumcheck::{E, eq_points, lane_weight, lt_points, lt_table_first_boolean, lt_table_second_boolean};
use crate::witness::TwistWitness;

const LABEL_FIRST: &[u8] = b"twist-zk/first-round";
const LABEL_SECOND: &[u8] = b"twist-zk/second-round";
const LABEL_LANES: &[u8] = b"twist-zk/lane-round";

/// Rank the increment column's blinding functionals must reach: three `GF(2^320)` values.
pub const INC_SPAN_RANK: usize = 3 * 320;

/// The trace columns and their blinding halves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkWitness {
    /// The `b = 0` half: the trace.
    pub data: TwistWitness,
    /// The `b = 1` half, in the layout of [`TwistWitness`]: bit `i` of `blind.ra[j]` is the
    /// blinding bit of `ra_i'` at cycle `j`, likewise `blind.wa`; `blind.rv[j]`, `blind.wv[j]`,
    /// `blind.inc[j]` are the blinding words of the word columns at cycle `j`. It is not a trace:
    /// no relation reads it. The caller draws it uniformly and keeps it in its committed table.
    pub blind: TwistWitness,
}

impl ZkWitness {
    /// `data` with uniform blinding halves from `next_u64` (for tests; a real caller takes them
    /// from its committed table).
    pub fn random(params: &TwistParams, data: TwistWitness, mut next_u64: impl FnMut() -> u64) -> Self {
        let t = data.ra.len();
        let addr_mask = (1u64 << params.log_k) - 1;
        let mut addrs = |n: usize| (0..n).map(|_| (next_u64() & addr_mask) as u32).collect::<Vec<_>>();
        let (ra, wa) = (addrs(t), addrs(t));
        let mut words = |n: usize| (0..n).map(|_| next_u64()).collect::<Vec<_>>();
        let blind = TwistWitness { ra, wa, rv: words(t), wv: words(t), inc: words(t) };
        Self { data, blind }
    }

    fn check(&self, params: &TwistParams) -> Result<(), TwistError> {
        self.data.check(params)?;
        self.blind.check(params)
    }
}

/// The round degrees of the three masked sum-checks; the caller's masks must have exactly these
/// (`Char2Mask::random(&mask_degrees(params)[i], ..)`).
///
/// 1. `log_k` address rounds of degree 2 (`RA'` or `WA'` times `Val'`, each linear in an address
///    bit; `Z_0` linear), then `log_t` cycle rounds and the `b` round of degree `d + 2` (`eq` or
///    `1 + b`, `d` digit factors, `Val'`).
/// 2. `log_t` cycle rounds of degree `d + 2` (`LT~`, `inc'`, `d` digit factors) and the `beta`
///    round of degree `d + 3` (`eq(b*, beta)`, `inc'`, `1 + beta`, `d` digit factors).
/// 3. Six lane rounds of degree 2.
pub fn mask_degrees(params: &TwistParams) -> [Vec<usize>; 3] {
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let mut first = vec![2; kappa];
    first.extend(vec![d + 2; tau + 1]);
    let mut second = vec![d + 2; tau];
    second.push(d + 3);
    [first, second, vec![2; LANE_VARS]]
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTwistProof {
    /// The first sum-check, over `(k, j, b)`.
    pub first: ZkSumcheckProof,
    /// `RA_i'(r_addr_i, r_cycle, b*) = 1 + r_addr_i + ra_i'~(r_cycle, b*)` per digit.
    pub ra_evals: Vec<BinExt>,
    /// `WA_i'(r_addr_i, r_cycle, b*)` per digit.
    pub wa_evals: Vec<BinExt>,
    /// `rv'^`, `wv'^`, `inc'^` at `(r_cycle, b*)`.
    pub word_evals: [BinExt; 3],
    /// `v = Val'~(r_addr, r_cycle, b*)`.
    pub val_eval: BinExt,
    /// The second sum-check, over `(j', beta)`.
    pub second: ZkSumcheckProof,
    /// `WA_i'(r_addr_i, r_2, beta*)` per digit.
    pub wa_evals2: Vec<BinExt>,
    /// `inc'^(r_2, beta*)`.
    pub inc_eval2: BinExt,
    /// The lane reduction.
    pub lanes: ZkSumcheckProof,
    /// The four word claims' multilinear values at the lane point.
    pub lane_evals: Vec<BinExt>,
    /// Only ever set by the `free_init` test variant.
    pub(crate) weak_init_eval: Option<BinExt>,
}

impl ZkTwistProof {
    fn shape_ok(&self, params: &TwistParams) -> bool {
        let degrees = mask_degrees(params);
        let d = params.d();
        let zk_ok = |p: &ZkSumcheckProof, degs: &[usize]| {
            p.rounds.len() == degs.len()
                && p.mask_evals.len() == degs.len()
                && p.rounds.iter().zip(degs).all(|(m, &deg)| m.len() == deg)
        };
        zk_ok(&self.first, &degrees[0])
            && zk_ok(&self.second, &degrees[1])
            && zk_ok(&self.lanes, &degrees[2])
            && self.ra_evals.len() == d
            && self.wa_evals.len() == d
            && self.wa_evals2.len() == d
            && self.lane_evals.len() == WORD_CLAIMS
    }

    fn elements(&self) -> Vec<E> {
        let zk = |p: &ZkSumcheckProof, out: &mut Vec<E>| {
            out.push(p.mask_sum);
            out.extend(p.rounds.iter().flatten());
            out.extend(&p.mask_evals);
        };
        let mut out = Vec::new();
        zk(&self.first, &mut out);
        out.extend(&self.ra_evals);
        out.extend(&self.wa_evals);
        out.extend(self.word_evals);
        out.push(self.val_eval);
        zk(&self.second, &mut out);
        out.extend(&self.wa_evals2);
        out.push(self.inc_eval2);
        zk(&self.lanes, &mut out);
        out.extend(&self.lane_evals);
        out
    }

    /// The proof as a string of field elements; its shape is fixed by the parameters.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.elements().iter().flat_map(|e| e.to_bytes()).collect()
    }

    pub fn from_bytes(params: &TwistParams, bytes: &[u8]) -> Option<Self> {
        if !bytes.len().is_multiple_of(BIN_EXT_BYTES) {
            return None;
        }
        let mut r = Reader(bytes.chunks_exact(BIN_EXT_BYTES).map(|c| E::from_bytes(c.try_into().expect("chunk width"))).collect::<Vec<_>>().into_iter());
        let degrees = mask_degrees(params);
        let d = params.d();
        let first = r.zk(&degrees[0])?;
        let ra_evals = r.take(d)?;
        let wa_evals = r.take(d)?;
        let word_evals: [E; 3] = r.take(3)?.try_into().ok()?;
        let val_eval = r.take(1)?[0];
        let second = r.zk(&degrees[1])?;
        let wa_evals2 = r.take(d)?;
        let inc_eval2 = r.take(1)?[0];
        let lanes = r.zk(&degrees[2])?;
        let lane_evals = r.take(WORD_CLAIMS)?;
        if r.0.next().is_some() {
            return None;
        }
        Some(Self {
            first,
            ra_evals,
            wa_evals,
            word_evals,
            val_eval,
            second,
            wa_evals2,
            inc_eval2,
            lanes,
            lane_evals,
            weak_init_eval: None,
        })
    }
}

/// Field elements read off in order.
struct Reader(std::vec::IntoIter<E>);

impl Reader {
    fn take(&mut self, n: usize) -> Option<Vec<E>> {
        (0..n).map(|_| self.0.next()).collect()
    }

    fn zk(&mut self, degrees: &[usize]) -> Option<ZkSumcheckProof> {
        let mask_sum = self.take(1)?[0];
        let rounds = degrees.iter().map(|&deg| self.take(deg)).collect::<Option<_>>()?;
        Some(ZkSumcheckProof { mask_sum, rounds, mask_evals: self.take(degrees.len())? })
    }
}

/// Which checks are in force. [`ZkMode::SOUND`] is the protocol; every other value drops exactly
/// one check, so the tests can show what each is for (as `protocol::Mode` does for the plain
/// protocol).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ZkMode {
    /// Leave identity (R) (the `ra' Val'` and `Z_0 rv'` terms) out of the first sum-check.
    pub drop_read: bool,
    /// Leave identity (W) (the `wa' Val'` and `Z_0 (wv' + inc')` terms) out of the first sum-check.
    pub drop_write: bool,
    /// Take `Init~(r_addr)` from the proof instead of from the verifier's memory image.
    pub free_init: bool,
    /// Use `j' > j` in place of `j' < j` when summing increments.
    pub swap_lt: bool,
}

impl ZkMode {
    pub(crate) const SOUND: Self = Self { drop_read: false, drop_write: false, free_init: false, swap_lt: false };
}

/// Dishonest prover behaviours, for the falsifiers. The verifier never sees this; [`prove_zk`] always
/// runs with [`Cheat::HONEST`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Cheat {
    /// Run the first sum-check on the claim 0 whatever the columns sum to: shift round `k` by
    /// `delta_k X` and move the last mask value so the verifier's reduced claim is the true final
    /// value (the adaptive cheater of `zk_sumcheck`). Only the mask queries catch it.
    pub adaptive_first: bool,
    /// Run the sum-checks honestly on the stated claims, then send the read word at
    /// `(r_cycle, b*)` and the `rv` lane value that make the verifier's final checks pass. Only
    /// the claim openings catch it.
    pub forge_finals: bool,
}

impl Cheat {
    pub(crate) const HONEST: Self = Self { adaptive_first: false, forge_finals: false };
}

/// Prove that the columns of `witness.data` are a consistent trace on `init`, in zero knowledge.
///
/// The caller must have absorbed its commitments to the blinded columns and to `masks` into `t`;
/// `masks[i]` must have the degrees `mask_degrees(params)[i]` and be uniform for the transcript to
/// hide the witness. Returns the proof, the claims on the blinded columns (the last coordinate of
/// each point is `b`), and the queries the caller must open on its mask commitment.
pub fn prove_zk(
    params: &TwistParams,
    init: &Init,
    witness: &ZkWitness,
    masks: &[Char2Mask; 3],
    t: &mut BinTranscript,
) -> Result<(ZkTwistProof, Vec<ColumnClaim>, [MaskQueries; 3]), TwistError> {
    let (proof, claims, queries, _) = prove_zk_core(params, init, init, witness, masks, t, ZkMode::SOUND, Cheat::HONEST)?;
    Ok((proof, claims, queries))
}

/// Check a [`ZkTwistProof`]. The caller must have absorbed the same commitments into `t` as the
/// prover, and must open every returned claim on the blinded columns and every returned mask
/// query on the mask commitment; the trace is consistent only if all of those verify.
#[must_use = "returned column claims and mask queries must be discharged against the hiding commitments"]
pub fn verify_zk(
    params: &TwistParams,
    init: &Init,
    proof: &ZkTwistProof,
    t: &mut BinTranscript,
) -> Result<(Vec<ColumnClaim>, [MaskQueries; 3]), TwistError> {
    verify_zk_mode(params, init, proof, t, ZkMode::SOUND)
}

fn check_params(params: &TwistParams) -> Result<(), TwistError> {
    params.check()?;
    if params.d() != params.log_k || !params.wide_columns().is_empty() {
        return Err(TwistError::Params("zero-knowledge Twist supports one-bit digits only (d = log_k)"));
    }
    Ok(())
}

fn bind_zk_statement(params: &TwistParams, init: &Init, t: &mut BinTranscript) {
    t.absorb(b"twist/variant", b"zero-knowledge, one-bit digits");
    bind_statement(params, init, t);
}

/// The batching weights of identities (R) and (W).
fn weights(mode: ZkMode, g: E) -> (E, E) {
    (if mode.drop_read { E::ZERO } else { E::ONE }, if mode.drop_write { E::ZERO } else { g })
}

fn product(xs: &[E]) -> E {
    xs.iter().fold(E::ONE, |a, &x| a * x)
}

/// The value the verifier checks the first sum-check's reduced claim against.
struct FirstFinal<'a> {
    pre: E,
    z0: E,
    read: E,
    write: E,
    ra: &'a [E],
    wa: &'a [E],
    words: [E; 3],
    val: E,
}

impl FirstFinal<'_> {
    fn value(&self) -> E {
        let rw = self.read * product(self.ra) + self.write * product(self.wa);
        self.pre * (rw * self.val + self.z0 * (self.read * self.words[0] + self.write * (self.words[1] + self.words[2])))
    }
}

/// The points the sum-checks end at.
struct ZkPoints {
    r_addr: Vec<E>,
    r_cycle: Vec<E>,
    b_star: E,
    r2: Vec<E>,
    beta_star: E,
    lane: Vec<E>,
}

fn zk_claims(params: &TwistParams, pts: &ZkPoints, proof: &ZkTwistProof) -> Vec<ColumnClaim> {
    let at = |y: &[E], b: E| [y, &[b]].concat();
    let (c1, c2) = (at(&pts.r_cycle, pts.b_star), at(&pts.r2, pts.beta_star));
    let mut claims = Vec::new();
    for i in 0..params.d() {
        // `A'(x, y, b) = 1 + x + a'~(y, b)` for the address bit column `a'`.
        let off = E::ONE + pts.r_addr[i];
        claims.push(ColumnClaim { column: ColumnId::Ra(i), point: c1.clone(), value: proof.ra_evals[i] + off });
        claims.push(ColumnClaim { column: ColumnId::Wa(i), point: c1.clone(), value: proof.wa_evals[i] + off });
        claims.push(ColumnClaim { column: ColumnId::Wa(i), point: c2.clone(), value: proof.wa_evals2[i] + off });
    }
    let words = [(ColumnId::Rv, &c1), (ColumnId::Wv, &c1), (ColumnId::Inc, &c1), (ColumnId::Inc, &c2)];
    for ((column, y), &value) in words.into_iter().zip(&proof.lane_evals) {
        claims.push(ColumnClaim { column, point: [&pts.lane[..], &y[..]].concat(), value });
    }
    claims
}

fn queries(proof: &ZkSumcheckProof, point: &[E]) -> MaskQueries {
    MaskQueries { point: point.to_vec(), evals: proof.mask_evals.clone() }
}

/// The witness round polynomials (all node evaluations) of the three sum-checks, recorded by the
/// prover for the simulator test.
pub(crate) type WitnessRounds = [Vec<Vec<E>>; 3];

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_zk_core(
    params: &TwistParams,
    init: &Init,
    stated: &Init,
    w: &ZkWitness,
    masks: &[Char2Mask; 3],
    t: &mut BinTranscript,
    mode: ZkMode,
    cheat: Cheat,
) -> Result<(ZkTwistProof, Vec<ColumnClaim>, [MaskQueries; 3], WitnessRounds), TwistError> {
    check_params(params)?;
    init.check(params)?;
    stated.check(params)?;
    w.check(params)?;
    let degrees = mask_degrees(params);
    for (mask, degs) in masks.iter().zip(&degrees) {
        if !mask.polys.iter().map(|p| p.len()).eq(degs.iter().map(|&deg| deg + 1)) {
            return Err(TwistError::Shape);
        }
    }
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let big_t = 1usize << tau;

    bind_zk_statement(params, stated, t);
    let r_prime = t.challenge_exts(tau);
    let g = t.challenge_ext();
    let (read, write) = weights(mode, g);

    // ---- First sum-check over `(k, j, b)`. ----
    let eqr = eq_table(&r_prime);
    let word_at_r = |words: &[u64]| word_of_lanes(&lane_sums(words, &eqr));
    let c_words = read * word_at_r(&w.data.rv) + write * (word_at_r(&w.data.wv) + word_at_r(&w.data.inc));
    let mut first = FirstOracle::new(params, w, init, mode, read, write, eqr.clone(), c_words);
    let before_first = cheat.forge_finals.then(|| t.clone());
    let mut rec = Recorder { inner: &mut first, rounds: Vec::new() };
    let (first_proof, p1) = masked_prove(E::ZERO, &mut rec, &degrees[0], &masks[0], LABEL_FIRST, t, cheat.adaptive_first);
    let rounds1 = rec.rounds;
    let init_eval = first.init_bound[0];
    let tables = &first.dense.as_ref().expect("cycle rounds ran").tables;
    let fin = |i: usize| tables[i][0];
    let (r_addr, r_cycle, b_star) = (p1[..kappa].to_vec(), p1[kappa..kappa + tau].to_vec(), p1[kappa + tau]);
    let ra_evals: Vec<E> = (0..d).map(|i| fin(5 + i)).collect();
    let wa_evals: Vec<E> = (0..d).map(|i| fin(5 + d + i)).collect();
    let mut word_evals = [fin(2), fin(3), fin(4)];
    let val_eval = fin(1);
    if let Some(mut tv) = before_first {
        // The reduced claim the verifier will hold, and the read word that matches it.
        let (_, reduced, _) = zk_sumcheck::verify(E::ZERO, &first_proof, &degrees[0], LABEL_FIRST, &mut tv).expect("well-formed");
        let z0 = product(&r_addr.iter().map(|&r| E::ONE + r).collect::<Vec<_>>());
        let pre = (E::ONE + b_star) * eq_points(&r_prime, &r_cycle);
        let mut honest = FirstFinal { pre, z0, read, write, ra: &ra_evals, wa: &wa_evals, words: word_evals, val: val_eval };
        honest.words[0] = E::ZERO;
        word_evals[0] = (reduced + honest.value()) * (pre * z0 * read).inverse();
    }
    let mut first_evals = [ra_evals.clone(), wa_evals.clone()].concat();
    first_evals.extend(word_evals);
    first_evals.push(val_eval);
    t.absorb_ext(b"twist-zk/first-evals", &first_evals);
    let weak_init_eval = mode.free_init.then_some(init_eval);
    if let Some(v) = weak_init_eval {
        t.absorb_ext(b"twist-zk/weak-init", &[v]);
    }

    // ---- Second sum-check over `(j', beta)`. ----
    let lt = if mode.swap_lt { lt_table_second_boolean(&r_cycle) } else { lt_table_first_boolean(&r_cycle) };
    let mut second = {
        let kernel: Vec<E> = lt.iter().map(|&l| (E::ONE + b_star) * l).chain(lt.iter().map(|&l| b_star * l)).collect();
        let beta: Vec<E> = (0..2 * big_t).map(|n| E::from_bit(n >= big_t)).collect();
        let mut tables = vec![kernel, gf64_words(&w.data.inc, &w.blind.inc), beta];
        tables.extend((0..d).map(|i| digit_table(&w.data.wa, &w.blind.wa, i, r_addr[i])));
        Dense {
            tables,
            f: Box::new(move |v: &[E]| v[0] * v[1] * ((E::ONE + v[2]) * product(&v[3..3 + d]) + v[2])),
        }
    };
    let mut rec = Recorder { inner: &mut second, rounds: Vec::new() };
    let (second_proof, p2) = masked_prove(val_eval + init_eval, &mut rec, &degrees[1], &masks[1], LABEL_SECOND, t, false);
    let rounds2 = rec.rounds;
    let (r2, beta_star) = (p2[..tau].to_vec(), p2[tau]);
    let inc_eval2 = second.tables[1][0];
    let wa_evals2: Vec<E> = (0..d).map(|i| second.tables[3 + i][0]).collect();
    drop(second);
    t.absorb_ext(b"twist-zk/second-evals", &[&wa_evals2[..], &[inc_eval2]].concat());

    // ---- The span check of section 8.3. ----
    let (eq_cycle, eq_r2) = (eq_table(&r_cycle), eq_table(&r2));
    if b_star == E::ZERO || beta_star == E::ZERO || inc_blinding_rank(&eq_cycle, &eq_r2, &lt) != INC_SPAN_RANK {
        return Err(TwistError::BlindingSpan);
    }
    drop(lt);

    // ---- Lane reduction of the four word claims. ----
    let e = t.challenge_exts(WORD_CLAIMS);
    let values = [word_evals[0], word_evals[1], word_evals[2], inc_eval2];
    let claim3 = e.iter().zip(&values).fold(E::ZERO, |a, (&x, &y)| a + x * y);
    let blinded_lanes = |data: &[u64], blind: &[u64], eqy: &[E], b: E| -> Vec<E> {
        lane_sums(data, eqy).iter().zip(lane_sums(blind, eqy)).map(|(&x, y)| (E::ONE + b) * x + b * y).collect()
    };
    let mut lanes = {
        let mut tables = vec![(0..64).map(|u| E::from_gf64(GF2_64(1 << u))).collect::<Vec<E>>()];
        tables.push(blinded_lanes(&w.data.rv, &w.blind.rv, &eq_cycle, b_star));
        tables.push(blinded_lanes(&w.data.wv, &w.blind.wv, &eq_cycle, b_star));
        tables.push(blinded_lanes(&w.data.inc, &w.blind.inc, &eq_cycle, b_star));
        tables.push(blinded_lanes(&w.data.inc, &w.blind.inc, &eq_r2, beta_star));
        let e = e.clone();
        Dense { tables, f: Box::new(move |v: &[E]| v[0] * (e[0] * v[1] + e[1] * v[2] + e[2] * v[3] + e[3] * v[4])) }
    };
    let before_lanes = cheat.forge_finals.then(|| t.clone());
    let mut rec = Recorder { inner: &mut lanes, rounds: Vec::new() };
    let (lanes_proof, lane) = masked_prove(claim3, &mut rec, &degrees[2], &masks[2], LABEL_LANES, t, false);
    let rounds3 = rec.rounds;
    let mut lane_evals: Vec<E> = (1..=WORD_CLAIMS).map(|c| lanes.tables[c][0]).collect();
    if let Some(mut tv) = before_lanes {
        let (_, reduced, _) = zk_sumcheck::verify(claim3, &lanes_proof, &degrees[2], LABEL_LANES, &mut tv).expect("well-formed");
        let rest = (1..WORD_CLAIMS).fold(E::ZERO, |a, c| a + e[c] * lane_evals[c]);
        lane_evals[0] = (reduced * lane_weight(&lane).inverse() + rest) * e[0].inverse();
    }
    t.absorb_ext(b"twist-zk/lane-evals", &lane_evals);

    let proof = ZkTwistProof {
        first: first_proof,
        ra_evals,
        wa_evals,
        word_evals,
        val_eval,
        second: second_proof,
        wa_evals2,
        inc_eval2,
        lanes: lanes_proof,
        lane_evals,
        weak_init_eval,
    };
    let qs = [queries(&proof.first, &p1), queries(&proof.second, &p2), queries(&proof.lanes, &lane)];
    let pts = ZkPoints { r_addr, r_cycle, b_star, r2, beta_star, lane };
    let claims = zk_claims(params, &pts, &proof);
    Ok((proof, claims, qs, [rounds1, rounds2, rounds3]))
}

pub(crate) fn verify_zk_mode(
    params: &TwistParams,
    init: &Init,
    proof: &ZkTwistProof,
    t: &mut BinTranscript,
    mode: ZkMode,
) -> Result<(Vec<ColumnClaim>, [MaskQueries; 3]), TwistError> {
    check_params(params)?;
    init.check(params)?;
    if !proof.shape_ok(params) || proof.weak_init_eval.is_some() != mode.free_init {
        return Err(TwistError::Shape);
    }
    let (kappa, tau) = (params.log_k, params.log_t);
    let degrees = mask_degrees(params);

    bind_zk_statement(params, init, t);
    let r_prime = t.challenge_exts(tau);
    let g = t.challenge_ext();
    let (read, write) = weights(mode, g);

    // First sum-check.
    let (p1, f1, q1) = zk_sumcheck::verify(E::ZERO, &proof.first, &degrees[0], LABEL_FIRST, t).ok_or(TwistError::Shape)?;
    let (r_addr, r_cycle, b_star) = (p1[..kappa].to_vec(), p1[kappa..kappa + tau].to_vec(), p1[kappa + tau]);
    let mut first_evals = [proof.ra_evals.clone(), proof.wa_evals.clone()].concat();
    first_evals.extend(proof.word_evals);
    first_evals.push(proof.val_eval);
    t.absorb_ext(b"twist-zk/first-evals", &first_evals);
    let expected = FirstFinal {
        pre: (E::ONE + b_star) * eq_points(&r_prime, &r_cycle),
        z0: product(&r_addr.iter().map(|&r| E::ONE + r).collect::<Vec<_>>()),
        read,
        write,
        ra: &proof.ra_evals,
        wa: &proof.wa_evals,
        words: proof.word_evals,
        val: proof.val_eval,
    };
    if f1 != expected.value() {
        return Err(TwistError::MainSumcheck);
    }

    // Second sum-check.
    let init_eval = match proof.weak_init_eval {
        Some(v) => {
            t.absorb_ext(b"twist-zk/weak-init", &[v]);
            v
        }
        None => init.eval(&r_addr),
    };
    let (p2, f2, q2) =
        zk_sumcheck::verify(proof.val_eval + init_eval, &proof.second, &degrees[1], LABEL_SECOND, t).ok_or(TwistError::Shape)?;
    let (r2, beta_star) = (p2[..tau].to_vec(), p2[tau]);
    t.absorb_ext(b"twist-zk/second-evals", &[&proof.wa_evals2[..], &[proof.inc_eval2]].concat());
    let lt = if mode.swap_lt { lt_points(&r_cycle, &r2) } else { lt_points(&r2, &r_cycle) };
    let bracket = (E::ONE + beta_star) * product(&proof.wa_evals2) + beta_star;
    if f2 != (E::ONE + b_star + beta_star) * lt * proof.inc_eval2 * bracket {
        return Err(TwistError::CycleSumcheck);
    }

    // Lane reduction.
    let e = t.challenge_exts(WORD_CLAIMS);
    let values = [proof.word_evals[0], proof.word_evals[1], proof.word_evals[2], proof.inc_eval2];
    let claim3 = e.iter().zip(&values).fold(E::ZERO, |a, (&x, &y)| a + x * y);
    let (lane, f3, q3) = zk_sumcheck::verify(claim3, &proof.lanes, &degrees[2], LABEL_LANES, t).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist-zk/lane-evals", &proof.lane_evals);
    let batched = e.iter().zip(&proof.lane_evals).fold(E::ZERO, |a, (&x, &y)| a + x * y);
    if f3 != lane_weight(&lane) * batched {
        return Err(TwistError::LaneSumcheck);
    }

    let pts = ZkPoints { r_addr, r_cycle, b_star, r2, beta_star, lane };
    Ok((zk_claims(params, &pts, proof), [q1, q2, q3]))
}

/// Whether `claim` holds on the blinded columns of `witness`: `C'~(z, z_b) = (1 + z_b) C~(z) +
/// z_b B~(z)` with `B` the blinding half. Linear in the column size; for tests and self-checks.
/// `false` for a column the one-bit variant does not have, or a point of the wrong length.
pub fn zk_claim_holds(params: &TwistParams, witness: &ZkWitness, claim: &ColumnClaim) -> bool {
    let Some((&z_b, z)) = claim.point.split_last() else { return false };
    if z.len() != params.column_vars(claim.column) {
        return false;
    }
    match (column_value(params, &witness.data, claim.column, z), column_value(params, &witness.blind, claim.column, z)) {
        (Some(c), Some(b)) => (E::ONE + z_b) * c + z_b * b == claim.value,
        _ => false,
    }
}

/// The multilinear extension of a one-bit-digit or word column of `w` at `point`.
fn column_value(params: &TwistParams, w: &TwistWitness, column: ColumnId, point: &[E]) -> Option<E> {
    let split = point.len() - params.log_t;
    let eq_cycle = eq_table(&point[split..]);
    match column {
        ColumnId::Ra(i) | ColumnId::Wa(i) if !params.is_wide(i) => {
            let addrs = if matches!(column, ColumnId::Ra(_)) { &w.ra } else { &w.wa };
            Some(addrs.iter().zip(&eq_cycle).filter(|&(&a, _)| params.digit_of(i, a) == 1).fold(E::ZERO, |acc, (_, &e)| acc + e))
        }
        ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
            let words = match column {
                ColumnId::Rv => &w.rv,
                ColumnId::Wv => &w.wv,
                _ => &w.inc,
            };
            Some(mle_eval(&lane_sums(words, &eq_cycle), &point[..split]))
        }
        _ => None,
    }
}

/// `GF(2)`-rank of the vectors `(eq_cycle[j], eq_r2[j], lt[j])` of `GF(2)^960`, stopping at 960.
/// This is the rank of the `GF(2)`-linear map from one lane's `T` blinding bits of `inc` to the
/// three `GF(2^320)` functionals they are revealed through.
pub(crate) fn inc_blinding_rank(eq_cycle: &[E], eq_r2: &[E], lt: &[E]) -> usize {
    const W: usize = INC_SPAN_RANK / 64;
    let mut basis: Vec<([u64; W], usize)> = Vec::with_capacity(INC_SPAN_RANK);
    for ((a, b), c) in eq_cycle.iter().zip(eq_r2).zip(lt) {
        let mut x = [0u64; W];
        for (n, v) in [a, b, c].into_iter().enumerate() {
            for (i, limb) in v.0.iter().enumerate() {
                x[5 * n + i] = limb.0;
            }
        }
        // Rows are in echelon form: each row is zero at the pivots of the rows before it.
        for (row, p) in &basis {
            if (x[p / 64] >> (p % 64)) & 1 == 1 {
                for i in 0..W {
                    x[i] ^= row[i];
                }
            }
        }
        if let Some(p) = (0..INC_SPAN_RANK).find(|&p| (x[p / 64] >> (p % 64)) & 1 == 1) {
            basis.push((x, p));
            if basis.len() == INC_SPAN_RANK {
                break;
            }
        }
    }
    basis.len()
}

/// The data words followed by the blinding words, as `GF(2^64)` elements.
fn gf64_words(data: &[u64], blind: &[u64]) -> Vec<E> {
    data.iter().chain(blind).map(|&x| E::from_gf64(GF2_64(x))).collect()
}

/// `A_i'(x, j, b) = 1 + x + a_i'(j, b)` over `(j, b)` for the address bit `i`.
fn digit_table(data: &[u32], blind: &[u32], i: usize, x: E) -> Vec<E> {
    let one_x = E::ONE + x;
    data.iter().chain(blind).map(|&a| if (a >> i) & 1 == 1 { x } else { one_x }).collect()
}

/// A summand as a function of the tables' values at one point.
type Summand = Box<dyn Fn(&[E]) -> E + Sync>;

/// A sum-check witness `sum f(tables[0][x], tables[1][x], ...)` over multilinear tables.
struct Dense {
    tables: Vec<Vec<E>>,
    f: Summand,
}

impl RoundOracle for Dense {
    fn round_evals(&mut self, degree: usize) -> Vec<E> {
        let f = &self.f;
        line_round_evals(&self.tables, degree, self.tables.len(), &|lo: &[E], step: &[E], out: &mut [E], cur: &mut [E]| {
            out[0] += f(lo);
            for x in 1..=degree {
                for ((c, &l), s) in cur.iter_mut().zip(lo).zip(step) {
                    *c = l + s.mul_gf64(GF2_64(x as u64));
                }
                out[x] += f(cur);
            }
        })
    }

    fn bind(&mut self, r: E) {
        bind(&mut self.tables, r);
    }
}

/// The first sum-check's witness. Address rounds use the address-round sums of the plain prover
/// (the `K x T` tables are never built: at `b = 0` the read and write terms are the plain ones,
/// and the factor `1 + b` removes `b = 1`), plus the `Z_0` term, `C P_m (1 + X)` in round `m` with
/// `C = rv^(r') + g (wv^(r') + inc^(r'))` and `P_m = prod_{i < m} (1 + r_i)`. After the last
/// address round it switches to dense tables over `(j, b)`.
struct FirstOracle<'a> {
    params: &'a TwistParams,
    w: &'a ZkWitness,
    mode: ZkMode,
    read: E,
    write: E,
    eqr: Vec<E>,
    c_words: E,
    order: Vec<u32>,
    read_w: Vec<E>,
    write_w: Vec<E>,
    write_plain: Vec<E>,
    init_bound: Vec<E>,
    z_prefix: E,
    r_addr: Vec<E>,
    dense: Option<Dense>,
}

impl<'a> FirstOracle<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(params: &'a TwistParams, w: &'a ZkWitness, init: &Init, mode: ZkMode, read: E, write: E, eqr: Vec<E>, c_words: E) -> Self {
        let big_t = 1usize << params.log_t;
        let order = (0..big_t).map(|n| if mode.swap_lt { big_t - 1 - n } else { n } as u32).collect();
        Self {
            params,
            w,
            mode,
            read,
            write,
            read_w: eqr.clone(),
            write_w: eqr.clone(),
            eqr,
            c_words,
            order,
            write_plain: vec![E::ONE; big_t],
            init_bound: (0..1usize << params.log_k).map(|k| E::from_gf64(GF2_64(init.cell(k)))).collect(),
            z_prefix: E::ONE,
            r_addr: Vec::with_capacity(params.log_k),
            dense: None,
        }
    }

    /// Tables over `(j, b)`, `j` low: `[(1 + b) eq(r', j), Val', rv'^, wv'^, inc'^, RA_i'..., WA_i'...]`.
    fn cycle_tables(&self) -> Dense {
        let (d, big_t) = (self.params.d(), 1usize << self.params.log_t);
        let (data, blind) = (&self.w.data, &self.w.blind);
        let init_eval = self.init_bound[0];
        let mut val = vec![E::ZERO; 2 * big_t];
        let (mut acc0, mut acc1) = (init_eval, init_eval);
        for &j in &self.order {
            let j = j as usize;
            val[j] = acc0;
            val[big_t + j] = acc1;
            if data.inc[j] != 0 {
                acc0 += self.write_plain[j].mul_gf64(GF2_64(data.inc[j]));
            }
            acc1 += E::from_gf64(GF2_64(blind.inc[j]));
        }
        let mut eqb = self.eqr.clone();
        eqb.resize(2 * big_t, E::ZERO);
        let mut tables = vec![eqb, val, gf64_words(&data.rv, &blind.rv), gf64_words(&data.wv, &blind.wv), gf64_words(&data.inc, &blind.inc)];
        tables.extend((0..d).map(|i| digit_table(&data.ra, &blind.ra, i, self.r_addr[i])));
        tables.extend((0..d).map(|i| digit_table(&data.wa, &blind.wa, i, self.r_addr[i])));
        let (read, write, z0) = (self.read, self.write, self.z_prefix);
        Dense {
            tables,
            f: Box::new(move |v: &[E]| {
                let rw = read * product(&v[5..5 + d]) + write * product(&v[5 + d..5 + 2 * d]);
                v[0] * (rw * v[1] + z0 * (read * v[2] + write * (v[3] + v[4])))
            }),
        }
    }
}

impl RoundOracle for FirstOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<E> {
        if let Some(dense) = &mut self.dense {
            return dense.round_evals(degree);
        }
        assert_eq!(degree, 2, "address rounds have degree 2");
        let data = &self.w.data;
        let (rd, wr) = address_round_sums(
            &AddressRound {
                m: self.r_addr.len(),
                order: &self.order,
                ra: &data.ra,
                wa: &data.wa,
                inc: &data.inc,
                read_w: &self.read_w,
                write_w: &self.write_w,
                write_plain: &self.write_plain,
                init_bound: &self.init_bound,
            },
            !self.mode.drop_read,
            !self.mode.drop_write,
        );
        let quad = |s: &[E; 3], x: E| s[0] + (s[0] + s[1] + s[2]) * x + s[2] * x * x;
        let zc = self.c_words * self.z_prefix;
        (0..=degree as u64)
            .map(|x| {
                let x = E::domain_node(x);
                self.read * quad(&rd, x) + self.write * quad(&wr, x) + zc * (E::ONE + x)
            })
            .collect()
    }

    fn bind(&mut self, r: E) {
        if let Some(dense) = &mut self.dense {
            return dense.bind(r);
        }
        let (m, data) = (self.r_addr.len(), &self.w.data);
        scale_by_bit(&mut self.read_w, r, |j| (data.ra[j] >> m) & 1 == 1);
        scale_by_bit(&mut self.write_w, r, |j| (data.wa[j] >> m) & 1 == 1);
        scale_by_bit(&mut self.write_plain, r, |j| (data.wa[j] >> m) & 1 == 1);
        self.init_bound = fold(&self.init_bound, r);
        self.z_prefix *= E::ONE + r;
        self.r_addr.push(r);
        if self.r_addr.len() == self.params.log_k {
            self.read_w = Vec::new();
            self.write_w = Vec::new();
            self.dense = Some(self.cycle_tables());
            self.write_plain = Vec::new();
        }
    }
}

/// Records the witness round polynomials it passes through.
struct Recorder<'o, O> {
    inner: &'o mut O,
    rounds: Vec<Vec<E>>,
}

impl<O: RoundOracle> RoundOracle for Recorder<'_, O> {
    fn round_evals(&mut self, degree: usize) -> Vec<E> {
        let evals = self.inner.round_evals(degree);
        self.rounds.push(evals.clone());
        evals
    }

    fn bind(&mut self, r: E) {
        self.inner.bind(r);
    }
}

/// [`zk_sumcheck::prove`], or with `adaptive` the cheater of [`Cheat::adaptive_first`], which
/// follows the same transcript.
fn masked_prove(
    claim: E,
    oracle: &mut impl RoundOracle,
    degrees: &[usize],
    mask: &Char2Mask,
    label: &[u8],
    t: &mut BinTranscript,
    adaptive: bool,
) -> (ZkSumcheckProof, Vec<E>) {
    if !adaptive {
        return zk_sumcheck::prove(claim, oracle, degrees, mask, label, t);
    }
    let mask_sum = mask.hypercube_sum();
    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[mask_sum]);
    let rho = t.challenge_ext();
    let mut mp = zk_sumcheck::MaskedProver::new(mask, rho);
    let (mut rounds, mut point) = (Vec::with_capacity(degrees.len()), Vec::with_capacity(degrees.len()));
    let mut delta = None;
    for &deg in degrees {
        let w = oracle.round_evals(deg);
        // `delta` is the gap between the stated claim and what the witness sums to.
        let dl = *delta.get_or_insert(claim + w[0] + w[1]);
        let full: Vec<E> =
            w.iter().zip(mp.round_evals()).enumerate().map(|(x, (&a, b))| a + b + dl * E::domain_node(x as u64)).collect();
        let msg = dsig_field::sumcheck::encode_round_evals(&full);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        oracle.bind(r);
        mp.bind(r);
        delta = Some(dl * r);
        rounds.push(msg);
        point.push(r);
    }
    let mut mask_evals = mp.into_evals();
    let n = degrees.len();
    let pre = product(&point[..n - 1]);
    mask_evals[n - 1] += delta.expect("at least one round") * (rho * pre).inverse();
    t.absorb_ext(b"zk-sumcheck/mask-evals", &mask_evals);
    (ZkSumcheckProof { mask_sum, rounds, mask_evals }, point)
}
