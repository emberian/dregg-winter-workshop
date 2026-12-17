//! Several claims on one packed bit table, reduced to one before the opening.
//!
//! **Linear claims.** The claims are made on a table `P` that is a public linear image of the
//! committed table `m : {0,1}^n -> {0,1}` (bit `b` of word `w` is index `64 w + b`), given by a
//! [`ClaimView`]: a claim `P~(z) = v` is the linear claim `sum_k c_k <m, w_k> = v`, each [`Term`]
//! `c_k w_k` a weight on `m`'s positions in product form, `w(u, y) = prod_j lane_j[u_j] eq(point, y)`
//! for bit `u` of word `y`. With `lane_j = (1 + z_j, z_j)`, `<m, w> = m~(z)`; other lane pairs
//! weigh the bits of a word otherwise (`(1, X^(2^j))` evaluates the word as a `GF(2^64)` element).
//! [`Identity`] is `m` itself (one term, `m~(z)`); a tiled [`crate::Layout`] maps a logical claim
//! to its pieces.
//!
//! **Batch.** With a challenge `gamma` drawn after every claim is absorbed, the claims become the
//! single sum `sum_x m(x) K(x) = sum_i gamma^i v_i` for `K = sum_i gamma^i sum_k c_ik w_ik`. A
//! degree-2 sum-check, variable `0` first, reduces it to `m~(r) = v` at a fresh point `r`; the
//! verifier evaluates `K~(r)` itself from the view's words (`ClaimView::shape_words`) with the
//! compiled Lean `Dsig.Verifier.ClaimBatchC` (`crate::claim_batch_lean`), which
//! `Dsig.Verifier.ClaimBatchCSound.batchWeight_eq_weightAt'` proves is `ClaimBatch.weightAt` of
//! the claims' linear claims. Each round sends `(c0, c2)` of `g(X) = c0 + c1 X + c2 X^2`; in
//! characteristic 2 the round claim `g(0) + g(1)` is `c1 + c2`, which fixes `c1`. The transcript
//! absorbs the claims as made (`(z, v)`); their terms are a public function of `z` and the view,
//! which the caller has bound (the slab absorbs its layout with the commitment).
//!
//! The slab ([`crate::slab`]) runs it whenever there are two claims or more, or the layout is
//! tiled, so its `BinPcs` opening always proves one plain claim: the opening's per-claim cost
//! (64 lane values, 2,560 bytes, and a pass over the claim's words) is paid once. `dsig-compress`
//! uses it for the claims its Akita wrap discharges.
//!
//! **Prover.** Nothing of size `2^n` is built per claim. A term's word point has a Boolean tail
//! (a claim lifted from a segment, a piece's selector), so `eq(point, .)` lives on one aligned
//! block of words, its *support*. One parallel pass gives every term's 64 lane values
//! `s(u) = sum_y eq(point, y) m(u, y)` over its support ([`dsig_binfield::pcs::lane_evals`]);
//! terms with the same lane pairs (the terms of one claim) share a 64-entry weight table and sum
//! their scaled lane values, and the six in-word rounds fold these. After them, at `rho`,
//! `M(y) = m~(rho, y)` (one byte-table pass) and `K'(y) = sum_k c_k lane_k(rho) eq(point_k, y)`
//! (one pass over the supports) are tables of `2^(n-6)` entries; each remaining round folds both
//! and computes the next round's message in the same pass.
//!
//! **Soundness** (Lean: `Dsig.Spine.ClaimBatch.claim_batch_sound`, over linear claims with
//! product-form weights). If some claim is false, `sum_i gamma^i (P~(z_i) - v_i)` is a nonzero
//! polynomial in `gamma` of degree below the number of claims `K`, so at most `K - 1` values of
//! `gamma` hide it; for every other `gamma` the batched sum is false and the sum-check ends at a
//! point where the reduced claim is false except on a `2n / 2^320` fraction of its challenges.
//! Every claim is absorbed before `gamma`: values chosen after it can cancel (`v_0 + gamma d`,
//! `v_1 + d`).

use dsig_binfield::ext::{fold_slice, mul_add_slice, pair_products_c02};
use dsig_binfield::pcs::lane_evals;
use dsig_binfield::poly::StreamingEq;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::par;

use crate::bit_stream::ByteLut;
use crate::claim_batch_lean::TilingWeight;
use crate::hidden::{Hid, Tx};

/// `m~(point) = value` on a packed bit table (`point[i]` binds index bit `i`).
pub type BinClaim = (Vec<BinExt>, BinExt);

const LABEL_HEAD: &[u8] = b"dsig-slab/claim-batch/v1";
const LABEL_POINT: &[u8] = b"dsig-slab/claim-batch/point";
const LABEL_VALUE: &[u8] = b"dsig-slab/claim-batch/value";
const LABEL_ROUND: &[u8] = b"dsig-slab/claim-batch/round";
const LABEL_FINAL: &[u8] = b"dsig-slab/claim-batch/final";

/// Bit-in-word variables, bound first.
const LANE_VARS: usize = 6;

/// One term `coef * <m, w>` of a linear claim, `w(u, y) = prod_j lane[j][u_j] * eq(point, y)` for
/// bit `u` of word `y`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub coef: BinExt,
    /// The weight of the six bit-in-word variables, one pair per variable: bit `u` of a word
    /// weighs `prod_j lane[j][u_j]`. `eq(z, .)` is `lane[j] = [1 + z_j, z_j]`.
    pub lane: [[BinExt; 2]; LANE_VARS],
    /// The point of the word variables.
    pub point: Vec<BinExt>,
}

impl Term {
    /// `coef * m~(z)` (`z` a table point, bit-in-word coordinates first).
    pub fn eq(coef: BinExt, z: &[BinExt]) -> Self {
        assert!(z.len() >= LANE_VARS, "a point of whole words");
        Self { coef, lane: core::array::from_fn(|j| [BinExt::ONE ^ z[j], z[j]]), point: z[LANE_VARS..].to_vec() }
    }

    /// The term's value `coef * <m, w>` on the packed table `words`.
    pub fn eval(&self, words: &[u64]) -> BinExt {
        assert_eq!(words.len(), 1 << self.point.len());
        let s = support_lanes(words, &self.point);
        let w = lane_table(&self.lane);
        self.coef * w.iter().zip(&s).fold(BinExt::ZERO, |acc, (a, b)| acc ^ (*a * *b))
    }
}

#[cfg(test)]
impl Term {
    /// The term's weight at the committed point `r`, written out:
    /// `coef · Π_j ((1 + r_j) lane_j[0] + r_j lane_j[1]) · eq(point, r[6..])`. The verifier takes
    /// this from the compiled Lean ([`tiling_weight`]); tests compare against this form.
    pub(crate) fn weight_at(&self, r: &[BinExt]) -> BinExt {
        assert_eq!(r.len(), LANE_VARS + self.point.len());
        let lane = self.lane.iter().zip(r).fold(BinExt::ONE, |acc, ([a, b], &rj)| acc * (*a ^ (rj * (*a ^ *b))));
        self.coef * lane * dsig_binfield::poly::eq_eval(&self.point, &r[LANE_VARS..])
    }
}

/// The 64 lane weights `prod_j lane[j][u_j]`.
fn lane_table(lane: &[[BinExt; 2]; LANE_VARS]) -> Vec<BinExt> {
    let mut t = vec![BinExt::ZERO; 1 << LANE_VARS];
    t[0] = BinExt::ONE;
    for (j, [a, b]) in lane.iter().enumerate() {
        for i in 0..1usize << j {
            let v = t[i];
            t[i] = v * *a;
            t[i | 1 << j] = v * *b;
        }
    }
    t
}

/// The aligned block of words on which `eq(point, .)` does not vanish: `point[k..]` is Boolean
/// with bits `sel`, so the block is words `sel << k ..` of length `2^k`. `(k, sel << k)`.
fn support(point: &[BinExt]) -> (usize, usize) {
    let k = point.iter().rposition(|&c| c != BinExt::ZERO && c != BinExt::ONE).map_or(0, |i| i + 1);
    let sel = point[k..].iter().enumerate().fold(0usize, |acc, (i, &c)| acc | (usize::from(c == BinExt::ONE) << i));
    (k, sel << k)
}

/// The 64 lane values `s(u) = sum_y eq(point, y) bit_u(words[y])`, read over the support.
fn support_lanes(words: &[u64], point: &[BinExt]) -> [BinExt; 64] {
    let (k, base) = support(point);
    lane_evals(1 << k, |w| words[base + w], &point[..k])
}

/// The claims' table as a public linear image of the committed table: the claim `P~(z) = v` is
/// `sum_k terms(z)_k = v` on the committed table. The view must be fixed (bound into the
/// transcript, or a public parameter) before the claims are absorbed.
pub trait ClaimView {
    /// Variables of the claims' table: the length of a claim's point.
    fn claim_vars(&self) -> usize;
    /// Variables of the committed table.
    fn committed_vars(&self) -> usize;
    /// The terms of a claim at `z`; their points have `committed_vars() - 6` coordinates. The
    /// prover's: the verifier weighs the claims by [`ClaimView::shape_words`].
    fn terms(&self, z: &[BinExt]) -> Vec<Term>;
    /// The view as the words of the compiled tiling weight (`Dsig.Verifier.ClaimBatchC`, the
    /// layout of `layout::shape_words_of`): what the verifier weighs the batch by. Its terms must be
    /// those words' terms (`ClaimBatchSpec.Shape.terms`).
    fn shape_words(&self) -> Vec<u64>;
}

/// The committed table itself, of `.0` variables: `terms(z) = [m~(z)]`.
pub struct Identity(pub usize);

impl ClaimView for Identity {
    fn claim_vars(&self) -> usize {
        self.0
    }

    fn committed_vars(&self) -> usize {
        self.0
    }

    fn terms(&self, z: &[BinExt]) -> Vec<Term> {
        vec![Term::eq(BinExt::ONE, z)]
    }

    /// An untiled table of `.0` variables with no segments.
    fn shape_words(&self) -> Vec<u64> {
        vec![0, self.0 as u64, self.0 as u64, 0, 0, 0]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof {
    /// `(c0, c2)` of each round polynomial, variable `0` first.
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(r)` at the sum-check point `r`.
    pub value: BinExt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimBatchError {
    /// No claims, claims not on the view's table, fewer than 7 variables, a table of the wrong
    /// size, a view whose terms do not fit its table, or a proof with the wrong round count.
    Shape,
    /// The final round claim is not `value * K~(r)`.
    FinalCheck,
}

impl ClaimBatchProof {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * BIN_EXT_BYTES
    }

    pub fn write_to(&self, w: &mut Writer) {
        self.rounds.iter().for_each(|r| w.exts(r));
        w.ext(self.value);
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        self.write_to(&mut w);
        w.finish()
    }

    /// Read a proof over `num_vars` variables.
    pub fn read_from(r: &mut Reader<'_>, num_vars: usize) -> Option<Self> {
        let flat = r.exts(num_vars.checked_mul(2)?)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        Some(Self { rounds, value: r.ext()? })
    }

    /// Decode a proof over `num_vars` variables; `None` unless the length is exact.
    pub fn from_bytes(num_vars: usize, bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let proof = Self::read_from(&mut r, num_vars)?;
        r.finish()?;
        Some(proof)
    }
}

/// Evidence that every external claim point reaching an inside-proof claim batch was absorbed into
/// the Fiat–Shamir transcript on entry (`push_claims`), while coprocessor claims have points
/// derived by the verifier from earlier transcript challenges (`wire.md` §2.3, §9.5).
///
/// Mirrors [`dsig_binfield::pcs::BoundStatement`]: standalone/bare callers of [`prove_claim_batch`]
/// and [`verify_claim_batch`] have no [`BoundClaims`] and therefore absorb `(num_vars, count, points, values)`.
pub struct BoundClaims(());

impl BoundClaims {
    /// Start an inside-proof claim accumulator before any external claims have entered.
    pub fn empty() -> Self {
        Self(())
    }

    /// Absorb an externally supplied batch of claims `(count, each point, each value)` into `t`
    /// where they enter (`push_claims`).
    pub fn bind_external(&mut self, claims: &[BinClaim], t: &mut BinTranscript) {
        t.absorb_count(LABEL_HEAD, claims.len());
        for (z, v) in claims {
            t.absorb_ext(LABEL_POINT, z);
            t.absorb_ext(LABEL_VALUE, &[*v]);
        }
    }
}

/// Absorb the claims (bare: `num_vars`, count, points and values) and draw `gamma`.
fn bind_claims(t: &mut BinTranscript, num_vars: usize, claims: &[BinClaim]) -> BinExt {
    t.absorb_words(LABEL_HEAD, &[num_vars as u64, claims.len() as u64]);
    for (z, v) in claims {
        t.absorb_ext(LABEL_POINT, z);
        t.absorb_ext(LABEL_VALUE, &[*v]);
    }
    t.challenge_ext()
}

/// Absorb an inside-proof claim batch's count and values (points were either derived from earlier
/// transcript challenges by a coprocessor or absorbed on entry by [`BoundClaims::bind_external`])
/// and draw `gamma`.
fn bind_claims_bound(_bound: &BoundClaims, t: &mut BinTranscript, claims: &[BinClaim]) -> BinExt {
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, v) in claims {
        t.absorb_ext(LABEL_VALUE, &[*v]);
    }
    t.challenge_ext()
}

/// `gamma^0, ..., gamma^(k - 1)`.
fn powers(gamma: BinExt, k: usize) -> Vec<BinExt> {
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(k).collect()
}

/// `sum_i gamma^i t_i` at the committed point `rho`, `t_i` the tiling weight of claim `i` on the
/// view: the compiled Lean (`crate::claim_batch_lean`) over the view's words. Words the compiled
/// code does not accept, or claims not on the view's table, are a shape refusal.
fn tiling_weight<'a, V: ClaimView + ?Sized>(
    view: &V,
    rho: &[BinExt],
    gamma: BinExt,
    points: impl IntoIterator<Item = &'a [BinExt]>,
) -> Result<BinExt, ClaimBatchError> {
    let points: Vec<&[BinExt]> = points.into_iter().collect();
    TilingWeight::new(view.shape_words()).and_then(|mut w| w.batch(rho, gamma, &points)).ok_or(ClaimBatchError::Shape)
}

fn shape(claims: &[BinClaim]) -> Result<usize, ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    if n <= LANE_VARS || claims.iter().any(|(z, _)| z.len() != n) {
        return Err(ClaimBatchError::Shape);
    }
    Ok(n)
}

/// `g(r)` for the round polynomial with `g(0) = c0`, leading coefficient `c2` and
/// `g(0) + g(1) = claim`.
#[inline]
fn round_eval(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn send(t: &mut BinTranscript, msg: [BinExt; 2]) -> BinExt {
    t.absorb_ext(LABEL_ROUND, &msg);
    t.challenge_ext()
}

/// Entries per parallel job of a word round; below `PAR_ENTRIES` a round runs on the caller.
const ROUND_JOB: usize = 1 << 11;
const PAR_ENTRIES: usize = 1 << 13;

/// Fold `(sk, sm)` at `r` into `(dk, dm)` and return the next round's message on them (zero
/// once a single entry is left), in one pass.
fn fold_round(sk: &[BinExt], sm: &[BinExt], r: BinExt, dk: &mut [BinExt], dm: &mut [BinExt]) -> [BinExt; 2] {
    let msg_of = |k: &[BinExt], m: &[BinExt]| if k.len() >= 2 { pair_products_c02(k, m) } else { [BinExt::ZERO; 2] };
    dsig_field::traffic::pass::<BinExt>(dk.len(), 4, 2);
    if dk.len() < PAR_ENTRIES {
        fold_slice(sk, r, dk);
        fold_slice(sm, r, dm);
        return msg_of(dk, dm);
    }
    let mut jobs: Vec<(&mut [BinExt], &mut [BinExt], [BinExt; 2])> =
        dk.chunks_mut(ROUND_JOB).zip(dm.chunks_mut(ROUND_JOB)).map(|(k, m)| (k, m, [BinExt::ZERO; 2])).collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        for (i, (k, m, msg)) in part.iter_mut().enumerate() {
            let at = 2 * (off + i) * ROUND_JOB;
            fold_slice(&sk[at..at + 2 * k.len()], r, k);
            fold_slice(&sm[at..at + 2 * m.len()], r, m);
            *msg = msg_of(k, m);
        }
    });
    jobs.iter().fold([BinExt::ZERO; 2], |[x0, x2], (_, _, [y0, y2])| [x0 ^ *y0, x2 ^ *y2])
}

/// Only blocks reached by a query need K storage. M is different: even
/// unreached words contribute to the final unweighted evaluation.
struct QueryBlocks {
    offsets: Vec<Option<usize>>,
    weights: Vec<BinExt>,
}

fn first_word_round(words: &[u64], lut: &ByteLut, streams: &[Option<(usize, usize, StreamingEq, BinExt)>]) -> (QueryBlocks, [BinExt; 2]) {
    // Dyadic supports and blocks are nested or disjoint. ROUND_JOB is
    // divisible by the largest StreamingEq low table (1024).
    let len = ROUND_JOB.min(words.len());
    let mut routes = vec![Vec::new(); words.len() / len];
    for stream in streams.iter().flatten() {
        let (base, count, _, _) = *stream;
        for route in &mut routes[base / len..(base + count).div_ceil(len)] {
            route.push(stream);
        }
    }
    let mut offsets = vec![None; routes.len()];
    let mut active = Vec::new();
    for (i, route) in routes.iter().enumerate() {
        if !route.is_empty() {
            offsets[i] = Some(active.len() * len);
            active.push(i);
        }
    }
    if crate::slab::trace_enabled() {
        eprintln!("claim batch: {} streams, {}/{} active blocks", streams.len(), active.len(), routes.len());
    }
    dsig_field::traffic::stream(active.len() * len * 8, active.len() * len * BIN_EXT_BYTES);
    let mut weights = vec![BinExt::ZERO; active.len() * len];
    let mut jobs: Vec<_> = weights.chunks_mut(len).map(|w| (w, [BinExt::ZERO; 2])).collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        let mut mb = vec![BinExt::ZERO; len];
        for (i, (wb, msg)) in part.iter_mut().enumerate() {
            let blk = active[off + i];
            let start = blk * len;
            for &&(base, count, ref eq, scale) in &routes[blk] {
                let step = eq.lo_len();
                for at in (base.max(start)..(base + count).min(start + len)).step_by(step) {
                    let s = scale * eq.block_scale((at - base) / step);
                    if s != BinExt::ZERO {
                        mul_add_slice(s, eq.lo_table(), &mut wb[at - start..at - start + step]);
                    }
                }
            }
            unpack_words(lut, &words[start..start + len], &mut mb);
            *msg = pair_products_c02(wb, &mb);
        }
    });
    let msg = jobs.into_iter().fold([BinExt::ZERO; 2], |[x, y], (_, [a, b])| [x ^ a, y ^ b]);
    (QueryBlocks { offsets, weights }, msg)
}

/// `out[i] = M(words[i])` through the byte table `lut` (zero words stay zero).
fn unpack_words(lut: &ByteLut, words: &[u64], out: &mut [BinExt]) {
    let mut chunks = out.chunks_exact_mut(8);
    let mut at = 0usize;
    for o in &mut chunks {
        let w8: [u64; 8] = core::array::from_fn(|k| words[at + k]);
        if w8.iter().any(|&v| v != 0) {
            o.copy_from_slice(&lut.eval8(&w8));
        } else {
            o.fill(BinExt::ZERO);
        }
        at += 8;
    }
    for o in chunks.into_remainder() {
        *o = lut.eval(words[at]);
        at += 1;
    }
}

/// The first word round's fold, from the words: `K'` folded, `M` folded straight from the words
/// through the byte tables of `(1 + r) eq(rho, .)` and `r eq(rho, .)`; and the next round's message
/// on them, in one pass.
fn fold_word_round(sk: &QueryBlocks, words: &[u64], eq6: &[BinExt; 1 << LANE_VARS], r: BinExt, dk: &mut [BinExt], dm: &mut [BinExt]) -> [BinExt; 2] {
    dsig_field::traffic::stream(sk.weights.len() * BIN_EXT_BYTES + core::mem::size_of_val(words), 2 * dk.len() * BIN_EXT_BYTES);
    let l0 = ByteLut::new(&core::array::from_fn(|j| (BinExt::ONE ^ r) * eq6[j]));
    let l1 = ByteLut::new(&core::array::from_fn(|j| r * eq6[j]));
    let msg_of = |k: &[BinExt], m: &[BinExt]| if k.len() >= 2 { pair_products_c02(k, m) } else { [BinExt::ZERO; 2] };
    let mut jobs: Vec<(&mut [BinExt], &mut [BinExt], [BinExt; 2])> =
        dk.chunks_mut(ROUND_JOB / 2).zip(dm.chunks_mut(ROUND_JOB / 2)).map(|(k, m)| (k, m, [BinExt::ZERO; 2])).collect();
    par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
        for (i, (k, m, msg)) in part.iter_mut().enumerate() {
            let at = (off + i) * ROUND_JOB;
            if let Some(base) = sk.offsets[off + i] {
                fold_slice(&sk.weights[base..base + 2 * k.len()], r, k);
            } else {
                k.fill(BinExt::ZERO);
            }
            let mut chunks = m.chunks_exact_mut(8);
            let mut j = 0usize;
            for chunk in &mut chunks {
                let w0: [u64; 8] = core::array::from_fn(|u| words[at + 2 * (j + u)]);
                let w1: [u64; 8] = core::array::from_fn(|u| words[at + 2 * (j + u) + 1]);
                let any0 = w0.iter().any(|&v| v != 0);
                let any1 = w1.iter().any(|&v| v != 0);
                match (any0, any1) {
                    (false, false) => chunk.fill(BinExt::ZERO),
                    (true, false) => chunk.copy_from_slice(&l0.eval8(&w0)),
                    (false, true) => chunk.copy_from_slice(&l1.eval8(&w1)),
                    (true, true) => {
                        let v0 = l0.eval8(&w0);
                        let v1 = l1.eval8(&w1);
                        for u in 0..8 {
                            chunk[u] = v0[u] ^ v1[u];
                        }
                    }
                }
                j += 8;
            }
            for slot in chunks.into_remainder() {
                let (w0, w1) = (words[at + 2 * j], words[at + 2 * j + 1]);
                let v0 = if w0 == 0 { BinExt::ZERO } else { l0.eval(w0) };
                *slot = if w1 == 0 { v0 } else { v0 ^ l1.eval(w1) };
                j += 1;
            }
            *msg = msg_of(k, m);
        }
    });
    jobs.iter().fold([BinExt::ZERO; 2], |[x0, x2], (_, _, [y0, y2])| [x0 ^ *y0, x2 ^ *y2])
}

/// Reduce `claims` on the packed bit table `words` to one claim. Returns the proof and the point
/// `r`; the reduced claim is `(r, proof.value)`.
///
/// The claims are not checked against the table: a false claim yields a reduced claim that is
/// false except with the probability in the module documentation.
pub fn prove_claim_batch(
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    prove_claim_batch_in(&Identity(shape(claims)?), words, claims, t)
}

/// [`prove_claim_batch`] for claims on the table `view` makes of the committed table `words`.
pub fn prove_claim_batch_in<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || words.len() != 1usize << (nc - LANE_VARS) {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims(t, n, claims);
    prove_claim_batch_with_gammas(view, words, claims, &powers(gamma, claims.len()), t)
}

/// Inside-proof [`prove_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound(
    bound: &BoundClaims,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    prove_claim_batch_bound_in(bound, &Identity(shape(claims)?), words, claims, t)
}

/// Inside-proof [`prove_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn prove_claim_batch_bound_in<V: ClaimView + ?Sized>(
    bound: &BoundClaims,
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || words.len() != 1usize << (nc - LANE_VARS) {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims_bound(bound, t, claims);
    prove_claim_batch_with_gammas(view, words, claims, &powers(gamma, claims.len()), t)
}

fn prove_claim_batch_with_gammas<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[BinClaim],
    gammas: &[BinExt],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>), ClaimBatchError> {
    let mut tx = Tx::plain(t);
    let (rounds, point, value, _) = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), gammas, |msg| {
        let sent = tx.send_pair(LABEL_ROUND, msg);
        (sent, tx.draw_challenge())
    })?;
    t.absorb_ext(LABEL_FINAL, &[value]);
    Ok((ClaimBatchProof { rounds, value }, point))
}

/// Inside-proof hiding claim batch (`hiding.md` §8 item 5, `ZKU1`): absorbs the
/// claim count and each claim's public constant part `h.c`, draws `gamma`, runs the degree-2
/// claim-batch sum-check on `words` with every round's `[c0, c2]` padded through `Tx::padded`
/// (`2 * view.committed_vars()` bank slots at `batch_base .. batch_base + 2 * nc`), reveals the
/// final evaluation `m~(r)` in the clear, and returns `(proof, r, final_bank_query)`.
///
/// The caller checks `final_bank_query` (if `Some`) against the committed bank via `WordClaim` and
/// opens `(r, proof.value)` via `UniformPlan`.
pub fn prove_claim_batch_hidden<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    pads: &[BinExt],
    t: &mut BinTranscript,
) -> Result<(ClaimBatchProof, Vec<BinExt>, Option<SparseQuery>), ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    let nc = view.committed_vars();
    if n <= LANE_VARS
        || n != view.claim_vars()
        || nc <= LANE_VARS
        || words.len() != 1usize << (nc - LANE_VARS)
        || pads.len() != 2 * nc
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(ClaimBatchError::Shape);
    }
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, h) in claims {
        t.absorb_ext(LABEL_VALUE, &[h.c]);
    }
    let gamma = t.challenge_ext();
    let gammas = powers(gamma, claims.len());
    let (rounds, point, value, w_at) = {
        let mut tx = Tx::padded(t, pads);
        let res = prove_claim_batch_core(view, words, claims.iter().map(|(z, _)| z.as_slice()), &gammas, |msg| {
            let sent = tx.send_pair(LABEL_ROUND, msg);
            (sent, tx.draw_challenge())
        })?;
        debug_assert!(tx.used_exactly(2 * nc));
        res
    };
    t.absorb_ext(LABEL_FINAL, &[value]);
    // K(r) already came out of the same folds as M(r). The verifier
    // independently reconstructs K(r) from the authenticated claims.
    let mut hid_claim = claims
        .iter()
        .zip(&gammas)
        .fold(Hid::from(BinExt::ZERO), |acc, ((_, h), &g)| acc + h.clone() * g);
    for (j, (&sent, &r)) in rounds.iter().zip(&point).enumerate() {
        let m0 = Hid::padded(sent[0], batch_base + 2 * j);
        let m2 = Hid::padded(sent[1], batch_base + 2 * j + 1);
        hid_claim = m0 + (hid_claim + m2.clone() + m2 * r) * r;
    }
    let diff = hid_claim + Hid::from(value * w_at);
    let query = if diff.is_public() {
        if diff.c != BinExt::ZERO {
            return Err(ClaimBatchError::FinalCheck);
        }
        None
    } else {
        Some(SparseQuery { terms: diff.terms, value: diff.c })
    };
    Ok((ClaimBatchProof { rounds, value }, point, query))
}

/// Verifier half of [`prove_claim_batch_hidden`]: replays the padded claim-batch rounds on `Hid`,
/// absorbs the clear final value `proof.value`, and returns the reduced plain claim
/// `(r, proof.value)` together with the single linear [`SparseQuery`] on the bank that ties the
/// hidden sum-check to `proof.value * K~(r)`.
pub fn verify_claim_batch_hidden<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<(BinClaim, Option<SparseQuery>), ClaimBatchError> {
    let (claim, query, _, _) = verify_claim_batch_hidden_with_weights(view, claims, batch_base, proof, t)?;
    Ok((claim, query))
}

/// The same verifier, exposing its initial constant and terminal tiling weight
/// to the fixed-point book. The weight depends on the query points even when
/// the opened value is zero and cannot be recovered by division in that case.
pub fn verify_claim_batch_hidden_with_weights<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[(Vec<BinExt>, Hid)],
    batch_base: usize,
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<(BinClaim, Option<SparseQuery>, BinExt, BinExt), ClaimBatchError> {
    let n = claims.first().ok_or(ClaimBatchError::Shape)?.0.len();
    let nc = view.committed_vars();
    if n <= LANE_VARS
        || n != view.claim_vars()
        || nc <= LANE_VARS
        || proof.rounds.len() != nc
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(ClaimBatchError::Shape);
    }
    t.absorb_count(LABEL_HEAD, claims.len());
    for (_, h) in claims {
        t.absorb_ext(LABEL_VALUE, &[h.c]);
    }
    let gamma = t.challenge_ext();
    let gammas = powers(gamma, claims.len());
    let mut hid_claim = claims
        .iter()
        .zip(&gammas)
        .fold(Hid::from(BinExt::ZERO), |acc, ((_, h), &g)| acc + h.clone() * g);
    let initial = hid_claim.c;
    let mut point = Vec::with_capacity(nc);
    for (j, &sent) in proof.rounds.iter().enumerate() {
        t.absorb_ext(LABEL_ROUND, &sent);
        let r = t.challenge_ext();
        let m0 = Hid::padded(sent[0], batch_base + 2 * j);
        let m2 = Hid::padded(sent[1], batch_base + 2 * j + 1);
        hid_claim = m0 + (hid_claim + m2.clone() + m2 * r) * r;
        point.push(r);
    }
    let w_at = tiling_weight(view, &point, gamma, claims.iter().map(|(z, _)| z.as_slice()))?;
    t.absorb_ext(LABEL_FINAL, &[proof.value]);
    let diff = hid_claim + Hid::from(proof.value * w_at);
    let query = if diff.is_public() {
        if diff.c != BinExt::ZERO {
            return Err(ClaimBatchError::FinalCheck);
        }
        None
    } else {
        Some(SparseQuery { terms: diff.terms, value: diff.c })
    };
    Ok(((point, proof.value), query, initial, w_at))
}

/// Clear round messages `[c0, c2]` and final value `m~(point)` that `claim_batch` computes on
/// `words` at fixed challenges `point` (for two-witness whole-proof view simulation tests).
#[cfg(test)]
pub(crate) fn claim_batch_clear_rounds_at<V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claim_points: &[&[BinExt]],
    gammas: &[BinExt],
    point: &[BinExt],
) -> (Vec<[BinExt; 2]>, BinExt) {
    let mut idx = 0usize;
    let (rounds, _, value, _) = prove_claim_batch_core(view, words, claim_points.iter().copied(), gammas, |msg| {
        let r = point[idx];
        idx += 1;
        (msg, r)
    })
    .expect("valid shape for claim_batch_clear_rounds_at");
    (rounds, value)
}

fn expand_points<'a, V: ClaimView + ?Sized>(
    view: &V,
    points: impl IntoIterator<Item = &'a [BinExt]>,
    gammas: &[BinExt],
) -> Result<Vec<Term>, ClaimBatchError> {
    let words_vars = view.committed_vars() - LANE_VARS;
    let mut out = Vec::new();
    for (z, &g) in points.into_iter().zip(gammas) {
        for mut term in view.terms(z) {
            if term.point.len() != words_vars {
                return Err(ClaimBatchError::Shape);
            }
            term.coef *= g;
            out.push(term);
        }
    }
    Ok(out)
}

fn prove_claim_batch_core<'a, V: ClaimView + ?Sized>(
    view: &V,
    words: &[u64],
    claim_points: impl IntoIterator<Item = &'a [BinExt]>,
    gammas: &[BinExt],
    mut step_round: impl FnMut([BinExt; 2]) -> ([BinExt; 2], BinExt),
) -> Result<(Vec<[BinExt; 2]>, Vec<BinExt>, BinExt, BinExt), ClaimBatchError> {
    let nc = view.committed_vars();
    let terms = expand_points(view, claim_points, gammas)?;
    let mut rounds = Vec::with_capacity(nc);
    let mut point = Vec::with_capacity(nc);

    // In-word rounds. Consecutive terms with the same lane pairs (the terms of one claim) share
    // the weight table `prod_j lane_j` and sum their scaled lane values.
    let lanes: Vec<[BinExt; 64]> = par::map_range(terms.len(), 1, |i| support_lanes(words, &terms[i].point));
    let mut group_of = Vec::with_capacity(terms.len());
    let mut groups: Vec<([[BinExt; 2]; LANE_VARS], Vec<BinExt>)> = Vec::new();
    for (term, s) in terms.iter().zip(&lanes) {
        if groups.last().is_none_or(|(lane, _)| *lane != term.lane) {
            groups.push((term.lane, vec![BinExt::ZERO; 1 << LANE_VARS]));
        }
        let g = groups.len() - 1;
        for (acc, v) in groups[g].1.iter_mut().zip(s) {
            *acc ^= term.coef * *v;
        }
        group_of.push(g);
    }
    let mut tables: Vec<(Vec<BinExt>, Vec<BinExt>)> = groups.into_iter().map(|(lane, s)| (lane_table(&lane), s)).collect();
    let mut scratch = (vec![BinExt::ZERO; 1 << (LANE_VARS - 1)], vec![BinExt::ZERO; 1 << (LANE_VARS - 1)]);
    for _ in 0..LANE_VARS {
        let msg = tables.iter().fold([BinExt::ZERO; 2], |[x0, x2], (w, s)| {
            let [p0, p2] = pair_products_c02(w, s);
            [x0 ^ p0, x2 ^ p2]
        });
        let (sent, r) = step_round(msg);
        rounds.push(sent);
        point.push(r);
        for (w, s) in &mut tables {
            let half = w.len() / 2;
            fold_slice(w, r, &mut scratch.0[..half]);
            fold_slice(s, r, &mut scratch.1[..half]);
            w.truncate(half);
            s.truncate(half);
            w.copy_from_slice(&scratch.0[..half]);
            s.copy_from_slice(&scratch.1[..half]);
        }
    }

    // Word rounds over `K'(y) = sum_k c_k lane_k(rho) eq(point_k, y)` and `M(y) = m~(rho, y)`.
    // `M` is read off the words through a byte table of `eq(rho, .)` and never written whole: the
    // first round's pass writes `K'` and reads its message off `K'` and the words, and the first
    // fold makes the folded `M` straight from the words.
    let eq6: [BinExt; 1 << LANE_VARS] = dsig_binfield::poly::eq_table(&point).try_into().expect("six bound variables");
    let lut = ByteLut::new(&eq6);
    // Per term: its support, its streamed `eq`, and its scale `c_k lane_k(rho)`.
    let streams: Vec<Option<(usize, usize, StreamingEq, BinExt)>> = par::map_range(terms.len(), 1, |i| {
        let scale = tables[group_of[i]].0[0] * terms[i].coef;
        if scale == BinExt::ZERO {
            return None;
        }
        let (k, base) = support(&terms[i].point);
        Some((base, 1usize << k, StreamingEq::new(&terms[i].point[..k]), scale))
    });
    let n = words.len();
    let words_vars = nc - LANE_VARS;
    let (w, mut msg) = first_word_round(words, &lut, &streams);
    drop(streams);
    let (sent, mut r) = step_round(msg);
    rounds.push(sent);
    point.push(r);
    let (mut w2, mut m2) = (par::fill_vec(n / 2, BinExt::ZERO, ROUND_JOB, |_, _| {}), par::fill_vec(n / 2, BinExt::ZERO, ROUND_JOB, |_, _| {}));
    msg = fold_word_round(&w, words, &eq6, r, &mut w2, &mut m2);
    #[cfg(feature = "vulkan")]
    if words_vars >= 2
        && let Some((mut session, auto)) = crate::gpu::maybe_start_dense_gpu(&w2, &m2)
    {
        drop(w);
        let mut bound = Vec::with_capacity(words_vars - 1);
        let mut fallback_from: Option<usize> = None;
        for i in 1..words_vars {
            let round_msg = if i == 1 {
                msg
            } else {
                match session.round_pair_products() {
                    Ok([c0, _, c2]) => [c0, c2],
                    Err(_) if auto => {
                        crate::gpu::record_cpu_fallback();
                        fallback_from = Some(i);
                        break;
                    }
                    Err(e) => panic!("Vulkan dense sumcheck round failed inside try_with_gpu scope: {e}"),
                }
            };
            let (sent, next_r) = step_round(round_msg);
            rounds.push(sent);
            point.push(next_r);
            bound.push(next_r);
            if let Err(e) = session.bind_checked(next_r) {
                if auto {
                    crate::gpu::record_cpu_fallback();
                    fallback_from = Some(i + 1);
                    break;
                }
                panic!("Vulkan dense sumcheck bind failed inside try_with_gpu scope: {e}");
            }
        }
        crate::gpu::record_dense_session_stats(session.stats());
        let (weight, value) = match fallback_from {
            None => session.final_wm().expect("all dense word variables bound"),
            Some(start_i) => {
                for b in bound {
                    w2 = dsig_binfield::poly::fold(&w2, b);
                    m2 = dsig_binfield::poly::fold(&m2, b);
                }
                for _ in start_i..words_vars {
                    let round_msg = pair_products_c02(&w2, &m2);
                    let (sent, next_r) = step_round(round_msg);
                    rounds.push(sent);
                    point.push(next_r);
                    w2 = dsig_binfield::poly::fold(&w2, next_r);
                    m2 = dsig_binfield::poly::fold(&m2, next_r);
                }
                (w2[0], m2[0])
            }
        };
        return Ok((rounds, point, value, weight));
    }
    // Recycle the compact allocation for both quarter tables.
    let mut scratch = w.weights;
    scratch.resize(n / 2, BinExt::ZERO);
    let (w4, m4) = scratch.split_at_mut(n / 4);
    let mut len = n / 2;
    for i in 1..words_vars {
        let (sent, next_r) = step_round(msg);
        r = next_r;
        rounds.push(sent);
        point.push(r);
        msg = if i % 2 == 1 {
            fold_round(&w2[..len], &m2[..len], r, &mut w4[..len / 2], &mut m4[..len / 2])
        } else {
            fold_round(&w4[..len], &m4[..len], r, &mut w2[..len / 2], &mut m2[..len / 2])
        };
        len /= 2;
    }
    let (value, weight) = if words_vars % 2 == 1 { (m2[0], w2[0]) } else { (m4[0], w4[0]) };
    Ok((rounds, point, value, weight))
}

/// Verify [`prove_claim_batch`] for `claims`; returns the reduced claim `(r, m~(r))`, which the
/// caller must still discharge against the table's commitment.
pub fn verify_claim_batch(
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch_in(&Identity(shape(claims)?), claims, proof, t)
}

/// [`verify_claim_batch`] for claims on the table `view` makes of the committed table; the
/// reduced claim is on the committed table.
pub fn verify_claim_batch_in<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || proof.rounds.len() != nc {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims(t, n, claims);
    verify_claim_batch_with_gamma(view, claims, gamma, proof, t)
}

/// Inside-proof [`verify_claim_batch`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound(
    bound: &BoundClaims,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch_bound_in(bound, &Identity(shape(claims)?), claims, proof, t)
}

/// Inside-proof [`verify_claim_batch_in`]: absorbs only the claim count and values (requiring
/// [`BoundClaims`] as evidence that any external points were bound on entry).
pub fn verify_claim_batch_bound_in<V: ClaimView + ?Sized>(
    bound: &BoundClaims,
    view: &V,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || nc <= LANE_VARS || proof.rounds.len() != nc {
        return Err(ClaimBatchError::Shape);
    }
    let gamma = bind_claims_bound(bound, t, claims);
    verify_claim_batch_with_gamma(view, claims, gamma, proof, t)
}

fn verify_claim_batch_with_gamma<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[BinClaim],
    gamma: BinExt,
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let nc = view.committed_vars();
    let mut claim = claims.iter().zip(powers(gamma, claims.len())).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (c * *v));
    let mut point = Vec::with_capacity(nc);
    for msg in &proof.rounds {
        let r = send(t, *msg);
        claim = round_eval(claim, *msg, r);
        point.push(r);
    }
    let w_at = tiling_weight(view, &point, gamma, claims.iter().map(|(z, _)| z.as_slice()))?;
    if claim != proof.value * w_at {
        return Err(ClaimBatchError::FinalCheck);
    }
    t.absorb_ext(LABEL_FINAL, &[proof.value]);
    Ok((point, proof.value))
}

/// Prover-side tiling-weight advice: each claim's tiling weight `t_i` at the sum-check endpoint
/// `r` (the compiled Lean over the view's words, `crate::claim_batch_lean`).
pub fn collect_tiling_advice<V: ClaimView + ?Sized>(
    view: &V,
    claims: &[BinClaim],
    r: &[BinExt],
) -> Result<Vec<BinExt>, ClaimBatchError> {
    let n = shape(claims)?;
    let nc = view.committed_vars();
    if n != view.claim_vars() || r.len() != nc || nc <= LANE_VARS {
        return Err(ClaimBatchError::Shape);
    }
    let points: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
    TilingWeight::new(view.shape_words()).and_then(|mut w| w.each(r, &points)).ok_or(ClaimBatchError::Shape)
}

/// Deferred/holographic [`verify_claim_batch_in`]: replays the exact same Fiat-Shamir transcript
/// and degree-2 sumcheck without evaluating the view's tiling weight. Instead it uses
/// prover-supplied `tiling_vals[i]` (one field element per claim), checks
/// `final_claim == proof.value * sum_i gamma^i * tiling_vals[i]`, and emits `claims.len()` typed
/// [`crate::carried_public::PublicMatrixClaim`] obligations targeting `matrix_id` into `acc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_claim_batch_deferred(
    matrix_id: dsig_binfield::BinDigest,
    claim_vars: usize,
    committed_vars: usize,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    tiling_vals: &[BinExt],
    acc: &mut dyn crate::carried_public::DeferredPublicEval,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    if n != claim_vars || committed_vars <= LANE_VARS || proof.rounds.len() != committed_vars || tiling_vals.len() != claims.len() {
        return Err(ClaimBatchError::Shape);
    }
    let gammas = powers(bind_claims(t, n, claims), claims.len());
    verify_claim_batch_deferred_with_gammas(matrix_id, claim_vars, committed_vars, claims, &gammas, proof, tiling_vals, acc, t)
}

/// Inside-proof deferred/holographic [`verify_claim_batch_bound_in`]: absorbs only claim count and
/// values (requiring [`BoundClaims`]) and defers tiling-weight evaluations into `acc`.
#[allow(clippy::too_many_arguments)]
pub fn verify_claim_batch_bound_deferred(
    bound: &BoundClaims,
    matrix_id: dsig_binfield::BinDigest,
    claim_vars: usize,
    committed_vars: usize,
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    tiling_vals: &[BinExt],
    acc: &mut dyn crate::carried_public::DeferredPublicEval,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    if n != claim_vars || committed_vars <= LANE_VARS || proof.rounds.len() != committed_vars || tiling_vals.len() != claims.len() {
        return Err(ClaimBatchError::Shape);
    }
    let gammas = powers(bind_claims_bound(bound, t, claims), claims.len());
    verify_claim_batch_deferred_with_gammas(matrix_id, claim_vars, committed_vars, claims, &gammas, proof, tiling_vals, acc, t)
}

#[allow(clippy::too_many_arguments)]
fn verify_claim_batch_deferred_with_gammas(
    matrix_id: dsig_binfield::BinDigest,
    claim_vars: usize,
    committed_vars: usize,
    claims: &[BinClaim],
    gammas: &[BinExt],
    proof: &ClaimBatchProof,
    tiling_vals: &[BinExt],
    acc: &mut dyn crate::carried_public::DeferredPublicEval,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let mut claim = claims.iter().zip(gammas).fold(BinExt::ZERO, |a, ((_, v), c)| a ^ (*c * *v));
    let mut point = Vec::with_capacity(committed_vars);
    for msg in &proof.rounds {
        let r = send(t, *msg);
        claim = round_eval(claim, *msg, r);
        point.push(r);
    }
    let w_at = tiling_vals.iter().zip(gammas).fold(BinExt::ZERO, |a, (&tv, &g)| a ^ (g * tv));
    if claim != proof.value * w_at {
        return Err(ClaimBatchError::FinalCheck);
    }
    t.absorb_ext(LABEL_FINAL, &[proof.value]);
    let kind = crate::carried_public::PublicMatrixKind::ClaimBatchTiling { claim_vars, committed_vars };
    for ((z, _), &tv) in claims.iter().zip(tiling_vals) {
        let mut full_pt = Vec::with_capacity(claim_vars + committed_vars);
        full_pt.extend_from_slice(z);
        full_pt.extend_from_slice(&point);
        acc.defer(crate::carried_public::PublicMatrixClaim {
            matrix_id,
            kind: kind.clone(),
            point: full_pt,
            claimed_val: tv,
        });
    }
    Ok((point, proof.value))
}

#[cfg(test)]
mod tests;
