//! Several multilinear claims on one packed bit table, reduced to one before the opening.
//!
//! Claims `m~(z_i) = v_i` on the table `m : {0,1}^n -> {0,1}` (bit `b` of word `w` is index
//! `64 w + b`) become, with a challenge `gamma` drawn after every claim is absorbed, the single sum
//! `sum_x m(x) W(x) = sum_i gamma^i v_i` for `W = sum_i gamma^i eq(z_i, .)`. A degree-2 sum-check,
//! variable `0` first, reduces it to `m~(r) = v` at a fresh point `r`; the verifier evaluates
//! `W~(r) = sum_i gamma^i eq(z_i, r)` itself. Each round sends `(c0, c2)` of
//! `g(X) = c0 + c1 X + c2 X^2`; in characteristic 2 the round claim `g(0) + g(1)` is `c1 + c2`,
//! which fixes `c1`.
//!
//! The slab ([`crate::slab`]) runs it whenever there are two claims or more, so its `BinPcs`
//! opening always proves one claim: the opening's per-claim cost (64 lane values, 2,560 bytes,
//! and a pass over the claim's words) is paid once. `dsig-compress` uses it for the claims its
//! Akita wrap discharges.
//!
//! **Prover.** Nothing of size `2^n` is built. With `z_i = (lo_i, hi_i)`, `lo_i` the six
//! bit-in-word coordinates, `W(u, y) = sum_i gamma^i eq(lo_i, u) eq(hi_i, y)`, so after binding
//! `rho` among the first six variables the remaining sum is
//! `sum_i sum_u gamma^i eq~(lo_i, (rho, u)) s_i~(rho, u)` with
//! `s_i(u) = sum_y eq(hi_i, y) m(u, y)` the claim's 64 lane values
//! ([`dsig_binfield::pcs::lane_evals`], one pass over the words `eq(hi_i, .)` does not vanish on;
//! a claim lifted from a segment reads only that segment's words). The six in-word rounds fold
//! these 64-entry tables. After them, `M(y) = m~(rho, y)` (one byte-table pass) and
//! `W'(y) = sum_i gamma^i eq~(lo_i, rho) eq(hi_i, y)` are tables of `2^(n-6)` entries, folded by
//! the remaining rounds.
//!
//! **Soundness** (Lean: `Dsig.Spine.ClaimBatch.claim_batch_sound`). If some claim is false,
//! `sum_i gamma^i (m~(z_i) - v_i)` is a nonzero polynomial in `gamma` of degree below the number
//! of claims `K`, so at most `K - 1` values of `gamma` hide it; for every other `gamma` the
//! batched sum is false and the sum-check ends at a point where the reduced claim is false
//! except on a `2n / 2^320` fraction of its challenges. Every claim is absorbed before `gamma`:
//! values chosen after it can cancel (`v_0 + gamma d`, `v_1 + d`).

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::pcs::lane_evals;
use dsig_binfield::poly::{StreamingEq, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::par;

use crate::bit_stream::ByteLut;

/// `m~(point) = value` on a packed bit table (`point[i]` binds index bit `i`).
pub type BinClaim = (Vec<BinExt>, BinExt);

const LABEL_HEAD: &[u8] = b"dsig-slab/claim-batch/v1";
const LABEL_POINT: &[u8] = b"dsig-slab/claim-batch/point";
const LABEL_VALUE: &[u8] = b"dsig-slab/claim-batch/value";
const LABEL_ROUND: &[u8] = b"dsig-slab/claim-batch/round";
const LABEL_FINAL: &[u8] = b"dsig-slab/claim-batch/final";

/// Bit-in-word variables, bound first.
const LANE_VARS: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof {
    /// `(c0, c2)` of each round polynomial, variable `0` first.
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(r)` at the sum-check point `r`.
    pub value: BinExt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimBatchError {
    /// No claims, claims on different numbers of variables, fewer than 7 variables, a table of
    /// the wrong size, or a proof with the wrong round count.
    Shape,
    /// The final round claim is not `value * W~(r)`.
    FinalCheck,
}

impl ClaimBatchProof {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * BIN_EXT_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        for e in self.rounds.iter().flatten().chain([&self.value]) {
            out.extend_from_slice(&e.to_bytes());
        }
        out
    }

    /// Decode a proof over `num_vars` variables; `None` unless the length is exact.
    pub fn from_bytes(num_vars: usize, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != (2 * num_vars + 1) * BIN_EXT_BYTES {
            return None;
        }
        let mut elems = bytes.chunks_exact(BIN_EXT_BYTES).map(|c| BinExt::from_bytes(c.try_into().unwrap()));
        let rounds = (0..num_vars).map(|_| Some([elems.next()?, elems.next()?])).collect::<Option<_>>()?;
        Some(Self { rounds, value: elems.next()? })
    }
}

/// Absorb the claims and draw the batching coefficients `gamma^0, gamma^1, ...`.
fn bind_claims(t: &mut BinTranscript, num_vars: usize, claims: &[BinClaim]) -> Vec<BinExt> {
    let mut head = [0u8; 16];
    head[..8].copy_from_slice(&(num_vars as u64).to_le_bytes());
    head[8..].copy_from_slice(&(claims.len() as u64).to_le_bytes());
    t.absorb(LABEL_HEAD, &head);
    for (z, v) in claims {
        t.absorb_ext(LABEL_POINT, z);
        t.absorb_ext(LABEL_VALUE, &[*v]);
    }
    let gamma = t.challenge_ext();
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(claims.len()).collect()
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

/// `(c0, c2)` of `sum_j (a_{2j} + X (a_{2j} + a_{2j+1})) (b_{2j} + X (b_{2j} + b_{2j+1}))`.
fn round_msg(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    const PAIRS: usize = 1 << 11;
    par::fold_range(
        (a.len() / 2).div_ceil(PAIRS),
        2,
        || [BinExt::ZERO; 2],
        |[x0, x2], blk| {
            let lo = 2 * PAIRS * blk;
            let hi = (lo + 2 * PAIRS).min(a.len());
            let [p0, p2] = pair_products_c02(&a[lo..hi], &b[lo..hi]);
            [x0 ^ p0, x2 ^ p2]
        },
        |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
    )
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
    let n = shape(claims)?;
    if words.len() != 1usize << (n - LANE_VARS) {
        return Err(ClaimBatchError::Shape);
    }
    let coef = bind_claims(t, n, claims);
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);

    // In-word rounds: per claim the 64-entry weight `gamma^i eq(lo_i, .)` and lane table `s_i`.
    let mut tables: Vec<(Vec<BinExt>, Vec<BinExt>)> = claims
        .iter()
        .zip(&coef)
        .map(|((z, _), &c)| {
            let weight = eq_table(&z[..LANE_VARS]).into_iter().map(|e| c * e).collect();
            let lanes = lane_evals(words.len(), |w| words[w], &z[LANE_VARS..]).to_vec();
            (weight, lanes)
        })
        .collect();
    for _ in 0..LANE_VARS {
        let msg = tables.iter().fold([BinExt::ZERO; 2], |[x0, x2], (w, s)| {
            let [p0, p2] = pair_products_c02(w, s);
            [x0 ^ p0, x2 ^ p2]
        });
        let r = send(t, msg);
        rounds.push(msg);
        point.push(r);
        for (w, s) in &mut tables {
            *w = fold(w, r);
            *s = fold(s, r);
        }
    }

    // Word rounds over `W'(y)` and `M(y) = m~(rho, y)`.
    let lut = ByteLut::new(eq_table(&point).as_slice().try_into().expect("six bound variables"));
    let mut m = vec![BinExt::ZERO; words.len()];
    par::for_each_chunk_mut(&mut m, 1 << 12, |off, part| {
        let mut chunks = part.chunks_exact_mut(8);
        let mut at = off;
        for out in &mut chunks {
            let w8: [u64; 8] = core::array::from_fn(|k| words[at + k]);
            if w8.iter().any(|&v| v != 0) {
                out.copy_from_slice(&lut.eval8(&w8));
            }
            at += 8;
        }
        for out in chunks.into_remainder() {
            *out = lut.eval(words[at]);
            at += 1;
        }
    });
    let mut w = vec![BinExt::ZERO; words.len()];
    for ((z, _), (wt, _)) in claims.iter().zip(&tables) {
        StreamingEq::new(&z[LANE_VARS..]).accumulate_scaled(&mut w, wt[0]);
    }
    for _ in LANE_VARS..n {
        let msg = round_msg(&w, &m);
        let r = send(t, msg);
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    let value = m[0];
    t.absorb_ext(LABEL_FINAL, &[value]);
    Ok((ClaimBatchProof { rounds, value }, point))
}

/// Verify [`prove_claim_batch`] for `claims`; returns the reduced claim `(r, m~(r))`, which the
/// caller must still discharge against the table's commitment.
pub fn verify_claim_batch(
    claims: &[BinClaim],
    proof: &ClaimBatchProof,
    t: &mut BinTranscript,
) -> Result<BinClaim, ClaimBatchError> {
    let n = shape(claims)?;
    if proof.rounds.len() != n {
        return Err(ClaimBatchError::Shape);
    }
    let coef = bind_claims(t, n, claims);
    let mut claim = claims.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
    let mut point = Vec::with_capacity(n);
    for msg in &proof.rounds {
        let r = send(t, *msg);
        claim = round_eval(claim, *msg, r);
        point.push(r);
    }
    let w_at = claims.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((z, _), c)| acc ^ (*c * eq_eval(z, &point)));
    if claim != proof.value * w_at {
        return Err(ClaimBatchError::FinalCheck);
    }
    t.absorb_ext(LABEL_FINAL, &[proof.value]);
    Ok((point, proof.value))
}

#[cfg(test)]
mod tests;
