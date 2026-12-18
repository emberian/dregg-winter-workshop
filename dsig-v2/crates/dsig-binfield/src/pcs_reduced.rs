//! Lossless single-stage fiber coding for merged openings.
//!
//! Every queried fiber folds to one already determined final-polynomial value.
//! This is five equations over GF(2^64) on its base symbols. Use the first
//! independent columns in wire order as pivots, transmitting only the others.
//! Challenges, query positions, and final coefficients all precede the Merkle
//! openings. Reconstruction runs before the ordinary leaf hashes and fold checks.
//! This codec does not remove any of those checks or change any challenge.
use super::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FiberWire {
    #[default]
    Full,
    /// Single stage only. Require all `E::WORDS` independent equations (one a word of the field).
    Reduced,
}

struct Equations {
    pivots: Vec<usize>,
    rows: Vec<Vec<GF2_64>>,
}

impl Equations {
    fn new<E: ChallengeField>(subs: &Subspaces, q: usize, challenges: &[(E, E)], value: E) -> Result<Self, BinPcsError> {
        // Transpose the affine fold from the root down to the base symbols.
        let n = E::WORDS;
        let mut weights = vec![E::ONE];
        for (step, &(alpha, beta)) in challenges.iter().enumerate().rev() {
            let base = q * weights.len();
            let mut next = Vec::with_capacity(2 * weights.len());
            for (i, w) in weights.into_iter().enumerate() {
                let j = base + i;
                let hi = fold_pair(E::ZERO, w, subs.twiddle(step, j), subs.point(step + 1, j), alpha, beta);
                next.extend([w ^ hi, hi]);
            }
            weights = next;
        }
        let width = weights.len();
        weights.push(value);
        let mut rows: Vec<Vec<GF2_64>> = (0..n).map(|i| weights.iter().map(|w| w.words()[i]).collect()).collect();
        let mut pivots = vec![0; n];
        let mut rank = 0;
        for col in 0..width {
            let Some(i) = (rank..n).find(|&i| rows[i][col] != GF2_64::ZERO) else {
                continue;
            };
            rows.swap(i, rank);
            let inv = rows[rank][col].inverse();
            for x in &mut rows[rank][col..] {
                *x = *x * inv;
            }
            for i in 0..n {
                if i == rank {
                    continue;
                }
                let scale = rows[i][col];
                for j in col..=width {
                    rows[i][j] = rows[i][j] ^ (scale * rows[rank][j]);
                }
            }
            pivots[rank] = col;
            rank += 1;
            if rank == n {
                return Ok(Self { pivots, rows });
            }
        }
        Err(BinPcsError::Shape)
    }
}

fn width(params: &BinPcsParams) -> Result<usize, BinPcsError> {
    if params.encoding != OpeningEncoding::Merged
        || params.fold_schedule.len() != 1
        || !(3..=8).contains(&params.fold_schedule[0])
    {
        return Err(BinPcsError::Shape);
    }
    Ok(1 << params.fold_schedule[0])
}

pub(super) fn reduce<E: ChallengeField>(p: &BinPcsParams, proof: &mut BinPcsProof<E>, coins: &OpeningCoins<E>) -> Result<(), BinPcsError> {
    let w = width(p)?;
    let subs = p.subspaces(p.word_vars + 1);
    let full = &mut proof.openings[0].base_fibers;
    if full.len() != coins.queries.len() * w || coins.folds.len() != p.total_folds() {
        return Err(BinPcsError::Shape);
    }
    let mut out = Vec::with_capacity(coins.queries.len() * (w - E::WORDS));
    for (&q, fiber) in coins.queries.iter().zip(full.chunks_exact(w)) {
        let eq = Equations::new(&subs, q, &coins.folds, E::ZERO)?;
        for (i, &x) in fiber.iter().enumerate() {
            if !eq.pivots.contains(&i) {
                out.push(x);
            }
        }
    }
    *full = out;
    Ok(())
}

pub(super) struct Expanded<E> {
    pub(super) proof: BinPcsProof<E>,
    pub(super) expected: Vec<(usize, E)>,
}

pub(super) fn expand<E: ChallengeField>(
    p: &BinPcsParams,
    proof: &BinPcsProof<E>,
    queries: &[usize],
    folds: &[(E, E)],
    subs: &Subspaces,
    scratch: &mut [E],
) -> Result<Expanded<E>, BinPcsError> {
    let w = width(p)?;
    let reduced = &proof.openings[0].base_fibers;
    if reduced.len() != queries.len() * (w - E::WORDS) {
        return Err(BinPcsError::Shape);
    }
    let mut out = vec![GF2_64::ZERO; queries.len() * w];
    let mut evaluate = final_evaluator(p, &proof.final_coeffs, subs, queries.len(), scratch);
    let mut expected = Vec::with_capacity(queries.len());
    let mut iter = reduced.iter();
    for (&q, fiber) in queries.iter().zip(out.chunks_exact_mut(w)) {
        let value = evaluate(q);
        expected.push((q, value));
        let eq = Equations::new(subs, q, folds, value)?;
        for (i, x) in fiber.iter_mut().enumerate() {
            if !eq.pivots.contains(&i) {
                *x = *iter.next().ok_or(BinPcsError::Shape)?;
            }
        }
        for (row, pivot) in eq.rows.iter().zip(eq.pivots) {
            fiber[pivot] = row[..w].iter().zip(fiber.iter()).fold(row[w], |acc, (&a, &b)| acc ^ a * b);
        }
    }
    let mut full = proof.clone();
    full.openings[0].base_fibers = out;
    Ok(Expanded { proof: full, expected })
}
