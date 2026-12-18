//! Experimental 32-row opening for the hiding Quarter fixture.
//! One word bank claim is batched *after* ring switching. Mixing before
//! switching reveals an extra bank projection (docs/foundations/row-argument.md).
//! This module has no production profile or whole-transcript ZK theorem.
use super::{
    BinCommitment, BinPcsError as Error, BinPcsProof, PhiLut, TreeOpening, WordClaim, lane_evals,
    powers_alpha, sumcheck_challenge, uniform,
};
use crate::{
    BinExt as E, BinTranscript, GF2_64 as K,
    ext::{dot, dot_gf64},
    poly::eq_table,
};

#[cfg(any(test, debug_assertions))]
#[path = "row_h.rs"]
mod row_h;
#[path = "row_rank.rs"]
mod row_rank;
#[path = "row_recover.rs"]
mod row_recover;
#[path = "row_shift.rs"]
mod row_shift;
#[path = "row_tree.rs"]
mod row_tree;
pub use row_shift::RowShiftSolver;

const ROUNDS: usize = 5;
const ROWS: usize = 1 << ROUNDS;
const COLS: usize = 512;
// Two interleaved 64-word pads per physical row. Keep 36 words on
// each side. After 56 samples this leaves 16 free base words for the
// earlier batch (two 320-bit block evaluations need at least ten).
const PAD: usize = 72;
const PAD_END: usize = 128;
pub const SENT: usize = COLS - (PAD_END - PAD);

/// Only these original reserved positions may be shortened. Both the
/// claim batch and the committed code read this same zero-filled table.
pub fn shorten(table: &mut [u64]) {
    assert_eq!(table.len(), ROWS * COLS);
    for row in table.chunks_exact_mut(256) {
        row[PAD / 2..PAD_END / 2].fill(0);
    }
}

const DOMAIN: usize = 1 << 18;
// The row code evaluates 456 coefficients on 2^18 points. The original
// Quarter descriptor below is used only to fix the shared slab allocation.
/// Upper bound on the number of distinct positions in either measurement.
pub const QUERIES: usize = 56;
pub const EVERYDAY_QUERIES: usize = 42;

#[derive(Clone, Copy)]
enum Sampling {
    Standard,
    Everyday,
}

impl Sampling {
    fn draws(self) -> usize {
        match self {
            Self::Standard => QUERIES,
            Self::Everyday => EVERYDAY_QUERIES,
        }
    }

    fn tag(self) -> &'static [u8] {
        match self {
            Self::Standard => b"Quarter/row/32x456/novel/56/18/eta/72/keccak-pair-384/addr10",
            Self::Everyday => b"Quarter/row/32x456/novel/42/18/eta/72/keccak-pair-384/addr10",
        }
    }
}

const POW: u32 = 18;
type Evaluation = (Vec<E>, E);

fn table_index(i: usize, j: usize) -> usize {
    let pair = i ^ ((i & 3) << 3);
    (pair << 9) | ((j & 1) << 8) | (j >> 1)
}

fn physical(index: usize) -> usize {
    let pair = index >> 9;
    let i = pair ^ ((pair & 3) << 3);
    i * COLS + 2 * (index & 255) + ((index >> 8) & 1)
}

pub struct RowState {
    tree: row_tree::Tree,
    commitment: BinCommitment,
}

struct Claim {
    #[cfg(any(test, debug_assertions))]
    coins: (E, E),
    sigma: E,
    right: Vec<E>,
    w: Vec<E>,
}

fn absorb_claim(
    eval: &Evaluation,
    bank: &WordClaim,
    lanes: &[E; 64],
    t: &mut BinTranscript,
) -> Result<(), Error> {
    if eval.0.len() != 20 || bank.terms.is_empty() || bank.terms.len() > ROWS * COLS {
        return Err(Error::Claims);
    }
    if dot(lanes, &eq_table(&eval.0[..6])) != eval.1 {
        return Err(Error::RingSwitch);
    }
    t.absorb_ext(b"eval", &eval.0);
    t.absorb_ext(b"values", &[eval.1, bank.value]);
    t.absorb_count(b"terms", bank.terms.len());
    for &(i, v) in &bank.terms {
        if i >= 48 * 256 || i % 256 < 64 {
            return Err(Error::Claims);
        }
        t.absorb_word(b"index", i as u64);
        t.absorb_ext(b"weight", &[v]);
    }
    t.absorb_ext(b"lanes", lanes);
    Ok(())
}

fn bind(eval: &Evaluation, bank: &WordClaim, lanes: &[E; 64], t: &mut BinTranscript) -> Result<Claim, Error> {
    absorb_claim(eval, bank, lanes, t)?;
    let eta = t.challenge_ext();
    let powers = powers_alpha(t.challenge_ext());
    let sigma = dot_gf64(&powers, &uniform::pack_lanes(lanes)) ^ eta * bank.value;
    let eq = eq_table(&eval.0[6..]);
    let right: Vec<_> = (0..ROWS * COLS)
        .map(|k| eq[table_index(k / COLS, k % COLS)])
        .collect();
    let mut w = vec![E::ZERO; ROWS * COLS];
    PhiLut::new(&powers).apply_xor_slice(&right, &mut w);
    for &(i, v) in &bank.terms {
        w[physical(i)] ^= eta * v;
    }
    Ok(Claim {
        sigma,
        right,
        w,
        #[cfg(any(test, debug_assertions))]
        coins: (eta, powers[1]),
    })
}

// Fold the low bit of the row address, leaving all column positions untouched.
fn fold(a: &mut Vec<E>, x: E) {
    let n = a.len() / 2;
    for i in 0..n {
        let j = (i / COLS) * 2 * COLS + i % COLS;
        a[i] = a[j] ^ x * (a[j] ^ a[j + COLS]);
    }
    a.truncate(n);
}

fn message(f: &[E], w: &[E]) -> [E; 2] {
    let mut c0 = E::ZERO;
    let mut c2 = E::ZERO;
    for (a, b) in f.chunks_exact(2 * COLS).zip(w.chunks_exact(2 * COLS)) {
        c0 ^= dot(&a[..COLS], &b[..COLS]);
        for j in 0..COLS {
            c2 ^= (a[j] ^ a[COLS + j]) * (b[j] ^ b[COLS + j]);
        }
    }
    [c0, c2]
}

fn positions(sampling: Sampling, t: &mut BinTranscript, nonce: u64) -> Result<Vec<usize>, Error> {
    t.absorb_word(b"binpcs/pow", nonce);
    if t.draw_word() & ((1 << POW) - 1) != 0 {
        return Err(Error::Pow);
    }
    let mut indices: Vec<_> = (0..sampling.draws())
        .map(|_| t.challenge_index(DOMAIN.ilog2() as usize))
        .collect();
    indices.sort_unstable();
    indices.dedup();
    Ok(indices)
}

impl RowState {
    pub fn commit(table: &[u64]) -> Self {
        let tree = row_tree::Tree::new(table);
        let commitment = BinCommitment { root: tree.root() };
        Self { tree, commitment }
    }
    pub fn commitment(&self) -> &BinCommitment {
        &self.commitment
    }
    pub fn open(
        &self,
        bound: &super::BoundStatement,
        table: &[u64],
        eval: &Evaluation,
        bank: &WordClaim,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof, Error> {
        self.open_inner(bound, table, eval, bank, t, |_, _, _, _| ())
            .map(|(proof, ())| proof)
    }

    /// Fixed-coin diagnostics only. A solver is sensitive local state and
    /// never a component of the serialized proof.
    pub fn open_with_solver(
        &self,
        bound: &super::BoundStatement,
        table: &[u64],
        eval: &Evaluation,
        bank: &WordClaim,
        t: &mut BinTranscript,
    ) -> Result<(BinPcsProof, RowShiftSolver), Error> {
        let (proof, solver) = self.open_inner(bound, table, eval, bank, t, RowShiftSolver::new)?;
        Ok((proof, solver.ok_or(Error::Shape)?))
    }

    fn open_inner<T>(
        &self,
        bound: &super::BoundStatement,
        table: &[u64],
        eval: &Evaluation,
        bank: &WordClaim,
        t: &mut BinTranscript,
        observe: impl FnOnce(&[E], &[E], &[E], &[usize]) -> T,
    ) -> Result<(BinPcsProof, T), Error> {
        let sampling = check_bound(bound, &self.commitment)?;
        if table.len() != ROWS * COLS || eval.0.len() != 20 {
            return Err(Error::Shape);
        }
        t.absorb_header(b"row", sampling.tag());
        let lanes = lane_evals(table.len(), |i| table[i], &eval.0[6..]);
        let Claim {
            mut sigma,
            right,
            w,
            ..
        } = bind(eval, bank, &lanes, t)?;
        let mut f: Vec<_> = (0..ROWS * COLS)
            .map(|k| E::from_gf64(K(table[table_index(k / COLS, k % COLS)])))
            .collect();
        let mut g = w.clone();
        let mut sumcheck = Vec::with_capacity(ROUNDS);
        let mut r = Vec::with_capacity(ROUNDS);
        for _ in 0..ROUNDS {
            let m = message(&f, &g);
            let x = sumcheck_challenge(t, &mut sigma, m);
            sumcheck.push(m);
            r.push(x);
            fold(&mut f, x);
            fold(&mut g, x);
        }
        if dot(&f, &g) != sigma {
            return Err(Error::Sumcheck);
        }
        if f[PAD..PAD_END].iter().any(|&x| x != E::ZERO) {
            return Err(Error::Shape);
        }
        f.drain(PAD..PAD_END);
        t.absorb_ext(b"Y", &f);
        let pow_nonce = t.find_pow_nonce(b"binpcs/pow", POW, None);
        let indices = positions(sampling, t, pow_nonce)?;
        if !row_rank::check(&right, &w, &r, &indices) {
            return Err(Error::Shape);
        }
        let codec = row_recover::Codec::new(&eq_table(&r)).ok_or(Error::Shape)?;
        let base_fibers = indices
            .iter()
            .flat_map(|&i| codec.pack(&self.tree.column(i)))
            .collect();
        let siblings = self.tree.siblings(&indices);
        Ok((
            BinPcsProof {
                lane_evals: vec![lanes],
                sumcheck,
                fold_terms: vec![],
                inner_roots: vec![],
                final_coeffs: f,
                openings: vec![TreeOpening {
                    base_fibers,
                    ext_fibers: vec![],
                    siblings,
                }],
                pow_nonce,
                canopies: vec![],
                digest_width: crate::merkle::DigestWidth::W48,
            },
            observe(&right, &w, &r, &indices),
        ))
    }
}

/// Both descriptors reserve 16 rows with 64 pad words. Their parent
/// soundness calculations do not automatically transfer to this row code.
pub fn is_quarter(p: &super::BinPcsParams) -> bool {
    sampling(p).is_some()
}

fn sampling(p: &super::BinPcsParams) -> Option<Sampling> {
    if p.bit_vars != 20
        || p.log_inv_rate != 9
        || p.pow_bits != POW
        || p.fold_schedule != [6]
        || p.final_vars != 8
        || p.encoding != super::OpeningEncoding::Merged
    {
        return None;
    }
    match (p.target, p.queries) {
        (super::BinTarget::Qrom128, 58) => Some(Sampling::Standard),
        (super::BinTarget::Classical128, 40) => Some(Sampling::Everyday),
        _ => None,
    }
}

// Sample according to the enclosing verifier's pinned statement. The
// number of distinct indices in a proof cannot select the draw count.
fn check_bound(bound: &super::BoundStatement, root: &BinCommitment) -> Result<Sampling, Error> {
    if bound.root() != &root.root {
        return Err(Error::Shape);
    }
    sampling(bound.params()).ok_or(Error::Shape)
}

/// The full authenticated columns and row weights for the EVM verifier.
/// The projection lists novel-basis coefficients in ascending degree order.
pub struct RowOpening {
    pub root: crate::BinDigest,
    /// EVM transcript frame immediately before row sumcheck, empty for other transcripts.
    pub fs: Vec<u8>,
    /// Pending transcript immediately before eta. Includes the derived claims.
    pub before_eta: Vec<u8>,
    pub indices: Vec<usize>,
    pub columns: Vec<[K; ROWS]>,
    pub siblings: Vec<crate::BinDigest>,
    pub weights: Vec<E>,
    pub projection: Vec<E>,
    /// Verifier-derived values for differential tests. Never accept as proof input.
    pub scalar_start: E,
    pub row_challenges: Vec<E>,
    pub column_weights: Vec<E>,
    /// Normalized coordinates s_0 at the sampled indices.
    pub points: Vec<K>,
    /// s_{j+1} = (s_j² + s_j) * scales[j].
    pub scales: [K; 8],
}

pub fn verify(
    bound: &super::BoundStatement,
    root: &BinCommitment,
    eval: &Evaluation,
    bank: &WordClaim,
    p: &BinPcsProof,
    t: &mut BinTranscript,
) -> Result<(), Error> {
    verify_inner(bound, root, eval, bank, p, t, |_, _, _, _, _, _, _| ())
}

/// Verify the same opening and export the data recovered by verification.
/// A caller must still authenticate the upstream transcript and statement.
pub fn verify_expanded(
    bound: &super::BoundStatement,
    root: &BinCommitment,
    eval: &Evaluation,
    bank: &WordClaim,
    p: &BinPcsProof,
    t: &mut BinTranscript,
) -> Result<RowOpening, Error> {
    let mut prefix = t.clone();
    prefix.absorb_header(b"row", check_bound(bound, root)?.tag());
    absorb_claim(eval, bank, p.lane_evals.first().ok_or(Error::Shape)?, &mut prefix)?;
    let before_eta = prefix.evm_pending_frame().unwrap_or_default().to_vec();
    verify_inner(
        bound,
        root,
        eval,
        bank,
        p,
        t,
        |indices, columns, weights, fs, scalar_start, row_challenges, column_weights| RowOpening {
            before_eta,
            scalar_start,
            row_challenges,
            column_weights,
            fs,
            root: root.root,
            points: indices.iter().copied().map(row_tree::point).collect(),
            scales: row_tree::scales(),
            indices,
            columns,
            siblings: p.openings[0].siblings.clone(),
            weights,
            projection: p.final_coeffs.clone(),
        },
    )
}

fn verify_inner<T>(
    bound: &super::BoundStatement,
    root: &BinCommitment,
    eval: &Evaluation,
    bank: &WordClaim,
    p: &BinPcsProof,
    t: &mut BinTranscript,
    finish: impl FnOnce(Vec<usize>, Vec<[K; ROWS]>, Vec<E>, Vec<u8>, E, Vec<E>, Vec<E>) -> T,
) -> Result<T, Error> {
    let sampling = check_bound(bound, root)?;
    if p.lane_evals.len() != 1
        || p.sumcheck.len() != ROUNDS
        || !p.fold_terms.is_empty()
        || !p.inner_roots.is_empty()
        || p.final_coeffs.len() != SENT
        || p.openings.len() != 1
        || !p.canopies.is_empty()
        || !p.openings[0].ext_fibers.is_empty()
    {
        return Err(Error::Shape);
    }
    t.absorb_header(b"row", sampling.tag());
    let Claim {
        mut sigma,
        mut w,
        #[cfg(any(test, debug_assertions))]
        coins,
        ..
    } = bind(eval, bank, &p.lane_evals[0], t)?;
    let mut r = Vec::with_capacity(ROUNDS);
    let scalar_start = sigma;
    let fs = t.evm_pending_frame().unwrap_or_default().to_vec();
    for &m in &p.sumcheck {
        let x = sumcheck_challenge(t, &mut sigma, m);
        r.push(x);
        fold(&mut w, x);
    }
    let mut expanded = [E::ZERO; COLS];
    expanded[..PAD].copy_from_slice(&p.final_coeffs[..PAD]);
    expanded[PAD_END..].copy_from_slice(&p.final_coeffs[PAD..]);
    let y = &expanded;
    #[cfg(any(test, debug_assertions))]
    if std::env::var_os("DSIG_ROW_H_CHECK").is_some() {
        row_h::compare(&eval.0[6..], bank, coins, &r, &w, y);
    }
    if sigma != dot(y, &w) {
        return Err(Error::Sumcheck);
    }
    t.absorb_ext(b"Y", &p.final_coeffs);
    let indices = positions(sampling, t, p.pow_nonce)?;
    let op = &p.openings[0];
    if op.base_fibers.len() != (ROWS - 5) * indices.len() {
        return Err(Error::Shape);
    }
    let weights = eq_table(&r);
    let codec = row_recover::Codec::new(&weights).ok_or(Error::Shape)?;
    // Five symbols per leaf are uniquely determined by the authenticated
    // weighted sum. Reconstruct *before* hashing, including at repeated draws.
    #[cfg(any(test, debug_assertions))]
    let lookup = std::env::var_os("DSIG_ROW_H_CHECK").map(|_| {
        let mut table: Box<[[E; 16]; 8]> = vec![[E::ZERO; 16]; 8].into_boxed_slice().try_into().unwrap();
        codec.prepare(&mut table);
        table
    });
    let columns: Vec<_> = indices
        .iter()
        .zip(op.base_fibers.as_chunks::<27>().0)
        .map(|(&i, rest)| {
            let target = dot_gf64(y, &row_tree::weights(i));
            let column = codec.recover(rest, target);
            #[cfg(any(test, debug_assertions))]
            if let Some(table) = &lookup {
                assert_eq!(codec.recover_table(rest, target, table), column);
            }
            column
        })
        .collect();
    if !row_tree::verify(&root.root, &indices, &columns, &op.siblings) {
        return Err(Error::Merkle { tree: 0 });
    }
    Ok(finish(indices, columns, weights, fs, scalar_start, r, w))
}
