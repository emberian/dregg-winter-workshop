//! A device that encodes and hashes: the codes of an opening and their trees made elsewhere, the rest of the
//! commitment and the opening on the host, whose transcript and proof bytes are the same either way. So are the two large
//! matrix jobs of the check of an opening's coins ([`uniform`]).
//!
//! [`BinPcsAccelerator`](super::BinPcsAccelerator) is for a device that keeps the committed table and opens it. This is
//! for one behind a slow link (a browser's GPU): it gets coefficients and hands back tables.

use super::*;
use crate::gf64::as_words;

/// One code and its tree: `columns` polynomials in the novel basis, each evaluated on the domain of `2^domain_vars` points
/// whose layer `s` has the twiddles `twiddles[s]`, the values interleaved (`code[i * columns + c]`), and an addressed leaf
/// for every `fiber` consecutive points.
pub struct CodeJob<'a> {
    /// `coeffs[i * columns + c]` is coefficient `i` of polynomial `c`; those not given, up to `2^vars`, are zero.
    pub coeffs: &'a [GF2_64],
    pub columns: usize,
    pub vars: usize,
    pub domain_vars: usize,
    /// Layer `s < vars`: its offset, then its basis ([`Subspaces::twiddle`]).
    pub twiddles: Vec<Vec<GF2_64>>,
    pub fiber: usize,
    pub tree: u64,
    pub hash: BinMerkleHash,
}

/// A device for [`CodeJob`]s and matrices over `GF(2^64)`. One that cannot finish a job does not return: nothing is done again on the host.
pub trait BinCodeDevice {
    /// Write `job`'s code, `columns << domain_vars` elements, and its tree as a heap: `nodes[1]` the root, the leaves the
    /// second half ([`BinMerkleTree::from_heap_nodes`]). `nodes[0]` stays zero.
    fn code_and_tree(&self, job: &CodeJob<'_>, code: &mut [GF2_64], nodes: &mut [BinDigest]);

    /// Whether a job of this many code elements goes to the device. The caller's host makes the others.
    fn takes(&self, code_elements: usize) -> bool;

    /// Whether a matrix job of about this many products in `GF(2^64)` does ([`Self::product`], [`Self::factor`]).
    fn takes_products(&self, products: usize) -> bool;

    /// `out[r][c] = sum_l left[r][l] right[l][c]`, the matrices row-major, an entry of `left` and `out` `limbs` elements.
    fn product(&self, limbs: usize, inner: usize, left: &[GF2_64], right: &[GF2_64], out: &mut [GF2_64]);

    /// Eliminate `matrix` (row-major, `pivots.len()` columns) forward, a column at a time, no row moved: `pivots[c]` is the row
    /// used as column `c`'s pivot, `u32::MAX` for none. A row holds, in the columns of the pivots before its own, the multiples of
    /// their rows that were taken from it, and from its own on what was left.
    fn factor(&self, matrix: &mut [GF2_64], pivots: &mut [u32]);
}

thread_local! {
    static DEVICE: core::cell::RefCell<Option<std::rc::Rc<dyn BinCodeDevice>>> = const { core::cell::RefCell::new(None) };
}

/// Run `f` with the codes and trees of this thread's commitments and openings made on `device`.
pub fn with_code_device<R>(device: std::rc::Rc<dyn BinCodeDevice>, f: impl FnOnce() -> R) -> R {
    struct Restore(Option<std::rc::Rc<dyn BinCodeDevice>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            DEVICE.with(|d| *d.borrow_mut() = self.0.take());
        }
    }
    let _restore = Restore(DEVICE.with(|d| d.borrow_mut().replace(device)));
    f()
}

/// The device of this thread, if it takes a code of `elements` elements.
pub(super) fn device_for(elements: usize) -> Option<std::rc::Rc<dyn BinCodeDevice>> {
    DEVICE.with(|d| d.borrow().clone()).filter(|d| d.takes(elements))
}

pub(super) fn device_for_products(products: usize) -> Option<std::rc::Rc<dyn BinCodeDevice>> {
    DEVICE.with(|d| d.borrow().clone()).filter(|d| d.takes_products(products))
}

/// A verifier refuses a wrong code. Nobody would see a wrong product or rank in the check of an opening's coins, so the host
/// checks those itself, against a vector of `n` elements read from TurboSHAKE256 of the job and the whole answer: `label`, the
/// dimensions `dims`, and the `tables` given and returned. The answer is fixed before the vector is, so as long as the hash
/// behaves as a random function, each wrong answer a device can form passes with probability `2^-64`, one made to miss an
/// earlier vector too. A device can hash as well, so this bounds each answer it tries, not the search for one that passes. The
/// vector is a function of the job alone: no entropy is read, and a proof from a seed stays the same bytes.
fn check_vector(label: &[u8], dims: &[usize], tables: &[&[u64]], n: usize) -> Vec<GF2_64> {
    let dims: Vec<u8> = dims.iter().flat_map(|&d| (d as u64).to_le_bytes()).collect();
    let mut words = vec![0u64; n];
    dsig_field::rng::XofRng::bound(*b"binpcs/code_device/check vector ", label, &[&dims], tables).fill_words(&mut words);
    words.into_iter().map(GF2_64).collect()
}

/// `rows[r][l]` for the rows of `inner` entries that lie end to end in the vectors of `left`, times the matrix with the columns
/// `right`, checked.
pub(super) fn certified_product<E: ChallengeField>(device: &dyn BinCodeDevice, left: &[Vec<E>], inner: usize, right: &[Vec<GF2_64>]) -> Vec<E> {
    let words: Vec<GF2_64> = left.iter().flatten().flat_map(|e| e.words().iter().copied()).collect();
    let by_row: Vec<GF2_64> = (0..inner).flat_map(|l| right.iter().map(move |c| c[l])).collect();
    let rows = words.len() / (inner * E::WORDS);
    let mut out = vec![GF2_64::ZERO; rows * right.len() * E::WORDS];
    device.product(E::WORDS, inner, &words, &by_row, &mut out);

    let tables = [as_words(&words), as_words(&by_row), as_words(&out)];
    let x = check_vector(b"product", &[E::WORDS, rows, inner, right.len()], &tables, right.len());
    let out: Vec<E> = out.chunks_exact(E::WORDS).map(E::from_words).collect();
    assert!(product_holds(left, inner, &by_row, &out, &x), "the device's product is wrong");
    out
}

/// `left (right x) = out x`, `right` row-major with `x.len()` columns.
fn product_holds<E: ChallengeField>(left: &[Vec<E>], inner: usize, right: &[GF2_64], out: &[E], x: &[GF2_64]) -> bool {
    let right_x: Vec<GF2_64> = right.chunks_exact(x.len()).map(|row| gf64_dot(row, x)).collect();
    left.iter().flat_map(|v| v.chunks_exact(inner)).zip(out.chunks_exact(x.len())).all(|(l, o)| dot_gf64(l, &right_x) == dot_gf64(o, x))
}

/// The rank of `matrix` (row-major): what the device says, once its factors show that the rank is no less. The caller compares it
/// with the greatest rank the matrix can have, so one that is too low costs a retry and nothing else.
pub(super) fn certified_rank(device: &dyn BinCodeDevice, matrix: &[GF2_64], rows: usize, cols: usize) -> usize {
    let mut factors = matrix.to_vec();
    let mut pivots = vec![u32::MAX; cols];
    device.factor(&mut factors, &mut pivots);
    let used: Vec<(usize, usize)> = pivots.iter().enumerate().filter(|(_, r)| **r != u32::MAX).map(|(c, &r)| (r as usize, c)).collect();
    let pivot_words: Vec<u64> = pivots.iter().map(|&r| r as u64).collect();
    let x = check_vector(b"factors", &[rows, cols], &[as_words(matrix), as_words(&factors), &pivot_words], used.len());
    assert!(factors_hold(matrix, &factors, &used, rows, cols, &x), "the device's factors are wrong");
    used.len()
}

/// The square matrix `A` of the entries at the pivots' rows and columns is `L U`, `L` with ones and `U` with no zero on the
/// diagonal, both read off `factors`: checked as `L (U x) = A x`. Then `A` is regular, and the whole has at least its rank.
fn factors_hold(matrix: &[GF2_64], factors: &[GF2_64], used: &[(usize, usize)], rows: usize, cols: usize, x: &[GF2_64]) -> bool {
    let mut seen = vec![false; rows];
    if !used.iter().all(|&(r, _)| r < rows && !core::mem::replace(&mut seen[r], true)) {
        return false;
    }
    let at = |m: &[GF2_64], r: usize| -> Vec<GF2_64> { used.iter().map(|&(_, c)| m[r * cols + c]).collect() };
    let lines: Vec<Vec<GF2_64>> = used.iter().map(|&(r, _)| at(factors, r)).collect();
    let ux: Vec<GF2_64> = lines.iter().enumerate().map(|(k, line)| gf64_dot(&line[k..], &x[k..])).collect();
    used.iter().zip(&lines).enumerate().all(|(k, (&(r, _), line))| {
        line[k] != GF2_64::ZERO && gf64_dot(&line[..k], &ux[..k]) ^ ux[k] == gf64_dot(&at(matrix, r), x)
    })
}

/// The inner product.
fn gf64_dot(a: &[GF2_64], b: &[GF2_64]) -> GF2_64 {
    a.iter().zip(b).fold(GF2_64::ZERO, |acc, (&x, &y)| acc ^ x * y)
}

impl Subspaces {
    /// The twiddles of the transform on step `step`'s domain of `2^d` points, as [`CodeJob::twiddles`] has them.
    fn layers(&self, step: usize, vars: usize, d: usize) -> Vec<Vec<GF2_64>> {
        (0..vars)
            .map(|s| core::iter::once(self.offsets[step + s]).chain(self.twiddle_basis[step + s].iter().copied().take(d - s - 1)).collect())
            .collect()
    }
}

/// The code of the words whose coefficients are `coeffs` and its tree: [`commit_tables`]'s.
pub(super) fn committed_code(device: &dyn BinCodeDevice, params: &BinPcsParams, coeffs: &[GF2_64]) -> (Buf<GF2_64>, BinMerkleTree) {
    let m = params.word_vars;
    let d = m + params.log_inv_rate;
    let fiber = 1usize << params.fold_schedule[0];
    let hash = params.merkle_hash();
    let job = CodeJob { coeffs, columns: 1, vars: m, domain_vars: d, twiddles: params.subspaces(m).layers(0, m, d), fiber, tree: 0, hash };
    let mut code = arena::fill(1 << d, GF2_64::ZERO, 1 << 14, |_, _| {});
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * (code.len() / fiber)];
    device.code_and_tree(&job, &mut code, &mut nodes);
    (code, BinMerkleTree::from_device_nodes(0, nodes))
}

/// The code of the stage that starts at fold step `step` and its tree of `2^k`-symbol fibers: [`encode_stage`] and
/// [`BinMerkleHash::tree_of_ext_fibers`].
#[allow(clippy::too_many_arguments)]
pub(super) fn stage_code<E: ChallengeField>(
    device: &dyn BinCodeDevice, params: &BinPcsParams, subs: &Subspaces, step: usize, tree: u64, k: usize, low: &[E], high: E,
) -> (Vec<E>, BinMerkleTree) {
    let vars = params.word_vars - step + 1;
    let d = vars - 1 + params.log_inv_rate;
    assert_eq!(low.len(), 1 << (vars - 1), "the stage's low coefficients");
    let coeffs: Vec<GF2_64> = low.iter().chain(core::iter::once(&high)).flat_map(|c| c.words().iter().copied()).collect();
    let hash = params.merkle_hash();
    let job =
        CodeJob { coeffs: &coeffs, columns: E::WORDS, vars, domain_vars: d, twiddles: subs.layers(step, vars, d), fiber: 1 << k, tree, hash };
    let mut words = vec![GF2_64::ZERO; E::WORDS << d];
    let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 << (d - k)];
    device.code_and_tree(&job, &mut words, &mut nodes);
    let code = words
        .chunks_exact(E::WORDS)
        .map(|w| {
            let mut e = E::ZERO;
            e.words_mut().copy_from_slice(w);
            e
        })
        .collect();
    (code, BinMerkleTree::from_device_nodes(tree, nodes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinExt, BinExt192};
    use core::cell::Cell;
    use dsig_field::rng::XofRng;

    /// The device's contract done plainly, one step at a time; with `wrong`, one element of each matrix answer is off by one.
    struct Plain {
        wrong: bool,
        jobs: Cell<usize>,
    }

    impl BinCodeDevice for Plain {
        fn takes(&self, _: usize) -> bool {
            true
        }

        fn takes_products(&self, _: usize) -> bool {
            true
        }

        fn code_and_tree(&self, job: &CodeJob<'_>, code: &mut [GF2_64], nodes: &mut [BinDigest]) {
            self.jobs.set(self.jobs.get() + 1);
            let w = job.columns;
            for (i, v) in code.iter_mut().enumerate() {
                *v = job.coeffs.get((i / w % (1 << job.vars)) * w + i % w).copied().unwrap_or(GF2_64::ZERO);
            }
            for s in (0..job.vars).rev() {
                for i in (0..1usize << job.domain_vars).filter(|i| i >> s & 1 == 0) {
                    let basis = job.twiddles[s][1..].iter().enumerate().filter(|(b, _)| i >> (s + 1 + b) & 1 == 1);
                    let t = basis.fold(job.twiddles[s][0], |t, (_, &b)| t ^ b);
                    for c in i * w..(i + 1) * w {
                        let odd = code[c + (w << s)];
                        code[c] ^= t * odd;
                        code[c + (w << s)] = code[c] ^ odd;
                    }
                }
            }
            let leaves = nodes.len() / 2;
            job.hash.hash_leaves_gf64_into(job.tree, code, w * job.fiber, &mut nodes[leaves..]);
            for i in (1..leaves).rev() {
                let level = (leaves.ilog2() - i.ilog2()) as u32;
                nodes[i] = job.hash.hash_node(job.tree, level, (i - (1 << i.ilog2())) as u64, &nodes[2 * i].clone(), &nodes[2 * i + 1].clone());
            }
        }

        fn product(&self, limbs: usize, inner: usize, left: &[GF2_64], right: &[GF2_64], out: &mut [GF2_64]) {
            let columns = right.len() / inner;
            for (at, o) in out.iter_mut().enumerate() {
                let (limb, c, r) = (at % limbs, at / limbs % columns, at / limbs / columns);
                *o = (0..inner).fold(GF2_64::ZERO, |acc, l| acc ^ left[(r * inner + l) * limbs + limb] * right[l * columns + c]);
            }
            out[7].0 ^= self.wrong as u64;
        }

        fn factor(&self, matrix: &mut [GF2_64], pivots: &mut [u32]) {
            let cols = pivots.len();
            let rows = matrix.len() / cols;
            let mut left: Vec<usize> = (0..rows).collect();
            for c in 0..cols {
                let Some(k) = left.iter().position(|&r| matrix[r * cols + c] != GF2_64::ZERO) else { continue };
                let p = left.remove(k);
                pivots[c] = p as u32;
                let inv = matrix[p * cols + c].inverse();
                for &r in &left {
                    let f = matrix[r * cols + c] * inv;
                    (c + 1..cols).for_each(|j| matrix[r * cols + j] = matrix[r * cols + j] ^ f * matrix[p * cols + j]);
                    matrix[r * cols + c] = f;
                }
            }
            if let Some(&p) = pivots.get(2).filter(|&&p| p != u32::MAX) {
                matrix[p as usize * cols + 1].0 ^= self.wrong as u64;
            }
        }
    }

    fn plain(wrong: bool) -> std::rc::Rc<Plain> {
        std::rc::Rc::new(Plain { wrong, jobs: Cell::new(0) })
    }

    fn elements<E: ChallengeField>(rng: &mut XofRng, n: usize) -> Vec<E> {
        (0..n).map(|_| E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>())).collect()
    }

    fn opening<E: ChallengeField>(params: &BinPcsParams, words: &[u64]) -> (BinDigest, Vec<u8>) {
        let z: Vec<E> = elements(&mut XofRng::from_seed([2; 32]), params.bit_vars);
        let lanes = lane_evals(words.len(), |i| words[i], &z[6..]);
        let value = lanes.iter().zip(eq_table(&z[..6])).fold(E::ZERO, |acc, (&l, e)| acc ^ (l * e));
        let claims = [(z, value)];
        let (commitment, state) = commit(params, words);
        let proof = open(params, &state, &claims, &mut BinTranscript::new(b"code device")).unwrap();
        verify(params, &commitment, &claims, &proof, &mut BinTranscript::new(b"code device")).unwrap();
        (commitment.root, proof.to_bytes())
    }

    /// Commitments and openings with every code and tree from a device are the host's, at both fields.
    #[test]
    fn a_device_leaves_the_proof_as_it_is() {
        for word_vars in [11, 13] {
            let params = BinPcsParams::for_destination(word_vars + 6, BinTarget::Everyday80, crate::Destination::Offchain).unwrap();
            let mut words = vec![0; 1 << word_vars];
            XofRng::from_seed([1; 32]).fill_words(&mut words);
            let device = plain(false);
            assert_eq!(opening::<BinExt>(&params, &words), with_code_device(device.clone(), || opening::<BinExt>(&params, &words)));
            assert_eq!(opening::<BinExt192>(&params, &words), with_code_device(device.clone(), || opening::<BinExt192>(&params, &words)));
            assert_eq!(device.jobs.get(), 2 * params.fold_schedule.len(), "every code went to it");
        }
    }

    /// Products and ranks from a device are the host's; one that is wrong in a bit stops the prover.
    #[test]
    fn a_wrong_matrix_answer_stops_the_prover() {
        let mut rng = XofRng::from_seed([3; 32]);
        let (inner, columns) = (9, 5);
        let left: Vec<Vec<BinExt>> = (0..3).map(|_| elements(&mut rng, 2 * inner)).collect();
        let right: Vec<Vec<GF2_64>> = (0..columns).map(|_| (0..inner).map(|_| GF2_64(rng.next_u64())).collect()).collect();
        let host: Vec<BinExt> =
            left.iter().flat_map(|v| v.chunks_exact(inner)).flat_map(|l| right.iter().map(|c| dot_gf64(l, c))).collect();
        assert_eq!(certified_product(plain(false).as_ref(), &left, inner, &right), host);

        // Rank 6 of 12 x 10, with a column of zeros and one that depends on those before it.
        let (rows, cols) = (12, 10);
        let words = |rng: &mut XofRng, n| (0..n).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>();
        let (a, mut b) = (words(&mut rng, rows * 6), words(&mut rng, 6 * cols));
        for row in b.chunks_exact_mut(cols) {
            row[0] = GF2_64::ZERO;
            row[3] = row[1] ^ row[2];
        }
        let mut matrix = vec![GF2_64::ZERO; rows * cols];
        plain(false).product(1, 6, &a, &b, &mut matrix);
        assert_eq!(certified_rank(plain(false).as_ref(), &matrix, rows, cols), 6);
        assert_eq!(uniform::FlatMatrix { data: matrix.clone(), rows, cols }.forward_rank(cols), 6);

        let stops = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
        assert!(stops(&|| _ = certified_product(plain(true).as_ref(), &left, inner, &right)));
        assert!(stops(&|| _ = certified_rank(plain(true).as_ref(), &matrix, rows, cols)));
    }

    /// A device whose matrix answers are wrong by an error orthogonal to the vector `x`, in the first row of a product and in
    /// the `U` part of the first pivot's row of a factorization.
    struct Orthogonal {
        x: Vec<GF2_64>,
    }

    impl Orthogonal {
        /// `x_1 e_0 + x_0 e_1`, whose inner product with `x` is `x_1 x_0 + x_0 x_1 = 0`, added at two places.
        fn add(&self, m: &mut [GF2_64], places: [usize; 2], entries: [usize; 2]) {
            m[places[0]] ^= self.x[entries[1]];
            m[places[1]] ^= self.x[entries[0]];
        }
    }

    impl BinCodeDevice for Orthogonal {
        fn takes(&self, _: usize) -> bool {
            true
        }

        fn takes_products(&self, _: usize) -> bool {
            true
        }

        fn code_and_tree(&self, job: &CodeJob<'_>, code: &mut [GF2_64], nodes: &mut [BinDigest]) {
            plain(false).code_and_tree(job, code, nodes);
        }

        fn product(&self, limbs: usize, inner: usize, left: &[GF2_64], right: &[GF2_64], out: &mut [GF2_64]) {
            plain(false).product(limbs, inner, left, right, out);
            self.add(out, [0, limbs], [0, 1]);
        }

        fn factor(&self, matrix: &mut [GF2_64], pivots: &mut [u32]) {
            plain(false).factor(matrix, pivots);
            let cols = pivots.len();
            let used: Vec<usize> = (0..cols).filter(|&c| pivots[c] != u32::MAX).collect();
            let row = pivots[used[0]] as usize * cols;
            self.add(matrix, [row + used[1], row + used[2]], [1, 2]);
        }
    }

    /// An error orthogonal to a vector known beforehand passes the check at that vector; the vector drawn from the answer
    /// itself finds it.
    #[test]
    fn an_error_orthogonal_to_a_known_vector_stops_the_prover() {
        let mut known = vec![0u64; 16];
        XofRng::from_seed(*b"binpcs/code_device/check vector ").fill_words(&mut known);
        let x: Vec<GF2_64> = known.into_iter().map(GF2_64).collect();
        let device = Orthogonal { x: x.clone() };
        let panics = |f: &dyn Fn()| {
            let e = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).expect_err("the wrong answer was taken");
            e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap()
        };
        let mut rng = XofRng::from_seed([4; 32]);

        let (inner, columns) = (9, 5);
        let left: Vec<Vec<BinExt>> = (0..3).map(|_| elements(&mut rng, 2 * inner)).collect();
        let right: Vec<Vec<GF2_64>> = (0..columns).map(|_| (0..inner).map(|_| GF2_64(rng.next_u64())).collect()).collect();
        let words: Vec<GF2_64> = left.iter().flatten().flat_map(|e| e.words().iter().copied()).collect();
        let by_row: Vec<GF2_64> = (0..inner).flat_map(|l| right.iter().map(move |c| c[l])).collect();
        let answer = |d: &dyn BinCodeDevice| -> Vec<BinExt> {
            let mut out = vec![GF2_64::ZERO; 6 * columns * BinExt::WORDS];
            d.product(BinExt::WORDS, inner, &words, &by_row, &mut out);
            out.chunks_exact(BinExt::WORDS).map(BinExt::from_words).collect()
        };
        assert_ne!(answer(&device), answer(plain(false).as_ref()));
        assert!(product_holds(&left, inner, &by_row, &answer(&device), &x[..columns]), "the error is orthogonal to the known vector");
        assert_eq!(panics(&|| _ = certified_product(&device, &left, inner, &right)), "the device's product is wrong");

        let (rows, cols) = (8, 8);
        let matrix: Vec<GF2_64> = (0..rows * cols).map(|_| GF2_64(rng.next_u64())).collect();
        let factored = |d: &dyn BinCodeDevice| {
            let (mut factors, mut pivots) = (matrix.clone(), vec![u32::MAX; cols]);
            d.factor(&mut factors, &mut pivots);
            (factors, pivots)
        };
        let (factors, pivots) = factored(&device);
        assert_ne!(factors, factored(plain(false).as_ref()).0);
        let used: Vec<(usize, usize)> = pivots.iter().enumerate().map(|(c, &r)| (r as usize, c)).collect();
        assert!(factors_hold(&matrix, &factors, &used, rows, cols, &x[..cols]), "the error is orthogonal to the known vector");
        assert_eq!(panics(&|| _ = certified_rank(&device, &matrix, rows, cols)), "the device's factors are wrong");
    }
}
