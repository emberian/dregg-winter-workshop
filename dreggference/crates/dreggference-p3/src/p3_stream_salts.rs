//! Seed-backed salt rows for S03. The stock MMCS verifies the same openings.
//! Research route, compiled only with `--cfg p3_stream_salts`; it needs direct
//! p3-commit and p3-matrix dependencies, which the stock crate build omits.
use std::sync::Mutex;

use p3_commit::{BatchOpening, BatchOpeningRef, Mmcs, MmcsProofGeometry};
use p3_matrix::{Dimensions, Matrix, stack::HorizontalPair};
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use zeroize::Zeroizing;

use super::{K, SALT, StockTree, Tag, digest};

type Inner = MerkleTreeMmcs<
    K,
    u8,
    SerializingHasher<Tag<0>>,
    CompressionFunctionFromHasher<Tag<1>, 2, 32>,
    2,
    32,
>;

pub struct SaltRows {
    seed: Zeroizing<[u8; 32]>,
    height: usize,
}

impl Matrix<K> for SaltRows {
    fn width(&self) -> usize {
        SALT
    }

    fn height(&self) -> usize {
        self.height
    }

    unsafe fn row_unchecked(&self, row: usize) -> impl Iterator<Item = K> + Send + Sync {
        // Tag 8 is reserved for salt expansion. The fixed-width input is the
        // secret matrix seed, the absolute row number and the block counter.
        let mut msg = Zeroizing::new([0; 41]);
        msg[..32].copy_from_slice(self.seed.as_ref());
        msg[32..40].copy_from_slice(&(row as u64).to_le_bytes());
        let first = digest::<8>(msg.as_ref());
        msg[40] = 1;
        let second = digest::<8>(msg.as_ref());
        let words = std::array::from_fn::<_, SALT, _>(|i| {
            let block = if i < 4 { &first } else { &second };
            let offset = (i % 4) * 8;
            K::from_le_bytes(block[offset..offset + 8].try_into().unwrap())
        });
        words.into_iter()
    }
}

#[cfg(p3_cosets)]
#[path = "p3_cosets.rs"]
mod cosets;

pub enum Handle<M> {
    Dense(<Inner as Mmcs<K>>::ProverData<HorizontalPair<M, SaltRows>>),
    #[cfg(p3_cosets)]
    Cosets(cosets::Commitment),
}

pub struct Tree {
    inner: Inner,
    stock: StockTree,
    rng: Mutex<StdRng>,
}

impl Tree {
    pub fn new(
        hash: SerializingHasher<Tag<0>>,
        compress: CompressionFunctionFromHasher<Tag<1>, 2, 32>,
        cap: usize,
        rng: StdRng,
    ) -> Self {
        Self {
            inner: Inner::new(hash.clone(), compress.clone(), cap),
            // The verifier never draws from this RNG.
            stock: StockTree::new(hash, compress, cap, StdRng::from_seed([0; 32])),
            rng: Mutex::new(rng),
        }
    }
}

impl Clone for Tree {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
            stock: self.stock.clone(),
            rng: Mutex::new(StdRng::from_rng(&mut *self.rng.lock().unwrap())),
        }
    }
}

fn split_salts(rows: Vec<Vec<K>>) -> (Vec<Vec<K>>, Vec<Vec<K>>) {
    rows.into_iter()
        .map(|mut row| {
            let salt = row.split_off(row.len() - SALT);
            (row, salt)
        })
        .unzip()
}

impl Mmcs<K> for Tree {
    type ProverData<M> = Handle<M>;
    type Commitment = <StockTree as Mmcs<K>>::Commitment;
    type Proof = <StockTree as Mmcs<K>>::Proof;
    type MultiProof = <StockTree as Mmcs<K>>::MultiProof;
    type Error = <StockTree as Mmcs<K>>::Error;

    fn proof_geometry(&self, log_height: usize) -> Option<MmcsProofGeometry> {
        self.stock.proof_geometry(log_height)
    }

    fn commit<M: Matrix<K>>(&self, inputs: Vec<M>) -> (Self::Commitment, Self::ProverData<M>) {
        let salted = {
            let mut rng = self.rng.lock().unwrap();
            inputs
                .into_iter()
                .map(|matrix| {
                    let height = matrix.height();
                    let seed = Zeroizing::new(rng.random());
                    HorizontalPair::new(matrix, SaltRows { seed, height })
                })
                .collect()
        };
        let (root, data) = self.inner.commit(salted);
        (root, Handle::Dense(data))
    }

    #[cfg(p3_cosets)]
    fn supports_rs(&self) -> bool {
        true
    }

    #[cfg(p3_cosets)]
    fn commit_rs<M: Matrix<K>>(&self, matrix: M, rate: usize) -> (Self::Commitment, Handle<M>) {
        assert_eq!(self.inner.cap_height(), 0);
        let seed = Zeroizing::new(self.rng.lock().unwrap().random());
        let data = cosets::Commitment::new(matrix, rate, seed);
        (data.cap(), Handle::Cosets(data))
    }

    fn open_batch<M: Matrix<K>>(
        &self,
        index: usize,
        data: &Self::ProverData<M>,
    ) -> BatchOpening<K, Self> {
        let (rows, siblings) = match data {
            Handle::Dense(tree) => self.inner.open_batch(index, tree).unpack(),
            #[cfg(p3_cosets)]
            Handle::Cosets(tree) => {
                let (mut rows, paths) = tree.open(&[index]);
                (rows.pop().unwrap(), paths.sibling_hashes)
            }
        };
        let (values, salts) = split_salts(rows);
        BatchOpening::new(values, (salts, siblings))
    }

    fn get_matrices<'a, M: Matrix<K>>(&self, data: &'a Self::ProverData<M>) -> Vec<&'a M> {
        let tree = match data {
            Handle::Dense(tree) => tree,
            #[cfg(p3_cosets)]
            Handle::Cosets(_) => panic!("RS handles support openings only"),
        };
        self.inner
            .get_matrices(tree)
            .into_iter()
            .map(|mat| &mat.left)
            .collect()
    }

    fn verify_batch(
        &self,
        cap: &Self::Commitment,
        dimensions: &[Dimensions],
        index: usize,
        opening: BatchOpeningRef<'_, K, Self>,
    ) -> Result<(), Self::Error> {
        let (values, proof) = opening.unpack();
        self.stock
            .verify_batch(cap, dimensions, index, BatchOpeningRef::new(values, proof))
    }

    fn open_multi_batch<M: Matrix<K>>(
        &self,
        indices: &[usize],
        data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<K>>>, Self::MultiProof) {
        let (rows, paths) = match data {
            Handle::Dense(tree) => self.inner.open_multi_batch(indices, tree),
            #[cfg(p3_cosets)]
            Handle::Cosets(tree) => tree.open(indices),
        };
        let (values, salts) = rows.into_iter().map(split_salts).unzip();
        (values, (salts, paths))
    }

    fn verify_multi_batch<Row: AsRef<[K]> + PartialEq>(
        &self,
        cap: &Self::Commitment,
        dimensions: &[Dimensions],
        indices: &[usize],
        values: &[Vec<Row>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        self.stock
            .verify_multi_batch(cap, dimensions, indices, values, proof)
    }
}

#[cfg(test)]
mod tests {
    use p3_matrix::dense::RowMajorMatrix;

    use super::*;

    #[cfg(p3_cosets)]
    #[test]
    fn coset_paths_match_dense_openings() {
        use p3_binary_dft::{AdditiveNtt, LchNtt};
        let tree = super::super::factory([42; 32])(0);
        for (height, rate, indices) in [
            (1, 0, vec![0]),
            (8, 2, vec![9, 1, 7, 31, 9, 8]),
            (64, 8, vec![3, 9, 70, 16383, 3]),
        ] {
            let message =
                RowMajorMatrix::new((0..height * 16).map(|x| K::new(x as u64)).collect(), 16);
            let dense = LchNtt::<K>::default().ntt_batch_borrowed(message.as_view(), rate);
            let dims = [dense.dimensions()];
            let (cap, data) = tree.commit_rs(message, rate);
            let (rows, mut proof) = tree.open_multi_batch(&indices, &data);
            for (&index, row) in indices.iter().zip(&rows) {
                assert_eq!(row[0], dense.values[index * 16..(index + 1) * 16]);
                let one = tree.open_batch(index, &data);
                tree.verify_batch(&cap, &dims, index, (&one).into())
                    .unwrap();
            }
            let verify = |proof: &<Tree as Mmcs<K>>::MultiProof| {
                tree.stock
                    .verify_multi_batch(&cap, &dims, &indices, &rows, proof)
            };
            verify(&proof).unwrap();
            for i in 0..proof.1.sibling_hashes.len() {
                proof.1.sibling_hashes[i][0] ^= 1;
                assert!(verify(&proof).is_err());
                proof.1.sibling_hashes[i][0] ^= 1;
            }
            proof.0[0][0][0] = K::new(proof.0[0][0][0].to_bits() ^ 1);
            assert!(verify(&proof).is_err());
        }
    }

    #[test]
    fn salt_openings_match_stock_verifier() {
        let tree = super::super::factory([42; 32])(0);
        let matrix = |height| RowMajorMatrix::new_col((0..height).map(K::new).collect());
        let matrices = vec![matrix(8), matrix(4)];
        let dimensions: Vec<_> = matrices.iter().map(Matrix::dimensions).collect();
        let (cap, data) = tree.commit(matrices.clone());
        let (next_cap, _) = tree.commit(matrices.clone());
        let (cloned_cap, _) = tree.clone().commit(matrices);
        assert_ne!(cap, next_cap);
        assert_ne!(cap, cloned_cap);
        assert_eq!(
            &tree.get_matrices(&data)[1].values,
            &[K::new(0), K::new(1), K::new(2), K::new(3)]
        );

        let (values, path) = tree.open_batch(3, &data).unpack();
        tree.stock
            .verify_batch(&cap, &dimensions, 3, BatchOpeningRef::new(&values, &path))
            .unwrap();

        let indices = [1, 7];
        let (values, mut proof) = tree.open_multi_batch(&indices, &data);
        assert_eq!(values[0], [vec![K::new(1)], vec![K::new(0)]]);
        assert_eq!(values[1], [vec![K::new(7)], vec![K::new(3)]]);
        assert_ne!(proof.0[0][0], proof.0[0][1]);
        assert_ne!(proof.0[0][0], proof.0[1][0]);
        tree.stock
            .verify_multi_batch(&cap, &dimensions, &indices, &values, &proof)
            .unwrap();
        proof.0[0][0][0] = K::new(proof.0[0][0][0].to_bits() ^ 1);
        assert!(
            tree.stock
                .verify_multi_batch(&cap, &dimensions, &indices, &values, &proof)
                .is_err()
        );
    }
}
