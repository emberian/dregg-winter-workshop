//! Seed-backed salt rows for S03. The stock MMCS verifies the same openings.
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
    type ProverData<M> = <Inner as Mmcs<K>>::ProverData<HorizontalPair<M, SaltRows>>;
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
        self.inner.commit(salted)
    }

    fn open_batch<M: Matrix<K>>(
        &self,
        index: usize,
        data: &Self::ProverData<M>,
    ) -> BatchOpening<K, Self> {
        let (rows, siblings) = self.inner.open_batch(index, data).unpack();
        let (values, salts) = split_salts(rows);
        BatchOpening::new(values, (salts, siblings))
    }

    fn get_matrices<'a, M: Matrix<K>>(&self, data: &'a Self::ProverData<M>) -> Vec<&'a M> {
        self.inner
            .get_matrices(data)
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
        let (rows, paths) = self.inner.open_multi_batch(indices, data);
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
