//! Retain the message and upper tree. Regenerate whole queried cosets once.
//! Research route, compiled only with `--cfg p3_stream_salts --cfg p3_cosets`
//! against Plonky3 0d80373 with `../p3-cosets.patch` applied (an opening-only
//! Reed-Solomon commitment handle) and direct p3-binary-dft and p3-matrix
//! dependencies. The stock crate build does not include it.
use super::super::MAGIC;
use super::{K, Matrix, SALT, SeedableRng, StdRng, Zeroizing, digest};
use p3_binary_dft::{AdditiveNtt, LchNtt, domain_point};
use p3_keccak::Keccak256Hash;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::{MerkleCap, PrunedMerklePaths};
use p3_symmetric::CryptographicHasher;
use std::collections::{BTreeMap, BTreeSet};
type Digest = [u8; 32];
type Paths = PrunedMerklePaths<u8, 32>;
type Rows = Vec<Vec<Vec<K>>>;

pub struct Commitment {
    message: RowMajorMatrix<K>,
    top: Vec<Vec<Digest>>,
    seed: Zeroizing<[u8; 32]>,
}
// Hash equal-length, fully tagged messages together so the Wasm SIMD
// implementation can evaluate both lanes of the Keccak permutation.
fn layers(leaves: Vec<Digest>) -> Vec<Vec<Digest>> {
    let mut levels = vec![leaves];
    let mut bytes = Vec::new();
    while levels.last().unwrap().len() > 1 {
        let current = levels.last().unwrap();
        bytes.clear();
        for pair in current.chunks_exact(2) {
            bytes.extend_from_slice(MAGIC);
            bytes.push(1);
            bytes.extend_from_slice(pair.as_flattened());
        }
        let mut next = vec![[0; 32]; current.len() / 2];
        Keccak256Hash.hash_many(&bytes, &mut next);
        levels.push(next);
    }
    levels
}

struct Subtree {
    rows: RowMajorMatrix<K>,
    salts: RowMajorMatrix<K>,
    levels: Vec<Vec<Digest>>,
}

impl Commitment {
    fn evaluate(&self, coset: usize) -> Subtree {
        let height = self.message.height();
        let encoded = LchNtt::<K>::default()
            .shifted_ntt_batch(self.message.clone(), domain_point(coset * height));
        // One independent stream per subtree. Replay order has no influence on salts.
        let mut input = Zeroizing::new([0; 40]);
        input[..32].copy_from_slice(self.seed.as_ref());
        input[32..].copy_from_slice(&(coset as u64).to_le_bytes());
        let mut rng = StdRng::from_seed(digest::<9>(input.as_ref()));
        let salts = RowMajorMatrix::<K>::rand(&mut rng, height, SALT);
        let mut leaves = vec![[0; 32]; height];
        let mut bytes = Vec::with_capacity(128 * (9 + 8 * (encoded.width + SALT)));
        for (chunk, out) in leaves.chunks_mut(128).enumerate() {
            bytes.clear();
            for i in chunk * 128..chunk * 128 + out.len() {
                bytes.extend_from_slice(MAGIC);
                bytes.push(0);
                let start = i * encoded.width;
                for k in encoded.values[start..start + encoded.width]
                    .iter()
                    .chain(&salts.values[i * SALT..(i + 1) * SALT])
                {
                    bytes.extend_from_slice(&k.to_bits().to_le_bytes());
                }
            }
            Keccak256Hash.hash_many(&bytes, out);
        }
        Subtree {
            rows: encoded,
            salts,
            levels: layers(leaves),
        }
    }

    pub fn new<M: Matrix<K>>(matrix: M, rate: usize, seed: Zeroizing<[u8; 32]>) -> Self {
        assert!(matrix.height().is_power_of_two());
        let mut data = Self {
            message: matrix.to_row_major_matrix(),
            top: Vec::new(),
            seed,
        };
        let roots = dsig_field::par::map_range(1usize << rate, 1, |coset| {
            data.evaluate(coset).levels.last().unwrap()[0]
        });

        // Keep only the small tree above the cosets. Its first layer is the
        // sequence of subtree roots, so these digests are compressed directly.
        data.top = layers(roots);
        data
    }
    pub fn cap(&self) -> MerkleCap<K, Digest> {
        MerkleCap::new(self.top.last().unwrap().clone())
    }
    pub fn open(&self, indices: &[usize]) -> (Rows, Paths) {
        let height = self.message.height();
        let top = &self.top;
        let depth = height.ilog2() as usize;
        let mut queries: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (slot, &index) in indices.iter().enumerate() {
            queries
                .entry(index / height)
                .or_default()
                .push((slot, index));
        }
        let mut lower = BTreeMap::new();
        let mut rows = vec![Vec::new(); indices.len()];
        for (coset, slots) in queries {
            let data = self.evaluate(coset);
            assert_eq!(data.levels.last().unwrap()[0], top[0][coset]);
            for (slot, index) in slots {
                let local = index % height;
                let start = local * data.rows.width;
                let mut row = data.rows.values[start..start + data.rows.width].to_vec();
                row.extend_from_slice(&data.salts.values[local * SALT..(local + 1) * SALT]);
                rows[slot] = vec![row];
                for (level, layer) in data.levels[..depth].iter().enumerate() {
                    let digest = layer[(local >> level) ^ 1];
                    lower.insert((level, (index >> level) ^ 1), digest);
                }
            }
        }

        // Recover the canonical pruned proof, ordered by level then parent.
        let mut frontier = indices.iter().copied().collect::<BTreeSet<_>>();
        let mut sibling_hashes = Vec::new();
        for level in 0..depth + top.len() - 1 {
            for &index in &frontier {
                let sibling = index ^ 1;
                if !frontier.contains(&sibling) {
                    sibling_hashes.push(if level < depth {
                        lower[&(level, sibling)]
                    } else {
                        top[level - depth][sibling]
                    });
                }
            }
            frontier = frontier.into_iter().map(|index| index >> 1).collect();
        }
        (rows, Paths { sibling_hashes })
    }
}
