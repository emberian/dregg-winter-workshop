//! Quarter row commitment. Encode each row on the same coset and authenticate
//! all 32 symbols at a sampled position as a single addressed leaf.

use std::sync::LazyLock;

use crate::gf64::GF2_64 as K;
use crate::merkle::{BinDigest, BinMerkleTree};
use crate::pcs::{Subspaces, bit_reverse, prefix};
use dsig_field::{
    keccak::{keccak_f_batch, keccak256},
    merkle::octopus_root_from_opening,
    par,
};

use super::{COLS, DOMAIN, PAD, PAD_END, ROUNDS, ROWS};

const COLUMN_BITS: usize = COLS.ilog2() as usize;
const HEIGHT: usize = DOMAIN.ilog2() as usize;
const TREE_ID: u64 = b'R' as u64;

// Keep the coordinates of docs/foundations/matrix-opening.md. The first five steps of the
// original coset were row variables, so the row encoder starts at step five.
static COSET: LazyLock<Subspaces> =
    LazyLock::new(|| Subspaces::coset(ROUNDS + HEIGHT, ROUNDS + COLUMN_BITS));

/// The first 72 coefficients are pads. The 384 remaining words follow
/// immediately in degree order, so every row has degree at most 455.
fn coefficients() -> impl Iterator<Item = (usize, usize)> {
    (0..PAD).chain(PAD_END..COLS).enumerate()
}

/// Novel-basis monomials in the original 512 slots. The omitted pad
/// positions have weight zero for every evaluation.
pub(super) fn weights(index: usize) -> Vec<K> {
    assert!(index < DOMAIN);
    let point: [K; COLUMN_BITS] = std::array::from_fn(|s| COSET.point(ROUNDS + s, index >> s));
    let mut basis = [K::ONE; COLS];
    let mut w = vec![K::ZERO; COLS];
    for (degree, j) in coefficients() {
        if degree != 0 {
            let bit = degree.trailing_zeros() as usize;
            basis[degree] = basis[degree & (degree - 1)] * point[bit];
        }
        w[j] = basis[degree];
    }
    w
}

pub(super) fn point(index: usize) -> K {
    COSET.point(ROUNDS, index)
}

pub(super) fn scales() -> [K; 8] {
    std::array::from_fn(|j| COSET.times_y_scales(ROUNDS + j, 1)[1].inverse())
}

// EVM header: level, big-endian u64 index, branch. Keeping the header
// at 10 bytes fits all 32 words plus padding in two Keccak-256 blocks.
// Leaves contain little-endian u64s. Nodes contain two 48-byte children.
// The verifier uses byte-oriented Keccak independently of the SIMD prover.
fn hash_pair(level: u32, index: u64, payload: &[u8]) -> BinDigest {
    let mut buf = [0u8; 10 + 8 * ROWS];
    let b = &mut buf[..10 + payload.len()];
    b[0] = level as u8;
    b[1..9].copy_from_slice(&index.to_be_bytes());
    b[10..].copy_from_slice(payload);
    let mut digest = [0; 48];
    digest[..32].copy_from_slice(&keccak256(b));
    b[9] = 1;
    digest[32..].copy_from_slice(&keccak256(b)[..16]);
    digest
}

// Four columns (or parent nodes), two independent branches per address.
// Absorb one row across the batch at a time to avoid a codeword transpose.
fn hash_batch<const WORDS: usize>(
    level: u32,
    start: u64,
    out: &mut [BinDigest],
    word: impl Fn(usize, usize) -> u64,
) {
    for (batch, dst) in out.chunks_mut(4).enumerate() {
        let mut states = [[0u64; 25]; 8];
        let states = &mut states[..2 * dst.len()];
        for (i, st) in states.iter_mut().enumerate() {
            let address = (start + (4 * batch + i / 2) as u64).swap_bytes();
            st[0] = u64::from(level) | (address << 8);
            st[1] = (address >> 56) | ((i as u64 & 1) << 8);
        }
        // Pack adjacent payload words into Keccak lanes starting at byte 10.
        // Keep the high two bytes of each word across rate boundaries.
        let mut pos = 1;
        let mut carry = [0u64; 4];
        for j in 0..WORDS {
            for (i, pair) in states.chunks_exact_mut(2).enumerate() {
                let x = word(4 * batch + i, j);
                let lane = carry[i] | (x << 16);
                carry[i] = x >> 48;
                pair[0][pos] ^= lane;
                pair[1][pos] ^= lane;
            }
            pos += 1;
            if pos == 17 {
                keccak_f_batch(states);
                pos = 0;
            }
        }
        for (i, st) in states.iter_mut().enumerate() {
            st[pos] ^= carry[i / 2] | (1 << 16);
            st[16] ^= 1 << 63;
        }
        keccak_f_batch(states);
        for (d, pair) in dst.iter_mut().zip(states.chunks_exact(2)) {
            for (bytes, x) in d
                .chunks_exact_mut(8)
                .zip(pair[0][..4].iter().chain(&pair[1][..2]))
            {
                bytes.copy_from_slice(&x.to_le_bytes());
            }
        }
    }
}

fn commit(rows: &[Vec<K>]) -> BinMerkleTree {
    let mut nodes = vec![[0u8; 48]; 2 * DOMAIN];
    par::for_each_chunk_mut(&mut nodes[DOMAIN..], 256, |off, chunk| {
        hash_batch::<ROWS>(0, off as u64, chunk, |i, j| rows[j][off + i].0);
    });
    BinMerkleTree::build_with(TREE_ID, nodes, DOMAIN, |level, start, children, dst| {
        hash_batch::<12>(level, start, dst, |i, j| {
            let child = &children[2 * i + j / 6];
            u64::from_le_bytes(child.as_chunks::<8>().0[j % 6])
        });
    })
}

pub(super) struct Tree {
    rows: Vec<Vec<K>>,
    merkle: BinMerkleTree,
}

impl Tree {
    /// The input is the original 64 × 256 table, including the random pads.
    pub(super) fn new(table: &[u64]) -> Self {
        assert_eq!(table.len(), ROWS * COLS);
        let luts: Vec<_> = (0..COLUMN_BITS)
            .map(|s| COSET.byte_luts(ROUNDS + s))
            .collect();
        let rows = par::map_range(ROWS, 1, |i| {
            let mut reversed = [K::ZERO; COLS];
            for (degree, j) in coefficients() {
                reversed[bit_reverse(degree, COLUMN_BITS)] = K(table[super::table_index(i, j)]);
            }
            prefix::additive_fft_row_seq(&reversed, HEIGHT, &luts)
        });
        // Only the sampled columns are needed after hashing. Preserve the
        // row layout instead of materializing another 64 MiB of fibers.
        let merkle = commit(&rows);
        Self { rows, merkle }
    }

    pub(super) fn root(&self) -> BinDigest {
        self.merkle.root()
    }

    pub(super) fn column(&self, index: usize) -> [K; ROWS] {
        std::array::from_fn(|i| self.rows[i][index])
    }

    pub(super) fn siblings(&self, indices: &[usize]) -> Vec<BinDigest> {
        assert!(indices.windows(2).all(|p| p[0] < p[1]));
        assert!(indices.last().is_none_or(|&i| i < DOMAIN));
        self.merkle.open(indices)
    }
}

pub(super) fn verify(
    root: &BinDigest,
    indices: &[usize],
    columns: &[[K; ROWS]],
    siblings: &[BinDigest],
) -> bool {
    // Reject invalid addresses before the addressed leaf hash packs them.
    if indices.len() != columns.len() || indices.iter().any(|&i| i >= DOMAIN) {
        return false;
    }
    let leaves: Vec<_> = indices
        .iter()
        .zip(columns)
        .map(|(&i, col)| {
            let words = col.map(|v| v.0.to_le_bytes());
            (i, hash_pair(0, i as u64, words.as_flattened()))
        })
        .collect();
    // Also enforces a nonempty, strictly increasing index set and exact sibling count.
    octopus_root_from_opening(HEIGHT, &leaves, siblings, |level, index, left, right| {
        hash_pair(level, index, [*left, *right].as_flattened())
    }) == Some(*root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn authenticated_columns_match_the_original_table() {
        let mut rng = SplitMix64::new(0x726f77);
        // Leave random words in the omitted slots to detect accidental reads.
        let table: Vec<_> = (0..16384).map(|_| rng.next_u64()).collect();
        let tree = Tree::new(&table);
        let indices = [0, 1, 511, 512, 0x2aa55, DOMAIN - 1];
        let mut columns = indices.map(|i| tree.column(i));
        // The coset is the upper half of the next larger linear subspace.
        let linear = Subspaces::on_coset(ROUNDS + HEIGHT + 1, ROUNDS + 9, K::ZERO);
        for (&index, col) in indices.iter().zip(&columns) {
            let mut scalar = [K::ZERO; 512];
            for (j, value) in scalar.iter_mut().enumerate() {
                let degree = match j {
                    0..72 => j,
                    72..128 => continue,
                    _ => j - 56,
                };
                *value = K::ONE;
                for bit in 0..9 {
                    if degree & (1 << bit) != 0 {
                        *value *= linear.point(5 + bit, (DOMAIN | index) >> bit);
                    }
                }
            }
            assert_eq!(weights(index), scalar);
            let mut x = point(index);
            for (j, scale) in scales().into_iter().enumerate() {
                x = (x.square() ^ x) * scale;
                assert_eq!(x, COSET.point(ROUNDS + j + 1, index >> (j + 1)));
            }
            let mut expected = [K::ZERO; 32];
            for (u, row) in table.chunks_exact(256).enumerate() {
                let i = u >> 1;
                let physical = i ^ ((i & 3) << 3);
                for (y, &value) in row.iter().enumerate() {
                    expected[physical] ^= K(value) * scalar[2 * y + (u & 1)];
                }
            }
            assert_eq!(*col, expected);
        }

        let root = tree.root();
        let mut siblings = tree.siblings(&indices);
        assert!(verify(&root, &indices, &columns, &siblings));
        assert!(!verify(&root, &indices, &columns[1..], &siblings));
        assert!(!verify(&root, &[usize::MAX], &columns[..1], &siblings));
        assert!(!verify(&root, &indices, &columns, &siblings[1..]));
        siblings.push(root);
        assert!(!verify(&root, &indices, &columns, &siblings));
        siblings.pop();
        columns[4][31] ^= K::ONE;
        assert!(!verify(&root, &indices, &columns, &siblings));
    }
}
