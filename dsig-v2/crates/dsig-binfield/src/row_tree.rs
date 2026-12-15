//! Quarter row commitment. Encode each row on the same coset and authenticate
//! all 32 symbols at a sampled position as a single addressed leaf.

use std::sync::LazyLock;

use crate::gf64::GF2_64 as K;
use crate::merkle::{BinDigest, BinMerkleTree, bin_root_from_opening, hash_leaf_gf64};
use crate::pcs::{Subspaces, bit_reverse, prefix};
use dsig_field::par;

use super::{COLS, DOMAIN, PAD, PAD_END, ROUNDS, ROWS};

const COLUMN_BITS: usize = COLS.ilog2() as usize;
const HEIGHT: usize = DOMAIN.ilog2() as usize;
const TREE_ID: u64 = b'R' as u64;

// Keep the coordinates of matrix_opening.py. The first five steps of the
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
        let merkle = crate::merkle::tree_of_gf64_columns(TREE_ID, &rows);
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
        .map(|(&i, col)| (i, hash_leaf_gf64(TREE_ID, i as u64, col)))
        .collect();
    // Also enforces a nonempty, strictly increasing index set and exact sibling count.
    bin_root_from_opening(TREE_ID, HEIGHT, &leaves, siblings) == Some(*root)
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
