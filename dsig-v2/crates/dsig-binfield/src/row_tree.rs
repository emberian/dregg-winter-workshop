//! Quarter row commitment. Encode each row on the same coset and authenticate
//! all 32 symbols at a sampled position as a single addressed leaf.

use std::sync::LazyLock;

use crate::gf64::GF2_64 as K;
use crate::merkle::{BinDigest, BinMerkleTree, bin_root_from_opening, hash_leaf_gf64};
use crate::pcs::{Subspaces, prefix};
use crate::poly::eq_table;
use dsig_field::par;

use super::{COLS, DOMAIN, ROUNDS, ROWS};

const COLUMN_BITS: usize = COLS.ilog2() as usize;
const HEIGHT: usize = DOMAIN.ilog2() as usize;
const TREE_ID: u64 = b'R' as u64;

// Keep the coordinates of matrix_opening.py. The first five steps of the
// original coset were row variables, so the row encoder starts at step five.
static COSET: LazyLock<Subspaces> =
    LazyLock::new(|| Subspaces::coset(ROUNDS + HEIGHT, ROUNDS + COLUMN_BITS));

/// Weights on Boolean row values. Pulling the novel-basis monomials back
/// through Möbius gives the equality polynomial at the normalized coordinates.
pub(super) fn weights(index: usize) -> Vec<K> {
    assert!(index < DOMAIN);
    let point: [K; COLUMN_BITS] = std::array::from_fn(|s| COSET.point(ROUNDS + s, index >> s));
    eq_table(&point)
}

pub(super) struct Tree {
    columns: Vec<K>,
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
            let values: [u64; COLS] = std::array::from_fn(|j| table[super::table_index(i, j)]);
            prefix::encode_one_row(&values, HEIGHT, &luts).1
        });
        let (columns, merkle) = prefix::transpose_and_build_tree_simd(TREE_ID, &rows, DOMAIN);
        Self { columns, merkle }
    }

    pub(super) fn root(&self) -> BinDigest {
        self.merkle.root()
    }

    pub(super) fn column(&self, index: usize) -> [K; ROWS] {
        self.columns.as_chunks::<ROWS>().0[index]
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
        let table: Vec<_> = (0..16384).map(|_| rng.next_u64()).collect();
        let tree = Tree::new(&table);
        let indices = [0, 1, 511, 512, 0x2aa55, DOMAIN - 1];
        let mut columns = indices.map(|i| tree.column(i));
        for (&index, col) in indices.iter().zip(&columns) {
            let w = weights(index);
            assert_eq!(w.len(), 512);
            let mut expected = [K::ZERO; 32];
            for (u, row) in table.chunks_exact(256).enumerate() {
                let i = u >> 1;
                let physical = i ^ ((i & 3) << 3);
                for (y, &value) in row.iter().enumerate() {
                    expected[physical] ^= K(value) * w[2 * y + (u & 1)];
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
