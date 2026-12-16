//! Synthetic rate-8 base encoder and opening probe. All input words are public.
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use p3_binary_dft::{AdditiveNtt, LchNtt, domain_point};
use p3_binary_field::Poly64;
use p3_commit::Mmcs;
use p3_matrix::{Dimensions, Matrix, dense::RowMajorMatrix, stack::HorizontalPair};
use p3_merkle_tree::{MerkleCap, MerkleTreeMmcs, PrunedMerklePaths};
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};

#[allow(dead_code)]
mod p3_salted;
use p3_salted::{SALT, Tag, digest};

const HEIGHT: usize = 8192;
const WIDTH: usize = 16;
const RATE: usize = 8;
type Digest = [u8; 32];
type Paths = PrunedMerklePaths<u8, 32>;
type Rows = Vec<Vec<Vec<Poly64>>>;
type Tree = MerkleTreeMmcs<
    Poly64,
    u8,
    SerializingHasher<Tag<0>>,
    CompressionFunctionFromHasher<Tag<1>, 2, 32>,
    2,
    32,
>;

fn node(left: Digest, right: Digest) -> Digest {
    let mut pair = [0; 64];
    pair[..32].copy_from_slice(&left);
    pair[32..].copy_from_slice(&right);
    digest::<1>(&pair)
}

// Public deterministic salts exercise the full S03 leaf width. Wallet
// salts come from fresh secret seeds in the actual browser prover.
struct PublicSaltRows {
    first_row: usize,
    height: usize,
}

impl Matrix<Poly64> for PublicSaltRows {
    fn width(&self) -> usize {
        SALT
    }

    fn height(&self) -> usize {
        self.height
    }

    unsafe fn row_unchecked(&self, row: usize) -> impl Iterator<Item = Poly64> + Send + Sync {
        let mut message = [0; 41];
        message[32..40].copy_from_slice(&((self.first_row + row) as u64).to_le_bytes());
        let first = digest::<8>(&message);
        message[40] = 1;
        let second = digest::<8>(&message);
        let words = std::array::from_fn::<_, SALT, _>(|i| {
            let block = if i < 4 { &first } else { &second };
            let offset = (i % 4) * 8;
            Poly64::from_le_bytes(block[offset..offset + 8].try_into().unwrap())
        });
        words.into_iter()
    }
}

fn with_salts(
    values: RowMajorMatrix<Poly64>,
    first_row: usize,
) -> HorizontalPair<RowMajorMatrix<Poly64>, PublicSaltRows> {
    let height = values.height();
    HorizontalPair::new(values, PublicSaltRows { first_row, height })
}

fn stream(
    tree: &Tree,
    message: &RowMajorMatrix<Poly64>,
    indices: &[usize],
) -> (Digest, Rows, Paths) {
    let ntt = LchNtt::<Poly64>::default();
    let evaluate = |coset| {
        let start = coset * HEIGHT;
        with_salts(
            ntt.shifted_ntt_batch(message.clone(), domain_point(start)),
            start,
        )
    };
    let roots = (0..(1 << RATE))
        .map(|coset| tree.commit_matrix(evaluate(coset)).0.roots()[0])
        .collect::<Vec<_>>();

    // Keep only the small tree above the cosets. Its first layer is the
    // sequence of subtree roots, so these digests are compressed directly.
    let mut top = vec![roots];
    while top.last().unwrap().len() > 1 {
        let next = top
            .last()
            .unwrap()
            .chunks_exact(2)
            .map(|p| node(p[0], p[1]))
            .collect();
        top.push(next);
    }
    let depth = HEIGHT.ilog2() as usize;
    let mut queries: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    for (slot, &index) in indices.iter().enumerate() {
        queries
            .entry(index / HEIGHT)
            .or_default()
            .push((slot, index));
    }
    let mut lower = BTreeMap::new();
    let mut rows = vec![Vec::new(); indices.len()];
    for (coset, slots) in queries {
        let (root, data) = tree.commit_matrix(evaluate(coset));
        assert_eq!(root.roots()[0], top[0][coset]);
        for (slot, index) in slots {
            let (opened, siblings) = tree.open_batch(index % HEIGHT, &data).unpack();
            rows[slot] = opened;
            for (level, digest) in siblings.into_iter().enumerate() {
                lower.insert((level, (index >> level) ^ 1), digest);
            }
        }
    }

    // Recover the canonical pruned proof, ordered by level then parent.
    let mut frontier = indices.iter().copied().collect::<BTreeSet<_>>();
    let mut sibling_hashes = Vec::new();
    for level in 0..depth + RATE {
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
    (top.last().unwrap()[0], rows, Paths { sibling_hashes })
}

fn main() {
    let mode = std::env::args().nth(1).unwrap();
    let t = Instant::now();
    let message = RowMajorMatrix::new(
        (0..WIDTH * HEIGHT)
            .map(|i| Poly64::new((i as u64).wrapping_mul(0x9e3779b97f4a7c15)))
            .collect(),
        WIDTH,
    );
    let tree = Tree::new(
        SerializingHasher::new(Tag),
        CompressionFunctionFromHasher::new(Tag),
        0,
    );
    let mut indices: Vec<_> = (0usize..23)
        .map(|i| (i * 194_641 + 891) % (HEIGHT << RATE))
        .collect();
    // Exercise sharing within a coset, duplicates and the end of the domain.
    indices.extend([891, 890, 8193, (HEIGHT << RATE) - 1]);
    let (root, rows, proof) = match mode.as_str() {
        "dense" => {
            let encoded = LchNtt::<Poly64>::default().ntt_batch_borrowed(message.as_view(), RATE);
            let (root, data) = tree.commit_matrix(with_salts(encoded, 0));
            let (values, proof) = tree.open_multi_batch(&indices, &data);
            (root.roots()[0], values, proof)
        }
        "stream" => stream(&tree, &message, &indices),
        _ => panic!("expected dense or stream"),
    };
    let dims = [Dimensions {
        width: WIDTH + SALT,
        height: HEIGHT << RATE,
    }];
    let cap = MerkleCap::new(vec![root]);
    tree.verify_multi_batch(&cap, &dims, &indices, &rows, &proof)
        .unwrap();
    let bytes = postcard::to_allocvec(&(root, rows, proof)).unwrap();
    println!(
        "{mode} {} bytes in {:.3}s",
        bytes.len(),
        t.elapsed().as_secs_f64()
    );
    std::fs::write(std::env::args_os().nth(2).unwrap(), bytes).unwrap();
}
