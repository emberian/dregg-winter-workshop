//! Fixed parameters for the opt-in folded, salted delivery profile.
//! Per-leaf salting does not hide algebraic answers.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{BooleanWhirData, BooleanWhirDeferredProof};
use p3_keccak::Keccak256Hash;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, CryptographicHasher, SerializingHasher};
use rand::{SeedableRng, rngs::StdRng};

pub const MAGIC: &[u8; 8] = b"DWWP3S03";
pub const SALT: usize = 8;
pub type StockTree = MerkleTreeHidingMmcs<
    K,
    u8,
    SerializingHasher<Tag<0>>,
    CompressionFunctionFromHasher<Tag<1>, 2, 32>,
    StdRng,
    2,
    32,
    SALT,
>;
#[cfg(not(p3_stream_salts))]
pub type Tree = StockTree;
#[cfg(p3_stream_salts)]
#[path = "p3_stream_salts.rs"]
#[rustfmt::skip]
mod stream;
#[cfg(p3_stream_salts)]
pub use stream::Tree;
pub type Data = BooleanWhirData<K, F, Tree>;
pub type Proof = BooleanWhirDeferredProof<K, F, Tree>;

#[derive(Clone, Copy, Debug)]
pub struct Tag<const ROLE: u8>;
impl<const ROLE: u8> CryptographicHasher<u8, [u8; 32]> for Tag<ROLE> {
    fn hash_iter<T: IntoIterator<Item = u8>>(&self, input: T) -> [u8; 32] {
        Keccak256Hash.hash_iter(MAGIC.iter().copied().chain([ROLE]).chain(input))
    }
}
pub fn digest<const ROLE: u8>(data: &[u8]) -> [u8; 32] {
    Tag::<ROLE>.hash_slice(data)
}
pub fn program(plan: &[u8], rate: usize) -> [u8; 32] {
    let label = b"Pool5/Poly64-192/Keccak256/23/104/4/2/4/ood1/pow0/salt8/fold6/";
    Tag::<3>.hash_iter(
        label
            .iter()
            .copied()
            .chain([rate as u8])
            .chain(plan.iter().copied()),
    )
}
pub fn factory(seed: [u8; 32]) -> impl Fn(usize) -> Tree {
    let rng = std::cell::RefCell::new(StdRng::from_seed(seed));
    move |cap| {
        Tree::new(
            SerializingHasher::new(Tag),
            CompressionFunctionFromHasher::new(Tag),
            cap,
            StdRng::from_rng(&mut *rng.borrow_mut()),
        )
    }
}
