//! Replay a public one-claim WHIR proof with a recording Keccak challenger.
//! This is a differential reference. The independent replay lives in p3_transcript.py.
use p3_binary_field::{BinaryChallenger, Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{
    BitCommitment, CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64,
};
use p3_challenger::HashChallenger;
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
use p3_symmetric::CryptographicHasher;
use std::{
    io::{self, Write},
    path::PathBuf,
};
#[derive(Clone)]
struct Trace;
impl CryptographicHasher<u8, [u8; 32]> for Trace {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, i: I) -> [u8; 32] {
        let msg: Vec<_> = i.into_iter().collect();
        let answer = Keccak256Hash.hash_slice(&msg);
        let mut out = io::stdout().lock();
        out.write_all(&(msg.len() as u32).to_le_bytes()).unwrap();
        out.write_all(&msg).unwrap();
        out.write_all(&answer).unwrap();
        answer
    }
}
fn main() {
    let root_dir = PathBuf::from(std::env::args().nth(1).unwrap());
    let read = |name: &str| std::fs::read(root_dir.join(format!("{name}.bin"))).unwrap();
    let field = |s: &[u8]| {
        F::new(std::array::from_fn(|i| {
            K::from_le_bytes(s[8 * i..][..8].try_into().unwrap())
        }))
    };
    let point = Point::new(read("point").chunks_exact(24).map(field).collect());
    let claim = WeightedClaim {
        opening: WeightedOpening {
            high: point,
            low_weights: (0..64).map(|i| F::from(K::new(1 << i))).collect(),
        },
        value: field(&read("value")),
    };
    let root = postcard::from_bytes(&read("root")).unwrap();
    let proof = postcard::from_bytes(&read("opening")).unwrap();
    let params = CommitmentParams {
        security_bits: 104,
        query_grinding: 0,
        log_inv_rate: 5,
        first_folding: 4,
        first_reduction: 2,
        folding: 4,
        commitment_ood: true,
    };
    type C = BinaryChallenger<K, HashChallenger<u8, Trace, 32>>;
    let pcs = BitCommitment::<K, F, keccak64::Mmcs, C>::new(23, &params, 1, |cap| {
        keccak64::Mmcs::new(
            keccak64::Hash::new(Keccak256Hash),
            keccak64::Compress::new(Keccak256Hash),
            cap,
        )
    })
    .unwrap();
    let mut sponge = C::from_hasher(Vec::new(), Trace);
    pcs.observe(&root, &mut sponge);
    pcs.verify(&root, &[claim], &proof, &mut sponge).unwrap();
}
