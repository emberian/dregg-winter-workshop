//! The preimage of the S03 key, shared by the crate (`salted::program`) and its
//! build script, which compares the key of the pinned graph with the key Lean
//! emits (`P3S03Forms.keyOf`).

/// The tag of every salted S03 hash; the key is its role 3.
pub const MAGIC: &[u8; 8] = b"DWWP3S03";

/// Keccak-256 of these bytes is the key of `plan` at log inverse rate `rate`.
pub fn preimage(plan: &[u8], rate: usize) -> Vec<u8> {
    let label = b"Pool5/Poly64-192/Keccak256/23/104/4/2/4/ood1/pow0/salt8/fold6/";
    [MAGIC.as_slice(), &[3], label, &[rate as u8], plan].concat()
}
