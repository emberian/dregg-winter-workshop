//! Merkle suite selection and recording of verified Keccak multiproofs.

use super::*;

/// The inputs of a verified Keccak Merkle multiproof.
///
/// Leaves are at level zero, and the root is at level `height`. Leaf positions
/// are strictly increasing. Siblings follow the order of [`BinMerkleTree::open`]:
/// traverse levels bottom-up, and within each level supply absent siblings in
/// order of the increasing positions of their known counterparts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakMerkleWitness {
    pub tree_id: u64,
    pub height: usize,
    /// Sorted positions and their complete leaf payloads in little-endian wire order.
    pub leaves: Vec<(usize, Vec<u8>)>,
    pub siblings: Vec<BinDigest>,
    pub root: BinDigest,
}

thread_local! {
    static WITNESSES: core::cell::RefCell<Option<Vec<KeccakMerkleWitness>>> =
        const { core::cell::RefCell::new(None) };
}

/// Record root-checked Keccak multiproofs on this thread during verification.
///
/// A failed outer verification may have checked some Merkle roots before
/// rejecting the proof. Use the returned witnesses for replay only if the
/// outer verification succeeds.
pub fn with_keccak_merkle_witness<R>(f: impl FnOnce() -> R) -> (R, Vec<KeccakMerkleWitness>) {
    struct Restore(Option<Vec<KeccakMerkleWitness>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            WITNESSES.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(WITNESSES.with(|slot| slot.replace(Some(Vec::new()))));
    let result = f();
    let witnesses = WITNESSES.with(|slot| slot.take().expect("active witness collector"));
    (result, witnesses)
}

/// Whether [`with_keccak_merkle_witness`] is collecting on this thread.
pub(crate) fn keccak_merkle_witness_active() -> bool {
    WITNESSES.with(|slot| slot.borrow().is_some())
}

pub(super) struct MerkleOpeningCheck<'a> {
    pub params: &'a BinPcsParams,
    pub tree_id: u64,
    pub height: usize,
    pub positions: &'a [usize],
    pub width: usize,
    pub siblings: &'a [BinDigest],
    pub root: BinDigest,
}

impl MerkleOpeningCheck<'_> {
    pub(super) fn verify_gf64(self, fibers: &[GF2_64]) -> Result<(), BinPcsError> {
        self.verify(fibers, |fiber| {
            fiber.iter().flat_map(|v| v.0.to_le_bytes()).collect()
        })
    }

    pub(super) fn verify_ext<E: ChallengeField>(self, fibers: &[E]) -> Result<(), BinPcsError> {
        self.verify(fibers, |fiber| {
            fiber.iter().flat_map(|v| ChallengeField::to_bytes(*v).as_ref().to_vec()).collect()
        })
    }

    fn verify<F: dsig_field::Field>(
        self,
        fibers: &[F],
        payload: impl Fn(&[F]) -> Vec<u8>,
    ) -> Result<(), BinPcsError> {
        if self.positions.len().checked_mul(self.width) != Some(fibers.len()) {
            return Err(BinPcsError::Shape);
        }
        let mode = self.params.merkle_hash();
        let pairs = || {
            self.positions
                .iter()
                .copied()
                .zip(fibers.chunks_exact(self.width))
        };
        let digests: Vec<_> = pairs()
            .map(|(q, fiber)| (q, mode.hash_field_leaf(self.tree_id, q as u64, fiber)))
            .collect();
        let actual = mode.root_from_opening(self.tree_id, self.height, &digests, self.siblings);
        if actual != Some(self.root) {
            return Err(BinPcsError::Merkle {
                tree: self.tree_id as usize,
            });
        }
        if self.params.uses_keccak_merkle() {
            WITNESSES.with(|slot| {
                if let Some(witnesses) = slot.borrow_mut().as_mut() {
                    witnesses.push(KeccakMerkleWitness {
                        tree_id: self.tree_id,
                        height: self.height,
                        leaves: pairs().map(|(q, fiber)| (q, payload(fiber))).collect(),
                        siblings: self.siblings.to_vec(),
                        root: self.root,
                    });
                }
            });
        }
        Ok(())
    }
}
