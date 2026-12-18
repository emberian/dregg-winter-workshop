//! A device for the BaseFold commitment ([`crate::basefold`]): the codewords of [`commit`] and of
//! the later rounds of [`open`] are encoded, hashed into their Merkle trees and kept on the
//! device; the host receives the roots, and on opening the queried fibers and their Octopus
//! siblings. Proof bytes are those of the host prover: the device computes the same Montgomery
//! elements, the same leaf messages and the same TurboSHAKE256 digests.
//!
//! The accelerator is attached to a thread by scope ([`with_basefold_accelerator`]). Inside a
//! scope every commitment of a field the device serves runs there and a field it does not serve
//! is an error ([`BaseFoldError::Accelerator`](crate::basefold::BaseFoldError)); outside a scope
//! the host computes everything. A device implementation lives in `dsig-vulkan`
//! (`dsig_vulkan::sidecar`).
//!
//! [`commit`]: crate::basefold::commit
//! [`open`]: crate::basefold::open

use std::cell::RefCell;
use std::rc::Rc;

/// A prime field as the device sees it: Montgomery elements `a 2^(64 L) mod p` of `L` 64-bit
/// little-endian limbs, fully reduced (the representation of [`crate::field::MontFp`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceField {
    pub name: &'static str,
    /// `p`, little-endian 64-bit limbs.
    pub modulus: &'static [u64],
}

impl DeviceField {
    /// 64-bit limbs per element.
    pub fn limbs(&self) -> usize {
        self.modulus.len()
    }
}

/// The twiddles of a [`crate::domain::FoldDomain`] in device words: `tw0[s]`, `tw1[s]` of layer
/// `s`, `tw1` absent for a symmetric domain (`tw1 = -tw0`).
pub struct DomainWords<'a> {
    /// Identifies the domain for the device's cache of resident twiddles (the address of the
    /// process-wide domain; equal keys mean equal twiddles).
    pub key: usize,
    pub log_size: usize,
    pub tw0: Vec<&'a [u64]>,
    pub tw1: Option<Vec<&'a [u64]>>,
}

/// One codeword and its Merkle tree.
///
/// The codeword is the DIF encoding ([`crate::domain::FoldDomain::fft_folded_scalar`]) of
/// `coeffs` on the domain folded `layer` times, `2^(log_size - layer)` scalars of `slots` base
/// elements each. Leaf `i` of the tree is
/// `TurboSHAKE256(prefix || fiber_i || mask_i || salt_i, DOMAIN_IDEAL_ORACLE, digest_bytes)`, with
/// `fiber_i` the codeword's scalars `i 2^fiber_log .. (i + 1) 2^fiber_log`, `mask_i` scalar `i` of
/// the mask codeword (the encoding of `mask` on the domain folded `layer + fiber_log` times, when
/// `mask` is not empty) and `salt_i` bytes `i salt_bytes ..` of `salts`; every field element is
/// written canonically, little-endian. Internal nodes are
/// `TurboSHAKE256(0x01 || left || right, DOMAIN_IDEAL_ORACLE, digest_bytes)`.
pub struct CommitJob<'a> {
    pub field: DeviceField,
    pub domain: DomainWords<'a>,
    pub layer: usize,
    /// Montgomery words of the coefficients (`slots` base elements per scalar).
    pub coeffs: &'a [u64],
    pub slots: usize,
    pub fiber_log: usize,
    /// Montgomery words of the mask's coefficients (`mask_slots` base elements per scalar).
    pub mask: &'a [u64],
    pub mask_slots: usize,
    pub salts: &'a [u8],
    pub salt_bytes: usize,
    pub prefix: u8,
    pub digest_bytes: usize,
}

/// What a device returns for the queried leaves.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeviceOpening {
    /// Each queried leaf's fiber, Montgomery words.
    pub fibers: Vec<u64>,
    /// Each queried leaf's mask scalar, Montgomery words (empty without a mask).
    pub mask: Vec<u64>,
    /// The Octopus-deduplicated sibling digests of the queried leaves, packed flat.
    pub siblings: Vec<u8>,
}

/// A committed codeword resident on the device.
pub trait DeviceCodeword: Send + Sync {
    /// The fibers, mask scalars and Merkle siblings of the sorted unique `leaves`.
    fn open(&self, leaves: &[usize]) -> Result<DeviceOpening, String>;
}

/// A device that commits codewords ([`CommitJob`]).
pub trait BaseFoldAccelerator {
    /// The root of the job's tree and the resident codeword.
    fn commit(&self, job: &CommitJob<'_>) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), String>;
}

thread_local! {
    static ACTIVE: RefCell<Option<Rc<dyn BaseFoldAccelerator>>> = const { RefCell::new(None) };
}

/// Run `f` with `accel` committing every BaseFold codeword on this thread.
pub fn with_basefold_accelerator<R>(accel: Rc<dyn BaseFoldAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<Rc<dyn BaseFoldAccelerator>>);
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            ACTIVE.with(|slot| *slot.borrow_mut() = prev);
        }
    }
    let prev = ACTIVE.with(|slot| slot.borrow_mut().replace(accel));
    let _guard = Guard(prev);
    f()
}

/// The accelerator attached to this thread, if any.
pub(crate) fn active() -> Option<Rc<dyn BaseFoldAccelerator>> {
    ACTIVE.with(|slot| slot.borrow().clone())
}
