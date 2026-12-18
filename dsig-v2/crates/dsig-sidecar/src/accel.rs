//! A device for the sidecar prover's two heavy parts, with proof bytes those of the host prover:
//!
//! * the BaseFold commitment ([`crate::basefold`]): the codewords of [`commit`] and of the later
//!   rounds of [`open`] are encoded, hashed into their Merkle trees and kept on the device; the
//!   host receives the roots, and on opening the queried fibers and their Octopus siblings. The
//!   device computes the same field words, the same leaf messages and the same
//!   TurboSHAKE256 digests.
//! * the GKR's tables ([`crate::quad_gkr`]): each layer's output weights, its phase tables
//!   `A_j` and `H_j` from the circuit's wiring, and the sumcheck rounds over them (sums and folds)
//!   run on the device, the layer values resident there; the host receives each round's three
//!   sums and the last pair, and runs the protocol (masks, transcript) itself.
//!
//! The accelerator is attached to a thread by scope ([`with_sidecar_accelerator`]). Inside a
//! scope every commitment and GKR of a field the device serves runs there, and a field it does
//! not serve is an error ([`BaseFoldError::Accelerator`](crate::basefold::BaseFoldError),
//! [`GkrError::Accelerator`](crate::quad_gkr::GkrError)); outside a scope the host computes
//! everything. A device implementation lives in `dsig-vulkan` (`dsig_vulkan::sidecar`).
//!
//! [`commit`]: crate::basefold::commit
//! [`open`]: crate::basefold::open

use std::cell::RefCell;
use std::rc::Rc;

/// A prime field as the device sees it: elements of `L` 64-bit little-endian limbs, fully
/// reduced, in the form [`crate::field::MontFp`] holds them ([`crate::field::Form`]: the value
/// for `2^255 - 19`, `a 2^(64 L) mod p` for BLS12-381), so host and device words are the same.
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

/// A [`crate::domain::FoldDomain`] for the device: its twiddles, or how to build them there.
pub struct DomainWords<'a> {
    /// Identifies the domain for the device's cache of resident twiddles: the field's name and
    /// the domain's size (each field has one domain of each size).
    pub key: (&'static str, usize),
    pub log_size: usize,
    pub source: DomainSource<'a>,
}

/// Where a device's twiddles come from.
pub enum DomainSource<'a> {
    /// `tw0[s]`, `tw1[s]` of layer `s`, `tw1` absent for a symmetric domain (`tw1 = -tw0`).
    Twiddles { tw0: Vec<&'a [u64]>, tw1: Option<Vec<&'a [u64]>> },
    /// An elliptic-curve FFT domain the device builds ([`crate::ecfft::DevicePlan`]).
    Ecfft(&'a EcfftWords),
}

/// [`crate::ecfft::DevicePlan`] in words: `a2`; `layers` steps and the coset offsets
/// as `(x, y)` element pairs; `layers - 1` isogenies as `(xk, A, B)` element triples.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EcfftWords {
    pub layers: usize,
    pub a2: Vec<u64>,
    pub steps: Vec<u64>,
    pub offsets: Vec<u64>,
    pub isos: Vec<u64>,
}

/// One codeword and its Merkle tree.
///
/// The codeword is the DIF encoding ([`crate::domain::FoldDomain::fft_folded_scalar`]) of
/// `coeffs` on the domain folded `layer` times, `2^(log_size - layer)` scalars of `slots` base
/// elements each. Leaf `i` of the tree is
/// `TurboSHAKE256(prefix || fiber_i || mask_i || salt_i, DOMAIN_IDEAL_ORACLE, digest_bytes)`, with
/// `fiber_i` the codeword's scalars `i 2^fiber_log .. (i + 1) 2^fiber_log`, `mask_i` scalar `i` of
/// the mask codeword (the encoding of `mask` on the domain folded `layer + fiber_log` times, when
/// `mask` is not empty) and `salt_i` bytes `i salt_bytes ..` of the salt stream; every field element is
/// written canonically, little-endian. Internal nodes are
/// `TurboSHAKE256(0x01 || left || right, DOMAIN_IDEAL_ORACLE, digest_bytes)`.
pub struct CommitJob<'a> {
    pub field: DeviceField,
    pub domain: DomainWords<'a>,
    pub layer: usize,
    /// words of the coefficients (`slots` base elements per scalar).
    pub coeffs: &'a [u64],
    pub slots: usize,
    pub fiber_log: usize,
    /// words of the mask's coefficients (`mask_slots` base elements per scalar).
    pub mask: &'a [u64],
    pub mask_slots: usize,
    /// The salts' stream (none without salts).
    pub salts: Option<SaltStream>,
    pub salt_bytes: usize,
    pub prefix: u8,
    pub digest_bytes: usize,
    /// Keep a copy of the coefficients beside the codeword, for [`DeviceCodeword::pair`].
    pub keep_coeffs: bool,
}

impl CommitJob<'_> {
    /// The job's sizes, without its data ([`CommitShape`]): `coeffs` scalars from the job's words,
    /// or `from_device` (a [`DevicePair::commit_f`] job, whose coefficients are the pair's `f`).
    pub fn shape(&self, from_device: usize) -> CommitShape {
        let limbs = self.field.limbs();
        let mask_words = (self.mask_slots * limbs).max(1);
        CommitShape {
            log_size: self.domain.log_size,
            layer: self.layer,
            coeffs: if self.coeffs.is_empty() { from_device } else { self.coeffs.len() / (self.slots * limbs).max(1) },
            slots: self.slots,
            fiber_log: self.fiber_log,
            mask_scalars: self.mask.len() / mask_words,
            mask_slots: self.mask_slots,
            salts: self.salts.is_some(),
            salt_bytes: self.salt_bytes,
            digest_bytes: self.digest_bytes,
            keep_coeffs: self.keep_coeffs,
        }
    }
}

/// The sizes of a [`CommitJob`] ([`SidecarAccelerator::commit_bytes`]): its domain's size and the
/// layer it is committed on, its coefficient scalars, slots and fibers, its mask scalars, whether it
/// has salts and their bytes a leaf, its digests, and whether the coefficients are kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitShape {
    pub log_size: usize,
    pub layer: usize,
    pub coeffs: usize,
    pub slots: usize,
    pub fiber_log: usize,
    pub mask_scalars: usize,
    pub mask_slots: usize,
    pub salts: bool,
    pub salt_bytes: usize,
    pub digest_bytes: usize,
    pub keep_coeffs: bool,
}

/// Device bytes of a commitment: at its peak (while the encodes and the tree are built) and of
/// the codeword it leaves resident.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CommitBytes {
    pub peak: u64,
    pub resident: u64,
}

/// Salts drawn from a prover's coin stream: bytes `pos ..` of the stream of `seed`
/// ([`dsig_field::rng::XofRng`], which a device computes from the seed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaltStream {
    pub seed: [u64; 4],
    pub pos: u64,
}

/// What a device returns for the queried leaves.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeviceOpening {
    /// Each queried leaf's fiber, words.
    pub fibers: Vec<u64>,
    /// Each queried leaf's mask scalar, words (empty without a mask).
    pub mask: Vec<u64>,
    /// The Octopus-deduplicated sibling digests of the queried leaves, packed flat.
    pub siblings: Vec<u8>,
}

/// A committed codeword resident on the device.
pub trait DeviceCodeword: Send + Sync {
    /// The fibers, mask scalars and Merkle siblings of the sorted unique `leaves`.
    fn open(&self, leaves: &[usize]) -> Result<DeviceOpening, String>;
    /// A sumcheck over `f` = the committed coefficients (kept by [`CommitJob::keep_coeffs`; base
    /// elements, one slot]) and `v` = `weights`.
    fn pair(&self, weights: PairWeights<'_>) -> Result<Box<dyn DevicePair>, String>;
}

/// The weights of a [`DeviceCodeword::pair`].
pub enum PairWeights<'a> {
    /// words, one element per coefficient.
    Dense(&'a [u64]),
    /// The sum of the terms, built on the device.
    Form(&'a [FormTerm]),
}

/// One GKR layer's wiring for the device, per copy (copy `c`'s outputs are `c 2^log_out ..`, its
/// inputs `c 2^log_in ..`), in two compressed sparse forms.
///
/// A weight source `w` is an output index of the copy, or `CHECK | k` for zero check `k`, whose
/// weight is `W[o1] z1^k + W[o2] z2^k`. A coefficient code is `0` for `1`, `1` for `-1`, and
/// `2 + i` for `coeffs[i]`.
///
/// * phase 1, by left input `u`: `A[u] = Σ_groups w(src) Σ_terms coeff V[right]`, the groups of
///   `u` at `p1_groups[3 p1_start[u] .. 3 p1_start[u + 1]]` as `(src, term start, term count)`,
///   terms `(right, code)` pairs in `p1_terms`;
/// * phase 2, by right input `v`: `H[v] = Σ_groups w(src) Σ_terms coeff E[left]`, likewise with
///   terms `(left, code)`;
/// * the layer's values, by output `g`: `V_j[g] = Σ_groups w'(src) Σ_terms coeff V[left] V[right]`,
///   terms `(left, right, code)`, `w'(0) = 1` (a static entry) and `w'(CHECK | k)` = `z1^k` at
///   `g = o1`, `z2^k` at `g = o2`.
pub struct GkrWiring<'a> {
    pub log_out: usize,
    pub log_in: usize,
    pub o1: u32,
    pub o2: u32,
    pub p1_start: &'a [u32],
    pub p1_groups: &'a [u32],
    pub p1_terms: &'a [u32],
    pub p2_start: &'a [u32],
    pub p2_groups: &'a [u32],
    pub p2_terms: &'a [u32],
    pub fw_start: &'a [u32],
    pub fw_groups: &'a [u32],
    pub fw_terms: &'a [u32],
    /// words of the coefficients other than `±1`.
    pub coeffs: &'a [u64],
    /// words of `z1^k`, `z2^k`.
    pub z1: &'a [u64],
    pub z2: &'a [u64],
}

/// The weight source bit of a zero check in [`GkrWiring`].
pub const CHECK: u32 = 1 << 31;

/// One GKR proof's layers: `layers[j]` maps `V_{j+1}` to `V_j`, `copies` copies of each
/// layer's wiring, `2^log_copies` copy blocks. The device computes every layer's values from the
/// input `V_D` and keeps them.
pub struct GkrJob<'a> {
    pub field: DeviceField,
    pub copies: usize,
    pub log_copies: usize,
    pub layers: Vec<GkrWiring<'a>>,
    /// words of `V_D`, `2^(log_in + log_copies)` elements of the last layer.
    pub input: &'a [u64],
}

/// A GKR's tables resident on the device. Every element is a word group of the field
/// (scalars are base-field elements here). A table of weights or equalities is given as terms
/// `lo_t ⊗ hi_t`: entry `i` is `Σ_t lo_t[i mod 2^log_lo] hi_t[i >> log_lo]`.
pub trait DeviceGkr: Send + Sync {
    /// `V_0`, the output layer's values.
    fn outputs(&mut self) -> Result<Vec<u64>, String>;
    /// Layer `j`'s output weights `W` from its terms.
    fn weights(&mut self, j: usize, log_lo: usize, terms: &[(&[u64], &[u64])]) -> Result<(), String>;
    /// The phase-1 tables of layer `j`: `f = A_j` from `W` and `V_{j+1}`, `v = V_{j+1}`.
    fn phase1(&mut self, j: usize) -> Result<(), String>;
    /// The phase-2 tables of layer `j`: `f = H_j` from `W` and the equality table `E` given as
    /// terms, `v = V_{j+1}`.
    fn phase2(&mut self, j: usize, log_lo: usize, eq: &[(&[u64], &[u64])]) -> Result<(), String>;
    /// `(Σ f0 v0, Σ f1 v1, Σ (2 f1 - f0)(2 v1 - v0))` over the pairs of the current tables.
    fn sums(&mut self) -> Result<Vec<u64>, String>;
    /// Fold both tables by `r` (`x0 + r (x1 - x0)` per pair) and return the folded tables' sums
    /// (empty when they hold one entry).
    fn fold_sums(&mut self, r: &[u64]) -> Result<Vec<u64>, String>;
    /// The current `f` and `v` tables, for the host to finish the phase.
    fn tables(&mut self) -> Result<(Vec<u64>, Vec<u64>), String>;
}

/// One term of a weight vector for the device ([`crate::linear_form::Term`] with the nonzero
/// entries of its high bits' product table as the products of two half tables): entry
/// `x + ((lo_idx[a] | hi_idx[b]) << low_bits)` gains `c lo_val[a] hi_val[b]` for every sparse
/// entry `(x, c)` (distinct `x`) and every `a`, `b` (the product indices `lo_idx[a] | hi_idx[b]`
/// distinct). Values are words.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FormTerm {
    pub low_bits: usize,
    pub sparse_idx: Vec<u32>,
    pub sparse_val: Vec<u64>,
    pub lo_idx: Vec<u32>,
    pub lo_val: Vec<u64>,
    pub hi_idx: Vec<u32>,
    pub hi_val: Vec<u64>,
}

/// Two tables `f`, `v` of one plain sumcheck on the device (BaseFold's first rounds over the
/// committed coefficients and the opening's weights): the same round sums and folds as
/// [`DeviceGkr`].
pub trait DevicePair: Send + Sync {
    /// `(Σ f0 v0, Σ f1 v1, Σ (2 f1 - f0)(2 v1 - v0))` over the pairs of the tables.
    fn sums(&mut self) -> Result<Vec<u64>, String>;
    /// Fold both tables by `r` and return the folded tables' sums (empty when one entry is left).
    fn fold_sums(&mut self, r: &[u64]) -> Result<Vec<u64>, String>;
    /// Both tables as they are now, `f` then `v`.
    fn tables(&mut self) -> Result<(Vec<u64>, Vec<u64>), String>;
    /// `Σ mask[i] v[i]` over the current tables (`mask` as long as they are), the mask kept on
    /// the device for [`Self::add_mask`].
    fn mask_claim(&mut self, mask: &[u64]) -> Result<Vec<u64>, String>;
    /// `f += beta mask`.
    fn add_mask(&mut self, beta: &[u64]) -> Result<(), String>;
    /// Commit the current `f` as a [`CommitJob`]'s coefficients (one slot; the job's own
    /// `coeffs` must be empty): the root and the resident codeword.
    fn commit_f(&mut self, job: &CommitJob<'_>) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), String>;
}

/// A device that commits codewords ([`CommitJob`]) and runs GKR tables ([`GkrJob`]).
pub trait SidecarAccelerator {
    /// The root of the job's tree and the resident codeword.
    fn commit(&self, job: &CommitJob<'_>) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), String>;
    /// A GKR session over the job's layers.
    fn gkr(&self, job: &GkrJob<'_>) -> Result<Box<dyn DeviceGkr>, String>;
    /// The least nonce that clears `bits` for `seed` ([`dsig_field::keccak::pow::grind_pow`]).
    fn grind(&self, seed: &[u64; 4], bits: u32) -> Result<u64, String>;
    /// Device bytes of committing `shape` in `field` ([`CommitBytes`]).
    fn commit_bytes(&self, field: &DeviceField, shape: &CommitShape) -> Result<CommitBytes, String>;
    /// Device bytes of a GKR session over `job`'s layers at its peak (the job's `input` may be
    /// empty: its size follows from the last layer).
    fn gkr_bytes(&self, job: &GkrJob<'_>) -> Result<u64, String>;
    /// Device bytes of a [`DeviceCodeword::pair`] over `n` coefficients at its peak (its tables,
    /// a mask over them, the weights' term lists), the codeword aside.
    fn pair_bytes(&self, field: &DeviceField, n: usize) -> Result<u64, String>;
    /// Reserve the device memory of one proof before its device work starts: `own` bytes for what
    /// the proof allocates, and each of `domains` made resident (counted once however many
    /// proofs use it). Blocks until the device has room; the proof's device work on this thread
    /// is charged to the reservation until the returned guard drops.
    fn reserve(&self, phase: &'static str, field: &DeviceField, own: u64, domains: &[&DomainWords<'_>]) -> Result<Box<dyn std::any::Any>, String>;
}

thread_local! {
    static ACTIVE: RefCell<Option<Rc<dyn SidecarAccelerator>>> = const { RefCell::new(None) };
}

/// Run `f` with `accel` committing every BaseFold codeword on this thread.
pub fn with_sidecar_accelerator<R>(accel: Rc<dyn SidecarAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<Rc<dyn SidecarAccelerator>>);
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
pub(crate) fn active() -> Option<Rc<dyn SidecarAccelerator>> {
    ACTIVE.with(|slot| slot.borrow().clone())
}
