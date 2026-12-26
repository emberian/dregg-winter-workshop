//! Interleaved Hiding BaseFold over a [`FoldDomain`]: the circle group `C(F_{p_256})` or an
//! elliptic-curve FFT tree over any large prime ([`crate::ecfft`]).
//!
//! Two modes share the first phase (`fold0` sumcheck rounds on the committed base-field
//! coefficients, the mask claim, `beta`, and `g = Fold_r(f_0) + beta R`) and differ in how `g` is
//! opened, selected by [`CircleBaseFoldParams::fold_step`]:
//!
//! * **One round** (`fold_step = 0`, the P-256 signatures): `g`'s `2^(log_deg - fold0)`
//!   coefficients are sent in the clear and every query checks its fiber's fold against `g`.
//! * **Multi-round** (`fold_step > 0`, the sidecar batches): `g`'s codeword on the `fold0`-times
//!   folded domain is committed, then sumcheck rounds on `g` continue against the folded weights,
//!   `fold_step` variables per round, each round committing the next folded codeword with its
//!   `2^steps`-point fibers as leaves, until `2^final_log` coefficients remain; those are sent in
//!   the clear. Every query index `i` of the first tree is position `i` of the first later
//!   codeword; its fiber there is leaf `i >> steps`, and the fold of that fiber is position
//!   `i >> steps` of the next codeword. From the second later round on the proof leaves out of each
//!   opened fiber the symbols the queries reach: the previous round's folds are those symbols, and
//!   the fiber's path checks them. The last fold must match the clear coefficients. Proof size and
//!   the query checks grow as `O(queries * log^2 N)`; folding the weight vector is still linear.
//!   The later trees carry no salts: everything they commit is a function of `g`, which the
//!   one-round mode reveals in full, so the multi-round mode reveals no more than it does.
//!
//! * **Single Merkle tree for the committed input:** Each leaf `i` of the Octopus-deduplicated
//!   TurboSHAKE256 Merkle tree interleaves:
//!   1. the `2^fold0` contiguous base-field symbols of `f_0` on its folding fiber (`256 B` at `fold0 = 3`),
//!   2. the single scalar symbol `R[i]` of the independent folded mask polynomial (`32 B` for
//!      `Everyday80`, `64 B` for `Standard128`), and
//!   3. a per-leaf random salt (`16 B` for `Everyday80`, `32 B` for `Standard128`).
//!
//!   The proof carries 1 and 3 of each queried leaf. `R[i]` is the one value the fold equation
//!   `g[i] = Fold_r(f_0[i]) + beta R[i]` leaves for it (`beta != 0`), with `g[i]` read from the clear
//!   coefficients or from the next round's opened fiber; the verifier solves for it and hashes it
//!   into the leaf, so the Merkle path checks the fold.
//! * **Two security profiles (default: `Everyday80`):**
//!   - [`CircleP256Profile::Everyday80`]: `>= 80`-bit QROM (`[CDHZ25]` at `t = 2^40`) and
//!     `>= 128`-bit classical ROM, `32 B` TurboSHAKE256 digests, base-field `Fp256` challenges,
//!     refereed `[BCIKS20]` Thm 1.5 Johnson bound (`m = 8`, `rho = 1/32`, `grind = 20`, `q = 73`).
//!   - [`CircleP256Profile::Standard128`]: `>= 128`-bit QROM (`[CDHZ25]` at `t = 2^64`), `50 B`
//!     TurboSHAKE256 digests, `Fp256Ext2` (`|E| ≈ 2^512`) challenges, refereed `[BCIKS20]` Thm 1.5
//!     Johnson bound (`m = 12`, `rho = 1/32`, `grind = 22`, `q = 104`, MCA `<= 2^-446.6`).
//!   - The QROM figures credit half the grinding bits (Grover), the classical ones all of them, the
//!     rule the binary openings use (`lean/Dsig/ConcreteSecurity/BinZkPlan.lean`). They are this
//!     opening's own soundness: P-256 ECDSA itself is classical, and a quantum adversary recovers
//!     the signing key, so the QROM figure adds no post-quantum security to what the signature
//!     vouches for.
//! * **Unconditional statistical hiding:** The lowest [`CircleBaseFoldParams::pad_slots`]
//!   (`queries * 2^fold0 + 32`, rounded up to even) coefficients of `f_0` are uniform pads in the
//!   Riemann–Roch MDS subspace (isomorphic to RS by HLP24 Thm 2), masking every opened base symbol
//!   plus the `fold0` sumcheck rounds; the independent degree-`2^(log_deg - fold0)` polynomial `R`
//!   masks the revealed folded polynomial `g = Fold_r(f_0) + beta * R`.

use std::collections::BTreeSet;

use dsig_field::keccak::pow::{grind_pow, pow_ok};
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, RATE, State, keccak_p12_batch, turboshake256};
use dsig_field::arena::Buf;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::accel::{CommitBytes, CommitJob, CommitShape, DeviceCodeword, DevicePair, DomainSource, DomainWords, PairWeights, SaltStream, SidecarAccelerator};
use crate::domain::{PairTwiddles, fold_base, fold_scalar_swap, fold_scalars, pair_sums, pair_sums_base};
use crate::field::{PrimeField, Scalar};
use crate::linear_form::LinearForm;

/// Pad slots of the unit tests' fixed toy layouts (`quad_gkr`, `mac_link` tests). Deployed layouts
/// reserve [`CircleBaseFoldParams::pad_slots`], which grows with the query count.
pub const PAD_SLOTS: usize = 832;

const LEAF_PREFIX: u8 = 0x00;
const NODE_PREFIX: u8 = 0x01;
/// Leaf prefix of the later rounds' trees (a fiber of folded-codeword scalars).
const FOLD_LEAF_PREFIX: u8 = 0x02;
const WIRE_MAGIC: &[u8; 4] = b"CBF2";

/// Security profile for native `Circle-P256`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CircleP256Profile {
    /// Default shipping profile: `>= 80`-bit QROM (`t = 2^40`) & `>= 128`-bit classical ROM,
    /// `Fp256` scalars (`32 B`), `256-bit` (`32 B`) TurboSHAKE256 Merkle (`~60 KiB` proof).
    #[default]
    Everyday80,
    /// Reference `128-bit` QROM (`[CDHZ25]` at `t = 2^64`), `Fp256Ext2` scalars (`64 B`),
    /// `400-bit` (`50 B`) TurboSHAKE256 Merkle (`~113 KiB` proof).
    Standard128,
}

impl CircleP256Profile {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Everyday80 => 0,
            Self::Standard128 => 1,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "everyday-80",
            Self::Standard128 => "standard-128",
        }
    }

    /// Minimum challenge-field extension degree (`Scalar::BASE_SLOTS`) for which Lean's concrete
    /// security schedules prove soundness (`Dsig.Crypto.CircleP256`, `EcfftSchedules`:
    /// `extDeg := 1` under `Everyday80`, `extDeg := 2` under `Standard128`).
    pub const fn min_ext_deg(self) -> usize {
        match self {
            Self::Everyday80 => 1,
            Self::Standard128 => 2,
        }
    }

    /// Refuse a scalar field `S` whose extension degree over `S::Base` is below what this
    /// profile's checked schedules require.
    pub const fn check_scalar<S: Scalar>(self) -> Result<(), BaseFoldError> {
        if S::BASE_SLOTS < self.min_ext_deg() {
            Err(BaseFoldError::Params)
        } else {
            Ok(())
        }
    }
}

/// Pinned BaseFold parameters mirrored verbatim in `lean/Dsig/Crypto/CircleP256.lean`
/// (`CircleBaseFoldSchedule`) and `lean/Dsig/Crypto/EcfftSchedules.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircleBaseFoldParams {
    pub profile: CircleP256Profile,
    pub log_deg: usize,
    pub log_inv_rate: usize,
    pub fold0: usize,
    pub queries: usize,
    pub grind_bits: u32,
    pub digest_bytes: usize,
    pub salt_bytes: usize,
    pub list_m: usize,
    /// Sumcheck variables folded per committed round after the first phase; `0` is the one-round
    /// mode (`g` sent in the clear).
    pub fold_step: usize,
    /// Multi-round mode: `log2` of the coefficient count sent in the clear. `0` in one-round mode.
    pub final_log: usize,
}

/// Variables folded per later round in the batch schedules.
pub const BATCH_FOLD_STEP: usize = 3;
/// `log2` of the clear coefficient count in the batch schedules.
pub const BATCH_FINAL_LOG: usize = 3;

/// Where a proof goes (`Dsig.ConcreteSecurity.BinPcsPlan.Destination`, the binary-field side's
/// vocabulary), which sets its batch rate ([`BatchRate::for_destination`]).
pub use dsig_binfield::pcs_plan::Destination;

/// The code rate of a batch opening ([`CircleBaseFoldParams::batch_at`]). A proof's rate follows
/// from its [`Destination`] (`EcfftSchedules.batchLogInvRate`): [`BatchRate::Sixteenth`] on chain,
/// where the verifier pays for every byte, [`BatchRate::Quarter`] off chain, where prover time is
/// what matters. [`BatchRate::Eighth`] exists to measure the trade between encoding work (the code
/// length) and queries. Every constructor that lays out a batch takes `impl Into<BatchRate>`: a
/// destination or, to measure, a rate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchRate {
    /// Rate `1/4`, off chain.
    Quarter,
    /// Rate `1/8`.
    Eighth,
    /// Rate `1/16`, on chain.
    Sixteenth,
}

impl From<Destination> for BatchRate {
    fn from(dest: Destination) -> Self {
        Self::for_destination(dest)
    }
}

impl BatchRate {
    pub const ALL: [BatchRate; 3] = [BatchRate::Sixteenth, BatchRate::Eighth, BatchRate::Quarter];

    /// The rate of a proof going to `dest` (`EcfftSchedules.batchLogInvRate`).
    pub const fn for_destination(dest: Destination) -> Self {
        match dest {
            Destination::Chain => BatchRate::Sixteenth,
            Destination::Offchain => BatchRate::Quarter,
        }
    }

    /// `log2` of the inverse rate.
    pub const fn log_inv_rate(self) -> usize {
        match self {
            BatchRate::Quarter => 2,
            BatchRate::Eighth => 3,
            BatchRate::Sixteenth => 4,
        }
    }

    /// The rate from its inverse (`4`, `8` or `16`).
    pub const fn from_inverse(inv: usize) -> Option<Self> {
        match inv {
            4 => Some(BatchRate::Quarter),
            8 => Some(BatchRate::Eighth),
            16 => Some(BatchRate::Sixteenth),
            _ => None,
        }
    }
}

impl CircleBaseFoldParams {
    /// The batch schedule of a proof going to `dest` (`EcfftSchedules.batch80`, `batch128`, checked
    /// for every admitted size by `destination_batch_checked_every_size`): 16-point base fibers,
    /// multi-round with [`BATCH_FOLD_STEP`] and [`BATCH_FINAL_LOG`], at rate `1/16` on chain and
    /// `1/4` off chain.
    pub const fn batch(profile: CircleP256Profile, log_deg: usize, dest: Destination) -> Self {
        Self::batch_at(profile, log_deg, BatchRate::for_destination(dest))
    }

    /// The batch schedule at `rate` (`EcfftSchedules.batchAt80`, `batchAt128`, checked for every
    /// admitted size by `destination_batch_checked_every_size` at `1/16` and `1/4` and
    /// `rate_schedules_checked_every_size` at `1/8`, query counts least by `batch_queries_tight` and
    /// `rate_queries_tight`). `(queries, m)`: `Everyday80` `(101, 2)`, `(132, 3)`, `(203, 4)` at
    /// `1/16`, `1/8`, `1/4`; `Standard128` `(130, 16)`, `(175, 16)`, `(266, 16)`.
    pub const fn batch_at(profile: CircleP256Profile, log_deg: usize, rate: BatchRate) -> Self {
        match profile {
            CircleP256Profile::Everyday80 => {
                let (queries, list_m) = match rate {
                    BatchRate::Sixteenth => (101, 2),
                    BatchRate::Eighth => (132, 3),
                    BatchRate::Quarter => (203, 4),
                };
                Self {
                    profile,
                    log_deg,
                    log_inv_rate: rate.log_inv_rate(),
                    fold0: 4,
                    queries,
                    grind_bits: 20,
                    digest_bytes: 32,
                    salt_bytes: 16,
                    list_m,
                    fold_step: BATCH_FOLD_STEP,
                    final_log: BATCH_FINAL_LOG,
                }
            }
            CircleP256Profile::Standard128 => {
                let queries = match rate {
                    BatchRate::Sixteenth => 130,
                    BatchRate::Eighth => 175,
                    BatchRate::Quarter => 266,
                };
                Self {
                    profile,
                    log_deg,
                    log_inv_rate: rate.log_inv_rate(),
                    fold0: 4,
                    queries,
                    grind_bits: 22,
                    digest_bytes: 50,
                    salt_bytes: 32,
                    list_m: 16,
                    fold_step: BATCH_FOLD_STEP,
                    final_log: BATCH_FINAL_LOG,
                }
            }
        }
    }

    /// Pinned production parameters for standalone (`log_deg = 12`) or linked (`log_deg = 12` for
    /// `Everyday80`, `log_deg = 13` at rate `1/256` with 16-point fibers for `Standard128`) proofs.
    pub const fn for_profile(profile: CircleP256Profile, log_deg: usize) -> Self {
        match profile {
            CircleP256Profile::Everyday80 => Self {
                profile,
                log_deg,
                log_inv_rate: 5, // rho = 1/32
                fold0: 3,        // 8-point base fibers
                queries: 73,     // RBR 194.5 bits (MCA-capped; 186.1 with grind/2): 97.8b QROM@2^40, 133.2b classical@2^60
                grind_bits: 20,
                digest_bytes: 32,
                salt_bytes: 16,
                list_m: 8,       // [BCIKS20] Thm 1.5 MCA <= 2^-194.5
                fold_step: 0,
                final_log: 0,
            },
            CircleP256Profile::Standard128 => {
                if log_deg >= 13 {
                    Self {
                        profile,
                        log_deg,
                        log_inv_rate: 8, // rho = 1/256
                        fold0: 4,        // 16-point fibers, 512 final_g coeffs
                        queries: 64,     // 64 * 3.970 + 22/2 = 265.1 RBR bits: 128.8b QROM@2^64 (63 misses)
                        grind_bits: 22,
                        digest_bytes: 50,
                        salt_bytes: 32,
                        list_m: 24,      // [BCIKS20] Thm 1.5 MCA <= 2^-427
                        fold_step: 0,
                        final_log: 0,
                    }
                } else {
                    Self {
                        profile,
                        log_deg,
                        log_inv_rate: 5, // rho = 1/32
                        fold0: 3,        // 8-point base fibers
                        queries: 104,    // 104 * 2.441 + 22/2 = 264.9 RBR bits: 128.5b QROM@2^64 (103 misses)
                        grind_bits: 22,
                        digest_bytes: 50,
                        salt_bytes: 32,
                        list_m: 12,      // [BCIKS20] Thm 1.5 MCA <= 2^-447
                        fold_step: 0,
                        final_log: 0,
                    }
                }
            }
        }
    }

    /// Even Riemann–Roch MDS pad dimension `>= queries * 2^fold0 + 32` reserved in `f_0[0..pad_slots]`.
    pub const fn pad_slots(self) -> usize {
        let min_pads = self.queries * self.fiber_len() + 32;
        if min_pads % 2 == 0 { min_pads } else { min_pads + 1 }
    }

    pub const fn log_domain(self) -> usize {
        self.log_deg + self.log_inv_rate
    }

    pub const fn num_leaves(self) -> usize {
        1usize << (self.log_domain() - self.fold0)
    }

    pub const fn fiber_len(self) -> usize {
        1usize << self.fold0
    }

    pub const fn folded_deg(self) -> usize {
        1usize << (self.log_deg - self.fold0)
    }

    /// Whether `g` is committed and folded further instead of sent in the clear.
    pub const fn multi_round(self) -> bool {
        self.fold_step > 0
    }

    /// Variables each later round folds: `fold_step` each, the last one fewer if
    /// `log_deg - fold0 - final_log` is not a multiple. Empty in one-round mode.
    pub fn round_steps(&self) -> Vec<usize> {
        let mut out = Vec::new();
        if self.multi_round() {
            let mut left = self.log_deg - self.fold0 - self.final_log;
            while left > 0 {
                let s = left.min(self.fold_step);
                out.push(s);
                left -= s;
            }
        }
        out
    }

    /// Coefficients sent in the clear: `g` in one-round mode, `2^final_log` otherwise.
    pub const fn final_len(self) -> usize {
        if self.multi_round() { 1usize << self.final_log } else { self.folded_deg() }
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-circle-basefold/v1".to_vec();
        out.push(self.profile.tag());
        for x in [
            self.log_deg,
            self.log_inv_rate,
            self.fold0,
            self.queries,
            self.grind_bits as usize,
            self.digest_bytes,
            self.salt_bytes,
            self.list_m,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        if self.multi_round() {
            for x in [self.fold_step, self.final_log] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
        out
    }

    /// Sanity-check structural invariants (and verify `PAD_SLOTS` covers all opened symbols).
    /// Rates from `1/4` (`log_inv_rate = 2`, [`BatchRate::Quarter`]) to `1/256`: the code needs
    /// only a domain of `2^(log_deg + log_inv_rate)` points (bounded below by `log_domain() <= 26`
    /// and, in the sidecar, by the field's fold depth) and `2^(log_domain - fold0)` fibers of
    /// `2^fold0` points to query, which every admitted rate leaves; what a higher rate costs is
    /// queries, which the schedule check prices.
    pub fn validate(&self) -> Result<(), BaseFoldError> {
        if self.log_deg < 11
            || self.log_deg > 22
            || !(2..=8).contains(&self.log_inv_rate)
            || self.log_domain() > 26
            || !(2..=4).contains(&self.fold0)
            || self.log_deg <= self.fold0
            || self.queries == 0
            || self.pad_slots() >= (1usize << self.log_deg)
            || !(self.digest_bytes == 32 || self.digest_bytes == 50)
            || !(16..=64).contains(&self.salt_bytes)
            || self.grind_bits > 28
            || self.fold_step > 4
            || (!self.multi_round() && self.final_log != 0)
            || (self.multi_round() && self.final_log >= self.log_deg - self.fold0)
        {
            return Err(BaseFoldError::Params);
        }
        Ok(())
    }

    /// Validate both structural parameter bounds ([`Self::validate`]) and that `S`'s extension
    /// degree satisfies [`CircleP256Profile::check_scalar`].
    pub fn validate_for_scalar<S: Scalar>(&self) -> Result<(), BaseFoldError> {
        self.profile.check_scalar::<S>()?;
        self.validate()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseFoldError {
    Params,
    Shape,
    Sumcheck,
    ClaimCheck,
    ProofOfWork,
    Merkle,
    FoldConsistency,
    Wire,
    /// The attached device failed or does not serve this field ([`crate::accel`]).
    Accelerator(String),
}

// ------------------------------------------------------------------------------------------------
// Variable-digest (32 B / 50 B) TurboSHAKE256 Octopus-deduplicated Merkle tree
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
#[inline]
fn hash_bytes(digest_bytes: usize, input: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; digest_bytes];
    turboshake256(input, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}

/// Byte length of an interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt`.
const fn leaf_message_len<S: Scalar>(fiber_len: usize, salt_bytes: usize) -> usize {
    1 + fiber_len * <S::Base as PrimeField>::BYTES + S::BYTES + salt_bytes
}

/// Write the interleaved leaf message `LEAF_PREFIX || fiber || R(idx) || salt` into `buf`
/// (exactly [`leaf_message_len`] bytes).
fn write_leaf_message<S: Scalar>(fiber: &[S::Base], r_val: S, salt: &[u8], buf: &mut [u8]) {
    let fb = <S::Base as PrimeField>::BYTES;
    let (prefix, rest) = buf.split_first_mut().expect("non-empty leaf message");
    *prefix = LEAF_PREFIX;
    let (fib_bytes, rest) = rest.split_at_mut(fiber.len() * fb);
    for (dst, f) in fib_bytes.chunks_exact_mut(fb).zip(fiber) {
        f.write_le(dst);
    }
    let (r_bytes, salt_dst) = rest.split_at_mut(S::BYTES);
    write_scalar(r_val, r_bytes);
    salt_dst.copy_from_slice(salt);
}

/// Write `v` as its base-field slots, little-endian (`S::BYTES` bytes).
#[inline]
fn write_scalar<S: Scalar>(v: S, dst: &mut [u8]) {
    let fb = <S::Base as PrimeField>::BYTES;
    let mut slots = [<S::Base as PrimeField>::ZERO; 2];
    v.write_base_slots(&mut slots[..S::BASE_SLOTS]);
    for (d, f) in dst.chunks_exact_mut(fb).zip(&slots) {
        f.write_le(d);
    }
}

/// Byte length of a later round's leaf message `FOLD_LEAF_PREFIX || fiber`.
const fn fold_leaf_len<S: Scalar>(fiber_len: usize) -> usize {
    1 + fiber_len * S::BYTES
}

/// Write the later round's leaf message `FOLD_LEAF_PREFIX || fiber` into `buf`.
fn write_fold_leaf<S: Scalar>(fiber: &[S], buf: &mut [u8]) {
    let (prefix, rest) = buf.split_first_mut().expect("non-empty leaf message");
    *prefix = FOLD_LEAF_PREFIX;
    for (dst, &v) in rest.chunks_exact_mut(S::BYTES).zip(fiber) {
        write_scalar(v, dst);
    }
}

/// For each symbol of the fibers `leaves` (`2^steps` positions each) in order, which of the sorted
/// unique positions `pos` it is at, if one of them.
fn reached<'a>(pos: &'a [usize], leaves: &'a [usize], steps: usize) -> impl Iterator<Item = Option<usize>> + 'a {
    let mut next = 0;
    leaves.iter().flat_map(move |&l| (l << steps)..(l + 1) << steps).map(move |p| {
        let here = pos.get(next) == Some(&p);
        next += usize::from(here);
        here.then(|| next - 1)
    })
}

/// `fibers`, those of `leaves` in full, without the symbols at the positions `pos`.
fn unreached<S: Scalar>(fibers: &[S], pos: &[usize], leaves: &[usize], steps: usize) -> Vec<S> {
    fibers.iter().zip(reached(pos, leaves, steps)).filter(|(_, at)| at.is_none()).map(|(&v, _)| v).collect()
}

/// The sorted unique leaves `p >> steps` of the sorted positions `pos`.
fn shifted_unique(pos: &[usize], steps: usize) -> Vec<usize> {
    let mut out: Vec<usize> = pos.iter().map(|&p| p >> steps).collect();
    out.dedup();
    out
}

/// XOR `bytes` (`<= RATE`) into the rate part of `st` starting at byte 0.
#[inline(always)]
fn xor_into_state(st: &mut State, bytes: &[u8]) {
    let mut lanes = bytes.chunks_exact(8);
    for (lane, chunk) in st.iter_mut().zip(&mut lanes) {
        *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
    }
    let tail_lane = bytes.len() / 8;
    for (i, &b) in lanes.remainder().iter().enumerate() {
        st[tail_lane] ^= (b as u64) << (8 * i);
    }
}

/// Keccak lanes absorbed in lockstep by [`hash_lockstep`] (two AVX2 4-way or one AVX-512 8-way
/// permutation per rate block).
const HASH_LANES: usize = 8;

/// `TurboSHAKE256(msg_k, DOMAIN_IDEAL_ORACLE, d)` for the `msgs.len() / msg_len <= HASH_LANES`
/// equal-length messages packed in `msgs`, written to `out[k * d..(k + 1) * d]`. Byte-identical
/// to `turboshake256` on each message; every rate block costs one multi-way permutation.
fn hash_lockstep(d: usize, msg_len: usize, msgs: &[u8], out: &mut [u8]) {
    crate::op_count::perms(((out.len() / d) * (msg_len / RATE + 1)) as u64);
    let count = msgs.len() / msg_len;
    debug_assert!(count <= HASH_LANES && out.len() == count * d && d <= RATE);
    if count == 0 {
        return;
    }
    if count == 1 {
        turboshake256(&msgs[..msg_len], DOMAIN_IDEAL_ORACLE, out);
        return;
    }
    let mut lanes = [[0u64; 25]; HASH_LANES];
    let states = &mut lanes[..count];
    let full_blocks = msg_len / RATE;
    for blk in 0..full_blocks {
        for (k, st) in states.iter_mut().enumerate() {
            let at = k * msg_len + blk * RATE;
            xor_into_state(st, &msgs[at..at + RATE]);
        }
        keccak_p12_batch(states);
    }
    let tail = msg_len - full_blocks * RATE;
    for (k, st) in states.iter_mut().enumerate() {
        xor_into_state(st, &msgs[k * msg_len + full_blocks * RATE..(k + 1) * msg_len]);
        st[tail / 8] ^= (DOMAIN_IDEAL_ORACLE as u64) << (8 * (tail % 8));
        st[RATE / 8 - 1] ^= 0x80 << 56;
    }
    keccak_p12_batch(states);
    for (st, o) in states.iter().zip(out.chunks_exact_mut(d)) {
        let mut chunks = o.chunks_exact_mut(8);
        for (i, chunk) in (&mut chunks).enumerate() {
            chunk.copy_from_slice(&st[i].to_le_bytes());
        }
        let rem = chunks.into_remainder();
        if !rem.is_empty() {
            let tail_bytes = st[d / 8].to_le_bytes();
            rem.copy_from_slice(&tail_bytes[..rem.len()]);
        }
    }
}

/// Sequential lockstep batch hashing over a pre-packed message slice.
fn hash_batch_packed(d: usize, msg_len: usize, msgs: &[u8], out: &mut [u8]) {
    let total = out.len() / d;
    debug_assert_eq!(msgs.len(), total * msg_len);
    for (m_chunk, o_chunk) in msgs.chunks(HASH_LANES * msg_len).zip(out.chunks_mut(HASH_LANES * d)) {
        hash_lockstep(d, msg_len, m_chunk, o_chunk);
    }
}

/// Sequential lockstep hashing into `out` using a caller-supplied scratch buffer `msgs`.
fn hash_many_seq(
    d: usize,
    msg_len: usize,
    out: &mut [u8],
    msgs: &mut [u8],
    fill: impl Fn(usize, &mut [u8]),
) {
    for (g, outs) in out.chunks_mut(HASH_LANES * d).enumerate() {
        let count = outs.len() / d;
        for (k, buf) in msgs.chunks_exact_mut(msg_len).take(count).enumerate() {
            fill(g * HASH_LANES + k, buf);
        }
        hash_lockstep(d, msg_len, &msgs[..count * msg_len], outs);
    }
}

/// Hash the `out.len() / d` equal-length messages written by `fill(i, buf)` into
/// `out[i * d..(i + 1) * d]`.
#[cfg(test)]
fn hash_many(d: usize, msg_len: usize, out: &mut [u8], fill: impl Fn(usize, &mut [u8]) + Sync) {
    par::for_each_aligned_chunk_mut(out, HASH_LANES * d, 8, |off, part| {
        let mut msgs = vec![0u8; HASH_LANES * msg_len];
        let first = off / d;
        for (g, outs) in part.chunks_mut(HASH_LANES * d).enumerate() {
            let count = outs.len() / d;
            for (k, buf) in msgs.chunks_exact_mut(msg_len).take(count).enumerate() {
                fill(first + g * HASH_LANES + k, buf);
            }
            hash_lockstep(d, msg_len, &msgs[..count * msg_len], outs);
        }
    });
}

/// Complete binary Merkle tree stored as L1-cache-resident subtrees (`subtrees[s]` in 1-indexed
/// heap layout) plus a tiny `top_nodes` heap over subtree roots — built in ONE parallel dispatch
/// instead of `log2(N)` separate thread-pool barriers.
#[derive(Clone)]
struct VarMerkleTree {
    digest_bytes: usize,
    num_leaves: usize,
    num_subtrees: usize,
    top_depth: usize,
    subtrees: Vec<Vec<u8>>,
    top_nodes: Vec<u8>,
}

impl VarMerkleTree {
    /// Build the tree over `num_leaves` leaves whose `leaf_len`-byte messages are written by
    /// `fill_leaf(i, buf)`; leaves and internal levels hash in 8-way SIMD lockstep batches.
    fn build(
        digest_bytes: usize,
        num_leaves: usize,
        leaf_len: usize,
        fill_leaf: impl Fn(usize, &mut [u8]) + Sync,
    ) -> Self {
        let (n, d) = (num_leaves, digest_bytes);
        assert!(n.is_power_of_two() && n >= 2);
        let node_msg_len = 1 + 2 * d;

        let sub_leaves = if n >= 512 { 256 } else { n };
        let num_subtrees = n / sub_leaves;
        let top_depth = num_subtrees.trailing_zeros() as usize;

        let build_subtree = |s: usize| -> Vec<u8> {
            let mut local = vec![0u8; 2 * sub_leaves * d];
            let mut msgs = vec![0u8; HASH_LANES * leaf_len.max(node_msg_len)];
            let base_leaf = s * sub_leaves;
            hash_many_seq(d, leaf_len, &mut local[sub_leaves * d..], &mut msgs[..HASH_LANES * leaf_len], |i, buf| {
                fill_leaf(base_leaf + i, buf);
            });
            let mut level_size = sub_leaves / 2;
            while level_size >= 1 {
                let (upper, lower) = local.split_at_mut(2 * level_size * d);
                let children = &lower[..2 * level_size * d];
                hash_many_seq(
                    d,
                    node_msg_len,
                    &mut upper[level_size * d..],
                    &mut msgs[..HASH_LANES * node_msg_len],
                    |j, buf| {
                        buf[0] = NODE_PREFIX;
                        buf[1..].copy_from_slice(&children[2 * j * d..(2 * j + 2) * d]);
                    },
                );
                level_size /= 2;
            }
            local
        };

        let subtrees: Vec<Vec<u8>> = if num_subtrees >= 2 {
            par::map_range(num_subtrees, 1, build_subtree)
        } else {
            vec![build_subtree(0)]
        };

        let top_nodes = if num_subtrees >= 2 {
            let mut top = vec![0u8; 2 * num_subtrees * d];
            for (s, st) in subtrees.iter().enumerate() {
                top[(num_subtrees + s) * d..(num_subtrees + s + 1) * d].copy_from_slice(&st[d..2 * d]);
            }
            let mut msgs = vec![0u8; HASH_LANES * node_msg_len];
            let mut level_size = num_subtrees / 2;
            while level_size >= 1 {
                let (upper, lower) = top.split_at_mut(2 * level_size * d);
                let children = &lower[..2 * level_size * d];
                hash_many_seq(
                    d,
                    node_msg_len,
                    &mut upper[level_size * d..],
                    &mut msgs,
                    |j, buf| {
                        buf[0] = NODE_PREFIX;
                        buf[1..].copy_from_slice(&children[2 * j * d..(2 * j + 2) * d]);
                    },
                );
                level_size /= 2;
            }
            top
        } else {
            Vec::new()
        };

        Self { digest_bytes: d, num_leaves: n, num_subtrees, top_depth, subtrees, top_nodes }
    }

    #[inline]
    fn node_slice(&self, node: usize) -> &[u8] {
        let d = self.digest_bytes;
        if self.num_subtrees == 1 {
            return &self.subtrees[0][node * d..(node + 1) * d];
        }
        if node < 2 * self.num_subtrees {
            return &self.top_nodes[node * d..(node + 1) * d];
        }
        let bits = (usize::BITS as usize) - (node.leading_zeros() as usize);
        let local_depth = bits - 1 - self.top_depth;
        let pos_in_level = node - (1usize << (bits - 1));
        let s = pos_in_level >> local_depth;
        let local_node = (1usize << local_depth) | (pos_in_level & ((1usize << local_depth) - 1));
        &self.subtrees[s][local_node * d..(local_node + 1) * d]
    }

    fn root(&self) -> Vec<u8> {
        self.node_slice(1).to_vec()
    }

    /// Octopus-deduplicated multi-proof sibling digests for sorted unique leaf indices.
    fn open_octopus(&self, sorted_unique_indices: &[usize]) -> Vec<u8> {
        let depth = self.num_leaves.trailing_zeros() as usize;
        let mut cur: Vec<usize> = sorted_unique_indices.iter().map(|&i| self.num_leaves + i).collect();
        let mut out = Vec::new();
        for _ in 0..depth {
            let mut next = Vec::with_capacity(cur.len());
            let mut k = 0;
            while k < cur.len() {
                let node = cur[k];
                let sib = node ^ 1;
                if k + 1 < cur.len() && cur[k + 1] == sib {
                    next.push(node >> 1);
                    k += 2;
                } else {
                    out.extend_from_slice(self.node_slice(sib));
                    next.push(node >> 1);
                    k += 1;
                }
            }
            cur = next;
        }
        out
    }

    /// Reconstruct Merkle root from sorted unique leaf indices, packed flat `leaf_digests`
    /// (`count * digest_bytes`), and Octopus siblings using 8-way SIMD lockstep hashing per level.
    fn verify_octopus(
        digest_bytes: usize,
        num_leaves: usize,
        sorted_unique_indices: &[usize],
        leaf_digests_flat: &[u8],
        siblings_flat: &[u8],
        expected_root: &[u8],
    ) -> bool {
        let d = digest_bytes;
        let count = sorted_unique_indices.len();
        if count == 0
            || leaf_digests_flat.len() != count * d
            || expected_root.len() != d
            || !siblings_flat.len().is_multiple_of(d)
        {
            return false;
        }
        let depth = num_leaves.trailing_zeros() as usize;
        let node_msg_len = 1 + 2 * d;

        let mut cur_ids: Vec<usize> = sorted_unique_indices.iter().map(|&i| num_leaves + i).collect();
        let mut cur_hashes: Vec<u8> = leaf_digests_flat.to_vec();
        let mut next_ids: Vec<usize> = Vec::with_capacity(count);
        let mut next_hashes: Vec<u8> = vec![0u8; count * d];
        let mut msg_buf: Vec<u8> = Vec::with_capacity(count * node_msg_len);

        let mut sib_pos = 0usize;
        for _ in 0..depth {
            next_ids.clear();
            msg_buf.clear();
            let mut k = 0;
            while k < cur_ids.len() {
                let node = cur_ids[k];
                let h = &cur_hashes[k * d..(k + 1) * d];
                let sib = node ^ 1;
                let (l, r) = if k + 1 < cur_ids.len() && cur_ids[k + 1] == sib {
                    let h_sib = &cur_hashes[(k + 1) * d..(k + 2) * d];
                    k += 2;
                    if node < sib { (h, h_sib) } else { (h_sib, h) }
                } else {
                    if sib_pos + d > siblings_flat.len() {
                        return false;
                    }
                    let h_sib = &siblings_flat[sib_pos..sib_pos + d];
                    sib_pos += d;
                    k += 1;
                    if node < sib { (h, h_sib) } else { (h_sib, h) }
                };
                msg_buf.push(NODE_PREFIX);
                msg_buf.extend_from_slice(l);
                msg_buf.extend_from_slice(r);
                next_ids.push(node >> 1);
            }
            let out_len = next_ids.len() * d;
            next_hashes.resize(out_len, 0);
            hash_batch_packed(d, node_msg_len, &msg_buf, &mut next_hashes);
            core::mem::swap(&mut cur_ids, &mut next_ids);
            core::mem::swap(&mut cur_hashes, &mut next_hashes);
        }
        sib_pos == siblings_flat.len() && cur_ids.len() == 1 && cur_ids[0] == 1 && cur_hashes == expected_root
    }
}

/// A later round's committed codeword: in host memory with its tree, or on the device.
enum RoundCodeword<S: Scalar> {
    Host(VarMerkleTree, Buf<S>),
    Device(Box<dyn DeviceCodeword>),
}

// ------------------------------------------------------------------------------------------------
// PoW grinding (`dsig_field::keccak::pow`)
// ------------------------------------------------------------------------------------------------

/// The PoW seed: four transcript words, the 32 little-endian bytes ahead of the nonce.
fn squeeze_pow_seed(t: &mut Transcript) -> [u64; 4] {
    [t.next_u64(), t.next_u64(), t.next_u64(), t.next_u64()]
}

/// Sample `count` sorted unique leaf indices in `0..num_leaves` from `t`.
fn sample_query_indices(t: &mut Transcript, num_leaves: usize, count: usize) -> Vec<usize> {
    let bits = num_leaves.trailing_zeros() as usize;
    let mut set = BTreeSet::new();
    while set.len() < count {
        set.insert(t.challenge_index(bits));
    }
    set.into_iter().collect()
}

// ------------------------------------------------------------------------------------------------
// Circle-BaseFold Commitment, Prover State, Proof & Codec
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleCommitment {
    pub root: Vec<u8>,
}

pub struct CircleProverState<S: Scalar> {
    pub params: CircleBaseFoldParams,
    pub coeffs: Vec<S::Base>,
    pub mask_r: Vec<S>,
    salts: Salts,
    codeword: Codeword<S>,
}

/// A commitment's salts: drawn into host memory, or a stretch of the coin stream that a device
/// drew itself (the bytes the host would have drawn there).
enum Salts {
    Bytes(Vec<u8>),
    Stream(SaltStream),
}

impl Salts {
    /// Bytes `at .. at + out.len()` of the salts.
    fn read(&self, at: usize, out: &mut [u8]) {
        match self {
            Salts::Bytes(b) => out.copy_from_slice(&b[at..at + out.len()]),
            Salts::Stream(s) => XofRng::bytes_at(&s.seed, s.pos + at as u64, out),
        }
    }
}

/// A committed codeword and its tree: in host memory, or resident on the attached device.
enum Codeword<S: Scalar> {
    Host { code0: Buf<S::Base>, tree: VarMerkleTree },
    Device { root: Vec<u8>, resident: Box<dyn DeviceCodeword> },
}

impl<S: Scalar> CircleProverState<S> {
    pub fn commitment(&self) -> CircleCommitment {
        CircleCommitment { root: self.root() }
    }

    fn root(&self) -> Vec<u8> {
        match &self.codeword {
            Codeword::Host { tree, .. } => tree.root(),
            Codeword::Device { root, .. } => root.clone(),
        }
    }
}

/// The domain of `2^log_size` points for the device: built there when it is an elliptic-curve
/// FFT tree ([`PrimeField::device_domain`]; the host never builds it), otherwise the host's
/// twiddles.
fn domain_words<B: PrimeField>(log_size: usize) -> Result<DomainWords<'static>, BaseFoldError> {
    let field = B::device_field().ok_or_else(|| device_field_error::<B>())?;
    let source = match B::device_domain(log_size) {
        Some(plan) => DomainSource::Ecfft(plan),
        None => {
            let domain = B::domain(log_size);
            let words = |v: &'static [B]| B::device_words(v).ok_or_else(|| device_field_error::<B>());
            DomainSource::Twiddles {
                tw0: domain.tw0.iter().map(|t| words(t)).collect::<Result<_, _>>()?,
                tw1: match &domain.tw1 {
                    None => None,
                    Some(tw1) => Some(tw1.iter().map(|t| words(t)).collect::<Result<_, _>>()?),
                },
            }
        }
    };
    Ok(DomainWords { key: (field.name, log_size), log_size, source })
}

fn device_field_error<B: PrimeField>() -> BaseFoldError {
    BaseFoldError::Accelerator(format!("no device kernels for a {}-bit field of this representation", B::MODULUS_BITS))
}

/// The base slots of `vals`, in order.
fn base_slots<S: Scalar>(vals: &[S]) -> Vec<S::Base> {
    let mut out = vec![<S::Base as PrimeField>::ZERO; vals.len() * S::BASE_SLOTS];
    for (v, dst) in vals.iter().zip(out.chunks_exact_mut(S::BASE_SLOTS)) {
        v.write_base_slots(dst);
    }
    out
}

/// The Montgomery words of one scalar.
fn base_words<S: Scalar>(v: S) -> Result<Vec<u64>, BaseFoldError> {
    let b = base_slots(&[v]);
    Ok(<S::Base as PrimeField>::device_words(&b).ok_or_else(|| device_field_error::<S::Base>())?.to_vec())
}

/// The scalars of a device's Montgomery words (`S::BASE_SLOTS` base elements each).
fn scalars_of_words<S: Scalar>(words: &[u64]) -> Result<Vec<S>, BaseFoldError> {
    let base = <S::Base as PrimeField>::from_device_words(words)
        .ok_or_else(|| BaseFoldError::Accelerator("the device returned an element not below the modulus".into()))?;
    Ok(base.chunks_exact(S::BASE_SLOTS).map(S::from_base_slots).collect())
}

/// Commit one codeword on `accel` ([`CommitJob`]): the encoding of `coeffs` (`slots` base
/// elements a scalar) on the domain folded `layer` times, leaves of `2^fiber_log` scalars, with the
/// mask codeword's scalars (`mask_slots` each) and the salts when given.
#[allow(clippy::too_many_arguments)]
fn device_commit<B: PrimeField>(
    accel: &dyn SidecarAccelerator,
    log_size: usize,
    layer: usize,
    coeffs: &[B],
    slots: usize,
    fiber_log: usize,
    mask: &[B],
    mask_slots: usize,
    salts: Option<SaltStream>,
    salt_bytes: usize,
    prefix: u8,
    digest_bytes: usize,
    keep_coeffs: bool,
) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), BaseFoldError> {
    let field = B::device_field().ok_or_else(|| device_field_error::<B>())?;
    let job = CommitJob {
        field,
        domain: domain_words::<B>(log_size)?,
        layer,
        coeffs: B::device_words(coeffs).ok_or_else(|| device_field_error::<B>())?,
        slots,
        fiber_log,
        mask: B::device_words(mask).ok_or_else(|| device_field_error::<B>())?,
        mask_slots,
        salts,
        salt_bytes,
        prefix,
        digest_bytes,
        keep_coeffs,
    };
    accel.commit(&job).map_err(BaseFoldError::Accelerator)
}

/// One later round of a multi-round opening: the commitment to a folded codeword of `g`, the
/// sumcheck rounds run after it, and its openings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleFoldRound<S: Scalar> {
    /// Merkle root over the codeword's `2^steps`-point fibers.
    pub root: Vec<u8>,
    /// The round's `steps` degree-2 sumcheck round polynomials `(p(0), p(2))`.
    pub sumcheck: Vec<[S; 2]>,
    /// The fibers at the round's queried leaves (ascending, unique), `2^steps` scalars each; after
    /// the first later round without the symbols at the queried positions ([`unreached`]).
    pub opened: Vec<S>,
    /// Octopus-deduplicated Merkle sibling digests (packed flat).
    pub merkle_siblings: Vec<u8>,
}

/// Interleaved Hiding BaseFold opening proof (one-round or multi-round, by the parameters).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircleBaseFoldProof<S: Scalar> {
    /// `fold0` degree-2 sumcheck round polynomials `(p(0), p(2))` (`p(1) = claim - p(0)`).
    pub fold_sumcheck: Vec<[S; 2]>,
    /// Claimed inner product `<R, W_folded>`.
    pub mask_claim: S,
    /// The later rounds (empty in one-round mode).
    pub rounds: Vec<CircleFoldRound<S>>,
    /// Clear coefficients: `g = Fold_r(f_0) + beta * R` in one-round mode, `g` folded down to
    /// `2^final_log` coefficients in multi-round mode.
    pub final_poly: Vec<S>,
    /// PoW grinding nonce.
    pub pow_nonce: u64,
    /// Opened base-field fibers (`queries * 2^fold0` `Fp256` elements).
    pub opened_fibers: Vec<S::Base>,
    /// Opened per-leaf salts (`queries * salt_bytes` bytes).
    pub opened_salts: Vec<u8>,
    /// Octopus-deduplicated Merkle sibling digests (packed flat).
    pub merkle_siblings: Vec<u8>,
}

impl<S: Scalar> CircleBaseFoldProof<S> {
    /// Wire form (`CBF2`). Multi-round proofs add the two schedule bytes after the header, each
    /// round's root and sumcheck after the mask claim, and each round's openings (counted) after
    /// the first tree's.
    pub fn to_bytes(&self, params: &CircleBaseFoldParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len(params));
        out.extend_from_slice(WIRE_MAGIC);
        out.push(params.profile.tag());
        out.push(params.log_deg as u8);
        out.push(params.log_inv_rate as u8);
        out.push(params.fold0 as u8);
        if params.multi_round() {
            out.push(params.fold_step as u8);
            out.push(params.final_log as u8);
        }
        for pair in &self.fold_sumcheck {
            pair[0].append_bytes(&mut out);
            pair[1].append_bytes(&mut out);
        }
        self.mask_claim.append_bytes(&mut out);
        for round in &self.rounds {
            out.extend_from_slice(&round.root);
            for pair in &round.sumcheck {
                pair[0].append_bytes(&mut out);
                pair[1].append_bytes(&mut out);
            }
        }
        for g in &self.final_poly {
            g.append_bytes(&mut out);
        }
        out.extend_from_slice(&self.pow_nonce.to_le_bytes());
        for f in &self.opened_fibers {
            let at = out.len();
            out.resize(at + <S::Base as PrimeField>::BYTES, 0);
            f.write_le(&mut out[at..]);
        }
        out.extend_from_slice(&self.opened_salts);
        out.extend_from_slice(&(self.merkle_siblings.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.merkle_siblings);
        for round in &self.rounds {
            out.extend_from_slice(&(round.opened.len() as u32).to_le_bytes());
            for v in &round.opened {
                v.append_bytes(&mut out);
            }
            out.extend_from_slice(&(round.merkle_siblings.len() as u32).to_le_bytes());
            out.extend_from_slice(&round.merkle_siblings);
        }
        out
    }

    /// The inverse of [`Self::to_bytes`]: `None` unless `bytes` is exactly one proof at `expected`.
    pub fn from_bytes(bytes: &[u8], expected: &CircleBaseFoldParams) -> Option<Self> {
        let mut rest = bytes;
        let proof = Self::read(&mut rest, expected)?;
        rest.is_empty().then_some(proof)
    }

    /// One proof at `expected` from the front of `input`, which is advanced past it: the wire form
    /// delimits itself (every count is the parameters' or written before its elements).
    pub fn read(input: &mut &[u8], expected: &CircleBaseFoldParams) -> Option<Self> {
        let bytes = *input;
        expected.validate_for_scalar::<S>().ok()?;
        let header = if expected.multi_round() { 10 } else { 8 };
        if bytes.len() < header || &bytes[0..4] != WIRE_MAGIC {
            return None;
        }
        if bytes[4] != expected.profile.tag()
            || bytes[5] as usize != expected.log_deg
            || bytes[6] as usize != expected.log_inv_rate
            || bytes[7] as usize != expected.fold0
        {
            return None;
        }
        if expected.multi_round()
            && (bytes[8] as usize != expected.fold_step || bytes[9] as usize != expected.final_log)
        {
            return None;
        }
        let d = expected.digest_bytes;
        let mut rest = &bytes[header..];
        let read_pairs = |rest: &mut &[u8], n: usize| -> Option<Vec<[S; 2]>> {
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                let p0 = S::read_bytes(rest)?;
                let p2 = S::read_bytes(rest)?;
                out.push([p0, p2]);
            }
            Some(out)
        };
        let take = |rest: &mut &[u8], n: usize| -> Option<Vec<u8>> {
            if rest.len() < n {
                return None;
            }
            let (head, tail) = rest.split_at(n);
            *rest = tail;
            Some(head.to_vec())
        };
        let read_u32 = |rest: &mut &[u8]| -> Option<usize> {
            let b = take(rest, 4)?;
            Some(u32::from_le_bytes(b.try_into().ok()?) as usize)
        };
        let fold_sumcheck = read_pairs(&mut rest, expected.fold0)?;
        let mask_claim = S::read_bytes(&mut rest)?;
        let steps = expected.round_steps();
        let mut rounds = Vec::with_capacity(steps.len());
        for &s in &steps {
            let root = take(&mut rest, d)?;
            let sumcheck = read_pairs(&mut rest, s)?;
            rounds.push(CircleFoldRound { root, sumcheck, opened: Vec::new(), merkle_siblings: Vec::new() });
        }
        let final_len = expected.final_len();
        let mut final_poly = Vec::with_capacity(final_len);
        for _ in 0..final_len {
            final_poly.push(S::read_bytes(&mut rest)?);
        }
        let pow_nonce = u64::from_le_bytes(take(&mut rest, 8)?.try_into().ok()?);

        let fib_count = expected.queries * expected.fiber_len();
        let fb = <S::Base as PrimeField>::BYTES;
        if rest.len() < fib_count * fb {
            return None;
        }
        let mut opened_fibers = Vec::with_capacity(fib_count);
        for _ in 0..fib_count {
            opened_fibers.push(<S::Base as PrimeField>::read_le(&rest[..fb])?);
            rest = &rest[fb..];
        }
        let opened_salts = take(&mut rest, expected.queries * expected.salt_bytes)?;
        let sib_len = read_u32(&mut rest)?;
        if !sib_len.is_multiple_of(d) {
            return None;
        }
        let merkle_siblings = take(&mut rest, sib_len)?;

        for (round, &s) in rounds.iter_mut().zip(&steps) {
            let n = read_u32(&mut rest)?;
            if n > expected.queries << s || n > rest.len() / S::BYTES {
                return None;
            }
            round.opened.reserve_exact(n);
            for _ in 0..n {
                round.opened.push(S::read_bytes(&mut rest)?);
            }
            let sib_len = read_u32(&mut rest)?;
            if !sib_len.is_multiple_of(d) {
                return None;
            }
            round.merkle_siblings = take(&mut rest, sib_len)?;
        }
        *input = rest;

        Some(Self {
            fold_sumcheck,
            mask_claim,
            rounds,
            final_poly,
            pow_nonce,
            opened_fibers,
            opened_salts,
            merkle_siblings,
        })
    }

    pub fn byte_len(&self, params: &CircleBaseFoldParams) -> usize {
        let rounds: usize = self
            .rounds
            .iter()
            .map(|r| {
                r.root.len() + r.sumcheck.len() * 2 * S::BYTES + 4 + r.opened.len() * S::BYTES + 4 + r.merkle_siblings.len()
            })
            .sum();
        8 + if params.multi_round() { 2 } else { 0 }
            + self.fold_sumcheck.len() * 2 * S::BYTES
            + S::BYTES
            + rounds
            + self.final_poly.len() * S::BYTES
            + 8
            + self.opened_fibers.len() * <S::Base as PrimeField>::BYTES
            + self.opened_salts.len()
            + 4
            + self.merkle_siblings.len()
    }
}

/// Commit a `2^log_deg`-element `Fp256` coefficient vector (whose low `PAD_SLOTS` entries are
/// uniform random `Fp256` pads) together with a fresh folded mask polynomial `R` into ONE
/// interleaved Octopus-deduplicated Merkle tree.
pub fn commit<S: Scalar>(
    params: &CircleBaseFoldParams,
    coeffs: Vec<S::Base>,
    rng: &mut XofRng,
) -> Result<(CircleCommitment, CircleProverState<S>), BaseFoldError> {
    params.validate_for_scalar::<S>()?;
    let deg = 1usize << params.log_deg;
    if coeffs.len() != deg {
        return Err(BaseFoldError::Shape);
    }
    if let Some(accel) = crate::accel::active() {
        return commit_on_device(&*accel, params, coeffs, rng);
    }
    let mut phase = crate::sidecar::Phases::new();
    let domain = <S::Base as PrimeField>::domain(params.log_domain());
    phase.mark("domain");
    let code0 = domain.fft_base(&coeffs);
    phase.mark("encode");

    let r_deg = params.folded_deg();
    let mask_r: Vec<S> = (0..r_deg).map(|_| S::sample_rng(rng)).collect();
    let code_r = domain.fft_folded_scalar(&mask_r, params.fold0);
    phase.mark("mask");

    let num_leaves = params.num_leaves();
    debug_assert_eq!(code_r.len(), num_leaves);
    let salts = sample_salts(rng, num_leaves * params.salt_bytes);
    let fiber_len = params.fiber_len();
    let d = params.digest_bytes;
    let s_bytes = params.salt_bytes;

    phase.mark("salts");
    let tree = VarMerkleTree::build(d, num_leaves, leaf_message_len::<S>(fiber_len, s_bytes), |i, buf| {
        write_leaf_message(
            &code0[i * fiber_len..(i + 1) * fiber_len],
            code_r[i],
            &salts[i * s_bytes..(i + 1) * s_bytes],
            buf,
        );
    });
    phase.mark("merkle");
    phase.print_as(|| format!("sidecar commit log_deg={} log_domain={} leaves={num_leaves}", params.log_deg, params.log_domain()));
    let codeword = Codeword::Host { code0, tree };
    let state = CircleProverState { params: *params, coeffs, mask_r, salts: Salts::Bytes(salts), codeword };
    Ok((state.commitment(), state))
}

/// [`commit`] on the attached device: the same randomness drawn in the same order, the codewords
/// and the tree computed and kept on the device.
fn commit_on_device<S: Scalar>(
    accel: &dyn SidecarAccelerator,
    params: &CircleBaseFoldParams,
    coeffs: Vec<S::Base>,
    rng: &mut XofRng,
) -> Result<(CircleCommitment, CircleProverState<S>), BaseFoldError> {
    let mut phase = crate::sidecar::Phases::new();
    let mask_r: Vec<S> = (0..params.folded_deg()).map(|_| S::sample_rng(rng)).collect();
    // The salts are the stream's next bytes, drawn on the device (`sample_salts`' bytes: a partial
    // last word takes a whole one).
    let (seed, pos) = rng.position();
    let len = params.num_leaves() * params.salt_bytes;
    rng.skip(len.div_ceil(8) as u64 * 8);
    let salts = SaltStream { seed, pos };
    phase.mark("salts");
    let shape = commit_shape::<S>(params);
    let (root, resident) = device_commit(
        accel,
        shape.log_size,
        shape.layer,
        &coeffs,
        shape.slots,
        shape.fiber_log,
        &base_slots(&mask_r),
        shape.mask_slots,
        Some(salts),
        shape.salt_bytes,
        LEAF_PREFIX,
        shape.digest_bytes,
        shape.keep_coeffs,
    )?;
    phase.mark("device");
    phase.print_as(|| format!("sidecar commit (device) log_deg={} log_domain={}", params.log_deg, params.log_domain()));
    let state = CircleProverState { params: *params, coeffs, mask_r, salts: Salts::Stream(salts), codeword: Codeword::Device { root, resident } };
    Ok((state.commitment(), state))
}

/// The sizes of [`commit_on_device`]'s job with `params`: the `2^log_deg` coefficients on the
/// whole domain in fibers of `2^fold0`, the folded mask, the salts, the coefficients kept when the
/// opening's first rounds run on the device.
fn commit_shape<S: Scalar>(params: &CircleBaseFoldParams) -> CommitShape {
    CommitShape {
        log_size: params.log_domain(),
        layer: 0,
        coeffs: 1 << params.log_deg,
        slots: 1,
        fiber_log: params.fold0,
        mask_scalars: params.folded_deg(),
        mask_slots: S::BASE_SLOTS,
        salts: true,
        salt_bytes: params.salt_bytes,
        digest_bytes: params.digest_bytes,
        keep_coeffs: device_rounds::<S>(params),
    }
}

/// Device bytes of a commitment with `params` on `accel` ([`commit_on_device`]), and of opening
/// it at the opening's peak ([`open_with`] with the accelerator attached): the pair over the kept
/// coefficients when the first rounds run on the device, and every later round's codeword,
/// which the opening holds to its end, the largest round's commitment beside them.
pub(crate) fn device_bytes<S: Scalar>(accel: &dyn SidecarAccelerator, params: &CircleBaseFoldParams) -> Result<(CommitBytes, u64), BaseFoldError> {
    let field = <S::Base as PrimeField>::device_field().ok_or_else(|| device_field_error::<S::Base>())?;
    let commit = accel.commit_bytes(&field, &commit_shape::<S>(params)).map_err(BaseFoldError::Accelerator)?;
    let on_device = device_rounds::<S>(params);
    let mut open = if on_device { accel.pair_bytes(&field, 1 << params.log_deg).map_err(BaseFoldError::Accelerator)? } else { 0 };
    let (mut layer, mut extra) = (params.fold0, 0u64);
    for s in params.round_steps() {
        let shape = CommitShape {
            log_size: params.log_domain(),
            layer,
            coeffs: 1 << (params.log_deg - layer),
            slots: if on_device { 1 } else { S::BASE_SLOTS },
            fiber_log: s,
            mask_scalars: 0,
            mask_slots: 0,
            salts: false,
            salt_bytes: 0,
            digest_bytes: params.digest_bytes,
            keep_coeffs: false,
        };
        let b = accel.commit_bytes(&field, &shape).map_err(BaseFoldError::Accelerator)?;
        open += b.resident;
        extra = extra.max(b.peak - b.resident);
        layer += s;
    }
    Ok((commit, open + extra))
}

/// The resident domain a commitment with `params` encodes on ([`domain_words`]).
pub(crate) fn device_domain<B: PrimeField>(params: &CircleBaseFoldParams) -> Result<DomainWords<'static>, BaseFoldError> {
    domain_words::<B>(params.log_domain())
}

/// Whether an opening's first rounds run on an attached device: scalars of one base slot and at
/// least 2^12 coefficients (the device keeps the coefficients of such a commitment).
fn device_rounds<S: Scalar>(params: &CircleBaseFoldParams) -> bool {
    S::BASE_SLOTS == 1 && params.log_deg >= 12
}

/// `len` salt bytes from `rng`: the stream's next `len` bytes, and a partial last word drawn
/// as a whole `next_u64`.
fn sample_salts(rng: &mut XofRng, len: usize) -> Vec<u8> {
    let mut salts = vec![0u8; len];
    let whole = len / 8 * 8;
    rng.fill(&mut salts[..whole]);
    let rem = &mut salts[whole..];
    if !rem.is_empty() {
        rem.copy_from_slice(&rng.next_u64().to_le_bytes()[..rem.len()]);
    }
    salts
}

/// Evaluate univariate degree-2 polynomial given `p(0), p(1), p(2)` at point `r`:
/// `p(r) = p0*(1-r)(2-r)/2 + p1*r*(2-r) + p2*r*(r-1)/2`.
#[inline]
fn eval_deg2<S: Scalar>(p0: S, p1: S, p2: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let inv2 = S::from_base(<S::Base as PrimeField>::INV2);
    let l0 = (one - r) * (two - r) * inv2;
    let l1 = r * (two - r);
    let l2 = r * (r - one) * inv2;
    p0 * l0 + p1 * l1 + p2 * l2
}

/// One degree-2 sumcheck round on `<c, w>` over scalars: send `(p(0), p(2))`, draw `r`, fold both
/// tables by `r` and move the claim to `p(r)`.
fn sumcheck_round<S: Scalar>(
    c: &mut Vec<S>,
    w: &mut Vec<S>,
    claim: &mut S,
    t: &mut Transcript,
    spares: &mut (Vec<S>, Vec<S>),
) -> Result<[S; 2], BaseFoldError> {
    let [p0, p1, p2] = pair_sums(c, w);
    if p0 + p1 != *claim {
        return Err(BaseFoldError::Sumcheck);
    }
    S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
    let r = S::sample_transcript(t);
    *claim = eval_deg2(p0, p1, p2, r);
    fold_scalar_swap(c, r, &mut spares.0);
    fold_scalar_swap(w, r, &mut spares.1);
    Ok([p0, p2])
}

/// The receiver's side of one sumcheck round: `p(1) = claim - p(0)`, absorb, draw `r`, and move
/// the claim to `p(r)`.
fn sumcheck_check_round<S: Scalar>(pair: [S; 2], claim: &mut S, t: &mut Transcript) -> S {
    use crate::arith_trace::{Tag, record};
    let [p0, p2] = pair;
    let p1 = *claim - p0;
    S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
    let r = S::sample_transcript(t);
    *claim = eval_deg2(p0, p1, p2, r);
    record(Tag::P0, p0);
    record(Tag::P2, p2);
    record(Tag::R, r);
    record(Tag::Out, *claim);
    r
}

/// Open a single linear query `<coeffs, weights> = claim` against a committed BaseFold state:
/// `fold0` sumcheck rounds on the base-field coefficients, the mask claim and `g`, then either
/// `g` in the clear (one-round mode) or the later committed rounds down to `2^final_log`
/// coefficients, proof of work, and the Merkle openings of every tree.
pub fn open<S: Scalar>(
    state: &CircleProverState<S>,
    weights: &[S],
    claim: S,
    t: &mut Transcript,
) -> Result<CircleBaseFoldProof<S>, BaseFoldError> {
    open_with(state, Weights::Dense(weights), claim, t, None)
}

/// [`open`] with the weights given as a linear form: an attached device builds them itself (a
/// form without chain terms), otherwise the host materializes them.
pub fn open_form<S: Scalar>(
    state: &CircleProverState<S>,
    form: &LinearForm<S>,
    claim: S,
    t: &mut Transcript,
) -> Result<CircleBaseFoldProof<S>, BaseFoldError> {
    open_with(state, Weights::Form(form), claim, t, None)
}

/// An opening's weights: a vector, or the linear form that builds it.
enum Weights<'a, S: Scalar> {
    Dense(&'a [S]),
    Form(&'a LinearForm<S>),
}

/// [`open`], adding one to every entry of later round `shifted_round`'s codeword before it is
/// committed when given (the tests' codeword that is not the fold of its predecessor); the round
/// after the last is the clear coefficients, which it changes to others of the same claim.
fn open_with<S: Scalar>(
    state: &CircleProverState<S>,
    weights: Weights<'_, S>,
    claim: S,
    t: &mut Transcript,
    shifted_round: Option<usize>,
) -> Result<CircleBaseFoldProof<S>, BaseFoldError> {
    let params = &state.params;
    params.validate_for_scalar::<S>()?;
    let mut phase = crate::sidecar::Phases::new();
    let accel_now = crate::accel::active();
    // The first rounds run on the device over the coefficients it kept at the commitment.
    let resident = match &state.codeword {
        Codeword::Device { resident, .. } if accel_now.is_some() && device_rounds::<S>(params) => Some(&**resident),
        _ => None,
    };
    let device_rounds = resident.is_some();
    // The device builds the weights from a chain-free form; otherwise they are a host vector.
    let device_terms = match &weights {
        Weights::Form(form) if device_rounds && form.log_len == params.log_deg => form.device_terms(),
        _ => None,
    };
    let materialized;
    let weights: &[S] = match weights {
        Weights::Dense(w) => w,
        Weights::Form(_) if device_terms.is_some() => &[],
        Weights::Form(form) => {
            materialized = form.materialize();
            &materialized
        }
    };
    if device_terms.is_none() && weights.len() != state.coeffs.len() {
        return Err(BaseFoldError::Shape);
    }
    phase.mark("weights");
    t.absorb(b"cbf/params", &params.descriptor());
    t.absorb(b"cbf/root", &state.root());
    S::absorb_slice(t, b"cbf/claim", &[claim]);
    let accel = accel_now;
    if accel.is_some() && shifted_round.is_some() {
        return Err(BaseFoldError::Accelerator("a shifted later round is a host-only test layout".into()));
    }

    let mut cur_claim = claim;
    let mut fold_sumcheck = Vec::with_capacity(params.fold0);

    // The first `fold0` rounds over the coefficients and the weights: on the attached device
    // (the same sums and folds) when the scalars are the base field, else on the host, round 0
    // directly on base-field `state.coeffs` via lazy `WideAcc`.
    let device_pair = match resident {
        Some(resident) => Some(
            match &device_terms {
                Some(terms) => resident.pair(PairWeights::Form(terms)),
                None => {
                    let w = base_slots(weights);
                    resident.pair(PairWeights::Dense(<S::Base as PrimeField>::device_words(&w).ok_or_else(|| device_field_error::<S::Base>())?))
                }
            }
            .map_err(BaseFoldError::Accelerator)?,
        ),
        None => None,
    };
    phase.mark("fold0 tables");
    // The buffers the host rounds' folds alternate with (`fold_scalar_swap`).
    let mut fold_spares: (Vec<S>, Vec<S>) = (Vec::new(), Vec::new());
    let mut tables = if let Some(mut pair) = device_pair {
        let mut sums = three_sums::<S>(pair.sums().map_err(BaseFoldError::Accelerator)?)?;
        for k in 0..params.fold0 {
            let [p0, p1, p2] = sums;
            if p0 + p1 != cur_claim {
                return Err(BaseFoldError::Sumcheck);
            }
            S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
            let r = S::sample_transcript(t);
            fold_sumcheck.push([p0, p2]);
            cur_claim = eval_deg2(p0, p1, p2, r);
            let next = pair.fold_sums(&base_words::<S>(r)?).map_err(BaseFoldError::Accelerator)?;
            if k + 1 < params.fold0 {
                sums = three_sums::<S>(next)?;
            }
        }
        phase.mark("fold0 rounds");
        Folded::Device(pair)
    } else {
    // Round 0 operates directly on base-field `state.coeffs` via lazy `WideAcc`.
    let (mut cur_c, mut cur_w) = {
        let coeffs = &state.coeffs;
        let [p0, p1, p2] = pair_sums_base(weights, coeffs);
        if p0 + p1 != cur_claim {
            return Err(BaseFoldError::Sumcheck);
        }
        S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
        let r0 = S::sample_transcript(t);
        fold_sumcheck.push([p0, p2]);
        cur_claim = eval_deg2(p0, p1, p2, r0);

        (fold_base(coeffs, r0), fold_scalars(weights, r0))
    };

    for _ in 1..params.fold0 {
        fold_sumcheck.push(sumcheck_round(&mut cur_c, &mut cur_w, &mut cur_claim, t, &mut fold_spares)?);
    }
    Folded::Host(cur_c, cur_w)
    };
    phase.mark("fold0");

    // Mask claim `s_R = <R, W_folded>`.
    let mask_claim = match &mut tables {
        Folded::Host(_, cur_w) => {
            let mut mc_acc = S::wide_zero();
            for (&r_val, &w_val) in state.mask_r.iter().zip(cur_w.iter()) {
                S::wide_add_prod(&mut mc_acc, r_val, w_val);
            }
            S::wide_reduce(mc_acc)
        }
        Folded::Device(pair) => {
            let mask = base_slots(&state.mask_r);
            let words = <S::Base as PrimeField>::device_words(&mask).ok_or_else(|| device_field_error::<S::Base>())?;
            let claim = scalars_of_words::<S>(&pair.mask_claim(words).map_err(BaseFoldError::Accelerator)?)?;
            *claim.first().filter(|_| claim.len() == 1).ok_or_else(|| BaseFoldError::Accelerator("the device returned other than one mask claim".into()))?
        }
    };
    S::absorb_slice(t, b"cbf/mask_claim", &[mask_claim]);
    let beta = S::sample_transcript(t);
    // CBF2 recovers the mask by division. Never emit a proof the reader must reject.
    if beta.is_zero() {
        return Err(BaseFoldError::FoldConsistency);
    }

    // Masked folded polynomial `g = Fold_r(f_0) + beta * R`.
    match &mut tables {
        Folded::Host(g, _) => {
            for (fc, &rm) in g.iter_mut().zip(state.mask_r.iter()) {
                *fc += beta * rm;
            }
        }
        Folded::Device(pair) => pair.add_mask(&base_words::<S>(beta)?).map_err(BaseFoldError::Accelerator)?,
    }
    phase.mark("mask");

    // Later rounds: commit `g`'s codeword on the current layer, fold `steps` variables.
    let d = params.digest_bytes;
    let steps = params.round_steps();
    let mut rounds = Vec::with_capacity(steps.len());
    let mut round_trees = Vec::with_capacity(steps.len());
    let mut g_claim = cur_claim + beta * mask_claim;
    let mut layer = params.fold0;
    // The device's round sums of its current tables, when known (a fold returns them).
    let mut pending: Option<[S; 3]> = None;
    for (j, &s) in steps.iter().enumerate() {
        let (root, committed) = match (&mut tables, &accel) {
            (Folded::Device(pair), _) => {
                let job = CommitJob {
                    field: <S::Base as PrimeField>::device_field().ok_or_else(|| device_field_error::<S::Base>())?,
                    domain: domain_words::<S::Base>(params.log_domain())?,
                    layer,
                    coeffs: &[],
                    slots: 1,
                    fiber_log: s,
                    mask: &[],
                    mask_slots: 0,
                    salts: None,
                    salt_bytes: 0,
                    prefix: FOLD_LEAF_PREFIX,
                    digest_bytes: d,
                    keep_coeffs: false,
                };
                let (root, resident) = pair.commit_f(&job).map_err(BaseFoldError::Accelerator)?;
                (root, RoundCodeword::Device(resident))
            }
            (Folded::Host(g, _), Some(accel)) => {
                let (root, resident) = device_commit(
                    &**accel,
                    params.log_domain(),
                    layer,
                    &base_slots(g),
                    S::BASE_SLOTS,
                    s,
                    &[],
                    0,
                    None,
                    0,
                    FOLD_LEAF_PREFIX,
                    d,
                    false,
                )?;
                (root, RoundCodeword::Device(resident))
            }
            (Folded::Host(g, _), None) => {
                let mut code = <S::Base as PrimeField>::domain(params.log_domain()).fft_folded_scalar(g, layer);
                if shifted_round == Some(j) {
                    for v in code.iter_mut() {
                        *v += S::ONE;
                    }
                }
                let fiber_len = 1usize << s;
                let tree = VarMerkleTree::build(d, code.len() >> s, fold_leaf_len::<S>(fiber_len), |i, buf| {
                    write_fold_leaf(&code[i * fiber_len..(i + 1) * fiber_len], buf);
                });
                (tree.root(), RoundCodeword::Host(tree, code))
            }
        };
        t.absorb(b"cbf/fold_root", &root);
        phase.mark("round commit");
        let mut sumcheck = Vec::with_capacity(s);
        for _ in 0..s {
            match &mut tables {
                Folded::Host(g, cur_w) => sumcheck.push(sumcheck_round(g, cur_w, &mut g_claim, t, &mut fold_spares)?),
                Folded::Device(pair) => {
                    let [p0, p1, p2] = match pending.take() {
                        Some(sums) => sums,
                        None => three_sums::<S>(pair.sums().map_err(BaseFoldError::Accelerator)?)?,
                    };
                    if p0 + p1 != g_claim {
                        return Err(BaseFoldError::Sumcheck);
                    }
                    S::absorb_slice(t, b"cbf/sc", &[p0, p2]);
                    let r = S::sample_transcript(t);
                    g_claim = eval_deg2(p0, p1, p2, r);
                    let next = pair.fold_sums(&base_words::<S>(r)?).map_err(BaseFoldError::Accelerator)?;
                    pending = if next.is_empty() { None } else { Some(three_sums::<S>(next)?) };
                    sumcheck.push([p0, p2]);
                }
            }
        }
        phase.mark("round sumcheck");
        rounds.push(CircleFoldRound { root, sumcheck, opened: Vec::new(), merkle_siblings: Vec::new() });
        round_trees.push(committed);
        layer += s;
    }
    let final_poly = match tables {
        Folded::Host(mut g, w) => {
            if shifted_round == Some(steps.len()) && g.len() >= 2 {
                g[0] += w[1];
                g[1] -= w[0];
            }
            g
        }
        Folded::Device(mut pair) => scalars_of_words::<S>(&pair.tables().map_err(BaseFoldError::Accelerator)?.0)?,
    };
    S::absorb_slice(t, b"cbf/final_g", &final_poly);

    // PoW grinding before sampling query indices.
    let pow_seed = squeeze_pow_seed(t);
    let pow_nonce = match &accel {
        Some(accel) => accel.grind(&pow_seed, params.grind_bits).map_err(BaseFoldError::Accelerator)?,
        None => grind_pow(&pow_seed, params.grind_bits),
    };
    t.absorb(b"cbf/pow_nonce", &pow_nonce.to_le_bytes());
    phase.mark("grind");

    let indices = sample_query_indices(t, params.num_leaves(), params.queries);
    let fiber_len = params.fiber_len();
    let s_bytes = params.salt_bytes;

    let mut opened_salts = vec![0u8; indices.len() * s_bytes];
    for (k, &idx) in indices.iter().enumerate() {
        state.salts.read(idx * s_bytes, &mut opened_salts[k * s_bytes..(k + 1) * s_bytes]);
    }
    let (opened_fibers, merkle_siblings) = match &state.codeword {
        Codeword::Host { code0, tree } => {
            let mut opened_fibers = Vec::with_capacity(indices.len() * fiber_len);
            for &idx in &indices {
                opened_fibers.extend_from_slice(&code0[idx * fiber_len..(idx + 1) * fiber_len]);
            }
            (opened_fibers, tree.open_octopus(&indices))
        }
        Codeword::Device { resident, .. } => {
            let o = resident.open(&indices).map_err(BaseFoldError::Accelerator)?;
            let fibers = <S::Base as PrimeField>::from_device_words(&o.fibers)
                .ok_or_else(|| BaseFoldError::Accelerator("the device returned an element not below the modulus".into()))?;
            if fibers.len() != indices.len() * fiber_len {
                return Err(BaseFoldError::Accelerator("the device opened fibers of another length".into()));
            }
            (fibers, o.siblings)
        }
    };

    let mut pos = indices;
    for (j, ((round, committed), &s)) in rounds.iter_mut().zip(&round_trees).zip(&steps).enumerate() {
        let leaves = shifted_unique(&pos, s);
        match committed {
            RoundCodeword::Host(tree, code) => {
                round.opened.reserve_exact(leaves.len() << s);
                for &l in &leaves {
                    round.opened.extend_from_slice(&code[l << s..(l + 1) << s]);
                }
                round.merkle_siblings = tree.open_octopus(&leaves);
            }
            RoundCodeword::Device(resident) => {
                let o = resident.open(&leaves).map_err(BaseFoldError::Accelerator)?;
                round.opened = scalars_of_words::<S>(&o.fibers)?;
                if round.opened.len() != leaves.len() << s {
                    return Err(BaseFoldError::Accelerator("the device opened fibers of another length".into()));
                }
                round.merkle_siblings = o.siblings;
            }
        }
        if j > 0 {
            round.opened = unreached(&round.opened, &pos, &leaves, s);
        }
        pos = leaves;
    }
    phase.mark("openings");
    phase.print_as(|| format!("sidecar open log_deg={} device={}", params.log_deg, accel.is_some()));

    Ok(CircleBaseFoldProof {
        fold_sumcheck,
        mask_claim,
        rounds,
        final_poly,
        pow_nonce,
        opened_fibers,
        opened_salts,
        merkle_siblings,
    })
}

/// An opening's tables after its first rounds: on the host (`g`, the weights), or still on the
/// device.
enum Folded<S: Scalar> {
    Host(Vec<S>, Vec<S>),
    Device(Box<dyn DevicePair>),
}

/// Three round sums from a device.
fn three_sums<S: Scalar>(w: Vec<u64>) -> Result<[S; 3], BaseFoldError> {
    scalars_of_words::<S>(&w)?.try_into().map_err(|_| BaseFoldError::Accelerator("the device returned other than three sums".into()))
}

/// The pairs `(layer, pair)` the verifier's folds read for each query, with the query's layer-0
/// position: the fiber's pairs at layers `0 .. fold0`, each later round's fiber pairs, and the
/// pairs of the pruned evaluation of the clear coefficients (the access patterns of
/// [`PairTwiddles::fold_fiber`], [`PairTwiddles::fold_fiber_at`] and
/// [`PairTwiddles::eval_folded_batch`]).
fn query_pairs(params: &CircleBaseFoldParams, indices: &[usize]) -> Vec<(usize, Vec<(usize, usize)>)> {
    let f0 = params.fold0;
    let steps = params.round_steps();
    let live = params.final_len().next_power_of_two().trailing_zeros() as usize;
    indices
        .iter()
        .map(|&idx| {
            let mut needs = Vec::new();
            for s in 0..f0 {
                let w = 1usize << (f0 - 1 - s);
                needs.extend((0..w).map(|t| (s, idx * w + t)));
            }
            let mut pos = idx;
            let mut layer = f0;
            for &st in &steps {
                let leaf = pos >> st;
                for u in 0..st {
                    let w = 1usize << (st - 1 - u);
                    needs.extend((0..w).map(|t| (layer + u, leaf * w + t)));
                }
                pos = leaf;
                layer += st;
            }
            needs.extend((0..live).map(|v| (layer + v, pos >> (v + 1))));
            (idx << f0, needs)
        })
        .collect()
}

/// Verify an Interleaved Hiding BaseFold opening proof (one-round or multi-round) of
/// `<V, form> = claim`. The weights are never built: the last check needs them folded by every
/// challenge, which [`LinearForm::fold_eval`] computes per term.
pub fn verify<S: Scalar>(
    params: &CircleBaseFoldParams,
    commitment: &CircleCommitment,
    form: &LinearForm<S>,
    claim: S,
    proof: &CircleBaseFoldProof<S>,
    t: &mut Transcript,
) -> Result<(), BaseFoldError> {
    params.validate_for_scalar::<S>()?;
    let d = params.digest_bytes;
    let steps = params.round_steps();
    if commitment.root.len() != d
        || form.log_len != params.log_deg
        || proof.fold_sumcheck.len() != params.fold0
        || proof.final_poly.len() != params.final_len()
        || proof.opened_fibers.len() != params.queries * params.fiber_len()
        || proof.opened_salts.len() != params.queries * params.salt_bytes
        || proof.rounds.len() != steps.len()
        || proof.rounds.iter().zip(&steps).any(|(r, &s)| r.root.len() != d || r.sumcheck.len() != s)
    {
        return Err(BaseFoldError::Shape);
    }

    use crate::op_count::{Purpose as P, enter};
    let purpose = enter(P::FoldRound);
    crate::arith_trace::record(crate::arith_trace::Tag::Batch, claim);
    t.absorb(b"cbf/params", &params.descriptor());
    t.absorb(b"cbf/root", &commitment.root);
    S::absorb_slice(t, b"cbf/claim", &[claim]);

    let mut cur_claim = claim;
    let challenges: Vec<S> =
        proof.fold_sumcheck.iter().map(|&pair| sumcheck_check_round(pair, &mut cur_claim, t)).collect();

    S::absorb_slice(t, b"cbf/mask_claim", &[proof.mask_claim]);
    let beta = S::sample_transcript(t);
    crate::arith_trace::record(crate::arith_trace::Tag::Mask, proof.mask_claim);
    crate::arith_trace::record(crate::arith_trace::Tag::BetaFold, beta);
    let mut g_claim = cur_claim + beta * proof.mask_claim;
    let round_challenges: Vec<Vec<S>> = proof
        .rounds
        .iter()
        .map(|round| {
            t.absorb(b"cbf/fold_root", &round.root);
            round.sumcheck.iter().map(|&pair| sumcheck_check_round(pair, &mut g_claim, t)).collect()
        })
        .collect();
    S::absorb_slice(t, b"cbf/final_g", &proof.final_poly);

    // The weights folded by every challenge, and `<final_poly, W_folded> == g_claim`.
    drop(purpose);
    let all: Vec<S> = challenges.iter().chain(round_challenges.iter().flatten()).copied().collect();
    let purpose = enter(P::FormFold);
    let w_folded = form.fold_eval(&all);
    drop(purpose);
    let purpose = enter(P::FinalInner);
    for &gv in &proof.final_poly {
        crate::arith_trace::record(crate::arith_trace::Tag::Final, gv);
    }
    for &wv in &w_folded {
        crate::arith_trace::record(crate::arith_trace::Tag::Wf, wv);
    }
    let mut lhs_acc = S::wide_zero();
    for (&gv, &wv) in proof.final_poly.iter().zip(w_folded.iter()) {
        S::wide_add_prod(&mut lhs_acc, gv, wv);
    }
    let lhs = S::wide_reduce(lhs_acc);
    if lhs != g_claim {
        return Err(BaseFoldError::ClaimCheck);
    }

    drop(purpose);
    let purpose = enter(P::QueryIndex);
    // Verify PoW nonce.
    let pow_seed = squeeze_pow_seed(t);
    if !pow_ok(&pow_seed, proof.pow_nonce, params.grind_bits) {
        return Err(BaseFoldError::ProofOfWork);
    }
    t.absorb(b"cbf/pow_nonce", &proof.pow_nonce.to_le_bytes());

    let indices = sample_query_indices(t, params.num_leaves(), params.queries);
    drop(purpose);
    let fiber_len = params.fiber_len();
    let s_bytes = params.salt_bytes;

    // The twiddles on the query paths only (never the whole domain): the fiber's pairs at layers
    // `0 .. fold0`, each later round's fiber pairs, and the final evaluation's pairs.
    let purpose = enter(P::Twiddles);
    let domain = <S::Base as PrimeField>::path_twiddles(params.log_domain(), &query_pairs(params, &indices));
    drop(purpose);
    let purpose = enter(P::QueryFold);

    // `g`'s codeword at every query, as what follows it says: the clear coefficients, or the first
    // later round's opened fiber at the query's slot.
    let mut vals: Vec<S> = match proof.rounds.first() {
        None => domain.eval_folded_batch(&proof.final_poly, params.fold0, &indices),
        Some(round) => {
            let leaves = shifted_unique(&indices, steps[0]);
            if round.opened.len() != leaves.len() << steps[0] {
                return Err(BaseFoldError::Shape);
            }
            let slot = |idx: usize| {
                let u = leaves.binary_search(&(idx >> steps[0])).expect("the leaf of a query");
                (u << steps[0]) + (idx & ((1 << steps[0]) - 1))
            };
            indices.iter().map(|&idx| round.opened[slot(idx)]).collect()
        }
    };
    // The mask symbol of each queried leaf: `R[idx] = (g[idx] - Fold_r(fiber)) / beta`. It is not
    // sent; the leaf's path checks it (Lean `Sidecar.DerivedSymbols.masks_iff`).
    if beta.is_zero() {
        return Err(BaseFoldError::FoldConsistency);
    }
    let beta_inv = beta.inverse();
    let masks: Vec<S> = indices
        .iter()
        .zip(proof.opened_fibers.chunks_exact(fiber_len))
        .zip(&vals)
        .map(|((&idx, fib), &g)| (g - domain.fold_fiber(idx, fib, &challenges)) * beta_inv)
        .collect();
    drop(purpose);

    // Hash all opened interleaved leaves in 8-way SIMD lockstep batches.
    let leaf_len = leaf_message_len::<S>(fiber_len, s_bytes);
    let mut leaf_digests_flat = vec![0u8; indices.len() * d];
    let mut leaf_msgs = vec![0u8; HASH_LANES * leaf_len];
    let purpose = enter(P::MerkleLeaf);
    hash_many_seq(d, leaf_len, &mut leaf_digests_flat, &mut leaf_msgs, |k, buf| {
        let fib = &proof.opened_fibers[k * fiber_len..(k + 1) * fiber_len];
        let salt = &proof.opened_salts[k * s_bytes..(k + 1) * s_bytes];
        write_leaf_message(fib, masks[k], salt, buf);
    });
    drop(purpose);
    let purpose = enter(P::MerklePath);
    if !VarMerkleTree::verify_octopus(
        d,
        params.num_leaves(),
        &indices,
        &leaf_digests_flat,
        &proof.merkle_siblings,
        &commitment.root,
    ) {
        return Err(BaseFoldError::Merkle);
    }
    drop(purpose);
    if proof.rounds.is_empty() {
        return Ok(());
    }
    let purpose = enter(P::QueryFold);

    // Later rounds: the first one's fibers are whole and gave the mask symbols above; in each after
    // it the previous folds take their places among the symbols sent (Lean
    // `Sidecar.DerivedSymbols.fibers_iff`). A round's folds are the next round's values.
    let mut pos = indices;
    let mut layer = params.fold0;
    for (j, ((round, ch), &s)) in proof.rounds.iter().zip(&round_challenges).zip(&steps).enumerate() {
        let fiber_len = 1usize << s;
        let leaves = shifted_unique(&pos, s);
        let known = if j == 0 { 0 } else { pos.len() };
        if round.opened.len() + known != leaves.len() << s {
            return Err(BaseFoldError::Shape);
        }
        let fibers: std::borrow::Cow<'_, [S]> = if j == 0 {
            round.opened.as_slice().into()
        } else {
            let mut sent = round.opened.iter();
            let at = |k: Option<usize>| k.map_or_else(|| *sent.next().expect("as many symbols as places"), |k| vals[k]);
            reached(&pos, &leaves, s).map(at).collect::<Vec<S>>().into()
        };
        let leaf_len = fold_leaf_len::<S>(fiber_len);
        let mut digests = vec![0u8; leaves.len() * d];
        let mut msgs = vec![0u8; HASH_LANES * leaf_len];
        let inner = enter(P::MerkleLeaf);
        hash_many_seq(d, leaf_len, &mut digests, &mut msgs, |u, buf| {
            write_fold_leaf(&fibers[u * fiber_len..(u + 1) * fiber_len], buf);
        });
        drop(inner);
        let inner = enter(P::MerklePath);
        let tree_leaves = 1usize << (params.log_domain() - layer - s);
        if !VarMerkleTree::verify_octopus(d, tree_leaves, &leaves, &digests, &round.merkle_siblings, &round.root) {
            return Err(BaseFoldError::Merkle);
        }
        drop(inner);
        vals = leaves
            .iter()
            .zip(fibers.chunks_exact(fiber_len))
            .map(|(&l, fiber)| domain.fold_fiber_at(layer, l, fiber, ch))
            .collect();
        pos = leaves;
        layer += s;
    }

    // The last values against the clear coefficients, through a pruned DIF tree.
    if domain.eval_folded_batch(&proof.final_poly, layer, &pos) != vals {
        return Err(BaseFoldError::FoldConsistency);
    }
    drop(purpose);

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Fp25519, Fp25519Ext2};
    use crate::fp256::{Fp256, Fp256Ext2};

    #[test]
    fn lockstep_hashing_matches_scalar_turboshake() {
        for (d, msg_len, count) in [(32, 65, 13), (50, 101, 8), (32, RATE, 9), (50, 2 * RATE, 3), (32, 305, 17), (50, 609, 5), (32, 1, 1)] {
            let msg = |i: usize, buf: &mut [u8]| {
                for (k, b) in buf.iter_mut().enumerate() {
                    *b = (i * 131 + k * 7 + msg_len) as u8;
                }
            };
            let mut out = vec![0u8; count * d];
            hash_many(d, msg_len, &mut out, msg);
            for i in 0..count {
                let mut buf = vec![0u8; msg_len];
                msg(i, &mut buf);
                assert_eq!(out[i * d..(i + 1) * d], hash_bytes(d, &buf)[..], "d {d}, len {msg_len}, msg {i}");
            }
        }
    }

    /// Fibers without the symbols at some positions, and those symbols in their places again.
    #[test]
    fn a_fiber_without_its_reached_symbols_is_put_together_again() {
        let mut rng = XofRng::from_seed([0x44; 32]);
        let (pos, steps) = ([1usize, 4, 5, 6, 7, 21], 2);
        let leaves = shifted_unique(&pos, steps);
        assert_eq!(leaves, [0, 1, 5]);
        let fibers: Vec<Fp256> = (0..12).map(|_| Fp256::sample_rng(&mut rng)).collect();
        let sent = unreached(&fibers, &pos, &leaves, steps);
        assert_eq!(sent, [0, 2, 3, 8, 10, 11].map(|i| fibers[i]));
        let vals = [1, 4, 5, 6, 7, 9].map(|i| fibers[i]);
        let mut rest = sent.iter();
        let again: Vec<Fp256> = reached(&pos, &leaves, steps).map(|at| at.map_or_else(|| *rest.next().unwrap(), |k| vals[k])).collect();
        assert_eq!(again, fibers);
    }

    #[test]
    fn grind_pow_returns_the_sequential_minimum_nonce() {
        for seed_byte in [0x01u8, 0x5a, 0xc3] {
            let seed = [u64::from_le_bytes([seed_byte; 8]); 4];
            let bits = 16;
            let want = (0u64..).find(|&n| pow_ok(&seed, n, bits)).unwrap();
            assert_eq!(grind_pow(&seed, bits), want, "seed byte {seed_byte:#x}");
        }
    }

    /// Commit, open, encode, decode and verify at `params` (grinding lowered to 10 bits), then
    /// check the receiver's rejections. Returns the opening's byte length plus the root.
    fn run_roundtrip<S: Scalar>(params: CircleBaseFoldParams) -> usize {
        let mut params = params;
        params.grind_bits = 10; // fast unit-test grinding (real grind tested in bench)
        let mut rng = XofRng::from_seed([0x21; 32]);
        let coeffs: Vec<S::Base> =
            (0..(1 << params.log_deg)).map(|_| <S::Base as PrimeField>::sample_rng(&mut rng)).collect();
        let weights: Vec<S> = (0..(1 << params.log_deg)).map(|_| S::sample_rng(&mut rng)).collect();
        let mut claim = S::ZERO;
        for (&c, &w) in coeffs.iter().zip(weights.iter()) {
            claim += w.mul_base(c);
        }
        let mut form = LinearForm::new(params.log_deg);
        form.add_points(weights.iter().copied().enumerate().collect());

        let (com, state) = commit::<S>(&params, coeffs, &mut rng).unwrap();
        let mut tp = Transcript::new(b"test-cbf");
        let proof = open(&state, &weights, claim, &mut tp).unwrap();
        assert_eq!(proof.rounds.len(), params.round_steps().len());

        let bytes = proof.to_bytes(&params);
        assert_eq!(bytes.len(), proof.byte_len(&params));
        let decoded = CircleBaseFoldProof::<S>::from_bytes(&bytes, &params).expect("wire roundtrip");
        assert_eq!(decoded, proof);
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(CircleBaseFoldProof::<S>::from_bytes(&longer, &params).is_none());

        let mut tv = Transcript::new(b"test-cbf");
        verify(&params, &com, &form, claim, &decoded, &mut tv).unwrap();

        // Wrong claim.
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert_eq!(
            verify(&params, &com, &form, claim + S::ONE, &decoded, &mut tv_bad),
            Err(BaseFoldError::ClaimCheck)
        );

        // A changed fiber value gives another mask symbol, and the leaf no longer matches the first tree's root.
        let mut changed = decoded.clone();
        changed.opened_fibers[0] += <S::Base as PrimeField>::ONE;
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert_eq!(verify(&params, &com, &form, claim, &changed, &mut tv_bad), Err(BaseFoldError::Merkle));

        // A changed nonce.
        let mut bad_pow = decoded.clone();
        bad_pow.pow_nonce ^= 1;
        let mut tv_bad = Transcript::new(b"test-cbf");
        assert!(matches!(
            verify(&params, &com, &form, claim, &bad_pow, &mut tv_bad),
            Err(BaseFoldError::ProofOfWork | BaseFoldError::Merkle)
        ));

        if params.multi_round() {
            // A changed value in a later round's tree no longer matches that round's root: the last
            // round that sends one (where the queries reach every place of a small tree, it sends none).
            let mut changed = decoded.clone();
            changed.rounds.iter_mut().rev().find(|r| !r.opened.is_empty()).unwrap().opened[0] += S::ONE;
            let mut tv_bad = Transcript::new(b"test-cbf");
            assert_eq!(verify(&params, &com, &form, claim, &changed, &mut tv_bad), Err(BaseFoldError::Merkle));

            // A committed codeword that is not the fold of its predecessor (every entry off by
            // one, so every query sees it): the symbols the verifier derives, of the first tree's
            // masks or of that round's fibers, are not what was committed. Clear coefficients that
            // are not the last codeword's, though they meet the claim, fail the last check.
            let later = params.round_steps().len();
            // The claim-preserving change to the final polynomial needs two coefficients.
            for j in 0..later + usize::from(params.final_len() >= 2) {
                let mut tp = Transcript::new(b"test-cbf");
                let shifted = open_with(&state, Weights::Dense(&weights), claim, &mut tp, Some(j)).unwrap();
                let mut tv_bad = Transcript::new(b"test-cbf");
                assert_eq!(
                    verify(&params, &com, &form, claim, &shifted, &mut tv_bad),
                    Err(if j < later { BaseFoldError::Merkle } else { BaseFoldError::FoldConsistency }),
                    "shifted round {j}"
                );
            }
        }

        // Invalid salt_bytes rejected by validate & from_bytes.
        let mut bad_params = params;
        bad_params.salt_bytes = 0;
        assert_eq!(bad_params.validate(), Err(BaseFoldError::Params));
        assert!(CircleBaseFoldProof::<S>::from_bytes(&bytes, &bad_params).is_none());

        bytes.len() + com.root.len()
    }

    #[test]
    fn circle_basefold_everyday80_and_standard128_roundtrip_and_rejections() {
        let e80_bytes = run_roundtrip::<Fp256>(CircleBaseFoldParams::for_profile(CircleP256Profile::Everyday80, 12));
        let s128_bytes =
            run_roundtrip::<Fp256Ext2>(CircleBaseFoldParams::for_profile(CircleP256Profile::Standard128, 12));
        assert!(e80_bytes < 60_000, "Everyday80 BaseFold opening was {e80_bytes} B");
        assert!(s128_bytes < 105_000, "Standard128 BaseFold opening was {s128_bytes} B");
    }

    /// `Standard128` schedules require quadratic-extension scalars (`extDeg >= 2`); committing,
    /// decoding or verifying a `Standard128` parameter set over base-field scalars (`extDeg = 1`)
    /// is refused with [`BaseFoldError::Params`].
    #[test]
    fn standard128_basefold_refuses_base_field_scalars() {
        let mut rng = XofRng::from_seed([0x77; 32]);
        for params in [
            CircleBaseFoldParams::for_profile(CircleP256Profile::Standard128, 12),
            CircleBaseFoldParams::batch(CircleP256Profile::Standard128, 14, Destination::Offchain),
            CircleBaseFoldParams::batch(CircleP256Profile::Standard128, 14, Destination::Chain),
        ] {
            assert_eq!(params.validate_for_scalar::<Fp256>(), Err(BaseFoldError::Params));
            assert!(params.validate_for_scalar::<Fp256Ext2>().is_ok());
            let coeffs = vec![Fp256::ZERO; 1 << params.log_deg];
            assert!(matches!(commit::<Fp256>(&params, coeffs, &mut rng), Err(BaseFoldError::Params)));
            let dummy = CircleBaseFoldProof::<Fp256> {
                fold_sumcheck: Vec::new(),
                mask_claim: Fp256::ZERO,
                rounds: Vec::new(),
                final_poly: Vec::new(),
                pow_nonce: 0,
                opened_fibers: Vec::new(),
                opened_salts: Vec::new(),
                merkle_siblings: Vec::new(),
            };
            let wire = dummy.to_bytes(&params);
            assert!(CircleBaseFoldProof::<Fp256>::from_bytes(&wire, &params).is_none());
            let form = LinearForm::<Fp256>::new(params.log_deg);
            let com = CircleCommitment { root: vec![0u8; params.digest_bytes] };
            let mut tv = Transcript::new(b"test-cbf-extdeg");
            assert_eq!(verify::<Fp256>(&params, &com, &form, Fp256::ZERO, &dummy, &mut tv), Err(BaseFoldError::Params));
        }
    }

    /// The multi-round mode over the symmetric circle domain.
    #[test]
    fn multi_round_roundtrip_over_circle_domain() {
        for dest in [Destination::Chain, Destination::Offchain] {
            run_roundtrip::<Fp256>(CircleBaseFoldParams::batch(CircleP256Profile::Everyday80, 14, dest));
            run_roundtrip::<Fp256Ext2>(CircleBaseFoldParams::batch(CircleP256Profile::Standard128, 14, dest));
        }
    }

    /// The batch schedules at rate `1/8`, which only measurements use, prove, verify and refuse
    /// changed proofs.
    #[test]
    fn batch_rate_eighth_roundtrips_over_circle_domain() {
        run_roundtrip::<Fp256>(CircleBaseFoldParams::batch_at(CircleP256Profile::Everyday80, 14, BatchRate::Eighth));
        run_roundtrip::<Fp256Ext2>(CircleBaseFoldParams::batch_at(CircleP256Profile::Standard128, 14, BatchRate::Eighth));
    }

    /// The multi-round mode over the elliptic-curve FFT tree of `2^255 - 19` at the batch
    /// schedules. At `log_deg = 18` the whole opening is smaller than `g` alone, which the
    /// one-round mode would send.
    #[test]
    fn multi_round_roundtrip_over_ecfft_25519() {
        for (log_deg, dest) in [(14, Destination::Chain), (18, Destination::Chain), (14, Destination::Offchain)] {
            let e80 = CircleBaseFoldParams::batch(CircleP256Profile::Everyday80, log_deg, dest);
            let s128 = CircleBaseFoldParams::batch(CircleP256Profile::Standard128, log_deg, dest);
            let e80_bytes = run_roundtrip::<Fp25519>(e80);
            let s128_bytes = run_roundtrip::<Fp25519Ext2>(s128);
            if log_deg == 18 {
                assert!(e80_bytes < 260_000, "Everyday80 batch opening at 2^18 was {e80_bytes} B");
                assert!(s128_bytes < 520_000, "Standard128 batch opening at 2^18 was {s128_bytes} B");
                assert!(e80_bytes < e80.folded_deg() * 32 / 2);
                assert!(s128_bytes < s128.folded_deg() * 64 / 2);
            }
        }
    }
}
