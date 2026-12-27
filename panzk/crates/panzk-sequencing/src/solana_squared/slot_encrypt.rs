// SPDX-License-Identifier: AGPL-3.0-or-later
//! Slot encryption: orders sealed to a whole committee under one short ciphertext, opened by the keys its members
//! release for the batch they lock. Lean `PanZk.Zkvm.SlotEncryption`.
//!
//! [`blind_seq`](super::blind_seq) seals an order to `t` of `n` ML-KEM-768 keys, one KEM ciphertext a member: 145 kB an
//! order at `n = 128`. Here a member's key for a batch is a module-LWE sample over `R_q = Z_q[X]/(X^256 + 1)` of rank 5,
//! and one LWE ciphertext `c1` with a short wrap a member carries a Shamir sharing of the order's tape: 2.6 kB
//! ([`Mode::Ramp`]), 3.5 kB ([`Mode::RomCompact`]) or 8.2 kB ([`Mode::Rom48`]) at `n = 128`.
//!
//! **Keys.** A member registers a pair `(a, b) = (Aᵀx + x', Aᵀy + y')` for each of the 256 batches of an epoch, `x` and
//! `x'` sums of three ternary vectors and `y`, `y'` ternary, with one proof that they are ([`Setup::register`],
//! [`Setup::admit`]; the proof is in `proof`). Members do not talk to each other for it. A registration is 2.0 MB of
//! pairs and a proof of 3.4 MB.
//!
//! **A batch's keys.** A batch has a 256-bit identity. Member `i`'s public key for it is `u_i = a_i + c_i·b_i`, with
//! `c_i = ±X^s` the member's symbol of a Reed–Solomon codeword of the identity ([`ChallengeCode`]), and its released key
//! is `z_i = x_i + c_i·y_i`: `‖z_i‖∞ ≤ 4` and `‖u_i − Aᵀz_i‖∞ ≤ 4`. A member releases one key a pair. Two identities
//! give a member the same challenge at no more than [`ChallengeCode::max_agreement`] places, so what the members
//! release for the batch they lock opens nothing sealed to another, while that number and the corrupt members are
//! fewer than `t` together.
//!
//! **Orders.** [`Committee::encrypt`] seals to a batch's identity; every coin of the ciphertext comes from its tape.
//! [`Combined::open`] finds the tape with `t` keys, makes the ciphertext again and compares, so every opener reads the
//! same. Whoever has the tape opens with no key at all ([`Committee::reopen`]).
//!
//! **What a batch carries** ([`KeyPart`], [`settle`]). For an order that opens, its tape. For one that does not, a
//! mark, and once for the batch the `t` keys that show it. Every order reserves the fee of that one key set; the
//! orders that did not open pay for it between them and the others get theirs back.
//!
//! **Or a proof in place of the keys** ([`succinct`], [`open_block`], [`VoidProof`]). A batch whose orders all open,
//! or are too short to be ciphertexts, carries no key. One with an order of full length that does not open carries
//! the `t` keys or a proof that `t` of the members' keys read the order so, whichever is shorter: the proof from
//! about a thousand members up. Either way a void is a function of the ciphertext, and nobody can call an order void
//! that a tape makes again (Lean `PanZk.Bushel.SuccinctOpening`: `succinct_void_never_convicts_valid`,
//! `rom_compact_void_never_convicts_valid`).
//!
//! **What a verifier holds** ([`dirfree`]). One 32-byte root a member an epoch. A batch without orders uses no pair
//! and carries nothing; another brings the releasing members' `(z_i, z'_i)`, from which `u_i` is computed, and an
//! opened column for each of the others.
//!
//! [`blind`] is this for a round of a SolanaSquared committee, with the fees in lamports.
//!
//! [`seal`] is the sender's side alone. A wallet has this file without the feature `full`: neither [`blind`] nor [`succinct`].
//!
//! This is Construction S of `pqtr` (`research/srpw`, where the parameters are argued), and makes the same bytes
//! (test `as_the_reference_computes`). No side-channel protection, and no persistent guard of a member's one
//! release: the caller keeps that ([`Secret::release`] consumes the secret).
#![forbid(unsafe_code)]

#[path = "slot_encrypt/adaptive.rs"]
pub mod adaptive;
#[cfg(feature = "full")]
#[path = "slot_encrypt/blind.rs"]
pub mod blind;
#[path = "slot_encrypt/block.rs"]
mod block;
#[path = "slot_encrypt/cipher.rs"]
mod cipher;
#[path = "slot_encrypt/dirfree.rs"]
pub mod dirfree;
#[path = "slot_encrypt/field.rs"]
mod field;
#[path = "slot_encrypt/ggm_envelope.rs"]
pub mod ggm_envelope;
#[path = "slot_encrypt/l1_epoch_envelope.rs"]
pub mod l1_epoch_envelope;
#[path = "slot_encrypt/l1_window_ticket.rs"]
pub mod l1_window_ticket;
#[path = "slot_encrypt/index.rs"]
mod index;
#[path = "slot_encrypt/proof.rs"]
mod proof;
#[path = "slot_encrypt/ring.rs"]
mod ring;
#[cfg(feature = "full")]
#[path = "slot_encrypt/succinct.rs"]
pub mod succinct;
#[path = "slot_encrypt/seal.rs"]
pub mod seal;
#[path = "slot_encrypt/ticket_lease.rs"]
pub mod ticket_lease;
#[path = "slot_encrypt/wire.rs"]
mod wire;
#[path = "slot_encrypt/zq.rs"]
mod zq;

pub use adaptive::{COMPACT_WRAP_BYTES, CompactMargin, compact_margin};
pub use block::{Entry, Invalid, KeyPart, Opened, Settled, release_len, settle, settle_entries};
pub use dirfree::{
    AuthenticatedRelease, BatchTracker, DirFreeError, DirectoryFreeWitness, EpochTree, FullRelease,
    SilentColumn, SlotSpec, build_directory_free_witness,
};
#[cfg(feature = "full")]
pub use ggm_envelope::{
    AttestedSeatRegistration, chaumian_voprf, verify_seat_hardware_attestation,
};
pub use ggm_envelope::{
    BlindTicketToken, CheckedTicketRelease, CombinatorialLeg, DomainCapError, DomainCapPolicy, DomainCapSummary,
    GGM_AEAD_TAG_BYTES, GGM_COMPACT_WRAP_BYTES, GGM_SHARED_C1_BYTES, GGM_SMALL_WRAP_BYTES,
    GGM_TAPE_BYTES, GGM_TICKET_KEY_BOUND, GgmEnvelopeError, GgmTicketMaster, GgmTicketVerdict, GgmWrapProfile, NO_TICKET_KEYS, PreFetchedTicket,
    SealedPayload, SeatFailureDomain, SeatTeeVendor, SingleUseTicketColumn,
    SingleUseTicketEnvelope, SpentTicketSerialSet, TicketSlab, TicketSlabTree, canonical_ggm_tape,
    check_ticket_release, open_single_use_ticket, reopen_single_use_ticket,
    seal_single_use_ticket,
    seat_attestation_report_data, single_use_envelope_seats, single_use_ticket_id, single_use_ticket_verdict, verify_all_ticket_columns,
    verify_single_use_column,
};
/// Shares of a key over GF(2^16), for what seals to a threshold of the committee beside the envelopes (`round_layer`).
#[cfg(feature = "full")]
pub(super) use field::interpolate as gf16_interpolate;
pub use index::ChallengeCode;
pub use l1_window_ticket::{
    L1_ENTRY_HEADER_BYTES, L1_WINDOW_AAD_BYTES, L1_WINDOW_AAD_TAG, L1_WINDOW_LOG2_DEFAULT, L1_WINDOW_LOG2_MAX, L1_WINDOW_LOG2_MIN, L1_WINDOW_MIN_SLOTS_LEFT, L1_WINDOW_PREFIX_BYTES,
    L1_WINDOW_SLAB_FLAG, L1_WINDOW_SLAB_LOG2, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, L1WindowSend, L1WindowTicket, SOLANA_MAX_PROCESSING_AGE, l1_entry_header, l1_window_aad,
    l1_window_blockhash_age, l1_window_key_hash, l1_window_of_slot, l1_window_payload_overhead, l1_window_send, l1_window_slab_ticket, l1_window_slots_left, open_l1_window_ticket,
    seal_l1_window_ticket, verify_l1_window_column,
};
pub use l1_epoch_envelope::{
    L1EnvelopeError, L1EpochEnvelope, L1EpochHints, L1EpochPublicKey, L1EpochSeatShare, L1InboxDecryptionShare,
    combine_l1_inbox_opening, partial_decrypt_l1_inbox_entry, seal_l1_epoch_envelope,
};
pub use ticket_lease::{LeasedBy, Owned, Signed, TicketLease, TicketName, opens, quorum_of, suffice};
use ring::{D, Poly, Ring};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
#[cfg(feature = "full")]
pub use succinct::{
    BlockSpec, BlockStatement, OpenedTickets, ProofPolicy, SuccinctBlockProof, SuccinctError, SuccinctShape, TicketVerdict, VoidEvidence, VoidProof, ct_digest, open_block,
    verify_opening_with_admitted, verify_opening_with_columns,
};
use wire::{pack, unpack};

pub type Hash = [u8; 32];
pub type Vector = Vec<Poly>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Parameters,
    Entropy,
    Registration(usize),
    InvalidRelease(usize),
    Duplicate(usize),
    TooFew,
    Ciphertext,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Mode {
    /// One packed polynomial, t-16 perfectly private shares (4 B/member wrap, 2t B tape).
    Ramp,
    /// Eight parallel two-symbol packings. t-1 leaves 128 bits unknown (32 B/member wrap, 16t B tape).
    Exact128,
    /// Adaptive-opening ROM wrap mode: 32 B wrap of a 128-bit random r_i plus
    /// 16 B ROM-masked Exact128 share w_i = H(r_i) XOR s_i (48 B/member wrap, 32 B seed tape).
    Rom48,
    /// Compact adaptive-opening ROM wrap mode: 8 B stride-4 (B=2, C=1) unbiased Z_{8q}
    /// Peikert reconciliation hint extracting a 128-bit r_i plus 2 B ROM-masked GF(2^16)
    /// ramp share w_i = H_16(r_i) XOR s_i, with 14-bit c_1 at rank 5 and hashed AEAD key
    /// (10 B/member wrap, 3,536 B ct overhead at N = 128, 32 B seed tape).
    RomCompact,
}
impl Mode {
    fn width(self) -> usize {
        match self {
            Self::Ramp | Self::RomCompact => 1,
            Self::Exact128 | Self::Rom48 => 8,
        }
    }
    pub(crate) fn tag(self) -> u8 {
        match self {
            Self::Ramp => 1,
            Self::Exact128 => 8,
            Self::RomCompact => 10,
            Self::Rom48 => 48,
        }
    }
    pub(crate) fn wrap_bytes(self) -> usize {
        match self {
            Self::Ramp => 4,
            Self::RomCompact => adaptive::COMPACT_WRAP_BYTES,
            Self::Exact128 => 32,
            Self::Rom48 => 48,
        }
    }
    /// The most shares of a tape that leave 128 bits of its key unknown, at threshold `t`. In [`Mode::Ramp`]
    /// `t - 16` shares say nothing and each one more gives 16 bits of the 256, and so in [`Mode::RomCompact`], whose
    /// key is a hash of the tape; in the other modes `t - 2` say nothing and one more gives 128.
    pub fn sealed_shares(self, t: usize) -> usize {
        match self {
            Self::Ramp | Self::RomCompact => t.saturating_sub(8),
            Self::Exact128 | Self::Rom48 => t.saturating_sub(1),
        }
    }
}

fn xof(parts: &[&[u8]]) -> impl XofReader + use<> {
    let mut h = Shake256::default();
    for part in parts {
        h.update(part);
    }
    h.finalize_xof()
}
fn read<const N: usize>(rng: &mut impl XofReader) -> [u8; N] {
    let mut buf = [0; N];
    rng.read(&mut buf);
    buf
}
/// Bytes of the operating system's generator.
fn entropy(out: &mut [u8]) -> Result<(), Error> {
    use std::io::Read;
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(out))
        .map_err(|_| Error::Entropy)
}

pub struct Setup {
    n: usize,
    code: ChallengeCode,
    k: usize,
    bits: usize,
    du: usize,
    ring: Ring,
    field: zq::Field,
    shape: proof::Shape,
    matrix: Vector,
    domain: Hash,
}

/// The slots a member registers for at once, under one proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Epoch {
    pub number: u64,
    pub first_slot: u64,
    /// At most `EPOCH_SLOTS`.
    pub slots: usize,
}
pub const EPOCH_SLOTS: usize = 256;
/// Module rank of the specified parameter set.
pub const RANK: usize = 5;
/// Module rank of single-use GGM common-matrix envelopes (`4 * 256 * 14 / 8 = 1,792 B` `c_1`).
pub const GGM_RANK: usize = 4;

/// What a member posts for an epoch: one pair per slot, in slot order, and
/// one proof that every slot's a-column is a sum of 3 ternary MLWE samples
/// and b-column is a ternary MLWE sample.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registration {
    pub pairs: Vec<Vec<u8>>,
    pub proof: Vec<u8>,
}

/// A registration whose proof verified for this member and epoch. Only
/// `Setup::admit` makes one.
pub struct Admitted {
    pub(crate) member: usize,
    pub(crate) epoch: Epoch,
    pub(crate) pairs: Vec<Vec<u8>>,
}

impl Admitted {
    pub fn member(&self) -> usize {
        self.member
    }
    pub fn epoch(&self) -> Epoch {
        self.epoch
    }
}

/// One slot's ternary summands: x_1, x_2, x_3, x'_1, x'_2, x'_3, y, y'.
type Samples = [Vector; 8];

impl Setup {
    /// The parameter set: rank 5, the modulus by the committee's size (25 bits to 128 members, 26 to 512, 27 to
    /// 2048). The seed is public and independent of the members' keys.
    pub fn new(seed: Hash, n: usize) -> Result<Self, Error> {
        Self::with_rank(seed, n, RANK)
    }

    /// Rank-4 common-matrix setup for single-use GGM ticket envelopes (`1,792 B` `c_1`,
    /// `2,062 B` header at `N = 27`, `2,432 B` header at `N = 64`, `N_lat = 1,024`).
    pub fn new_single_use(seed: Hash, n: usize) -> Result<Self, Error> {
        Self::with_rank(seed, n, GGM_RANK)
    }

    fn with_rank(seed: Hash, n: usize, k: usize) -> Result<Self, Error> {
        if !(1..=2048).contains(&n) || !(4..=5).contains(&k) {
            return Err(Error::Parameters);
        }
        let bits = match n {
            1..=128 => 25,
            129..=512 => 26,
            _ => 27,
        };
        // Rank 5 keeps 13 bits of c1 at every committee size so wrap failure
        // stays < 2^-157 even for the worst admitted key (||z||_inf = 4).
        let du = if k == 5 { 13 } else { 12 };
        let ring = Ring::new(bits);
        let field = zq::Field::new(ring.q as u32, bits);
        let shape = proof::Shape::standard();
        debug_assert!(shape.query_bits() >= 128.0 && shape.challenge_bits(field.q) >= 128.0);
        let domain = read(&mut xof(&[
            b"srpw/1/setup",
            &seed,
            &(n as u32).to_le_bytes(),
            &[k as u8, bits as u8, du as u8],
        ]));
        let mut rng = xof(&[b"srpw/1/matrix", &domain]);
        let matrix = ring.matrix(
            (0..k * k)
                .map(|_| {
                    std::array::from_fn(|_| {
                        loop {
                            let x = (u32::from_le_bytes(read(&mut rng)) >> (32 - bits)) as i32;
                            if x < ring.q {
                                break x;
                            }
                        }
                    })
                })
                .collect(),
        );
        Ok(Self {
            n,
            code: ChallengeCode::for_committee(n).ok_or(Error::Parameters)?,
            k,
            bits,
            du,
            ring,
            field,
            shape,
            matrix,
            domain,
        })
    }

    pub fn release_entry_len(&self) -> usize {
        2 + self.k * D * 4 / 8
    }

    /// Bytes a ciphertext of `mode` adds to its plaintext: `c1`, every member's wrap and
    /// the AEAD tag (`3,536` in `Mode::RomCompact` at `N = 128`).
    pub fn ciphertext_overhead(&self, mode: Mode) -> usize {
        cipher::header_len_for(self, mode) + 16
    }

    /// Bytes of a key set of `t` releases, with their count.
    pub fn key_set_len(&self, t: usize) -> usize {
        2 + t * self.release_entry_len()
    }

    fn fits(&self, epoch: &Epoch, member: usize) -> bool {
        member < self.n && epoch.slots >= 1 && epoch.slots <= self.shape.ell
    }

    /// Member numbers are zero-based roster indices. The registration is
    /// bound to (setup, epoch, member) by its proof. One secret per slot.
    pub fn register(
        &self,
        epoch: &Epoch,
        member: usize,
    ) -> Result<(Registration, Vec<Secret>), Error> {
        let mut seed = [0; 32];
        entropy(&mut seed)?;
        self.register_seeded(epoch, member, seed)
    }

    /// [`Setup::register`] with every coin from `seed`, which is as secret as the keys.
    pub fn register_seeded(
        &self,
        epoch: &Epoch,
        member: usize,
        seed: Hash,
    ) -> Result<(Registration, Vec<Secret>), Error> {
        if !self.fits(epoch, member) {
            return Err(Error::Registration(member));
        }
        let samples = self.samples(epoch, member, seed);
        let (pairs, secrets, witness) = self.build(member, samples);
        let columns = self.columns(&pairs).expect("packed below q");
        let proof = proof::Ctx::new(self, self.shape)
            .prove(
                &self.statement(epoch, member, &pairs),
                &columns,
                &witness,
                &seed,
            )
            .expect("ternary samples");
        Ok((Registration { pairs, proof }, secrets))
    }

    /// The secrets that [`Setup::register_seeded`] makes from `seed`, for a member that has registered.
    pub fn secrets(&self, epoch: &Epoch, member: usize, seed: Hash) -> Result<Vec<Secret>, Error> {
        if !self.fits(epoch, member) {
            return Err(Error::Registration(member));
        }
        Ok(self.build(member, self.samples(epoch, member, seed)).1)
    }

    fn samples(&self, epoch: &Epoch, member: usize, seed: Hash) -> Vec<Samples> {
        (0..epoch.slots as u64)
            .map(|i| {
                let mut rng = xof(&[
                    b"srpw/1/register",
                    &self.domain,
                    &(epoch.first_slot + i).to_be_bytes(),
                    &(member as u32).to_be_bytes(),
                    &seed,
                ]);
                std::array::from_fn(|_| {
                    (0..self.k)
                        .map(|_| {
                            std::array::from_fn(|_| {
                                loop {
                                    let [v] = read(&mut rng);
                                    if v < 255 {
                                        break (v % 3) as i32 - 1;
                                    }
                                }
                            })
                        })
                        .collect()
                })
            })
            .collect()
    }

    /// Pairs, secrets and the proof's witness ([x_1, x_2, x_3, x'_1, x'_2, y] per slot).
    fn build(
        &self,
        member: usize,
        samples: Vec<Samples>,
    ) -> (Vec<Vec<u8>>, Vec<Secret>, Vec<Vec<u32>>) {
        let mut out = (vec![], vec![], vec![]);
        let add3 = |u: &[Poly], v: &[Poly], w: &[Poly]| -> Vector {
            (0..self.k)
                .map(|j| std::array::from_fn(|h| u[j][h] + v[j][h] + w[j][h]))
                .collect()
        };
        for [x1, x2, x3, x1p, x2p, x3p, y, yp] in samples {
            let x = add3(&x1, &x2, &x3);
            let xp = add3(&x1p, &x2p, &x3p);
            let a = self.product_plus(&x, &xp, true);
            let b = self.product_plus(&y, &yp, true);
            out.0
                .push(pack(a.into_iter().chain(b).flatten(), self.bits));
            let mut slot_wit = Vec::with_capacity(6 * self.k * D);
            for v in [&x1, &x2, &x3, &x1p, &x2p, &y] {
                slot_wit.extend(v.iter().flatten().map(|&c| self.field.signed(c as i64)));
            }
            out.2.push(slot_wit);
            out.1.push(Secret {
                member,
                code: self.code,
                x,
                x_err: xp,
                y,
                y_err: yp,
            });
        }
        out
    }

    /// The columns of well-sized pairs with every entry below q.
    fn columns(&self, pairs: &[Vec<u8>]) -> Option<Vec<Vec<u32>>> {
        let half = self.k * D;
        let mut out = Vec::with_capacity(2 * pairs.len());
        for raw in pairs {
            if raw.len() != 2 * half * self.bits / 8 {
                return None;
            }
            let values: Vec<u32> = unpack(raw, self.bits).map(|v| v as u32).collect();
            if values.iter().any(|&v| v >= self.field.q) {
                return None;
            }
            out.push(values[..half].to_vec());
            out.push(values[half..].to_vec());
        }
        Some(out)
    }

    fn statement(&self, epoch: &Epoch, member: usize, pairs: &[Vec<u8>]) -> Hash {
        let mut h = Shake256::default();
        h.update(b"srpw/1/keyproof/statement");
        h.update(&self.domain);
        h.update(&(member as u32).to_be_bytes());
        h.update(&epoch.number.to_be_bytes());
        h.update(&epoch.first_slot.to_be_bytes());
        let shape = self.shape;
        for x in [epoch.slots, shape.ell, shape.h, shape.cosets, shape.t] {
            h.update(&(x as u32).to_be_bytes());
        }
        for raw in pairs {
            h.update(raw);
        }
        read(&mut h.finalize_xof())
    }

    /// Check a posted registration. A failure names the member, and
    /// nothing of the registration is usable.
    pub fn admit(
        &self,
        epoch: &Epoch,
        member: usize,
        posted: &Registration,
    ) -> Result<Admitted, Error> {
        let refuse = Err(Error::Registration(member));
        if !self.fits(epoch, member) || posted.pairs.len() != epoch.slots {
            return refuse;
        }
        let Some(columns) = self.columns(&posted.pairs) else {
            return refuse;
        };
        let statement = self.statement(epoch, member, &posted.pairs);
        if !proof::Ctx::new(self, self.shape).verify(&statement, &columns, &posted.proof) {
            return refuse;
        }
        Ok(Admitted {
            member,
            epoch: *epoch,
            pairs: posted.pairs.clone(),
        })
    }

    /// For tests: a smaller proof shape, so that large committees register
    /// quickly. The statement binds the shape.
    #[cfg(test)]
    fn with_shape(mut self, shape: proof::Shape) -> Self {
        self.shape = shape;
        self
    }

    /// For tests: the prover's algorithm run on pairs and a witness that
    /// need not match, with a pair encoding that need not be canonical.
    #[cfg(test)]
    fn register_with(
        &self,
        epoch: &Epoch,
        member: usize,
        pairs: Vec<Vec<u8>>,
        witness: &[Vec<u32>],
    ) -> Registration {
        let half = self.k * D;
        let columns: Vec<Vec<u32>> = pairs
            .iter()
            .flat_map(|raw| {
                let values: Vec<u32> = unpack(raw, self.bits)
                    .map(|v| v as u32 % self.field.q)
                    .collect();
                [values[..half].to_vec(), values[half..].to_vec()]
            })
            .collect();
        let statement = self.statement(epoch, member, &pairs);
        let (proof, _) = proof::Ctx::new(self, self.shape).prove_any(
            &statement,
            &columns,
            witness,
            &[9; 32],
            |_, _| (),
        );
        Registration { pairs, proof }
    }

    fn product_plus(&self, x: &[Poly], e: &[Poly], transpose: bool) -> Vector {
        let mut out = e.to_vec();
        self.product_plus_in_place(&mut x.to_vec(), &mut out, transpose);
        out
    }

    /// Reuse the two sampled vectors: x becomes its transform and e becomes the public column.
    fn product_plus_in_place(&self, x: &mut [Poly], e: &mut [Poly], transpose: bool) {
        assert_eq!(x.len(), e.len());
        for (row, dst) in self.ring.apply_rows(&self.matrix, x, transpose).zip(e) {
            for (d, z) in dst.iter_mut().zip(row) {
                *d = (z + *d).rem_euclid(self.ring.q);
            }
        }
    }

    /// The committee of a slot, from admitted registrations in roster
    /// order, all of one epoch.
    pub fn committee(
        &self,
        slot: u64,
        roster: &[Admitted],
        t: usize,
        mode: Mode,
    ) -> Result<Committee<'_>, Error> {
        let Some(first) = roster.first() else {
            return Err(Error::Parameters);
        };
        let epoch = first.epoch;
        let index = slot.wrapping_sub(epoch.first_slot);
        if index >= epoch.slots as u64 {
            return Err(Error::Parameters);
        }
        if let Some(i) =
            (0..roster.len()).find(|&i| roster[i].member != i || roster[i].epoch != epoch)
        {
            return Err(Error::Registration(i));
        }
        let pairs: Vec<&[u8]> = roster
            .iter()
            .map(|a| &a.pairs[index as usize][..])
            .collect();
        self.committee_of(slot, &pairs, t, mode)
    }

    /// Committee for non-empty batch `batch` at `slot`, from admitted registrations.
    pub fn committee_for_batch(
        &self,
        slot: u64,
        batch: usize,
        roster: &[Admitted],
        t: usize,
        mode: Mode,
    ) -> Result<Committee<'_>, Error> {
        let Some(first) = roster.first() else {
            return Err(Error::Parameters);
        };
        let epoch = first.epoch;
        if batch >= epoch.slots {
            return Err(Error::Parameters);
        }
        if let Some(i) =
            (0..roster.len()).find(|&i| roster[i].member != i || roster[i].epoch != epoch)
        {
            return Err(Error::Registration(i));
        }
        let pairs: Vec<&[u8]> = roster.iter().map(|a| &a.pairs[batch][..]).collect();
        self.committee_of(slot, &pairs, t, mode)
    }

    /// Committee for batch `batch` of a rolling window where up to `n - t` seats
    /// may be absent. Preserves each admitted seat's original member index.
    pub fn committee_for_window_batch(
        &self,
        slot: u64,
        batch: usize,
        roster: &[Admitted],
        t: usize,
        mode: Mode,
    ) -> Result<Committee<'_>, Error> {
        if roster.len() == self.n {
            return self.committee_for_batch(slot, batch, roster, t, mode);
        }
        let Some(first) = roster.first() else {
            return Err(Error::Parameters);
        };
        let epoch = first.epoch;
        if batch >= epoch.slots || t > roster.len() || t < 16 / mode.width() {
            return Err(Error::Parameters);
        }
        let mut pairs = vec![(vec![], vec![]); self.n];
        let mut prev: Option<usize> = None;
        for a in roster {
            let i = a.member;
            if i >= self.n || a.epoch != epoch || prev.is_some_and(|p| p >= i) {
                return Err(Error::Registration(i));
            }
            pairs[i] = self.decode_pair(i, &a.pairs[batch])?;
            prev = Some(i);
        }
        Ok(Committee {
            setup: self,
            slot,
            pairs,
            t,
            mode,
        })
    }

    /// Decode full precision columns, in roster order. This checks syntax
    /// only: with shared sender randomness, columns that nobody proved
    /// well formed let their owners read every other member's wrap.
    pub(crate) fn committee_of(
        &self,
        slot: u64,
        roster: &[&[u8]],
        t: usize,
        mode: Mode,
    ) -> Result<Committee<'_>, Error> {
        if roster.len() != self.n || t > self.n || t < 16 / mode.width() {
            return Err(Error::Parameters);
        }
        let mut pairs = Vec::with_capacity(self.n);
        for (i, raw) in roster.iter().enumerate() {
            pairs.push(self.decode_pair(i, raw)?);
        }
        Ok(Committee {
            setup: self,
            slot,
            pairs,
            t,
            mode,
        })
    }

    fn decode_pair(&self, i: usize, raw: &[u8]) -> Result<(Vector, Vector), Error> {
        if raw.len() != 2 * self.k * D * self.bits / 8 {
            return Err(Error::Registration(i));
        }
        let mut pair = vectors(unpack(raw, self.bits), 2 * self.k);
        if pair.iter().flatten().any(|&v| v >= self.ring.q) {
            return Err(Error::Registration(i));
        }
        let b = pair.split_off(self.k);
        Ok((pair, b))
    }
}

fn vectors(mut coeffs: impl Iterator<Item = i32>, k: usize) -> Vector {
    (0..k)
        .map(|_| std::array::from_fn(|_| coeffs.next().unwrap()))
        .collect()
}

/// x + c*y with c = ±X^shift, member `member`'s challenge for the batch's
/// identity `id` under the committee's code (`index`), in signed
/// representatives. Public inputs need no reduction until the next product
/// or residual check.
fn identity(x: &[Poly], y: &[Poly], code: &ChallengeCode, member: usize, id: &Hash) -> Vector {
    let (shift, sign) = code.challenge(id, member);
    x.iter()
        .zip(y)
        .map(|(a, b)| {
            std::array::from_fn(|h| {
                let v = b[(D + h - shift) % D] * sign;
                a[h] + if h < shift { -v } else { v }
            })
        })
        .collect()
}

pub struct Secret {
    member: usize,
    code: ChallengeCode,
    x: Vector,
    x_err: Vector,
    y: Vector,
    y_err: Vector,
}

/// A slot's secret does not outlive its one release.
impl Drop for Secret {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        for v in [&mut self.x, &mut self.x_err, &mut self.y, &mut self.y_err] {
            v.zeroize();
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Release {
    pub member: usize,
    pub bytes: Vec<u8>,
}

impl Secret {
    /// Consumes the slot secret. Never issue two releases for this pair.
    pub fn release(self, id: &Hash) -> Release {
        self.opening(id)
    }

    // The only non-consuming use is inside a sealed round layer.
    fn opening(&self, id: &Hash) -> Release {
        let z = identity(&self.x, &self.y, &self.code, self.member, id);
        Release {
            member: self.member,
            bytes: pack(z.into_iter().flatten().map(|v| v + 4), 4),
        }
    }

    /// Consumes the slot secret and emits both `z = x + c*y` and `z' = x' + c*y'`
    /// so that a verifier without the member's pairs computes `u = A^T z + z'`
    /// ([`dirfree`]).
    pub fn release_with_error(self, id: &Hash) -> FullRelease {
        let z = identity(&self.x, &self.y, &self.code, self.member, id);
        let z_err = identity(&self.x_err, &self.y_err, &self.code, self.member, id);
        FullRelease {
            member: self.member,
            z_bytes: pack(z.into_iter().flatten().map(|v| v + 4), 4),
            z_err_bytes: pack(z_err.into_iter().flatten().map(|v| v + 4), 4),
        }
    }
}

pub struct Committee<'s> {
    setup: &'s Setup,
    slot: u64,
    pairs: Vec<(Vector, Vector)>,
    t: usize,
    mode: Mode,
}

/// A batch's key set, checked. It serves every order of the batch.
pub struct Combined<'c, 's> {
    committee: &'c Committee<'s>,
    id: Hash,
    keys: Vec<(usize, Vector)>,
}

impl<'s> Committee<'s> {
    pub(crate) fn public_key(&self, i: usize, id: &Hash) -> Vector {
        let (a, b) = &self.pairs[i];
        let q = self.setup.ring.q;
        let mut u = identity(a, b, &self.setup.code, i, id);
        for v in u.iter_mut().flatten() {
            *v = v.rem_euclid(q);
        }
        u
    }
    pub(crate) fn all_public_keys(&self, id: &Hash) -> Vec<Vector> {
        (0..self.setup.n).map(|i| self.public_key(i, id)).collect()
    }
    fn checked(&self, id: &Hash, r: &Release) -> Result<Vector, Error> {
        let s = self.setup;
        let i = r.member;
        if i >= s.n || self.pairs[i].0.is_empty() || r.bytes.len() != s.k * D * 4 / 8 {
            return Err(Error::InvalidRelease(i));
        }
        let z = vectors(unpack(&r.bytes, 4).map(|v| v - 4), s.k);
        if z.iter().flatten().any(|&v| v > 4) {
            return Err(Error::InvalidRelease(i));
        }
        let az = s.ring.apply(&s.matrix, &z, true);
        let u = self.public_key(i, id);
        if u.iter().flatten().zip(az.iter().flatten()).any(|(&a, &b)| {
            let d = (a - b).rem_euclid(s.ring.q);
            d > 4 && d < s.ring.q - 4
        }) {
            return Err(Error::InvalidRelease(i));
        }
        Ok(z)
    }
    pub fn check(&self, id: &Hash, r: &Release) -> Result<(), Error> {
        self.checked(id, r).map(drop)
    }
    /// Verify all supplied releases, retain the first t distinct keys.
    pub fn combine(&self, id: &Hash, releases: &[Release]) -> Result<Combined<'_, 's>, Error> {
        let mut seen = vec![false; self.setup.n];
        let mut keys = Vec::with_capacity(self.t);
        for r in releases {
            let z = self.checked(id, r)?;
            if seen[r.member] {
                return Err(Error::Duplicate(r.member));
            }
            seen[r.member] = true;
            if keys.len() < self.t {
                keys.push((r.member, z))
            }
        }
        if keys.len() < self.t {
            return Err(Error::TooFew);
        }
        Ok(Combined {
            committee: self,
            id: *id,
            keys,
        })
    }
}

#[cfg(test)]
#[path = "slot_encrypt/tests.rs"]
pub(crate) mod tests;
