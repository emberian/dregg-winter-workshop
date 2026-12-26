// SPDX-License-Identifier: AGPL-3.0-or-later
//! Forced sealed entries of L1's inbox (kind 3), sealed to the ticket of a clock window (Lean `PanZk.Zkvm.ClockWindowEnvelope`).
//!
//! A sender that the sequencer refuses cannot ask it for a ticket. Here nobody hands tickets out: the ticket of an entry is the window of Solana's clock that it is posted in,
//! `window = Clock.slot >> K` ([`l1_window_of_slot`]), and L1 refuses an entry that names another. Any number of senders seal to one window. When the window is over, final and
//! locked, each seat gives its key of that one ticket, once ([`GgmTicketMaster::release_and_puncture`] at [`l1_window_slab_ticket`]), and every entry of the window is read with
//! the same keys. What a seat gives is a function of its tree and the window's number: no byte of any entry enters it.
//!
//! **What L1 holds.** A kind-3 payload is `window_le8 ‖ epoch_le8 ‖ envelope`, and L1 checks `window == Clock.slot >> K` and `epoch == vault.epoch`. The envelope is a
//! [`super::ggm_envelope`] header (`c_1` and a wrap a seat) and a ChaCha20-Poly1305 body, whose authenticated data is [`l1_window_aad`]: the vault, the epoch, the window, and
//! the 112 bytes of the entry that L1 keeps beside the payload ([`l1_entry_header`]). A copy of an envelope under another of those is void.
//!
//! **What an epoch commits to.** `vault.epoch_enc_key_hash` is [`l1_window_key_hash`] of [`L1WindowKeys`]: the committee's seed and threshold, which slabs of windows have keys,
//! and one root a seat over its columns of all of them ([`L1WindowSeatTree`]). A window's ticket is a pure function of the window, so an epoch may cross from one slab into the
//! next, and the root is over as many slabs as the epoch can reach. [`verify_l1_window_column`] checks a seat's column of a window against it.
//!
//! **What opens.** [`open_l1_window_ticket`] reads a payload with the keys that were given for its window, and says [`GgmTicketVerdict::Valid`] or [`GgmTicketVerdict::Void`].
//! Both are functions of the payload, the entry and the epoch's keys: which `t` seats gave their keys makes no difference
//! ([`super::ggm_envelope::single_use_ticket_verdict`]), and bytes that no sender could have sealed are void, never an error. An error is of what the opener brought: a column
//! that is missing, or fewer keys than open the entry.
//!
//! The slabs of windows are apart from the sequencer's slabs in every seat's tree ([`L1_WINDOW_SLAB_FLAG`]), so a key that a seat gives for a sequencer's ticket is none of a
//! window, whatever seed the two trees are made of.

use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit, Nonce,
    aead::{Aead, Payload},
};
use sha3::{Digest, Keccak256};

use super::{
    FullRelease, Hash, Release, Setup, Vector, adaptive,
    ggm_envelope::{
        CheckedTicketRelease, GGM_AEAD_TAG_BYTES, GGM_TAPE_BYTES, GgmEnvelopeError, GgmTicketMaster, GgmTicketVerdict, GgmWrapProfile, NO_TICKET_KEYS,
        SingleUseTicketColumn, SingleUseTicketEnvelope, check_ticket_release, ggm_aad, ggm_aead_key, ggm_ticket_domain, sealing_tape, seals_to,
        single_use_envelope_seats, single_use_ticket_id, ticket_tree_node, ticket_u_leaf, ticket_verdict, verify_single_use_column, verify_ticket_merkle,
    },
    read, vectors,
    wire::{pack, unpack},
    xof,
};

// ============================================================================
// 1. The window of a slot, and its ticket
// ============================================================================

/// `seal_window_log2` of a vault that names none: windows of 64 slots.
pub const L1_WINDOW_LOG2_DEFAULT: u8 = 6;
/// The least and the most `seal_window_log2` that a vault takes.
pub const L1_WINDOW_LOG2_MIN: u8 = 1;
pub const L1_WINDOW_LOG2_MAX: u8 = 8;
/// `tickets_log2` of an epoch that has no reason for another: 32,768 windows a slab.
pub const L1_WINDOW_SLAB_LOG2: u8 = 15;
/// Set in the slab of every window's ticket and in no slab that the sequencer gives tickets of.
pub const L1_WINDOW_SLAB_FLAG: u32 = 1 << 31;

/// The window that L1 puts an entry of `slot` in: `slot >> window_log2`.
pub const fn l1_window_of_slot(slot: u64, window_log2: u8) -> u64 {
    if window_log2 >= 64 { 0 } else { slot >> window_log2 }
}

/// The ticket `(slab_id, ticket_j)` of `window`, where a slab has `2^tickets_log2` windows: `(FLAG | window >> tickets_log2, window mod 2^tickets_log2)`. A function of the
/// window alone. `None` where the slab would not fit 31 bits, or a slab would be larger than a seat's tree of one ([`GgmTicketMaster::build_slab_root`]).
pub const fn l1_window_slab_ticket(window: u64, tickets_log2: u8) -> Option<(u32, u32)> {
    if tickets_log2 > 16 {
        return None;
    }
    let slab = window >> tickets_log2;
    if slab >= L1_WINDOW_SLAB_FLAG as u64 {
        return None;
    }
    Some((L1_WINDOW_SLAB_FLAG | slab as u32, (window & ((1 << tickets_log2) - 1)) as u32))
}

// ============================================================================
// 2. What an envelope is bound to
// ============================================================================

/// The bytes of an entry that L1 keeps beside its payload: the enqueue instruction's bytes `1..113`, and the inbox record's `24..136`.
pub const L1_ENTRY_HEADER_BYTES: usize = 112;
/// `window_le8 ‖ epoch_le8` before the envelope.
pub const L1_WINDOW_PREFIX_BYTES: usize = 16;
pub const L1_WINDOW_AAD_TAG: [u8; 8] = *b"SSQL1WT1";
pub const L1_WINDOW_AAD_BYTES: usize = 8 + 32 + 8 + 8 + L1_ENTRY_HEADER_BYTES;

/// `mint (32) ‖ amount_le8 ‖ refund_to (32) ‖ l2_recipient (32) ‖ kind_le4 ‖ decimals (1) ‖ 0, 0, 0`.
pub fn l1_entry_header(mint: &Hash, amount: u64, refund_to: &Hash, l2_recipient: &Hash, kind: u32, decimals: u8) -> [u8; L1_ENTRY_HEADER_BYTES] {
    let mut h = [0; L1_ENTRY_HEADER_BYTES];
    h[..32].copy_from_slice(mint);
    h[32..40].copy_from_slice(&amount.to_le_bytes());
    h[40..72].copy_from_slice(refund_to);
    h[72..104].copy_from_slice(l2_recipient);
    h[104..108].copy_from_slice(&kind.to_le_bytes());
    h[108] = decimals;
    h
}

/// The authenticated data of an envelope: `"SSQL1WT1" ‖ vault (32) ‖ epoch_le8 ‖ window_le8 ‖ entry_header (112)`.
pub fn l1_window_aad(vault: &Hash, epoch: u64, window: u64, entry_header: &[u8; L1_ENTRY_HEADER_BYTES]) -> [u8; L1_WINDOW_AAD_BYTES] {
    let mut a = [0; L1_WINDOW_AAD_BYTES];
    a[..8].copy_from_slice(&L1_WINDOW_AAD_TAG);
    a[8..40].copy_from_slice(vault);
    a[40..48].copy_from_slice(&epoch.to_le_bytes());
    a[48..56].copy_from_slice(&window.to_le_bytes());
    a[56..].copy_from_slice(entry_header);
    a
}

/// Bytes that a payload has beyond its plaintext, for a committee of `n` that `t` open: the prefix, the header and the tag. 1,920 at `n = 4`.
pub const fn l1_window_payload_overhead(n: usize, t: usize) -> usize {
    L1_WINDOW_PREFIX_BYTES + SingleUseTicketEnvelope::header_bytes_for(n, t) + GGM_AEAD_TAG_BYTES
}

// ============================================================================
// 3. What an epoch commits to
// ============================================================================

/// The keys of an epoch's windows: what `vault.epoch_enc_key_hash` is the hash of ([`l1_window_key_hash`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1WindowKeys {
    /// Of the committee's [`Setup::new_single_use`].
    pub seed: Hash,
    pub epoch: u64,
    /// Seats that open an envelope.
    pub threshold: u32,
    /// A slab has `2^tickets_log2` windows ([`l1_window_slab_ticket`]).
    pub tickets_log2: u8,
    /// `2^slabs_log2` slabs have keys.
    pub slabs_log2: u8,
    /// The first of them, as `window >> tickets_log2`.
    pub first_slab: u32,
    /// [`L1WindowSeatTree::root`] by seat, and [`NO_TICKET_KEYS`] for a seat that has no keys of the epoch.
    pub roots: Vec<Hash>,
}

impl L1WindowKeys {
    /// The windows that have keys.
    pub fn windows(&self) -> core::ops::Range<u64> {
        let first = u64::from(self.first_slab) << self.tickets_log2.min(16);
        first..first + (1u64 << (self.tickets_log2.min(16) + self.slabs_log2.min(16)))
    }

    /// Whether `window` has keys. An entry of a window that has none is void: nothing was there to seal it to.
    pub fn covers(&self, window: u64) -> bool {
        self.windows().contains(&window)
    }

    /// The seats that have keys, in their order.
    pub fn seats(&self) -> impl Iterator<Item = usize> + '_ {
        self.roots.iter().enumerate().filter(|r| *r.1 != NO_TICKET_KEYS).map(|r| r.0)
    }

    fn well_formed(&self) -> bool {
        self.tickets_log2 <= 16
            && self.slabs_log2 <= 16
            && u64::from(self.first_slab) + (1u64 << self.slabs_log2) <= u64::from(L1_WINDOW_SLAB_FLAG)
            && (4..=2048).contains(&self.roots.len())
            && self.threshold >= 2
            && self.threshold as usize <= self.seats().count()
    }
}

/// `Keccak256("SSQWKEY1" ‖ epoch_le8 ‖ threshold_le8 ‖ seats_le8 ‖ tickets_log2 ‖ slabs_log2 ‖ first_slab_le8 ‖ seed ‖ roots)`: what a rotation (`SSQROT01`) commits an epoch to,
/// as `epoch_enc_key_hash`. Whoever names another committee, threshold, range of windows or root has another hash.
pub fn l1_window_key_hash(keys: &L1WindowKeys) -> Hash {
    let mut h = Keccak256::new()
        .chain_update(b"SSQWKEY1")
        .chain_update(keys.epoch.to_le_bytes())
        .chain_update(u64::from(keys.threshold).to_le_bytes())
        .chain_update((keys.roots.len() as u64).to_le_bytes())
        .chain_update([keys.tickets_log2, keys.slabs_log2])
        .chain_update(u64::from(keys.first_slab).to_le_bytes())
        .chain_update(keys.seed);
    for root in &keys.roots {
        h.update(root);
    }
    h.finalize().into()
}

fn l1_window_slab_node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"ssq/l1-window/slab-node/v1", left, right]))
}

/// Check a seat's column of `window` against the epoch's keys, and decode its key `u`. The column's path is the `tickets_log2` hashes to its slab's root
/// ([`super::ggm_envelope::TicketSlabTree`]'s) and then the `slabs_log2` hashes from there to the seat's root in `keys`. `setup` is the epoch's ([`L1WindowEpoch::setup`]).
pub fn verify_l1_window_column(setup: &Setup, keys: &L1WindowKeys, window: u64, column: &SingleUseTicketColumn) -> Result<Vector, GgmEnvelopeError> {
    if !keys.well_formed() {
        return Err(GgmEnvelopeError::Parameters);
    }
    let tickets = 1u32 << keys.tickets_log2;
    let Some((slab_id, ticket_j)) = l1_window_slab_ticket(window, keys.tickets_log2).filter(|_| keys.covers(window)) else {
        return Err(GgmEnvelopeError::TicketOutOfSlabRange { ticket_j: column.ticket_j, tickets_per_slab: tickets });
    };
    let i = column.member;
    let Some(root) = keys.roots.get(i).filter(|r| **r != NO_TICKET_KEYS) else {
        return Err(GgmEnvelopeError::InvalidColumn(i));
    };
    let depth = keys.tickets_log2 as usize;
    if column.path.len() != depth + keys.slabs_log2 as usize {
        return Err(GgmEnvelopeError::BadMerkleProof(i));
    }
    let (in_slab, over_slabs) = column.path.split_at(depth);
    let slab_root = verify_ticket_merkle(ticket_u_leaf(keys.epoch, i, slab_id, ticket_j, &column.u_bytes), ticket_j as usize, in_slab);
    let mut at = ((slab_id ^ L1_WINDOW_SLAB_FLAG) - keys.first_slab) as usize;
    let mut top = slab_root;
    for sibling in over_slabs {
        top = if at & 1 == 0 { l1_window_slab_node(&top, sibling) } else { l1_window_slab_node(sibling, &top) };
        at >>= 1;
    }
    if top != *root {
        return Err(GgmEnvelopeError::BadMerkleProof(i));
    }
    let in_slab = SingleUseTicketColumn { path: in_slab.to_vec(), ..column.clone() };
    verify_single_use_column(setup, keys.epoch, slab_id, ticket_j, tickets, &slab_root, &in_slab)
}

/// One seat's hashes over its columns of an epoch's windows. It holds no key: the columns are made again from the seat's tree ([`L1WindowSeatTree::column`]) or from what the
/// seat gave ([`L1WindowSeatTree::column_of_release`]).
#[derive(Clone, Debug)]
pub struct L1WindowSeatTree {
    epoch: u64,
    member: usize,
    tickets_log2: u8,
    first_slab: u32,
    /// By slab, the heap of its tickets' leaves.
    slabs: Vec<Vec<Hash>>,
    /// The heap over the slabs' roots.
    top: Vec<Hash>,
}

impl L1WindowSeatTree {
    /// Of the windows of `2^slabs_log2` slabs from `first_slab` on. A seat makes `2^(tickets_log2 + slabs_log2)` keys for it, and punctures none.
    pub fn build(setup: &Setup, master: &GgmTicketMaster, tickets_log2: u8, first_slab: u32, slabs_log2: u8) -> Result<Self, GgmEnvelopeError> {
        if tickets_log2 > 16 || slabs_log2 > 16 || u64::from(first_slab) + (1u64 << slabs_log2) > u64::from(L1_WINDOW_SLAB_FLAG) {
            return Err(GgmEnvelopeError::Parameters);
        }
        let tickets = 1u32 << tickets_log2;
        master.check_slab(setup, tickets)?;
        let (m, count) = (tickets as usize, 1usize << slabs_log2);
        let mut packed = Vec::new();
        let mut slabs = Vec::with_capacity(count);
        let mut top = vec![[0u8; 32]; 2 * count];
        for s in 0..count {
            let slab_id = L1_WINDOW_SLAB_FLAG | (first_slab + s as u32);
            let mut nodes = vec![[0u8; 32]; 2 * m];
            for j in 0..tickets {
                nodes[m + j as usize] = master.slab_leaf(setup, slab_id, j, &mut packed)?;
            }
            for idx in (1..m).rev() {
                nodes[idx] = ticket_tree_node(&nodes[2 * idx], &nodes[2 * idx + 1]);
            }
            top[count + s] = nodes[1];
            slabs.push(nodes);
        }
        for idx in (1..count).rev() {
            top[idx] = l1_window_slab_node(&top[2 * idx], &top[2 * idx + 1]);
        }
        Ok(Self { epoch: master.epoch(), member: master.member(), tickets_log2, first_slab, slabs, top })
    }

    /// What the seat's place in [`L1WindowKeys::roots`] holds.
    pub fn root(&self) -> Hash {
        self.top[1]
    }

    pub fn member(&self) -> usize {
        self.member
    }

    /// Where `window` is: its ticket, its slab among those of the tree, and its place in the slab.
    fn place(&self, window: u64) -> Result<((u32, u32), usize, usize), GgmEnvelopeError> {
        let out = GgmEnvelopeError::TicketOutOfSlabRange { ticket_j: (window & 0xffff_ffff) as u32, tickets_per_slab: 1 << self.tickets_log2 };
        let (slab_id, ticket_j) = l1_window_slab_ticket(window, self.tickets_log2).ok_or(out.clone())?;
        let slab = (slab_id ^ L1_WINDOW_SLAB_FLAG).checked_sub(self.first_slab).map(|s| s as usize).filter(|s| *s < self.slabs.len()).ok_or(out)?;
        Ok(((slab_id, ticket_j), slab, ticket_j as usize))
    }

    /// The hashes from the leaf of `window` to the root: through its slab, then over the slabs.
    pub fn path(&self, window: u64) -> Result<Vec<Hash>, GgmEnvelopeError> {
        let (_, slab, j) = self.place(window)?;
        let nodes = &self.slabs[slab];
        let mut path = Vec::new();
        let mut idx = nodes.len() / 2 + j;
        while idx > 1 {
            path.push(nodes[idx ^ 1]);
            idx >>= 1;
        }
        let mut idx = self.top.len() / 2 + slab;
        while idx > 1 {
            path.push(self.top[idx ^ 1]);
            idx >>= 1;
        }
        Ok(path)
    }

    /// The seat's column of `window` with its path, from the seat's tree: for as long as the seat has not given or erased the window's key.
    pub fn column(&self, setup: &Setup, master: &GgmTicketMaster, window: u64) -> Result<SingleUseTicketColumn, GgmEnvelopeError> {
        let ((slab_id, ticket_j), _, _) = self.place(window)?;
        if master.member() != self.member || master.epoch() != self.epoch {
            return Err(GgmEnvelopeError::Parameters);
        }
        let mut u_bytes = Vec::new();
        master.slab_leaf(setup, slab_id, ticket_j, &mut u_bytes)?;
        Ok(SingleUseTicketColumn { member: self.member, slab_id, ticket_j, u_bytes, path: self.path(window)? })
    }

    /// The same column from what the seat gave for `window`: `u = A^T z + z'`. Whoever has the release and these hashes shows the column that the release is a key of.
    pub fn column_of_release(&self, setup: &Setup, window: u64, release: &FullRelease) -> Result<SingleUseTicketColumn, GgmEnvelopeError> {
        let ((slab_id, ticket_j), _, _) = self.place(window)?;
        let len = setup.k * super::D * 4 / 8;
        if release.member != self.member || release.z_bytes.len() != len || release.z_err_bytes.len() != len {
            return Err(GgmEnvelopeError::InvalidRelease(release.member));
        }
        let z = vectors(unpack(&release.z_bytes, 4).map(|v| v - 4), setup.k);
        let z_err = vectors(unpack(&release.z_err_bytes, 4).map(|v| v - 4), setup.k);
        let u_bytes = pack(setup.product_plus(&z, &z_err, true).into_iter().flatten(), setup.bits);
        Ok(SingleUseTicketColumn { member: self.member, slab_id, ticket_j, u_bytes, path: self.path(window)? })
    }
}

// ============================================================================
// 4. An epoch's keys, a window's ticket, sealing and opening
// ============================================================================

/// An epoch's keys with the committee's setup made of them.
pub struct L1WindowEpoch {
    keys: L1WindowKeys,
    setup: Setup,
}

impl L1WindowEpoch {
    pub fn new(keys: L1WindowKeys) -> Result<Self, GgmEnvelopeError> {
        if !keys.well_formed() {
            return Err(GgmEnvelopeError::Parameters);
        }
        let setup = Setup::new_single_use(keys.seed, keys.roots.len()).map_err(|_| GgmEnvelopeError::Parameters)?;
        Ok(Self { keys, setup })
    }

    pub fn keys(&self) -> &L1WindowKeys {
        &self.keys
    }

    pub fn setup(&self) -> &Setup {
        &self.setup
    }

    /// What the vault holds of these keys.
    pub fn key_hash(&self) -> Hash {
        l1_window_key_hash(&self.keys)
    }

    /// The ticket of `window` with the columns that were given: each is checked ([`verify_l1_window_column`]), and no seat has two. A sender seals to the seats whose columns
    /// it has, which are as many as open an envelope or it seals nothing; an opener brings the columns of the seats that an entry is sealed to.
    pub fn ticket(&self, window: u64, columns: &[SingleUseTicketColumn]) -> Result<L1WindowTicket<'_>, GgmEnvelopeError> {
        let Some((slab_id, ticket_j)) = l1_window_slab_ticket(window, self.keys.tickets_log2).filter(|_| self.keys.covers(window)) else {
            return Err(GgmEnvelopeError::TicketOutOfSlabRange { ticket_j: (window & 0xffff_ffff) as u32, tickets_per_slab: 1 << self.keys.tickets_log2 });
        };
        let mut u_keys = vec![Vector::new(); self.setup.n];
        for column in columns {
            let u = verify_l1_window_column(&self.setup, &self.keys, window, column)?;
            if !u_keys[column.member].is_empty() {
                return Err(GgmEnvelopeError::DuplicateMember(column.member));
            }
            u_keys[column.member] = u;
        }
        Ok(L1WindowTicket { epoch: self, window, slab_id, ticket_j, u_keys, released: Vec::new() })
    }
}

/// The ticket of one window: the seats' columns that are at hand, and the keys that seats gave for it.
pub struct L1WindowTicket<'e> {
    epoch: &'e L1WindowEpoch,
    window: u64,
    slab_id: u32,
    ticket_j: u32,
    u_keys: Vec<Vector>,
    released: Vec<CheckedTicketRelease>,
}

impl L1WindowTicket<'_> {
    pub fn window(&self) -> u64 {
        self.window
    }

    /// `(slab_id, ticket_j)`: what a seat gives its key of ([`GgmTicketMaster::release_and_puncture`]).
    pub fn slab_ticket(&self) -> (u32, u32) {
        (self.slab_id, self.ticket_j)
    }

    /// The seats whose columns are at hand.
    pub fn seats(&self) -> impl Iterator<Item = usize> + '_ {
        self.u_keys.iter().enumerate().filter(|u| !u.1.is_empty()).map(|u| u.0)
    }

    /// The seats whose keys are at hand.
    pub fn released(&self) -> impl Iterator<Item = usize> + '_ {
        self.released.iter().map(CheckedTicketRelease::member)
    }

    /// Take what a seat gave for the window, if it is a key of the seat's column ([`check_ticket_release`]). A seat gives one.
    pub fn admit_release(&mut self, release: &Release) -> Result<(), GgmEnvelopeError> {
        let Some(u) = self.u_keys.get(release.member).filter(|u| !u.is_empty()) else {
            return Err(GgmEnvelopeError::InvalidRelease(release.member));
        };
        if self.released().any(|i| i == release.member) {
            return Err(GgmEnvelopeError::DuplicateMember(release.member));
        }
        self.released.push(check_ticket_release(&self.epoch.setup, u, release)?);
        Ok(())
    }

    /// A window's ticket is nobody's ([`super::ticket_lease`] is of the tickets that the sequencer hands out): whose an entry is, L1 says in the 112 bytes beside it, which
    /// the body is sealed under.
    fn envelope(&self, ciphertext: Vec<u8>) -> SingleUseTicketEnvelope {
        SingleUseTicketEnvelope { epoch: self.epoch.keys.epoch, slab_id: self.slab_id, ticket_j: self.ticket_j, blind_token: None, owned: None, ciphertext }
    }

    fn seal_within(
        &self,
        vault: &Hash,
        entry_header: &[u8; L1_ENTRY_HEADER_BYTES],
        plaintext: &[u8],
        raw_seed: &[u8; GGM_TAPE_BYTES],
        radius: i64,
    ) -> Result<(Vec<u8>, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
        let (setup, keys, t) = (&self.epoch.setup, &self.epoch.keys, self.epoch.keys.threshold as usize);
        if !seals_to(setup, t, &self.u_keys) {
            return Err(GgmEnvelopeError::Parameters);
        }
        let profile = GgmWrapProfile::for_threshold(t);
        let id = single_use_ticket_id(setup, keys.epoch, self.slab_id, self.ticket_j);
        let domain = ggm_ticket_domain(setup, keys.epoch, self.slab_id, self.ticket_j, t, profile, &self.u_keys);
        let aad = l1_window_aad(vault, keys.epoch, self.window, entry_header);
        let (tape, header) = sealing_tape(setup, keys.epoch, self.slab_id, self.ticket_j, t, &self.u_keys, raw_seed, radius).ok_or(GgmEnvelopeError::Parameters)?;
        let body = ChaCha20Poly1305::new((&ggm_aead_key(&domain, &id, &tape)).into())
            .encrypt(&Nonce::default(), Payload { msg: plaintext, aad: &ggm_aad(&domain, &id, &header, &aad) })
            .map_err(|_| GgmEnvelopeError::Ciphertext)?;
        let mut payload = Vec::with_capacity(L1_WINDOW_PREFIX_BYTES + header.len() + body.len());
        payload.extend_from_slice(&self.window.to_le_bytes());
        payload.extend_from_slice(&keys.epoch.to_le_bytes());
        payload.extend_from_slice(&header);
        payload.extend_from_slice(&body);
        Ok((payload, tape))
    }
}

/// Seal `plaintext` as the payload of a kind-3 entry of `ticket`'s window: `window_le8 ‖ epoch_le8 ‖ header ‖ body`, [`l1_window_payload_overhead`] bytes longer than the
/// plaintext, and the tape that makes it. It is sealed to the seats whose columns the ticket has ([`L1WindowTicket::seats`]), under `vault` and the entry's 112 bytes
/// ([`l1_entry_header`]): the same payload in another entry is void. `raw_seed` is fresh and secret. The sender's transaction has to be unable to land after the window
/// ([`l1_window_send`]).
pub fn seal_l1_window_ticket(
    ticket: &L1WindowTicket<'_>,
    vault: &Hash,
    entry_header: &[u8; L1_ENTRY_HEADER_BYTES],
    plaintext: &[u8],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> Result<(Vec<u8>, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
    ticket.seal_within(vault, entry_header, plaintext, raw_seed, adaptive::reconcile_radius(ticket.epoch.setup.ring.q))
}

/// What the entry `(vault, entry_header, payload)` of `ticket`'s window is, read with the keys that the ticket was given ([`L1WindowTicket::admit_release`]).
///
/// `Ok(Void)`, as a function of the payload, the entry and the epoch's keys, whoever opens:
/// * the payload is shorter than its prefix, a header and a tag, or names another window or epoch (L1 admits neither);
/// * it has a share for fewer seats than open an envelope, or for a seat that has no keys of the epoch;
/// * the tape that the keys find does not make its header again within the reconciliation radius, or its body is not the tape's under [`l1_window_aad`].
///
/// `Ok(Valid)` otherwise, and the same under every `t` keys of the seats that the entry is sealed to. `Err` is of what the opener brought, and no verdict:
/// [`GgmEnvelopeError::MissingMember`] for a seat of the entry whose column the ticket lacks, [`GgmEnvelopeError::TooFewReleases`] while fewer than `t` of its seats gave a key.
pub fn open_l1_window_ticket(
    ticket: &L1WindowTicket<'_>,
    vault: &Hash,
    entry_header: &[u8; L1_ENTRY_HEADER_BYTES],
    payload: &[u8],
) -> Result<GgmTicketVerdict, GgmEnvelopeError> {
    let (setup, keys, t) = (&ticket.epoch.setup, &ticket.epoch.keys, ticket.epoch.keys.threshold as usize);
    let Some((prefix, envelope)) = payload.split_first_chunk::<L1_WINDOW_PREFIX_BYTES>() else {
        return Ok(GgmTicketVerdict::Void);
    };
    let (window, epoch) = (u64::from_le_bytes(prefix[..8].try_into().unwrap()), u64::from_le_bytes(prefix[8..].try_into().unwrap()));
    if window != ticket.window || epoch != keys.epoch || envelope.len() < SingleUseTicketEnvelope::header_bytes_for(setup.n, t) + GGM_AEAD_TAG_BYTES {
        return Ok(GgmTicketVerdict::Void);
    }
    let env = ticket.envelope(envelope.to_vec());
    let Ok(named) = single_use_envelope_seats(setup, t, &env) else {
        return Ok(GgmTicketVerdict::Void);
    };
    if named.len() < t || named.iter().any(|i| keys.roots[*i] == NO_TICKET_KEYS) {
        return Ok(GgmTicketVerdict::Void);
    }
    if let Some(i) = named.iter().find(|i| ticket.u_keys[**i].is_empty()) {
        return Err(GgmEnvelopeError::MissingMember(*i));
    }
    let u_keys: Vec<Vector> = (0..setup.n).map(|i| if named.contains(&i) { ticket.u_keys[i].clone() } else { Vector::new() }).collect();
    let given: Vec<&CheckedTicketRelease> = ticket.released.iter().filter(|r| named.contains(&r.member())).take(t).collect();
    if given.len() < t {
        return Err(GgmEnvelopeError::TooFewReleases { got: given.len(), need: t });
    }
    ticket_verdict(setup, t, &u_keys, &env, &l1_window_aad(vault, epoch, window, entry_header), &given)
}

// ============================================================================
// 5. A transaction that cannot land after its window
// ============================================================================

/// Blocks after its own for which a recent blockhash lets a transaction be processed.
///
/// This is Agave's `MAX_PROCESSING_AGE` (`MAX_RECENT_BLOCKHASHES / 2 = 150`) as this file's author recalls it, and the helpers below read it so: a blockhash that is `age`
/// blocks old (0 for the newest) is accepted in the block being made and in `150 - age` blocks after it. Over RPC, `age = 150 - (lastValidBlockHeight - blockHeight)`. None of
/// this has been checked against Devnet; one transaction signed over an old blockhash settles it.
pub const SOLANA_MAX_PROCESSING_AGE: u64 = 150;
/// With fewer slots left in the window than this, a sender waits for the next: a transaction would have under 12 blocks to land in.
pub const L1_WINDOW_MIN_SLOTS_LEFT: u64 = 24;

/// Slots of `slot`'s window that are not over, `slot` among them.
pub const fn l1_window_slots_left(slot: u64, window_log2: u8) -> u64 {
    let size = 1u64 << if window_log2 > 63 { 63 } else { window_log2 };
    size - (slot & (size - 1))
}

/// The fewest slots left with which a sender still sends: [`L1_WINDOW_MIN_SLOTS_LEFT`], and the whole window where it is shorter than that, so that a sender sends in its
/// first slot alone.
const fn least_left(window_log2: u8) -> u64 {
    let size = 1u64 << if window_log2 > 63 { 63 } else { window_log2 };
    if size < L1_WINDOW_MIN_SLOTS_LEFT { size } else { L1_WINDOW_MIN_SLOTS_LEFT }
}

/// How old, in blocks, the blockhash of a transaction sent at `slot` has to be so that the transaction is dead before the next window opens: `150 - floor(left / 2)` with
/// `left` slots left. A failed transaction is on Solana's ledger with its bytes, and the keys of a window that held other entries are public, so an entry that lands late
/// would be read while its owner sends it again. With this age it is accepted in the block of `slot` and `floor(left / 2)` more, so it lands in its window or does not exist,
/// unless more than half of the slots left are skipped. `None`: too few slots are left, wait for the next window.
pub const fn l1_window_blockhash_age(slot: u64, window_log2: u8) -> Option<u64> {
    let left = l1_window_slots_left(slot, window_log2);
    if left < least_left(window_log2) {
        return None;
    }
    Some(SOLANA_MAX_PROCESSING_AGE.saturating_sub(left / 2))
}

/// What a wallet does at `slot` with the blockhashes it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum L1WindowSend {
    /// Seal to `window` and sign over the held blockhash at `held`, which is `age` blocks old.
    Now { window: u64, held: usize, age: u64 },
    /// `window` can be sealed to and no held blockhash is right for it: get one that is `age` blocks old, or a few more.
    Fetch { window: u64, age: u64 },
    /// Too few slots are left: seal to `window`, the next, and send from `slot` on.
    Wait { window: u64, slot: u64 },
}

/// Which of the blockhashes that a wallet holds to sign over at `slot`, each given by its age in blocks ([`SOLANA_MAX_PROCESSING_AGE`]): the youngest that is at least
/// [`l1_window_blockhash_age`] old, if it still has half of [`L1_WINDOW_MIN_SLOTS_LEFT`] blocks to live (half of the window where that is shorter).
pub fn l1_window_send(slot: u64, window_log2: u8, held_ages: &[u64]) -> L1WindowSend {
    let window = l1_window_of_slot(slot, window_log2);
    let Some(age) = l1_window_blockhash_age(slot, window_log2) else {
        return L1WindowSend::Wait { window: window + 1, slot: slot + l1_window_slots_left(slot, window_log2) };
    };
    let oldest = SOLANA_MAX_PROCESSING_AGE - least_left(window_log2) / 2;
    match held_ages.iter().enumerate().filter(|a| (age..=oldest).contains(a.1)).min_by_key(|a| *a.1) {
        Some((held, &age)) => L1WindowSend::Now { window, held, age },
        None => L1WindowSend::Fetch { window, age },
    }
}

#[cfg(test)]
mod tests {
    use super::super::ggm_envelope::{HeaderReach, canonical_ggm_tape, ggm_header};
    use super::*;

    const VAULT: Hash = [0xa7; 32];
    const EPOCH: u64 = 9;
    const TICKETS_LOG2: u8 = 2;
    const FIRST_SLAB: u32 = 1_000;
    /// The windows that the epoch of [`net`] has keys of: two slabs of four.
    const WINDOWS: core::ops::Range<u64> = 4_000..4_008;

    /// `n` seats of which `t` open, each with a tree over [`WINDOWS`]; the seats in `without` have no keys of the epoch.
    fn net(n: usize, t: u32, without: &[usize]) -> (L1WindowEpoch, Vec<GgmTicketMaster>, Vec<L1WindowSeatTree>) {
        let seed = [0x51; 32];
        let setup = Setup::new_single_use(seed, n).unwrap();
        let masters: Vec<_> = (0..n).map(|i| GgmTicketMaster::from_seed(i, EPOCH, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, TICKETS_LOG2, FIRST_SLAB, 1).unwrap()).collect();
        let roots = (0..n).map(|i| if without.contains(&i) { NO_TICKET_KEYS } else { trees[i].root() }).collect();
        let keys = L1WindowKeys { seed, epoch: EPOCH, threshold: t, tickets_log2: TICKETS_LOG2, slabs_log2: 1, first_slab: FIRST_SLAB, roots };
        let epoch = L1WindowEpoch::new(keys).unwrap();
        assert_eq!(epoch.keys().windows(), WINDOWS);
        (epoch, masters, trees)
    }

    fn columns(epoch: &L1WindowEpoch, masters: &[GgmTicketMaster], trees: &[L1WindowSeatTree], window: u64, seats: &[usize]) -> Vec<SingleUseTicketColumn> {
        seats.iter().map(|&i| trees[i].column(epoch.setup(), &masters[i], window).unwrap()).collect()
    }

    /// What a seat gives for a window, once.
    fn give(epoch: &L1WindowEpoch, master: &mut GgmTicketMaster, window: u64) -> FullRelease {
        let (slab_id, ticket_j) = l1_window_slab_ticket(window, TICKETS_LOG2).unwrap();
        master.release_and_puncture(epoch.setup(), slab_id, ticket_j).unwrap()
    }

    fn entry(sender: u8) -> [u8; L1_ENTRY_HEADER_BYTES] {
        l1_entry_header(&[0; 32], 5_000 + u64::from(sender), &[0x20 + sender; 32], &[0x30 + sender; 32], 3, 9)
    }

    fn valid(tape: [u8; GGM_TAPE_BYTES], plaintext: &[u8]) -> Result<GgmTicketVerdict, GgmEnvelopeError> {
        Ok(GgmTicketVerdict::Valid { tape, plaintext: plaintext.to_vec() })
    }

    const VOID: Result<GgmTicketVerdict, GgmEnvelopeError> = Ok(GgmTicketVerdict::Void);

    #[test]
    fn the_ticket_of_a_window_is_a_function_of_the_window_and_no_sequencer_ticket() {
        assert_eq!(l1_window_of_slot(64 * 4_002, 6), 4_002);
        assert_eq!(l1_window_of_slot(64 * 4_002 + 63, 6), 4_002);
        assert_eq!(l1_window_of_slot(64 * 4_002 + 64, 6), 4_003);
        assert_eq!(l1_window_of_slot(511, L1_WINDOW_LOG2_MAX), 1);
        assert_eq!(l1_window_of_slot(5, L1_WINDOW_LOG2_MIN), 2);
        assert_eq!(l1_window_of_slot(u64::MAX, 64), 0);

        assert_eq!(l1_window_slab_ticket(4_002, 2), Some((L1_WINDOW_SLAB_FLAG | 1_000, 2)));
        assert_eq!(l1_window_slab_ticket(4_003, 2), Some((L1_WINDOW_SLAB_FLAG | 1_000, 3)));
        assert_eq!(l1_window_slab_ticket(4_004, 2), Some((L1_WINDOW_SLAB_FLAG | 1_001, 0)));
        // Devnet's slot today, at the default of 64 slots a window and 32,768 windows a slab.
        let window = l1_window_of_slot(431_000_123, L1_WINDOW_LOG2_DEFAULT);
        assert_eq!(l1_window_slab_ticket(window, L1_WINDOW_SLAB_LOG2), Some((L1_WINDOW_SLAB_FLAG | (window >> 15) as u32, (window & 0x7fff) as u32)));
        assert_eq!(l1_window_slab_ticket(7, 0), Some((L1_WINDOW_SLAB_FLAG | 7, 0)));
        // Every slab of a window has the flag, and the last window that has a ticket is the last of slab 2^31 - 1.
        let last = (u64::from(L1_WINDOW_SLAB_FLAG) << 15) - 1;
        assert_eq!(l1_window_slab_ticket(last, 15), Some((u32::MAX, 0x7fff)));
        assert_eq!(l1_window_slab_ticket(last + 1, 15), None);
        assert_eq!(l1_window_slab_ticket(0, 17), None);

        // A key that a seat gives for the sequencer's ticket of the same numbers without the flag is no key of the window.
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let window = 4_002;
        let mut ticket = epoch.ticket(window, &columns(&epoch, &masters, &trees, window, &[0, 1, 2, 3])).unwrap();
        assert_eq!(ticket.slab_ticket(), (L1_WINDOW_SLAB_FLAG | 1_000, 2));
        let sequencers = masters[0].release_and_puncture(epoch.setup(), 1_000, 2).unwrap().into_release();
        assert_eq!(ticket.admit_release(&sequencers), Err(GgmEnvelopeError::InvalidRelease(0)));
        let windows = give(&epoch, &mut masters[0], window).into_release();
        assert_eq!(ticket.admit_release(&windows), Ok(()));
        assert_eq!(ticket.admit_release(&windows), Err(GgmEnvelopeError::DuplicateMember(0)));
        assert_eq!(ticket.released().collect::<Vec<_>>(), [0]);
    }

    #[test]
    fn a_seats_column_of_a_window_is_under_the_epochs_key_hash() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let (setup, keys) = (epoch.setup(), epoch.keys());
        assert_eq!(epoch.key_hash(), l1_window_key_hash(keys));
        for window in WINDOWS {
            let slab = l1_window_slab_ticket(window, TICKETS_LOG2).unwrap();
            for i in 0..4 {
                let column = trees[i].column(setup, &masters[i], window).unwrap();
                assert_eq!((column.member, column.slab_id, column.ticket_j, column.path.len()), (i, slab.0, slab.1, 3));
                let u = verify_l1_window_column(setup, keys, window, &column).unwrap();
                assert_eq!(u.len(), setup.k);
                // It is the column of that window and that seat alone.
                for other in WINDOWS.filter(|w| *w != window) {
                    assert!(verify_l1_window_column(setup, keys, other, &column).is_err());
                }
                let mut seat = column.clone();
                seat.member = (i + 1) % 4;
                assert_eq!(verify_l1_window_column(setup, keys, window, &seat), Err(GgmEnvelopeError::BadMerkleProof(seat.member)));
                let mut key = column.clone();
                key.u_bytes[100] ^= 1;
                assert_eq!(verify_l1_window_column(setup, keys, window, &key), Err(GgmEnvelopeError::BadMerkleProof(i)));
                for at in 0..3 {
                    let mut path = column.clone();
                    path.path[at][0] ^= 1;
                    assert_eq!(verify_l1_window_column(setup, keys, window, &path), Err(GgmEnvelopeError::BadMerkleProof(i)));
                }
                let mut long = column.clone();
                long.path.push([0; 32]);
                assert_eq!(verify_l1_window_column(setup, keys, window, &long), Err(GgmEnvelopeError::BadMerkleProof(i)));
            }
        }
        // The epoch crosses from one slab into the next, and a window on either side of its range has no key.
        assert_ne!(l1_window_slab_ticket(4_003, TICKETS_LOG2).unwrap().0, l1_window_slab_ticket(4_004, TICKETS_LOG2).unwrap().0);
        for outside in [3_999, 4_008] {
            assert!(!keys.covers(outside));
            assert!(trees[0].column(setup, &masters[0], outside).is_err() && trees[0].path(outside).is_err());
            assert!(matches!(epoch.ticket(outside, &[]), Err(GgmEnvelopeError::TicketOutOfSlabRange { .. })));
            let mut column = trees[0].column(setup, &masters[0], 4_000).unwrap();
            column.ticket_j = l1_window_slab_ticket(outside, TICKETS_LOG2).unwrap().1;
            assert!(matches!(verify_l1_window_column(setup, keys, outside, &column), Err(GgmEnvelopeError::TicketOutOfSlabRange { .. })));
        }

        // What a seat gave shows the same column, when its tree has forgotten the key.
        let before = trees[2].column(setup, &masters[2], 4_005).unwrap();
        let given = give(&epoch, &mut masters[2], 4_005);
        assert_eq!(trees[2].column(setup, &masters[2], 4_005), Err(GgmEnvelopeError::TicketAlreadyPunctured { slab_id: before.slab_id, ticket_j: before.ticket_j }));
        assert_eq!(trees[2].column_of_release(setup, 4_005, &given), Ok(before));

        // The hash is of every part: another committee, threshold, range or root is another epoch key.
        let hash = l1_window_key_hash(keys);
        let changed: [&dyn Fn(&mut L1WindowKeys); 8] = [
            &|k| k.seed[0] ^= 1,
            &|k| k.epoch += 1,
            &|k| k.threshold += 1,
            &|k| k.tickets_log2 += 1,
            &|k| k.slabs_log2 += 1,
            &|k| k.first_slab += 1,
            &|k| k.roots[3][31] ^= 1,
            &|k| k.roots.push(NO_TICKET_KEYS),
        ];
        let mut seen = vec![hash];
        for change in changed {
            let mut other = keys.clone();
            change(&mut other);
            let h = l1_window_key_hash(&other);
            assert!(!seen.contains(&h));
            seen.push(h);
        }
        // Keys that no committee has: fewer seats than four, fewer keys than open an envelope, a range past the last slab.
        let refused: [&dyn Fn(&mut L1WindowKeys); 5] = [&|k| k.roots.truncate(3), &|k| k.threshold = 5, &|k| k.threshold = 1, &|k| k.first_slab = L1_WINDOW_SLAB_FLAG - 1, &|k| k.tickets_log2 = 17];
        for change in refused {
            let mut other = keys.clone();
            change(&mut other);
            assert!(L1WindowEpoch::new(other).is_err());
        }
    }

    #[test]
    fn a_payload_of_four_seats_is_1920_bytes_and_its_plaintext() {
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(4, 3), 1_888);
        assert_eq!(l1_window_payload_overhead(4, 3), 16 + 1_888 + 16);
        assert_eq!(l1_window_payload_overhead(4, 3), 1_920);
        assert_eq!((l1_window_payload_overhead(7, 5), l1_window_payload_overhead(16, 11), l1_window_payload_overhead(27, 19)), (1_992, 2_208, 2_094));
        assert_eq!(L1_WINDOW_AAD_BYTES, 168);

        let (epoch, masters, trees) = net(4, 3, &[]);
        let ticket = epoch.ticket(4_001, &columns(&epoch, &masters, &trees, 4_001, &[0, 1, 2, 3])).unwrap();
        for (plain, payload) in [(0usize, 1_920usize), (1_600, 3_520), (1_664, 3_584)] {
            let (sealed, _) = seal_l1_window_ticket(&ticket, &VAULT, &entry(0), &vec![0x5a; plain], &[7; 32]).unwrap();
            assert_eq!(sealed.len(), payload);
            assert!(sealed.len() <= 3_584);
            assert_eq!(sealed[..8], 4_001u64.to_le_bytes());
            assert_eq!(sealed[8..16], EPOCH.to_le_bytes());
        }

        let header = l1_entry_header(&[0x11; 32], 0x0102_0304_0506_0708, &[0x22; 32], &[0x33; 32], 3, 9);
        assert_eq!(header[..32], [0x11; 32]);
        assert_eq!(header[32..40], [8, 7, 6, 5, 4, 3, 2, 1]);
        assert_eq!(header[40..72], [0x22; 32]);
        assert_eq!(header[72..104], [0x33; 32]);
        assert_eq!(header[104..], [3, 0, 0, 0, 9, 0, 0, 0]);
        let aad = l1_window_aad(&VAULT, 0x0a0b, 0x0c0d, &header);
        assert_eq!(&aad[..8], b"SSQL1WT1");
        assert_eq!(aad[8..40], VAULT);
        assert_eq!(aad[40..48], [0x0b, 0x0a, 0, 0, 0, 0, 0, 0]);
        assert_eq!(aad[48..56], [0x0d, 0x0c, 0, 0, 0, 0, 0, 0]);
        assert_eq!(aad[56..], header);
    }

    /// Any number of senders seal to one window, the seats give their keys of it once, and every three of the four read every entry alike.
    #[test]
    fn every_three_of_four_seats_read_all_the_entries_of_a_window_alike() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let window = 4_003;
        let all = columns(&epoch, &masters, &trees, window, &[0, 1, 2, 3]);
        let ticket = epoch.ticket(window, &all).unwrap();
        assert_eq!(ticket.seats().collect::<Vec<_>>(), [0, 1, 2, 3]);
        let orders: Vec<Vec<u8>> = (0..3u8).map(|s| format!("order {s} of the window").into_bytes()).collect();
        let sealed: Vec<_> = (0..3u8).map(|s| seal_l1_window_ticket(&ticket, &VAULT, &entry(s), &orders[usize::from(s)], &[0x40 + s; 32]).unwrap()).collect();
        // Nothing is read before the seats give their keys, and that is no verdict.
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &sealed[0].0), Err(GgmEnvelopeError::TooFewReleases { got: 0, need: 3 }));

        let given: Vec<Release> = masters.iter_mut().map(|m| give(&epoch, m, window).into_release()).collect();
        let (slab_id, ticket_j) = ticket.slab_ticket();
        for m in &mut masters {
            assert_eq!(m.release_and_puncture(epoch.setup(), slab_id, ticket_j), Err(GgmEnvelopeError::TicketAlreadyPunctured { slab_id, ticket_j }));
        }
        for order in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [3, 1, 0], [2, 3, 1]] {
            let mut ticket = epoch.ticket(window, &all).unwrap();
            for i in order {
                ticket.admit_release(&given[i]).unwrap();
            }
            for (s, (payload, tape)) in sealed.iter().enumerate() {
                assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(s as u8), payload), valid(*tape, &orders[s]), "seats {order:?} sender {s}");
            }
        }
        // With all four keys, and with the columns given in another order.
        let mut ticket = epoch.ticket(window, &all.iter().rev().cloned().collect::<Vec<_>>()).unwrap();
        for r in given.iter().rev() {
            ticket.admit_release(r).unwrap();
        }
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(1), &sealed[1].0), valid(sealed[1].1, &orders[1]));
        // The keys of this window are none of the next.
        let mut next = epoch.ticket(window + 1, &columns(&epoch, &masters, &trees, window + 1, &[0, 1, 2, 3])).unwrap();
        assert_eq!(next.admit_release(&given[0]), Err(GgmEnvelopeError::InvalidRelease(0)));
    }

    /// An envelope is of its entry: the same payload beside another header or in another vault is void, and so is one whose prefix names another window or epoch, also when the
    /// keys of that other window are the ones that read it.
    #[test]
    fn a_copy_under_another_header_vault_epoch_or_window_is_void() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let (window, other) = (4_003, 4_004);
        let mut tickets: Vec<_> = [window, other].map(|w| epoch.ticket(w, &columns(&epoch, &masters, &trees, w, &[0, 1, 2, 3])).unwrap()).into();
        let (payload, tape) = seal_l1_window_ticket(&tickets[0], &VAULT, &entry(0), b"mine", &[0x21; 32]).unwrap();
        for (ticket, w) in tickets.iter_mut().zip([window, other]) {
            for m in &mut masters[..3] {
                ticket.admit_release(&give(&epoch, m, w).into_release()).unwrap();
            }
        }
        let (own, next) = (&tickets[0], &tickets[1]);
        assert_eq!(open_l1_window_ticket(own, &VAULT, &entry(0), &payload), valid(tape, b"mine"));

        // Somebody else's record with this payload: every field of the header counts.
        for byte in [0, 32, 39, 40, 71, 72, 103, 104, 108, 111] {
            let mut header = entry(0);
            header[byte] ^= 1;
            assert_eq!(open_l1_window_ticket(own, &VAULT, &header, &payload), VOID, "header byte {byte}");
        }
        assert_eq!(open_l1_window_ticket(own, &VAULT, &entry(1), &payload), VOID);
        assert_eq!(open_l1_window_ticket(own, &[0xa8; 32], &entry(0), &payload), VOID);

        // Another window in the prefix: L1 admits it in that window alone, and there it is void under that window's keys.
        let mut moved = payload.clone();
        moved[..8].copy_from_slice(&other.to_le_bytes());
        assert_eq!(open_l1_window_ticket(own, &VAULT, &entry(0), &moved), VOID);
        assert_eq!(open_l1_window_ticket(next, &VAULT, &entry(0), &moved), VOID);
        assert_eq!(open_l1_window_ticket(next, &VAULT, &entry(0), &payload), VOID);
        let mut epochs = payload.clone();
        epochs[8] ^= 1;
        assert_eq!(open_l1_window_ticket(own, &VAULT, &entry(0), &epochs), VOID);
    }

    /// Whatever bytes a sender posts, the opener has a verdict and no error.
    #[test]
    fn bytes_that_no_tape_makes_are_void_and_never_an_error() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let window = 4_006;
        let mut ticket = epoch.ticket(window, &columns(&epoch, &masters, &trees, window, &[0, 1, 2, 3])).unwrap();
        let (payload, tape) = seal_l1_window_ticket(&ticket, &VAULT, &entry(0), b"a sealed order", &[0x31; 32]).unwrap();
        for m in &mut masters {
            ticket.admit_release(&give(&epoch, m, window).into_release()).unwrap();
        }
        let open = |bytes: &[u8]| open_l1_window_ticket(&ticket, &VAULT, &entry(0), bytes);
        assert_eq!(open(&payload), valid(tape, b"a sealed order"));

        let (prefix, header) = (L1_WINDOW_PREFIX_BYTES, 1_888);
        for len in (0..payload.len()).step_by(61).chain([0, 1, 15, 16, 17, prefix + header - 1, prefix + header, prefix + header + 15, payload.len() - 1]) {
            assert_eq!(open(&payload[..len]), VOID, "cut to {len}");
        }
        for at in [prefix, prefix + 900, prefix + 1_791, prefix + 1_792, prefix + 1_800, prefix + 1_815, prefix + 1_887, prefix + header, payload.len() - 17, payload.len() - 1] {
            for bit in [1, 0x80] {
                let mut bytes = payload.clone();
                bytes[at] ^= bit;
                assert_eq!(open(&bytes), VOID, "byte {at} bit {bit}");
            }
        }
        let mut longer = payload.clone();
        longer.push(0);
        assert_eq!(open(&longer), VOID);

        // Bytes of nobody's making, with the prefix that L1 admits.
        let with_prefix = |fill: &dyn Fn(usize) -> u8, len: usize| {
            let mut bytes = payload[..prefix].to_vec();
            bytes.extend((0..len).map(fill));
            bytes
        };
        for len in [header + 16, header + 17, 3_584 - prefix] {
            assert_eq!(open(&with_prefix(&|_| 0, len)), VOID);
            assert_eq!(open(&with_prefix(&|_| 0xff, len)), VOID);
            assert_eq!(open(&with_prefix(&|i| (i * 31 + 7) as u8, len)), VOID);
        }
        // The shape that read the per-epoch key: one coefficient of `c_1` at q/16 and the rest of it zero, here with a share for every seat.
        let crafted = with_prefix(&|i| if i == 1 { 0x04 } else if (1_792..header).contains(&i) { 1 } else { 0 }, header + 16);
        assert_eq!(open(&crafted), VOID);
        // A header of this window under another sender's body.
        let (theirs, _) = seal_l1_window_ticket(&ticket, &VAULT, &entry(0), b"another sealed order", &[0x32; 32]).unwrap();
        let mut spliced = payload[..prefix + header].to_vec();
        spliced.extend_from_slice(&theirs[prefix + header..]);
        assert_eq!(open(&spliced), VOID);
    }

    /// A sender seals to the seats whose columns it has. Its entry is read by the keys of those seats, as many as open an envelope: other seats' keys read nothing of it, and
    /// while fewer of its seats have given a key there is no verdict yet. An entry with a share for a seat that has no keys of the epoch, or for fewer seats than open one, is
    /// void whoever looks.
    #[test]
    fn an_entry_is_read_by_the_seats_it_is_sealed_to() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let window = 4_000;
        let all = columns(&epoch, &masters, &trees, window, &[0, 1, 2, 3]);
        let three = epoch.ticket(window, &all[..3]).unwrap();
        assert_eq!(three.seats().collect::<Vec<_>>(), [0, 1, 2]);
        let (payload, tape) = seal_l1_window_ticket(&three, &VAULT, &entry(0), b"to three", &[0x11; 32]).unwrap();
        assert_eq!(payload.len(), l1_window_payload_overhead(4, 3) + 8);
        let two = epoch.ticket(window, &all[..2]).unwrap();
        assert_eq!(seal_l1_window_ticket(&two, &VAULT, &entry(0), b"to two", &[0x11; 32]), Err(GgmEnvelopeError::Parameters));
        assert_eq!(epoch.ticket(window, &[all[0].clone(), all[0].clone()]).err(), Some(GgmEnvelopeError::DuplicateMember(0)));

        let given: Vec<Release> = masters.iter_mut().map(|m| give(&epoch, m, window).into_release()).collect();
        let with = |cols: &[SingleUseTicketColumn], seats: &[usize]| {
            let mut ticket = epoch.ticket(window, cols).unwrap();
            for &i in seats {
                ticket.admit_release(&given[i]).unwrap();
            }
            open_l1_window_ticket(&ticket, &VAULT, &entry(0), &payload)
        };
        assert_eq!(with(&all, &[1, 2, 3]), Err(GgmEnvelopeError::TooFewReleases { got: 2, need: 3 }));
        assert_eq!(with(&all, &[3, 2, 1, 0]), valid(tape, b"to three"));
        assert_eq!(with(&all[..3], &[2, 0, 1]), valid(tape, b"to three"));
        assert_eq!(with(&all[1..], &[1, 2, 3]), Err(GgmEnvelopeError::MissingMember(0)));

        // A share for fewer seats than open an envelope.
        let wrap = |seat: usize| L1_WINDOW_PREFIX_BYTES + 1_792 + 24 * seat..L1_WINDOW_PREFIX_BYTES + 1_792 + 24 * (seat + 1);
        let mut fewer = payload.clone();
        fewer[wrap(2)].fill(0);
        let mut ticket = epoch.ticket(window, &all).unwrap();
        for r in &given {
            ticket.admit_release(r).unwrap();
        }
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &fewer), VOID);

        // A share for a seat that has no keys of the epoch.
        let (epoch, mut masters, trees) = net(4, 3, &[3]);
        assert_eq!(epoch.keys().seats().collect::<Vec<_>>(), [0, 1, 2]);
        let cols = columns(&epoch, &masters, &trees, window, &[0, 1, 2]);
        let stray = trees[3].column(epoch.setup(), &masters[3], window).unwrap();
        assert_eq!(verify_l1_window_column(epoch.setup(), epoch.keys(), window, &stray), Err(GgmEnvelopeError::InvalidColumn(3)));
        let mut ticket = epoch.ticket(window, &cols).unwrap();
        let (payload, tape) = seal_l1_window_ticket(&ticket, &VAULT, &entry(0), b"to the three that have keys", &[0x12; 32]).unwrap();
        for m in &mut masters[..3] {
            ticket.admit_release(&give(&epoch, m, window).into_release()).unwrap();
        }
        assert_eq!(ticket.admit_release(&give(&epoch, &mut masters[3], window).into_release()), Err(GgmEnvelopeError::InvalidRelease(3)));
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &payload), valid(tape, b"to the three that have keys"));
        let mut names_fourth = payload.clone();
        names_fourth[wrap(3)].fill(0x5a);
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &names_fourth), VOID);
    }

    /// A sender passes over a tape whose coins leave the radius, and what it seals then is read like any other. The radius is narrowed here to one that the first tape
    /// leaves, which no tape does at the real one in this test.
    #[test]
    fn a_sender_passes_over_a_tape_that_leaves_the_radius() {
        let (epoch, mut masters, trees) = net(4, 3, &[]);
        let window = 4_007;
        let mut ticket = epoch.ticket(window, &columns(&epoch, &masters, &trees, window, &[0, 1, 2, 3])).unwrap();
        let (setup, t) = (epoch.setup(), 3);
        let radius = adaptive::reconcile_radius(setup.ring.q);
        let profile = GgmWrapProfile::for_threshold(t);
        let id = single_use_ticket_id(setup, EPOCH, ticket.slab_id, ticket.ticket_j);
        let domain = ggm_ticket_domain(setup, EPOCH, ticket.slab_id, ticket.ticket_j, t, profile, &ticket.u_keys);
        let reach_of = |tape: &[u8; GGM_TAPE_BYTES]| {
            let mut reach = HeaderReach::default();
            ggm_header(setup, &domain, &id, t, profile, &ticket.u_keys, tape, &mut reach);
            reach.reach()
        };
        // Of eight seeds, the one whose first tape reaches furthest.
        let (first, seed) = (0u8..8)
            .map(|s| (reach_of(&canonical_ggm_tape(setup, EPOCH, ticket.slab_id, ticket.ticket_j, t, &ticket.u_keys, &[s; 32])), [s; 32]))
            .max()
            .unwrap();
        assert!(first <= radius);
        let (payload, tape) = seal_l1_window_ticket(&ticket, &VAULT, &entry(0), b"second try", &seed).unwrap();
        assert_eq!(reach_of(&tape), first);
        let (narrow_payload, narrow_tape) = ticket.seal_within(&VAULT, &entry(0), b"second try", &seed, first - 1).unwrap();
        assert_ne!(narrow_tape, tape);
        assert_ne!(narrow_payload, payload);
        assert!(reach_of(&narrow_tape) < first);
        assert_eq!(ticket.seal_within(&VAULT, &entry(0), b"second try", &seed, 0), Err(GgmEnvelopeError::Parameters));

        for m in &mut masters[1..] {
            ticket.admit_release(&give(&epoch, m, window).into_release()).unwrap();
        }
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &payload), valid(tape, b"second try"));
        assert_eq!(open_l1_window_ticket(&ticket, &VAULT, &entry(0), &narrow_payload), valid(narrow_tape, b"second try"));
        println!("radius {radius}, the furthest first tape of eight seeds reaches {first}");
    }

    #[test]
    fn a_transaction_signed_over_an_old_blockhash_dies_inside_its_window() {
        // 64 slots a window.
        let first = 64 * 4_002;
        assert_eq!(l1_window_slots_left(first, 6), 64);
        assert_eq!(l1_window_slots_left(first + 63, 6), 1);
        assert_eq!(l1_window_blockhash_age(first, 6), Some(118));
        assert_eq!(l1_window_blockhash_age(first + 1, 6), Some(119));
        assert_eq!(l1_window_blockhash_age(first + 39, 6), Some(138));
        assert_eq!(l1_window_blockhash_age(first + 40, 6), Some(138));
        assert_eq!(l1_window_blockhash_age(first + 41, 6), None);
        assert_eq!(l1_window_blockhash_age(first + 63, 6), None);
        assert_eq!(l1_window_blockhash_age(first + 64, 6), Some(118));
        // 256 slots, and windows shorter than 24: a sender sends in the first slot alone.
        assert_eq!(l1_window_blockhash_age(256 * 7, 8), Some(22));
        assert_eq!(l1_window_blockhash_age(256 * 7 + 232, 8), Some(138));
        assert_eq!(l1_window_blockhash_age(256 * 7 + 233, 8), None);
        assert_eq!(l1_window_blockhash_age(16 * 9, 4), Some(142));
        assert_eq!(l1_window_blockhash_age(16 * 9 + 1, 4), None);
        assert_eq!(l1_window_blockhash_age(2 * 9, 1), Some(149));
        assert_eq!(l1_window_blockhash_age(2 * 9 + 1, 1), None);

        // Whenever a sender sends: with no slot skipped the last block that takes the transaction is in the window, at most half of what is left away, and it has at least
        // half of the least there.
        for log2 in L1_WINDOW_LOG2_MIN..=L1_WINDOW_LOG2_MAX {
            let size = 1u64 << log2;
            let mut sends = 0;
            for slot in 5 * size..6 * size {
                let left = l1_window_slots_left(slot, log2);
                assert_eq!(l1_window_of_slot(slot + left, log2), 6);
                assert_eq!(l1_window_of_slot(slot + left - 1, log2), 5);
                match l1_window_blockhash_age(slot, log2) {
                    Some(age) => {
                        let lives = SOLANA_MAX_PROCESSING_AGE - age;
                        assert_eq!(lives, left / 2);
                        assert!(slot + lives < 6 * size && lives >= size.min(L1_WINDOW_MIN_SLOTS_LEFT) / 2);
                        sends += 1;
                    }
                    None => assert!(left < L1_WINDOW_MIN_SLOTS_LEFT),
                }
            }
            assert_eq!(sends, if size < 24 { 1 } else { size - 23 });
        }

        // The blockhash to sign over, of those a wallet holds.
        use L1WindowSend::*;
        assert_eq!(l1_window_send(first, 6, &[0, 60, 117, 120, 118, 140]), Now { window: 4_002, held: 4, age: 118 });
        assert_eq!(l1_window_send(first, 6, &[0, 60, 117, 120, 140]), Now { window: 4_002, held: 3, age: 120 });
        assert_eq!(l1_window_send(first, 6, &[0, 60, 117, 139, 150]), Fetch { window: 4_002, age: 118 });
        assert_eq!(l1_window_send(first, 6, &[138]), Now { window: 4_002, held: 0, age: 138 });
        assert_eq!(l1_window_send(first, 6, &[]), Fetch { window: 4_002, age: 118 });
        assert_eq!(l1_window_send(first + 40, 6, &[0, 138]), Now { window: 4_002, held: 1, age: 138 });
        assert_eq!(l1_window_send(first + 41, 6, &[0, 138]), Wait { window: 4_003, slot: first + 64 });
        assert_eq!(l1_window_send(first + 63, 6, &[150]), Wait { window: 4_003, slot: first + 64 });
        assert_eq!(l1_window_send(16 * 9, 4, &[141, 142, 143]), Now { window: 9, held: 1, age: 142 });
        assert_eq!(l1_window_send(16 * 9 + 5, 4, &[142]), Wait { window: 10, slot: 160 });
    }
}
