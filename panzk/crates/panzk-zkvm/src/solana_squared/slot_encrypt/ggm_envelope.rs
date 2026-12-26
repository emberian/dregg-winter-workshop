// SPDX-License-Identifier: AGPL-3.0-or-later
//! Silent-setup `2.1–2.4 kB` single-use common-matrix GGM ticket envelopes, Chaumian blinded
//! pre-fetched ticket tokens (`0 ms` click latency), `tee-verify` + `PreDecryptSketch`
//! failure-domain caps, and typed [`SealedPayload`]s (`PanZk.Zkvm.SlotEncryption`).
//!
//! ### Why single-use GGM ticket columns retire `(a_i + c_i b_i)` reuse
//! Old `slot_encrypt` reused one `(a_i, b_i)` pair across all orders of a batch and across twin
//! proposals via `u_i = a_i + c_i b_i`:
//! 1. **Excluded-order leakage**: once honest seats released `z_i` for the locked batch, ANY order
//!    sealed to that batch's identity that the proposer excluded/censored was decryptable in the clear.
//! 2. **Twin-challenge floor**: `maxAgree = 28..92` Reed–Solomon collisions forced `t - 16 >= f + 28`
//!    (`N >= 104` seats), breaking small committees (`N = 4..64`).
//! 3. **`256`-batch epoch exhaustion**: fixed `256`-pair registrations exhausted after `256` active slots.
//!
//! Here each seat `i` holds a puncturable 64-bit GGM prefix tree ([`GgmTicketMaster`]) over rolling
//! ticket slabs `(slab_id: u32, ticket_j: u32)` under the common public matrix `A`:
//! - Single-use public column: `u_{i,j} = A^T x_{i,j} + x'_{i,j} (mod q)` (`||x_{i,j}||_inf <= 3`,
//!   `||x'_{i,j}||_inf <= 3`), committed per rolling slab under a 32-byte [`TicketSlabTree::root`].
//! - Shared `1,792 B` `14`-bit `c_1 = A r + e_1` + `10 B/seat` Peikert `Z_{8q}` reconciliation wrap
//!   (`2,062 B` header at `N = 27`, `2,432 B` header at `N = 64`; and `24 B/seat` 8-lane Peikert
//!   Exact128 wrap when `t < 16`, giving `1,888 B` at `N = 4, t = 3` and working at **every `N >= 4`**!).
//! - Strict `S2` leave-out secrecy (`excluded_single_use_ticket_stays_sealed`): honest seats release
//!   and immediately puncture `(slab_id, ticket_j)` ONLY for tickets committed in the locked batch,
//!   and puncture excluded/expired tickets without releasing. What `f` corrupt seats then hold of an excluded ticket
//!   hides it for `f < t` under the 24-byte wrap, and for `f <= t - 8` under the 10-byte one, whose shares are a ramp:
//!   each past `t - 16` gives 16 of the seed's 256 bits ([`super::adaptive`]).
//!
//! ### The vault's slab
//! The slabs below [`L1_FORCED_SLAB_ID`] are the off-chain path's: a sender comes by a ticket there, with a
//! [`PreFetchedTicket`] or without, from whoever runs that path. The last slab is the vault's
//! (`PanZk.Zkvm.TicketlessL1Seal`): its ticket `j` belongs to the entry that the vault's log of sealed entries numbers
//! `j`, and the seats commit its [`TicketSlabTree::root`] on the vault when they take their seats. A sender that the
//! off-chain path turns away reads the vault's next number, seals with [`seal_for_l1_forced_seq`] and shows no token.
//! The off-chain path refuses that slab ([`GgmEnvelopeError::ReservedL1ForcedSlab`]), so nothing it does spends or
//! punctures a ticket of the log. One ticket opens for whoever sealed to it: an order sealed to a number that another
//! entry took opens with that entry, and its sender seals again, with a fresh seed, to the next number.

use std::collections::{BTreeMap, BTreeSet};

use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit, Nonce,
    aead::{Aead, Payload},
};
use sha3::digest::XofReader;
use zeroize::{Zeroize, Zeroizing};

use super::{
    D, FullRelease, GGM_RANK, Hash, Release, Setup, Vector, adaptive,
    dirfree::check_release_against_u,
    field::interpolate,
    read, vectors,
    wire::{compress, decompress, pack, unpack},
    xof,
};

/// Shared `14`-bit rank-4 `c_1` byte length (`4 * 256 * 14 / 8 = 1,792 B`).
pub const GGM_SHARED_C1_BITS: usize = 14;
pub const GGM_SHARED_C1_BYTES: usize = GGM_RANK * D * GGM_SHARED_C1_BITS / 8;
/// Compact `10 B/seat` wrap (`8 B` Peikert hint + `2 B` ROM-masked `GF(2^16)` ramp share, for `t >= 16`).
pub const GGM_COMPACT_WRAP_BYTES: usize = adaptive::COMPACT_WRAP_BYTES;
/// Small-committee `24 B/seat` wrap (`8 B` Peikert hint + `16 B` ROM-masked 8-lane `Exact128` share, for `2 <= t < 16`).
pub const GGM_SMALL_WRAP_BYTES: usize = adaptive::COMPACT_HINT_BYTES + 16;
/// Poly1305 AEAD tag length (`16 B`).
pub const GGM_AEAD_TAG_BYTES: usize = 16;
/// Deterministic seed tape length (`32 B`).
pub const GGM_TAPE_BYTES: usize = 32;
/// The slab whose tickets the vault's log numbers: ticket `j` is the entry that the log of sealed entries numbers `j`
/// (`PanZk.Zkvm.TicketlessL1Seal.L1_FORCED_SLAB`). No [`PreFetchedTicket`] is of it.
pub const L1_FORCED_SLAB_ID: u32 = u32::MAX;

const _: () = {
    assert!(GGM_SHARED_C1_BYTES == 1_792);
    assert!(GGM_SHARED_C1_BYTES + 27 * GGM_COMPACT_WRAP_BYTES == 2_062);
    assert!(GGM_SHARED_C1_BYTES + 64 * GGM_COMPACT_WRAP_BYTES == 2_432);
};

// ============================================================================
// 1. Puncturable 64-Bit GGM Master Tree Over `(slab_id: u32, ticket_j: u32)`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GgmEnvelopeError {
    Parameters,
    TicketAlreadyPunctured { slab_id: u32, ticket_j: u32 },
    TicketOutOfSlabRange { ticket_j: u32, tickets_per_slab: u32 },
    InvalidColumn(usize),
    BadMerkleProof(usize),
    DuplicateMember(usize),
    MissingMember(usize),
    TooFewReleases { got: usize, need: usize },
    InvalidRelease(usize),
    Ciphertext,
    MalformedWireBytes,
    BlindTokenInvalid,
    BlindTokenSerialReused([u8; 32]),
    BlindTokenSlabMismatch { expected: u32, got: u32 },
    /// The off-chain path was asked for the vault's slab ([`L1_FORCED_SLAB_ID`]), or an envelope of that slab shows a token.
    ReservedL1ForcedSlab,
    /// The vault's path was given an envelope of another slab.
    NotL1ForcedSlab { slab_id: u32 },
    /// The envelope is of another epoch than the one whose columns the vault holds.
    L1ForcedEpochMismatch { expected: u64, got: u64 },
    /// The envelope is sealed to another number than the one the vault's log gave its entry.
    L1ForcedSeqMismatch { expected: u32, got: u32 },
}

struct GgmPrefixNode {
    /// Prefix depth in `0..=64`.
    bits: u8,
    /// High `bits` bits of `(slab_id << 32) | ticket_j`; low `64 - bits` bits are zero.
    prefix: u64,
    value: Zeroizing<[u8; 32]>,
}

/// Puncturable GGM master secret for one validator seat across rolling `(slab_id, ticket_j)` slabs.
///
/// Puncturing a ticket replaces the unique covering subtree root with sibling roots off the path
/// and `zeroize`s every ancestor node before dropping it, making re-derivation of the punctured
/// ticket impossible even under subsequent host compromise.
pub struct GgmTicketMaster {
    member: usize,
    epoch: u64,
    nodes: Vec<GgmPrefixNode>,
}

#[inline]
const fn ticket_path(slab_id: u32, ticket_j: u32) -> u64 {
    ((slab_id as u64) << 32) | (ticket_j as u64)
}

#[inline]
const fn path_bit(path: u64, depth: u8) -> u8 {
    ((path >> (63 - depth)) & 1) as u8
}

#[inline]
const fn prefix_mask(bits: u8) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        u64::MAX << (64 - bits)
    }
}

#[inline]
const fn prefix_agrees(a: u64, b: u64, bits: u8) -> bool {
    (a ^ b) & prefix_mask(bits) == 0
}

fn ggm_children(parent: &[u8; 32]) -> [Zeroizing<[u8; 32]>; 2] {
    let mut raw = Zeroizing::new([0u8; 64]);
    xof(&[b"ssq/ggm-ticket/tree-step/v1", parent]).read(&mut *raw);
    let mut left = Zeroizing::new([0u8; 32]);
    let mut right = Zeroizing::new([0u8; 32]);
    left.copy_from_slice(&raw[..32]);
    right.copy_from_slice(&raw[32..64]);
    [left, right]
}

fn ggm_descend(start: &[u8; 32], path: u64, from_bits: u8, to_bits: u8) -> Zeroizing<[u8; 32]> {
    let mut cur = Zeroizing::new(*start);
    for d in from_bits..to_bits {
        let [l, r] = ggm_children(&cur);
        cur = if path_bit(path, d) == 0 { l } else { r };
    }
    cur
}

fn sample_single_use_short_pair(
    setup: &Setup,
    epoch: u64,
    member: usize,
    slab_id: u32,
    ticket_j: u32,
    leaf_seed: &[u8; 32],
) -> (Vector, Vector) {
    let mut rng = xof(&[
        b"ssq/ggm-ticket/leaf-mlwe/v1",
        &setup.domain,
        &epoch.to_le_bytes(),
        &(member as u32).to_le_bytes(),
        &slab_id.to_le_bytes(),
        &ticket_j.to_le_bytes(),
        leaf_seed,
    ]);
    // Sum of 3 independent ternary vectors -> coefficients in [-3, 3] (strictly within [-4, 4]!).
    let mut draw_sum3 = || -> Vector {
        (0..setup.k)
            .map(|_| {
                std::array::from_fn(|_| {
                    let mut acc = 0i32;
                    for _ in 0..3 {
                        loop {
                            let [v] = read(&mut rng);
                            if v < 255 {
                                acc += (v % 3) as i32 - 1;
                                break;
                            }
                        }
                    }
                    acc
                })
            })
            .collect()
    };
    let x = draw_sum3();
    let x_err = draw_sum3();
    (x, x_err)
}

impl GgmTicketMaster {
    pub fn from_seed(member: usize, epoch: u64, root_seed: [u8; 32]) -> Self {
        Self {
            member,
            epoch,
            nodes: vec![GgmPrefixNode {
                bits: 0,
                prefix: 0,
                value: Zeroizing::new(root_seed),
            }],
        }
    }

    pub fn member(&self) -> usize {
        self.member
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Active disjoint subtree count held in memory (`O(log T)` per puncture).
    pub fn retained_node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_punctured(&self, slab_id: u32, ticket_j: u32) -> bool {
        let path = ticket_path(slab_id, ticket_j);
        !self
            .nodes
            .iter()
            .any(|n| n.bits <= 64 && prefix_agrees(n.prefix, path, n.bits))
    }

    fn derive_leaf(&self, slab_id: u32, ticket_j: u32) -> Result<Zeroizing<[u8; 32]>, GgmEnvelopeError> {
        let path = ticket_path(slab_id, ticket_j);
        let node = self
            .nodes
            .iter()
            .find(|n| n.bits <= 64 && prefix_agrees(n.prefix, path, n.bits))
            .ok_or(GgmEnvelopeError::TicketAlreadyPunctured { slab_id, ticket_j })?;
        Ok(ggm_descend(&node.value, path, node.bits, 64))
    }

    /// Puncture a prefix of length `target_bits` (`64` for one ticket, `32` for an entire retired slab).
    fn puncture_prefix(&mut self, path: u64, target_bits: u8) -> bool {
        let mut retained = Vec::with_capacity(self.nodes.len() + (64 - target_bits as usize));
        let mut hit = false;
        for node in self.nodes.drain(..) {
            if node.bits >= target_bits {
                // Node is inside the punctured subtree iff it agrees on `target_bits`.
                if prefix_agrees(node.prefix, path, target_bits) {
                    hit = true;
                    // `node.value` is `Zeroizing<[u8; 32]>`: wiped in place on drop!
                } else {
                    retained.push(node);
                }
            } else if prefix_agrees(node.prefix, path, node.bits) {
                // Covering ancestor: split down to `target_bits`, keeping only off-path siblings.
                hit = true;
                let mut cur = Zeroizing::new(*node.value);
                for d in node.bits..target_bits {
                    let b = path_bit(path, d);
                    let [left, right] = ggm_children(&cur);
                    let (on_path, sibling, sib_bit) = if b == 0 {
                        (left, right, 1u64)
                    } else {
                        (right, left, 0u64)
                    };
                    let sib_prefix = (path & prefix_mask(d)) | (sib_bit << (63 - d));
                    retained.push(GgmPrefixNode {
                        bits: d + 1,
                        prefix: sib_prefix,
                        value: sibling,
                    });
                    cur = on_path;
                }
            } else {
                retained.push(node);
            }
        }
        self.nodes = retained;
        hit
    }

    /// Build the public [`TicketSlabTree`] of single-use columns `u_{i, 0..M}` for `slab_id`
    /// without puncturing any leaves.
    pub fn build_slab_tree(
        &self,
        setup: &Setup,
        slab_id: u32,
        tickets_per_slab: u32,
    ) -> Result<TicketSlabTree, GgmEnvelopeError> {
        if self.member >= setup.n
            || tickets_per_slab == 0
            || !tickets_per_slab.is_power_of_two()
            || tickets_per_slab > (1 << 16)
        {
            return Err(GgmEnvelopeError::Parameters);
        }
        let m = tickets_per_slab as usize;
        let mut columns_packed = Vec::with_capacity(m);
        let mut tree_nodes = vec![[0u8; 32]; 2 * m];

        for j in 0..tickets_per_slab {
            let leaf_seed = self.derive_leaf(slab_id, j)?;
            let (mut x, mut x_err) = sample_single_use_short_pair(
                setup,
                self.epoch,
                self.member,
                slab_id,
                j,
                &leaf_seed,
            );
            let u = setup.product_plus(&x, &x_err, true);
            for p in &mut x {
                p.zeroize();
            }
            for p in &mut x_err {
                p.zeroize();
            }
            let packed = pack(u.into_iter().flatten(), setup.bits);
            tree_nodes[m + j as usize] =
                ticket_u_leaf(self.epoch, self.member, slab_id, j, &packed);
            columns_packed.push(packed);
        }
        for idx in (1..m).rev() {
            tree_nodes[idx] = ticket_tree_node(&tree_nodes[2 * idx], &tree_nodes[2 * idx + 1]);
        }
        Ok(TicketSlabTree {
            epoch: self.epoch,
            member: self.member,
            slab_id,
            tickets_per_slab,
            bits: setup.bits,
            columns_packed,
            tree_nodes,
        })
    }

    /// Release `(x_{i,j}, x'_{i,j})` for an **included** ticket `(slab_id, ticket_j)` and
    /// immediately puncture its GGM leaf so it can never be released again.
    pub fn release_and_puncture(
        &mut self,
        setup: &Setup,
        slab_id: u32,
        ticket_j: u32,
    ) -> Result<FullRelease, GgmEnvelopeError> {
        if self.member >= setup.n {
            return Err(GgmEnvelopeError::Parameters);
        }
        let leaf_seed = self.derive_leaf(slab_id, ticket_j)?;
        let (mut x, mut x_err) = sample_single_use_short_pair(
            setup,
            self.epoch,
            self.member,
            slab_id,
            ticket_j,
            &leaf_seed,
        );
        let ok = self.puncture_prefix(ticket_path(slab_id, ticket_j), 64);
        debug_assert!(ok);
        let z_bytes = pack(x.iter().flatten().map(|&v| v + 4), 4);
        let z_err_bytes = pack(x_err.iter().flatten().map(|&v| v + 4), 4);
        for p in &mut x {
            p.zeroize();
        }
        for p in &mut x_err {
            p.zeroize();
        }
        Ok(FullRelease {
            member: self.member,
            z_bytes,
            z_err_bytes,
        })
    }

    /// Puncture an **excluded / expired** ticket `(slab_id, ticket_j)` WITHOUT emitting any
    /// release, guaranteeing `excluded_single_use_ticket_stays_sealed` even under post-slot compromise.
    pub fn puncture_excluded(&mut self, slab_id: u32, ticket_j: u32) -> bool {
        self.puncture_prefix(ticket_path(slab_id, ticket_j), 64)
    }

    /// Puncture an entire retired slab `slab_id` (`2^32` leaves erased in `<= 32` sibling splits).
    pub fn puncture_slab(&mut self, slab_id: u32) -> bool {
        self.puncture_prefix(ticket_path(slab_id, 0), 32)
    }
}

fn ticket_u_leaf(epoch: u64, member: usize, slab_id: u32, ticket_j: u32, u_packed: &[u8]) -> Hash {
    read(&mut xof(&[
        b"ssq/ggm-ticket/u-leaf/v1",
        &epoch.to_le_bytes(),
        &(member as u32).to_le_bytes(),
        &slab_id.to_le_bytes(),
        &ticket_j.to_le_bytes(),
        u_packed,
    ]))
}

fn ticket_tree_node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"ssq/ggm-ticket/node/v1", left, right]))
}

fn verify_ticket_merkle(mut hash: Hash, mut idx: usize, path: &[Hash]) -> Hash {
    for sib in path {
        hash = if (idx & 1) == 0 {
            ticket_tree_node(&hash, sib)
        } else {
            ticket_tree_node(sib, &hash)
        };
        idx >>= 1;
    }
    hash
}

/// Authenticated single-use public column `u_{i, j}` for `(slab_id, ticket_j)` under `root_i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleUseTicketColumn {
    pub member: usize,
    pub slab_id: u32,
    pub ticket_j: u32,
    pub u_bytes: Vec<u8>,
    pub path: Vec<Hash>,
}

/// Public Merkle tree of one seat's single-use columns `u_{i, 0..M}` for a rolling slab.
#[derive(Clone, Debug)]
pub struct TicketSlabTree {
    epoch: u64,
    member: usize,
    slab_id: u32,
    tickets_per_slab: u32,
    bits: usize,
    columns_packed: Vec<Vec<u8>>,
    tree_nodes: Vec<Hash>,
}

impl TicketSlabTree {
    pub fn root(&self) -> Hash {
        self.tree_nodes[1]
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn member(&self) -> usize {
        self.member
    }

    pub fn slab_id(&self) -> u32 {
        self.slab_id
    }

    pub fn tickets_per_slab(&self) -> u32 {
        self.tickets_per_slab
    }

    pub fn open_column(&self, ticket_j: u32) -> Result<SingleUseTicketColumn, GgmEnvelopeError> {
        if ticket_j >= self.tickets_per_slab {
            return Err(GgmEnvelopeError::TicketOutOfSlabRange {
                ticket_j,
                tickets_per_slab: self.tickets_per_slab,
            });
        }
        let m = self.tickets_per_slab as usize;
        let mut idx = m + ticket_j as usize;
        let mut path = Vec::with_capacity(self.tickets_per_slab.trailing_zeros() as usize);
        while idx > 1 {
            path.push(self.tree_nodes[idx ^ 1]);
            idx >>= 1;
        }
        let _ = self.bits;
        Ok(SingleUseTicketColumn {
            member: self.member,
            slab_id: self.slab_id,
            ticket_j,
            u_bytes: self.columns_packed[ticket_j as usize].clone(),
            path,
        })
    }
}

/// Whom the envelopes of a slab are sealed to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TicketSlab {
    /// Of the committee's [`Setup::new_single_use`].
    pub seed: Hash,
    pub epoch: u64,
    pub slab_id: u32,
    pub tickets: u32,
    /// Seats that open an envelope.
    pub threshold: u32,
    /// [`TicketSlabTree::root`] by seat.
    pub roots: Vec<Hash>,
}

impl TicketSlab {
    /// What a wallet pins of it: whoever names other seats, other keys, or fewer seats that open an envelope, has another digest.
    pub fn digest(&self) -> Hash {
        read(&mut xof(&[
            b"ssq/ggm-ticket/slab/v1",
            &self.seed,
            &self.epoch.to_le_bytes(),
            &self.slab_id.to_le_bytes(),
            &self.tickets.to_le_bytes(),
            &self.threshold.to_le_bytes(),
            &(self.roots.len() as u32).to_le_bytes(),
            self.roots.as_flattened(),
        ]))
    }
}

/// Verify an opened [`SingleUseTicketColumn`] against `slab_root` and decode `u_{i,j} \in R_q^5`.
pub fn verify_single_use_column(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    tickets_per_slab: u32,
    slab_root: &Hash,
    col: &SingleUseTicketColumn,
) -> Result<Vector, GgmEnvelopeError> {
    if !tickets_per_slab.is_power_of_two() || tickets_per_slab == 0 {
        return Err(GgmEnvelopeError::Parameters);
    }
    if ticket_j >= tickets_per_slab || col.slab_id != slab_id || col.ticket_j != ticket_j {
        return Err(GgmEnvelopeError::TicketOutOfSlabRange {
            ticket_j: col.ticket_j,
            tickets_per_slab,
        });
    }
    let j = col.member;
    if j >= setup.n || col.u_bytes.len() != setup.k * D * setup.bits / 8 {
        return Err(GgmEnvelopeError::InvalidColumn(j));
    }
    let depth = tickets_per_slab.trailing_zeros() as usize;
    if col.path.len() != depth {
        return Err(GgmEnvelopeError::BadMerkleProof(j));
    }
    let u = vectors(unpack(&col.u_bytes, setup.bits), setup.k);
    if u.iter().flatten().any(|&v| v >= setup.ring.q) {
        return Err(GgmEnvelopeError::InvalidColumn(j));
    }
    let leaf = ticket_u_leaf(epoch, j, slab_id, ticket_j, &col.u_bytes);
    if verify_ticket_merkle(leaf, ticket_j as usize, &col.path) != *slab_root {
        return Err(GgmEnvelopeError::BadMerkleProof(j));
    }
    Ok(u)
}

/// Verify all `N` columns of `(epoch, slab_id, ticket_j)` against the committee's `slab_roots`.
pub fn verify_all_ticket_columns(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    tickets_per_slab: u32,
    slab_roots: &[Hash],
    columns: &[SingleUseTicketColumn],
) -> Result<Vec<Vector>, GgmEnvelopeError> {
    if slab_roots.len() != setup.n || columns.len() != setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    let mut out: Vec<Option<Vector>> = vec![None; setup.n];
    for col in columns {
        if col.member >= setup.n {
            return Err(GgmEnvelopeError::InvalidColumn(col.member));
        }
        if out[col.member].is_some() {
            return Err(GgmEnvelopeError::DuplicateMember(col.member));
        }
        out[col.member] = Some(verify_single_use_column(
            setup,
            epoch,
            slab_id,
            ticket_j,
            tickets_per_slab,
            &slab_roots[col.member],
            col,
        )?);
    }
    out.into_iter()
        .enumerate()
        .map(|(i, v)| v.ok_or(GgmEnvelopeError::MissingMember(i)))
        .collect()
}

// ============================================================================
// 2. Single-Use `2.1–2.4 kB` Peikert Envelope Cipher (`N >= 4` Universal)
// ============================================================================

/// Wrap mode selected automatically from `(N, t)`:
/// - `Compact10` (`t >= 16`): `1,792 B` `c_1` + `10 B/seat` (`2,062 B` at `N = 27`, `2,432 B` at `N = 64`).
/// - `SmallCommittee24` (`2 <= t < 16`): `1,792 B` `c_1` + `24 B/seat` (`1,888 B` at `N = 4, t = 3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum GgmWrapProfile {
    Compact10 = 10,
    SmallCommittee24 = 24,
}

impl GgmWrapProfile {
    pub const fn for_threshold(t: usize) -> Self {
        if t >= 16 {
            Self::Compact10
        } else {
            Self::SmallCommittee24
        }
    }

    pub const fn wrap_bytes(self) -> usize {
        match self {
            Self::Compact10 => GGM_COMPACT_WRAP_BYTES,
            Self::SmallCommittee24 => GGM_SMALL_WRAP_BYTES,
        }
    }

    pub const fn header_bytes(self, n: usize) -> usize {
        GGM_SHARED_C1_BYTES + n * self.wrap_bytes()
    }

    pub const fn header_bytes_for_rank(self, k: usize, n: usize) -> usize {
        (k * D * GGM_SHARED_C1_BITS) / 8 + n * self.wrap_bytes()
    }
}

/// Deterministic 32-byte ticket identity binding `(setup.domain, epoch, slab_id, ticket_j)`.
pub fn single_use_ticket_id(setup: &Setup, epoch: u64, slab_id: u32, ticket_j: u32) -> Hash {
    read(&mut xof(&[
        b"ssq/ggm-ticket/id/v1",
        &setup.domain,
        &epoch.to_le_bytes(),
        &slab_id.to_le_bytes(),
        &ticket_j.to_le_bytes(),
    ]))
}

fn ggm_ticket_domain(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    t: usize,
    profile: GgmWrapProfile,
    u_keys: &[Vector],
) -> Hash {
    let mut parts_acc = Vec::with_capacity(64 + u_keys.len() * setup.k * D * setup.bits / 8);
    parts_acc.extend_from_slice(&setup.domain);
    parts_acc.extend_from_slice(&epoch.to_le_bytes());
    parts_acc.extend_from_slice(&slab_id.to_le_bytes());
    parts_acc.extend_from_slice(&ticket_j.to_le_bytes());
    parts_acc.extend_from_slice(&(t as u32).to_le_bytes());
    parts_acc.push(profile as u8);
    for u in u_keys {
        parts_acc.extend_from_slice(&pack(u.iter().flatten().copied(), setup.bits));
    }
    read(&mut xof(&[b"ssq/ggm-ticket/domain/v1", &parts_acc]))
}

fn sample_normals(rng: &mut impl XofReader, std: f64, out: &mut [i32]) {
    let mut uniform =
        || ((u64::from_le_bytes(read(rng)) >> 12) as f64 + 0.5) / (1u64 << 52) as f64;
    for pair in out.as_chunks_mut::<2>().0 {
        let radius = libm::sqrt(-2.0 * libm::log(uniform())) * std;
        let (sin, cos) = libm::sincos(std::f64::consts::TAU * uniform());
        pair[0] = (radius * cos).round_ties_even() as i32;
        pair[1] = (radius * sin).round_ties_even() as i32;
    }
}

fn small24_wrap_mask(
    domain: &Hash,
    id: &Hash,
    member: usize,
    r_seed: &[u8; adaptive::COMPACT_SEED_BYTES],
) -> [u8; 16] {
    read(&mut xof(&[
        b"ssq/ggm-ticket/small24-wrap/v1",
        domain,
        id,
        &(member as u32).to_le_bytes(),
        r_seed,
    ]))
}

fn build_ggm_header(
    setup: &Setup,
    domain: &Hash,
    id: &Hash,
    t: usize,
    profile: GgmWrapProfile,
    u_keys: &[Vector],
    tape: &[u8; GGM_TAPE_BYTES],
) -> Vec<u8> {
    let width = match profile {
        GgmWrapProfile::Compact10 => 1usize,
        GgmWrapProfile::SmallCommittee24 => 8usize,
    };
    let input_words: Vec<u16> = match profile {
        GgmWrapProfile::Compact10 => adaptive::rom_compact_poly_words(domain, id, tape, t),
        GgmWrapProfile::SmallCommittee24 => {
            // Pack the first 16 bytes (128 bits) of `H("poly-seed", tape)` into row 0 (`8` u16 lanes)
            // and fill rows `1..t` with independent uniform `GF(2^16)^8` Shamir randomness ->
            // `t - 1` shares reveal ZERO bits of the 128-bit master seed even at `N = 4, t = 3`!
            let mut full = Vec::with_capacity(t * 8);
            for chunk in tape[..16].as_chunks::<2>().0 {
                full.push(u16::from_le_bytes(*chunk));
            }
            let mut mask_rng = xof(&[b"ssq/ggm-ticket/small24-poly/v1", domain, id, tape]);
            for _ in 8..(t * 8) {
                full.push(u16::from_le_bytes(read(&mut mask_rng)));
            }
            full
        }
    };
    let inputs: Vec<u16> = (1..=t).map(|i| (setup.n + i) as u16).collect();
    let targets: Vec<u16> = (1..=setup.n as u16).collect();
    let shares = interpolate(&inputs, &input_words, &targets, width);

    let mut rng = xof(&[b"ssq/ggm-ticket/coins/v1", domain, id, tape]);
    let std = 15.9 / libm::sqrt(std::f64::consts::TAU);
    let flood = adaptive::compact_flood_std(setup.n, setup.k);
    let mut sample_vec = || {
        let mut v = vec![[0i32; D]; setup.k];
        sample_normals(&mut rng, std, v.as_flattened_mut());
        v
    };
    let r = sample_vec();
    let e = sample_vec();
    let q = setup.ring.q;
    let c1 = setup.product_plus(&r, &e, false);
    let mut raw = pack(
        c1.into_iter()
            .flatten()
            .map(|x| compress(x as i64, q, GGM_SHARED_C1_BITS)),
        GGM_SHARED_C1_BITS,
    );
    raw.reserve(setup.n * profile.wrap_bytes());

    for (i, share) in shares.chunks_exact(width).enumerate() {
        let dot = adaptive::inner_stride4(&u_keys[i], &r);
        let mut noise64 = [0i32; adaptive::COMPACT_COORDS];
        sample_normals(&mut rng, flood, &mut noise64);
        let dither: [u8; adaptive::COMPACT_DITHER_BYTES] = read(&mut rng);
        let (hint_bytes, r_seed) = adaptive::reconcile_seal_64(&dot, &noise64, &dither, q);
        raw.extend_from_slice(&hint_bytes);
        match profile {
            GgmWrapProfile::Compact10 => {
                let mask = adaptive::rom_compact_wrap_mask(domain, id, i, &r_seed);
                raw.extend_from_slice(&(mask ^ share[0]).to_le_bytes());
            }
            GgmWrapProfile::SmallCommittee24 => {
                let mask = small24_wrap_mask(domain, id, i, &r_seed);
                for (lane, &sw) in share.iter().enumerate() {
                    let [lo, hi] = sw.to_le_bytes();
                    raw.push(mask[2 * lane] ^ lo);
                    raw.push(mask[2 * lane + 1] ^ hi);
                }
            }
        }
    }
    raw
}

fn expand_tape_from_seed16(domain: &Hash, id: &Hash, seed16: &[u8; 16]) -> [u8; GGM_TAPE_BYTES] {
    let mut tape = [0u8; GGM_TAPE_BYTES];
    tape[..16].copy_from_slice(seed16);
    let tail: [u8; 16] = read(&mut xof(&[b"ssq/ggm-ticket/small24-expand/v1", domain, id, seed16]));
    tape[16..].copy_from_slice(&tail);
    tape
}

fn ggm_aead_key(domain: &Hash, id: &Hash, tape: &[u8; GGM_TAPE_BYTES]) -> [u8; 32] {
    adaptive::rom_compact_aead_key(domain, id, tape)
}

fn ggm_aad(domain: &Hash, id: &Hash, header: &[u8], extra_aad: &[u8]) -> Hash {
    read(&mut xof(&[
        b"ssq/ggm-ticket/aad/v1",
        domain,
        id,
        header,
        extra_aad,
    ]))
}

/// What an envelope's seal covers besides its ticket: the serial of the token it shows; on the vault's slab, where none is
/// shown, that it came by the vault and under which number; and nothing otherwise.
fn envelope_extra_aad(epoch: u64, slab_id: u32, ticket_j: u32, blind_token: Option<&PreFetchedTicket>) -> [u8; 32] {
    match blind_token {
        Some(tok) => tok.serial,
        None if slab_id == L1_FORCED_SLAB_ID => read(&mut xof(&[
            b"ssq/ggm-ticket/l1-forced-seal/v1",
            &epoch.to_le_bytes(),
            &slab_id.to_le_bytes(),
            &ticket_j.to_le_bytes(),
        ])),
        None => [0u8; 32],
    }
}

/// Canonical `2.1–2.4 kB` single-use GGM ticket envelope ready for L1 `SEAL` or off-chain submission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleUseTicketEnvelope {
    pub epoch: u64,
    pub slab_id: u32,
    pub ticket_j: u32,
    /// Optional Chaumian pre-fetched anonymous ticket token (`0 ms` click latency).
    pub blind_token: Option<PreFetchedTicket>,
    /// `header (1,792 + N * wrap_bytes) || ChaCha20-Poly1305(SealedPayload, 16 B tag)`.
    pub ciphertext: Vec<u8>,
}

impl SingleUseTicketEnvelope {
    /// Header overhead (`2,062 B` at `N = 27, t = 19`; `2,432 B` at `N = 64, t = 43`).
    pub const fn header_bytes_for(n: usize, t: usize) -> usize {
        GgmWrapProfile::for_threshold(t).header_bytes(n)
    }

    pub fn token_aad(&self) -> [u8; 32] {
        envelope_extra_aad(self.epoch, self.slab_id, self.ticket_j, self.blind_token.as_ref())
    }

    /// An envelope of the vault's slab shows no token.
    fn reserved_slab_shows_no_token(&self) -> Result<(), GgmEnvelopeError> {
        if self.slab_id == L1_FORCED_SLAB_ID && self.blind_token.is_some() {
            return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let tok_bytes = self
            .blind_token
            .as_ref()
            .map_or_else(Vec::new, PreFetchedTicket::to_bytes);
        let mut out = Vec::with_capacity(8 + 8 + 4 + 4 + 1 + tok_bytes.len() + 4 + self.ciphertext.len());
        out.extend_from_slice(b"GGMSEAL1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.slab_id.to_le_bytes());
        out.extend_from_slice(&self.ticket_j.to_le_bytes());
        if self.blind_token.is_some() {
            out.push(1);
            out.extend_from_slice(&tok_bytes);
        } else {
            out.push(0);
        }
        out.extend_from_slice(&(self.ciphertext.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.ciphertext);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, GgmEnvelopeError> {
        if bytes.len() < 29 || &bytes[..8] != b"GGMSEAL1" {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let epoch = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let slab_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let ticket_j = u32::from_le_bytes(bytes[20..24].try_into().unwrap());
        let has_tok = bytes[24];
        let mut at = 25usize;
        let blind_token = match has_tok {
            0 => None,
            1 => {
                if bytes.len() < at + PreFetchedTicket::WIRE_BYTES + 4 {
                    return Err(GgmEnvelopeError::MalformedWireBytes);
                }
                let tok = PreFetchedTicket::from_bytes(&bytes[at..at + PreFetchedTicket::WIRE_BYTES])?;
                at += PreFetchedTicket::WIRE_BYTES;
                Some(tok)
            }
            _ => return Err(GgmEnvelopeError::MalformedWireBytes),
        };
        if slab_id == L1_FORCED_SLAB_ID && blind_token.is_some() {
            return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
        }
        if bytes.len() < at + 4 {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let ct_len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        at += 4;
        if bytes.len() != at + ct_len {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        Ok(Self {
            epoch,
            slab_id,
            ticket_j,
            blind_token,
            ciphertext: bytes[at..].to_vec(),
        })
    }
}

/// Normalize a caller-provided 32-byte seed into a canonical self-consistent tape under `profile`.
pub fn canonical_ggm_tape(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    t: usize,
    u_keys: &[Vector],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> [u8; GGM_TAPE_BYTES] {
    let profile = GgmWrapProfile::for_threshold(t);
    match profile {
        GgmWrapProfile::Compact10 => *raw_seed,
        GgmWrapProfile::SmallCommittee24 => {
            let id = single_use_ticket_id(setup, epoch, slab_id, ticket_j);
            let domain = ggm_ticket_domain(setup, epoch, slab_id, ticket_j, t, profile, u_keys);
            let seed16: [u8; 16] = raw_seed[..16].try_into().unwrap();
            expand_tape_from_seed16(&domain, &id, &seed16)
        }
    }
}

/// Seal `plaintext` (typically [`SealedPayload::to_bytes`]) to single-use ticket `(slab_id, ticket_j)`
/// for ANY committee size `N >= 4` and threshold `2 <= t <= N` (`Setup` rank 4 or 5).
/// The vault's slab is not sealed to here, with a token or without ([`seal_for_l1_forced_seq`]).
pub fn seal_single_use_ticket(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    t: usize,
    u_keys: &[Vector],
    blind_token: Option<PreFetchedTicket>,
    plaintext: &[u8],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
    if slab_id == L1_FORCED_SLAB_ID || blind_token.as_ref().is_some_and(|tok| tok.slab_id == L1_FORCED_SLAB_ID) {
        return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
    }
    seal_ticket(setup, epoch, slab_id, ticket_j, t, u_keys, blind_token, plaintext, raw_seed)
}

/// Seal `plaintext` to the ticket `l1_seal_seq` of the vault's slab: the number that the vault's log of sealed entries
/// gives next, which anyone reads from the vault. No token is asked for and none is shown, and what the seal covers
/// names the number, so the envelope opens as that entry of the log and as no other
/// (`PanZk.Zkvm.TicketlessL1Seal.zero_ticket_server_trust`). `u_keys` are the seats' columns of that ticket
/// ([`verify_all_ticket_columns`] against the roots the seats committed on the vault).
pub fn seal_for_l1_forced_seq(
    setup: &Setup,
    epoch: u64,
    l1_seal_seq: u32,
    t: usize,
    u_keys: &[Vector],
    plaintext: &[u8],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
    seal_ticket(setup, epoch, L1_FORCED_SLAB_ID, l1_seal_seq, t, u_keys, None, plaintext, raw_seed)
}

/// Seal for direct L1 transport, including the tokenless GGMSEAL1 frame in the byte limit.
/// Use [`seal_for_l1_forced_seq`] for transports that support larger envelopes.
#[cfg(feature = "full")]
pub fn seal_direct_l1_forced_seq(
    setup: &Setup,
    epoch: u64,
    l1_seal_seq: u32,
    t: usize,
    u_keys: &[Vector],
    plaintext: &[u8],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
    const FRAME: usize = 8 + 8 + 4 + 4 + 1 + 4;
    if !(4..=5).contains(&setup.k) || setup.n != u_keys.len() {
        return Err(GgmEnvelopeError::Parameters);
    }

    let header = GgmWrapProfile::for_threshold(t)
        .header_bytes_for_rank(setup.k, setup.n);

    let room = dsig_solana_wire::sealed::MAX_DIRECT_SEAL_ENVELOPE
        .checked_sub(FRAME + GGM_AEAD_TAG_BYTES + header)
        .ok_or(GgmEnvelopeError::Parameters)?;

    if plaintext.len() > room {
        return Err(GgmEnvelopeError::Parameters);
    }

    seal_for_l1_forced_seq(
        setup, epoch, l1_seal_seq, t, u_keys, plaintext, raw_seed,
    )
}

fn seal_ticket(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    t: usize,
    u_keys: &[Vector],
    blind_token: Option<PreFetchedTicket>,
    plaintext: &[u8],
    raw_seed: &[u8; GGM_TAPE_BYTES],
) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), GgmEnvelopeError> {
    if !(4..=5).contains(&setup.k) || setup.n < 4 || t < 2 || t > setup.n || u_keys.len() != setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    if let Some(tok) = &blind_token {
        if tok.epoch != epoch || tok.slab_id != slab_id {
            return Err(GgmEnvelopeError::BlindTokenSlabMismatch {
                expected: slab_id,
                got: tok.slab_id,
            });
        }
    }
    let profile = GgmWrapProfile::for_threshold(t);
    let id = single_use_ticket_id(setup, epoch, slab_id, ticket_j);
    let domain = ggm_ticket_domain(setup, epoch, slab_id, ticket_j, t, profile, u_keys);
    let tape = canonical_ggm_tape(setup, epoch, slab_id, ticket_j, t, u_keys, raw_seed);
    let mut ct = build_ggm_header(setup, &domain, &id, t, profile, u_keys, &tape);
    let extra_aad = envelope_extra_aad(epoch, slab_id, ticket_j, blind_token.as_ref());
    let aead = ChaCha20Poly1305::new((&ggm_aead_key(&domain, &id, &tape)).into());
    let body = aead
        .encrypt(
            &Nonce::default(),
            Payload {
                msg: plaintext,
                aad: &ggm_aad(&domain, &id, &ct, &extra_aad),
            },
        )
        .map_err(|_| GgmEnvelopeError::Ciphertext)?;
    ct.extend_from_slice(&body);
    Ok((
        SingleUseTicketEnvelope {
            epoch,
            slab_id,
            ticket_j,
            blind_token,
            ciphertext: ct,
        },
        tape,
    ))
}

/// Deterministic public `reopen` of a [`SingleUseTicketEnvelope`] from its `32 B` `tape` alone
/// (`0` secret keys required; bit-exact Fujisaki–Okamoto header re-synthesis).
pub fn reopen_single_use_ticket(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    tape: &[u8; GGM_TAPE_BYTES],
) -> Result<Vec<u8>, GgmEnvelopeError> {
    if !(4..=5).contains(&setup.k) || setup.n < 4 || t < 2 || t > setup.n || u_keys.len() != setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    let profile = GgmWrapProfile::for_threshold(t);
    let hdr_len = profile.header_bytes_for_rank(setup.k, setup.n);
    if env.ciphertext.len() < hdr_len + GGM_AEAD_TAG_BYTES {
        return Err(GgmEnvelopeError::Ciphertext);
    }
    env.reserved_slab_shows_no_token()?;
    let id = single_use_ticket_id(setup, env.epoch, env.slab_id, env.ticket_j);
    let domain = ggm_ticket_domain(
        setup,
        env.epoch,
        env.slab_id,
        env.ticket_j,
        t,
        profile,
        u_keys,
    );
    let (header, body) = env.ciphertext.split_at(hdr_len);
    if build_ggm_header(setup, &domain, &id, t, profile, u_keys, tape) != header {
        return Err(GgmEnvelopeError::Ciphertext);
    }
    let extra_aad = env.token_aad();
    let aead = ChaCha20Poly1305::new((&ggm_aead_key(&domain, &id, tape)).into());
    aead.decrypt(
        &Nonce::default(),
        Payload {
            msg: body,
            aad: &ggm_aad(&domain, &id, header, &extra_aad),
        },
    )
    .map_err(|_| GgmEnvelopeError::Ciphertext)
}

/// Threshold-open a [`SingleUseTicketEnvelope`] using `>= t` single-use GGM releases for
/// `(env.slab_id, env.ticket_j)`, returning `(tape, plaintext)` iff re-encryption matches byte-for-byte.
pub fn open_single_use_ticket(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    releases: &[Release],
) -> Result<([u8; GGM_TAPE_BYTES], Vec<u8>), GgmEnvelopeError> {
    if !(4..=5).contains(&setup.k) || setup.n < 4 || t < 2 || t > setup.n || u_keys.len() != setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    let profile = GgmWrapProfile::for_threshold(t);
    let hdr_len = profile.header_bytes_for_rank(setup.k, setup.n);
    if env.ciphertext.len() < hdr_len + GGM_AEAD_TAG_BYTES {
        return Err(GgmEnvelopeError::Ciphertext);
    }
    env.reserved_slab_shows_no_token()?;

    let mut seen = vec![false; setup.n];
    let mut keys = Vec::with_capacity(t);
    for rel in releases {
        if rel.member >= setup.n {
            return Err(GgmEnvelopeError::InvalidRelease(rel.member));
        }
        if seen[rel.member] {
            return Err(GgmEnvelopeError::DuplicateMember(rel.member));
        }
        let z = check_release_against_u(setup, &u_keys[rel.member], rel)
            .map_err(|_| GgmEnvelopeError::InvalidRelease(rel.member))?;
        seen[rel.member] = true;
        if keys.len() < t {
            keys.push((rel.member, z));
        }
    }
    if keys.len() < t {
        return Err(GgmEnvelopeError::TooFewReleases {
            got: keys.len(),
            need: t,
        });
    }

    let id = single_use_ticket_id(setup, env.epoch, env.slab_id, env.ticket_j);
    let domain = ggm_ticket_domain(
        setup,
        env.epoch,
        env.slab_id,
        env.ticket_j,
        t,
        profile,
        u_keys,
    );
    let header = &env.ciphertext[..hdr_len];
    let c1_bytes = (setup.k * D * GGM_SHARED_C1_BITS) / 8;
    let (raw_c1, wraps) = header.split_at(c1_bytes);
    let q = setup.ring.q;
    let c1 = vectors(
        unpack(raw_c1, GGM_SHARED_C1_BITS).map(|x| decompress(x, q, GGM_SHARED_C1_BITS)),
        setup.k,
    );

    let width = match profile {
        GgmWrapProfile::Compact10 => 1usize,
        GgmWrapProfile::SmallCommittee24 => 8usize,
    };
    let step = profile.wrap_bytes();
    let mut xs = Vec::with_capacity(t);
    let mut shares = vec![0u16; width * t];
    for ((i, z), share) in keys.iter().zip(shares.chunks_exact_mut(width)) {
        xs.push((*i + 1) as u16);
        let start = *i * step;
        let dot = adaptive::inner_stride4(&c1, z);
        let (hint_bytes, masked) = wraps[start..start + step]
            .split_first_chunk::<{ adaptive::COMPACT_HINT_BYTES }>()
            .expect("wrap bytes");
        let r_seed = adaptive::reconcile_open_64(&dot, hint_bytes, q);
        match profile {
            GgmWrapProfile::Compact10 => {
                let mask = adaptive::rom_compact_wrap_mask(&domain, &id, *i, &r_seed);
                share[0] = u16::from_le_bytes([masked[0], masked[1]]) ^ mask;
            }
            GgmWrapProfile::SmallCommittee24 => {
                let mask = small24_wrap_mask(&domain, &id, *i, &r_seed);
                for lane in 0..8 {
                    let lo = masked[2 * lane] ^ mask[2 * lane];
                    let hi = masked[2 * lane + 1] ^ mask[2 * lane + 1];
                    share[lane] = u16::from_le_bytes([lo, hi]);
                }
            }
        }
    }

    let targets: Vec<u16> = (1..=t).map(|i| (setup.n + i) as u16).collect();
    let recovered_u16 = interpolate(&xs, &shares, &targets, width);
    let recovered_bytes: Vec<u8> = recovered_u16.into_iter().flat_map(u16::to_le_bytes).collect();
    let tape: [u8; GGM_TAPE_BYTES] = match profile {
        GgmWrapProfile::Compact10 => recovered_bytes[..32].try_into().unwrap(),
        GgmWrapProfile::SmallCommittee24 => {
            let seed16: [u8; 16] = recovered_bytes[..16].try_into().unwrap();
            expand_tape_from_seed16(&domain, &id, &seed16)
        }
    };
    let pt = reopen_single_use_ticket(setup, t, u_keys, env, &tape)?;
    Ok((tape, pt))
}

/// Whether `env` is what the vault's path takes as the entry that the vault's log numbers `l1_seal_seq`: of this epoch,
/// sealed to that ticket of the vault's slab, among the `window` tickets whose columns the seats committed, showing no
/// token, and no shorter than an envelope to these seats is (`PanZk.Zkvm.TicketlessL1Seal.l1Accepts`). Nobody's leave is
/// asked. The log gives a number to one entry, so two entries that pass are of two tickets
/// (`l1_monotonic_log_assigns_unique_single_use_column`).
pub fn verify_l1_forced_envelope(
    setup: &Setup,
    epoch: u64,
    l1_seal_seq: u32,
    t: usize,
    window: u32,
    env: &SingleUseTicketEnvelope,
) -> Result<(), GgmEnvelopeError> {
    if !(4..=5).contains(&setup.k) || setup.n < 4 || t < 2 || t > setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    if env.slab_id != L1_FORCED_SLAB_ID {
        return Err(GgmEnvelopeError::NotL1ForcedSlab { slab_id: env.slab_id });
    }
    env.reserved_slab_shows_no_token()?;
    if env.epoch != epoch {
        return Err(GgmEnvelopeError::L1ForcedEpochMismatch { expected: epoch, got: env.epoch });
    }
    if env.ticket_j != l1_seal_seq {
        return Err(GgmEnvelopeError::L1ForcedSeqMismatch { expected: l1_seal_seq, got: env.ticket_j });
    }
    if l1_seal_seq >= window {
        return Err(GgmEnvelopeError::TicketOutOfSlabRange { ticket_j: l1_seal_seq, tickets_per_slab: window });
    }
    let hdr_len = GgmWrapProfile::for_threshold(t).header_bytes_for_rank(setup.k, setup.n);
    if env.ciphertext.len() < hdr_len + GGM_AEAD_TAG_BYTES {
        return Err(GgmEnvelopeError::Ciphertext);
    }
    Ok(())
}

/// Open the entry that the vault's log numbers `l1_seal_seq` with `t` of the seats' releases of that ticket
/// ([`GgmTicketMaster::release_and_puncture`] of `(L1_FORCED_SLAB_ID, l1_seal_seq)`, which a seat gives once).
pub fn open_l1_forced_envelope(
    setup: &Setup,
    epoch: u64,
    l1_seal_seq: u32,
    t: usize,
    window: u32,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    releases: &[Release],
) -> Result<([u8; GGM_TAPE_BYTES], Vec<u8>), GgmEnvelopeError> {
    verify_l1_forced_envelope(setup, epoch, l1_seal_seq, t, window, env)?;
    open_single_use_ticket(setup, t, u_keys, env, releases)
}

// ============================================================================
// 3. Chaumian Blinded Pre-Fetched Ticket Token (RFC 9497 Ristretto255 VOPRF)
// ============================================================================

/// Anonymous pre-fetched slab admission token (`0 ms` click latency, unlinking reservation payer
/// from encrypted submission via Ristretto255 Chaum–Pedersen DLEQ VOPRF blinding).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreFetchedTicket {
    pub epoch: u64,
    pub slab_id: u32,
    /// Unlinkable random 256-bit serial chosen privately by the client before blinding.
    pub serial: [u8; 32],
    /// Unblinded Ristretto255 VOPRF evaluation `W = k * H_group(epoch, slab_id, serial)` (`32 B`).
    pub voprf_evaluation: [u8; 32],
}

/// Alias matching node wire naming (`BlindTicketToken == PreFetchedTicket`).
pub type BlindTicketToken = PreFetchedTicket;

impl PreFetchedTicket {
    pub const WIRE_BYTES: usize = 8 + 8 + 4 + 32 + 32;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(b"GGMTKT01");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.slab_id.to_le_bytes());
        out.extend_from_slice(&self.serial);
        out.extend_from_slice(&self.voprf_evaluation);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, GgmEnvelopeError> {
        if bytes.len() != Self::WIRE_BYTES || &bytes[..8] != b"GGMTKT01" {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let epoch = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let slab_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        if slab_id == L1_FORCED_SLAB_ID {
            return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
        }
        let serial: [u8; 32] = bytes[20..52].try_into().unwrap();
        let voprf_evaluation: [u8; 32] = bytes[52..84].try_into().unwrap();
        Ok(Self {
            epoch,
            slab_id,
            serial,
            voprf_evaluation,
        })
    }
}

/// Replay-prevention nullifier set of redeemed [`PreFetchedTicket::serial`]s per `(epoch, slab_id)`.
#[derive(Clone, Debug, Default)]
pub struct SpentTicketSerialSet {
    spent: BTreeSet<(u64, u32, [u8; 32])>,
}

impl SpentTicketSerialSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_spent(&self, epoch: u64, slab_id: u32, serial: &[u8; 32]) -> bool {
        self.spent.contains(&(epoch, slab_id, *serial))
    }

    pub fn len(&self) -> usize {
        self.spent.len()
    }

    pub fn is_empty(&self) -> bool {
        self.spent.is_empty()
    }
}

#[cfg(feature = "full")]
pub mod chaumian_voprf {
    use curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT,
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
    };
    use zeroize::Zeroize;

    use super::{GgmEnvelopeError, L1_FORCED_SLAB_ID, PreFetchedTicket, SpentTicketSerialSet, read, xof};

    /// Public verification key `Y = k * G` of the Chaumian ticket mint (`32 B` Ristretto255).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct TicketMintPubkey(pub [u8; 32]);

    /// Secret scalar `k` of the Chaumian ticket mint.
    pub struct TicketMintKeypair {
        sk: Scalar,
        pub pk: TicketMintPubkey,
    }

    impl Drop for TicketMintKeypair {
        fn drop(&mut self) {
            self.sk.zeroize();
        }
    }

    /// Blinded reservation request sent when paying the anti-DoS reservation fee (`44 B`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct BlindTicketRequest {
        pub epoch: u64,
        pub slab_id: u32,
        /// `B = r * H_group(epoch, slab_id, serial)` (`32 B` compressed Ristretto255).
        pub blinded_point: [u8; 32],
    }

    /// Mint's blind evaluation `Z = k * B` + Chaum–Pedersen DLEQ proof `(c, s)` (`96 B`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct BlindTicketResponse {
        pub evaluated_point: [u8; 32],
        pub dleq_c: [u8; 32],
        pub dleq_s: [u8; 32],
    }

    /// Client's private blinding state held until unblinding into [`PreFetchedTicket`].
    pub struct BlindTicketClientState {
        epoch: u64,
        slab_id: u32,
        serial: [u8; 32],
        r_inv: Scalar,
        blinded_point: [u8; 32],
    }

    impl Drop for BlindTicketClientState {
        fn drop(&mut self) {
            self.serial.zeroize();
            self.r_inv.zeroize();
        }
    }

    fn hash_to_ristretto(epoch: u64, slab_id: u32, serial: &[u8; 32]) -> RistrettoPoint {
        let wide: [u8; 64] = read(&mut xof(&[
            b"ssq/ggm-ticket/voprf-h2c/v1",
            &epoch.to_le_bytes(),
            &slab_id.to_le_bytes(),
            serial,
        ]));
        RistrettoPoint::from_uniform_bytes(&wide)
    }

    fn nonzero_scalar_from_seed(domain: &[u8], seed: &[u8; 32]) -> Scalar {
        let mut ctr = 0u32;
        loop {
            let wide: [u8; 64] = read(&mut xof(&[domain, seed, &ctr.to_le_bytes()]));
            let s = Scalar::from_bytes_mod_order_wide(&wide);
            if s != Scalar::ZERO {
                return s;
            }
            ctr += 1;
        }
    }

    fn dleq_challenge(
        pk_bytes: &[u8; 32],
        b_bytes: &[u8; 32],
        z_bytes: &[u8; 32],
        a1_bytes: &[u8; 32],
        a2_bytes: &[u8; 32],
    ) -> Scalar {
        let wide: [u8; 64] = read(&mut xof(&[
            b"ssq/ggm-ticket/voprf-dleq/v1",
            pk_bytes,
            b_bytes,
            z_bytes,
            a1_bytes,
            a2_bytes,
        ]));
        Scalar::from_bytes_mod_order_wide(&wide)
    }

    impl TicketMintKeypair {
        pub fn from_seed(seed: &[u8; 32]) -> Self {
            let sk = nonzero_scalar_from_seed(b"ssq/ggm-ticket/mint-sk/v1", seed);
            let pk = TicketMintPubkey((sk * RISTRETTO_BASEPOINT_POINT).compress().to_bytes());
            Self { sk, pk }
        }

        /// Blindly evaluate `Z = k * B` and attach a deterministic Chaum–Pedersen DLEQ proof
        /// proving `log_G(Y) == log_B(Z)` so a malicious mint cannot Partition/Tag users.
        pub fn issue_blind_ticket(
            &self,
            req: &BlindTicketRequest,
            nonce_seed: &[u8; 32],
        ) -> Result<BlindTicketResponse, GgmEnvelopeError> {
            if req.slab_id == L1_FORCED_SLAB_ID {
                return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
            }
            let b_pt = CompressedRistretto(req.blinded_point)
                .decompress()
                .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;
            if b_pt == RistrettoPoint::default() {
                return Err(GgmEnvelopeError::BlindTokenInvalid);
            }
            let z_pt = self.sk * b_pt;
            let z_bytes = z_pt.compress().to_bytes();

            let mut dleq_seed: [u8; 32] = read(&mut xof(&[
                b"ssq/ggm-ticket/dleq-nonce/v1",
                nonce_seed,
                &req.blinded_point,
            ]));
            let t = nonzero_scalar_from_seed(b"ssq/ggm-ticket/dleq-k/v1", &dleq_seed);
            dleq_seed.zeroize();

            let a1 = (t * RISTRETTO_BASEPOINT_POINT).compress().to_bytes();
            let a2 = (t * b_pt).compress().to_bytes();
            let c = dleq_challenge(&self.pk.0, &req.blinded_point, &z_bytes, &a1, &a2);
            let s = t - c * self.sk;
            Ok(BlindTicketResponse {
                evaluated_point: z_bytes,
                dleq_c: c.to_bytes(),
                dleq_s: s.to_bytes(),
            })
        }

        /// Verify an unblinded [`PreFetchedTicket`] (`W == k * H_group(epoch, slab_id, serial)`)
        /// and atomically record `serial` in `spent` so no paid ticket can be replayed.
        pub fn verify_and_redeem(
            &self,
            epoch: u64,
            slab_id: u32,
            token: &PreFetchedTicket,
            spent: &mut SpentTicketSerialSet,
        ) -> Result<(), GgmEnvelopeError> {
            if slab_id == L1_FORCED_SLAB_ID || token.slab_id == L1_FORCED_SLAB_ID {
                return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
            }
            if token.epoch != epoch || token.slab_id != slab_id {
                return Err(GgmEnvelopeError::BlindTokenSlabMismatch {
                    expected: slab_id,
                    got: token.slab_id,
                });
            }
            if spent.is_spent(epoch, slab_id, &token.serial) {
                return Err(GgmEnvelopeError::BlindTokenSerialReused(token.serial));
            }
            let t_pt = hash_to_ristretto(epoch, slab_id, &token.serial);
            let expected_w = (self.sk * t_pt).compress().to_bytes();
            if expected_w != token.voprf_evaluation {
                return Err(GgmEnvelopeError::BlindTokenInvalid);
            }
            spent.spent.insert((epoch, slab_id, token.serial));
            Ok(())
        }
    }

    /// Construct a blinded ticket reservation request (`B = r * H_group(epoch, slab_id, serial)`).
    pub fn create_blind_ticket_request(
        epoch: u64,
        slab_id: u32,
        serial: [u8; 32],
        blind_seed: &[u8; 32],
    ) -> (BlindTicketRequest, BlindTicketClientState) {
        let r = nonzero_scalar_from_seed(b"ssq/ggm-ticket/client-blind/v1", blind_seed);
        let t_pt = hash_to_ristretto(epoch, slab_id, &serial);
        let b_bytes = (r * t_pt).compress().to_bytes();
        let req = BlindTicketRequest {
            epoch,
            slab_id,
            blinded_point: b_bytes,
        };
        let st = BlindTicketClientState {
            epoch,
            slab_id,
            serial,
            r_inv: r.invert(),
            blinded_point: b_bytes,
        };
        (req, st)
    }

    /// Verify the mint's Chaum–Pedersen DLEQ proof and unblind `Z` into an unlinkable [`PreFetchedTicket`].
    pub fn finalize_blind_ticket(
        mint_pk: &TicketMintPubkey,
        client: BlindTicketClientState,
        resp: &BlindTicketResponse,
    ) -> Result<PreFetchedTicket, GgmEnvelopeError> {
        if client.slab_id == L1_FORCED_SLAB_ID {
            return Err(GgmEnvelopeError::ReservedL1ForcedSlab);
        }
        let y_pt = CompressedRistretto(mint_pk.0)
            .decompress()
            .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;
        let b_pt = CompressedRistretto(client.blinded_point)
            .decompress()
            .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;
        let z_pt = CompressedRistretto(resp.evaluated_point)
            .decompress()
            .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;
        let c = Option::<Scalar>::from(Scalar::from_canonical_bytes(resp.dleq_c))
            .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;
        let s = Option::<Scalar>::from(Scalar::from_canonical_bytes(resp.dleq_s))
            .ok_or(GgmEnvelopeError::BlindTokenInvalid)?;

        let a1 = (s * RISTRETTO_BASEPOINT_POINT + c * y_pt).compress().to_bytes();
        let a2 = (s * b_pt + c * z_pt).compress().to_bytes();
        let expected_c = dleq_challenge(
            &mint_pk.0,
            &client.blinded_point,
            &resp.evaluated_point,
            &a1,
            &a2,
        );
        if c != expected_c {
            return Err(GgmEnvelopeError::BlindTokenInvalid);
        }

        let w_bytes = (client.r_inv * z_pt).compress().to_bytes();
        Ok(PreFetchedTicket {
            epoch: client.epoch,
            slab_id: client.slab_id,
            serial: client.serial,
            voprf_evaluation: w_bytes,
        })
    }
}

// ============================================================================
// 4. Operator + TEE Silicon Failure-Domain Cap (`PreDecryptSketch` + `tee-verify`)
// ============================================================================

/// Hardware TEE enclave silicon family (`1:1` with `tee_verify_core::TeeVendor` and
/// `Hfhss.PreDecryptSketch.SiliconVendor`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SeatTeeVendor {
    AmdSevSnp = 1,
    IntelTdx = 2,
    AwsNitro = 3,
}

impl SeatTeeVendor {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::AmdSevSnp),
            2 => Some(Self::IntelTdx),
            3 => Some(Self::AwsNitro),
            _ => None,
        }
    }
}

#[cfg(feature = "full")]
impl From<tee_verify_core::TeeVendor> for SeatTeeVendor {
    fn from(v: tee_verify_core::TeeVendor) -> Self {
        match v {
            tee_verify_core::TeeVendor::AmdSevSnp => Self::AmdSevSnp,
            tee_verify_core::TeeVendor::IntelTdx => Self::IntelTdx,
            tee_verify_core::TeeVendor::AwsNitro => Self::AwsNitro,
        }
    }
}

#[cfg(feature = "full")]
impl From<SeatTeeVendor> for tee_verify_core::TeeVendor {
    fn from(v: SeatTeeVendor) -> Self {
        match v {
            SeatTeeVendor::AmdSevSnp => Self::AmdSevSnp,
            SeatTeeVendor::IntelTdx => Self::IntelTdx,
            SeatTeeVendor::AwsNitro => Self::AwsNitro,
        }
    }
}

/// Failure-domain classification `(vendor, operator_id)` and share count of one registered seat.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeatFailureDomain {
    pub seat: u16,
    pub vendor: SeatTeeVendor,
    pub operator_id: [u8; 32],
    pub shares: u32,
}

/// Failure-domain cap policy enforcing `Hfhss.PreDecryptSketch.vendor_operator_domain_cap_survives_full_break`:
/// no single TEE vendor (`AMD SEV-SNP`, `Intel TDX`, `AWS Nitro`), no single operator/cloud, and no
/// `(vendor, operator)` pair may hold `>= threshold` shares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DomainCapPolicy {
    pub max_vendor_shares: u32,
    pub max_operator_shares: u32,
    pub max_pair_shares: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainCapSummary {
    pub total_shares: u32,
    pub max_observed_vendor: (SeatTeeVendor, u32),
    pub max_observed_operator_shares: u32,
    pub max_observed_pair_shares: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DomainCapError {
    InvalidPolicy { threshold: u32 },
    EmptyRoster,
    DuplicateSeat(u16),
    ZeroSeatShares(u16),
    InsufficientTotalShares { total: u32, threshold: u32 },
    VendorCapExceeded {
        vendor: SeatTeeVendor,
        shares: u32,
        cap: u32,
    },
    OperatorCapExceeded {
        operator_id: [u8; 32],
        shares: u32,
        cap: u32,
    },
    PairDomainCapExceeded {
        vendor: SeatTeeVendor,
        operator_id: [u8; 32],
        shares: u32,
        cap: u32,
    },
    #[cfg(feature = "full")]
    HardwareAttestation(tee_verify_core::VerifyError),
    UnpinnedEnclaveMeasurement {
        vendor: SeatTeeVendor,
        measurement: [u8; 48],
    },
}

impl DomainCapPolicy {
    /// Strict production failure-domain cap for `threshold`:
    /// - any single TEE silicon vendor `< threshold` (`<= threshold - 1`, capped at `(2 * threshold) / 3` when `threshold >= 3`),
    /// - any single operator/cloud `<= (threshold - 1) / 2` (at least 3 operators to reach `t`),
    /// - any `(vendor, operator)` pair `<= (threshold - 1) / 2`.
    pub const fn strict_for_threshold(threshold: u32) -> Result<Self, DomainCapError> {
        if threshold < 2 {
            return Err(DomainCapError::InvalidPolicy { threshold });
        }
        let max_vendor = if threshold >= 3 {
            let two_thirds = (2 * threshold) / 3;
            if two_thirds < threshold {
                two_thirds
            } else {
                threshold - 1
            }
        } else {
            1
        };
        let half = (threshold - 1) / 2;
        let max_op = if half >= 1 { half } else { 1 };
        Ok(Self {
            max_vendor_shares: max_vendor,
            max_operator_shares: max_op,
            max_pair_shares: max_op,
        })
    }

    /// Verify that no single TEE vendor, no single cloud/operator, and no `(vendor, operator)` pair
    /// exceeds its cap or reaches `>= threshold` shares.
    pub fn verify_roster(
        &self,
        threshold: u32,
        seats: &[SeatFailureDomain],
    ) -> Result<DomainCapSummary, DomainCapError> {
        if threshold == 0
            || self.max_vendor_shares >= threshold
            || self.max_operator_shares >= threshold
            || self.max_pair_shares >= threshold
        {
            return Err(DomainCapError::InvalidPolicy { threshold });
        }
        if seats.is_empty() {
            return Err(DomainCapError::EmptyRoster);
        }

        let mut seen_seats = BTreeSet::new();
        let mut by_vendor: BTreeMap<SeatTeeVendor, u32> = BTreeMap::new();
        let mut by_operator: BTreeMap<[u8; 32], u32> = BTreeMap::new();
        let mut by_pair: BTreeMap<(SeatTeeVendor, [u8; 32]), u32> = BTreeMap::new();
        let mut total_shares = 0u32;

        for s in seats {
            if !seen_seats.insert(s.seat) {
                return Err(DomainCapError::DuplicateSeat(s.seat));
            }
            if s.shares == 0 {
                return Err(DomainCapError::ZeroSeatShares(s.seat));
            }
            total_shares = total_shares.saturating_add(s.shares);

            let vc = by_vendor.entry(s.vendor).or_insert(0);
            *vc = vc.saturating_add(s.shares);
            if *vc > self.max_vendor_shares {
                return Err(DomainCapError::VendorCapExceeded {
                    vendor: s.vendor,
                    shares: *vc,
                    cap: self.max_vendor_shares,
                });
            }

            let oc = by_operator.entry(s.operator_id).or_insert(0);
            *oc = oc.saturating_add(s.shares);
            if *oc > self.max_operator_shares {
                return Err(DomainCapError::OperatorCapExceeded {
                    operator_id: s.operator_id,
                    shares: *oc,
                    cap: self.max_operator_shares,
                });
            }

            let pc = by_pair.entry((s.vendor, s.operator_id)).or_insert(0);
            *pc = pc.saturating_add(s.shares);
            if *pc > self.max_pair_shares {
                return Err(DomainCapError::PairDomainCapExceeded {
                    vendor: s.vendor,
                    operator_id: s.operator_id,
                    shares: *pc,
                    cap: self.max_pair_shares,
                });
            }
        }

        if total_shares < threshold {
            return Err(DomainCapError::InsufficientTotalShares {
                total: total_shares,
                threshold,
            });
        }

        let max_observed_vendor = by_vendor
            .into_iter()
            .max_by_key(|&(_, v)| v)
            .unwrap_or((SeatTeeVendor::AmdSevSnp, 0));
        let max_observed_operator_shares = by_operator.values().copied().max().unwrap_or(0);
        let max_observed_pair_shares = by_pair.values().copied().max().unwrap_or(0);

        Ok(DomainCapSummary {
            total_shares,
            max_observed_vendor,
            max_observed_operator_shares,
            max_observed_pair_shares,
        })
    }
}

/// Exact 64-byte hardware enclave `REPORT_DATA` / Nitro `user_data` binding a seat's TEE quote to
/// `(setup_domain, epoch, seat, operator_id, slab_root)`.
pub fn seat_attestation_report_data(
    setup_domain: &Hash,
    epoch: u64,
    seat: u16,
    operator_id: &[u8; 32],
    slab_root: &Hash,
) -> [u8; 64] {
    read(&mut xof(&[
        b"ssq/ggm-ticket/tee-report-data/v1",
        setup_domain,
        &epoch.to_le_bytes(),
        &seat.to_le_bytes(),
        operator_id,
        slab_root,
    ]))
}

/// Verified hardware-attested seat registration produced by [`verify_seat_hardware_attestation`].
#[cfg(feature = "full")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttestedSeatRegistration {
    pub domain: SeatFailureDomain,
    pub measurement: [u8; 48],
    pub slab_root: Hash,
}

/// Verify a seat's native AMD SEV-SNP, Intel TDX, or AWS Nitro hardware attestation quote via
/// [`tee_verify_core::verify_evidence_with_policy`], enforcing both 64-byte `report_data` binding
/// to `(setup_domain, epoch, seat, operator_id, slab_root)` and pinned enclave measurements.
#[cfg(feature = "full")]
pub fn verify_seat_hardware_attestation(
    setup_domain: &Hash,
    epoch: u64,
    seat: u16,
    operator_id: [u8; 32],
    shares: u32,
    slab_root: Hash,
    evidence: &tee_verify_core::Evidence,
    anchors: &tee_verify_core::TrustAnchors,
    time: tee_verify_core::VerifyTime,
    base_policy: &tee_verify_core::VerifyPolicy,
    pinned_measurements: &BTreeSet<(SeatTeeVendor, [u8; 48])>,
) -> Result<AttestedSeatRegistration, DomainCapError> {
    let expected_rd =
        seat_attestation_report_data(setup_domain, epoch, seat, &operator_id, &slab_root);
    let policy = base_policy.clone().with_expected_report_data(expected_rd);
    let verified = tee_verify_core::verify_evidence_with_policy(evidence, anchors, time, &policy)
        .map_err(DomainCapError::HardwareAttestation)?;
    let vendor = SeatTeeVendor::from(verified.vendor);
    if pinned_measurements.is_empty() || !pinned_measurements.contains(&(vendor, verified.measurement)) {
        return Err(DomainCapError::UnpinnedEnclaveMeasurement {
            vendor,
            measurement: verified.measurement,
        });
    }
    Ok(AttestedSeatRegistration {
        domain: SeatFailureDomain {
            seat,
            vendor,
            operator_id,
            shares,
        },
        measurement: verified.measurement,
        slab_root,
    })
}

// ============================================================================
// 5. Typed `SealedPayload` (Retiring Plaintext `ShieldedSwap` & Front-Running)
// ============================================================================

/// Leg of a multi-market combinatorial intent for `DarkLadder` / `ScoringDealer`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CombinatorialLeg {
    pub market_id: [u8; 32],
    pub outcome_or_bin: u32,
    pub signed_lots: i64,
    pub limit_price_q62: u64,
}

/// Typed confidential payload carried inside a silent `2.1–2.4 kB` single-use GGM envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SealedPayload {
    /// Multi-market combinatorial intent settled in-circuit by `ScoringDealer` / `DarkLadder`.
    CombinatorialIntent {
        escrow_note_cm: [u8; 32],
        max_total_debit: u64,
        min_fill_bps: u16,
        expiry_log_seq: u64,
        legs: Vec<CombinatorialLeg>,
    },
    /// Submitter-bound `.zolean` `(SLBC, SLRN)` Word64 supercompiler bounty submission
    /// (`ReifiedSkewRatchetCert`), binding `submitter_owner` so searchers cannot steal the proof.
    ZoleanSupercompilerBounty {
        bounty_account: [u8; 32],
        submitter_owner: [u8; 32],
        claimed_wcet_cycles: u64,
        slbc_bytes: Vec<u8>,
        slrn_bytes: Vec<u8>,
        ratchet_cert_bytes: Vec<u8>,
    },
    /// Keyless `SovereignAgent` (`Soonvar` × `FutamuraWordMembrane`) confidential inbox turn.
    SovereignAgentTurn {
        agent_key: [u8; 32],
        episode_nonce: u64,
        reply_encrypt_pk: [u8; 32],
        message_bytes: Vec<u8>,
    },
    /// Oblivious `@handle` naming registration / renewal claim preventing mempool name sniping.
    ObliviousHandleClaim {
        handle_commitment: [u8; 32],
        owner_root: [u8; 32],
        lease_epochs: u32,
        claim_witness: Vec<u8>,
    },
}

fn push_len_bytes(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

fn take_exact<'a>(cursor: &mut &'a [u8], n: usize) -> Result<&'a [u8], GgmEnvelopeError> {
    if cursor.len() < n {
        return Err(GgmEnvelopeError::MalformedWireBytes);
    }
    let (head, rest) = cursor.split_at(n);
    *cursor = rest;
    Ok(head)
}

fn take_len_vec(cursor: &mut &[u8]) -> Result<Vec<u8>, GgmEnvelopeError> {
    let n = u32::from_le_bytes(take_exact(cursor, 4)?.try_into().unwrap()) as usize;
    Ok(take_exact(cursor, n)?.to_vec())
}

impl SealedPayload {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"SSQPLD01");
        match self {
            Self::CombinatorialIntent {
                escrow_note_cm,
                max_total_debit,
                min_fill_bps,
                expiry_log_seq,
                legs,
            } => {
                out.push(1);
                out.extend_from_slice(escrow_note_cm);
                out.extend_from_slice(&max_total_debit.to_le_bytes());
                out.extend_from_slice(&min_fill_bps.to_le_bytes());
                out.extend_from_slice(&expiry_log_seq.to_le_bytes());
                out.extend_from_slice(&(legs.len() as u32).to_le_bytes());
                for leg in legs {
                    out.extend_from_slice(&leg.market_id);
                    out.extend_from_slice(&leg.outcome_or_bin.to_le_bytes());
                    out.extend_from_slice(&leg.signed_lots.to_le_bytes());
                    out.extend_from_slice(&leg.limit_price_q62.to_le_bytes());
                }
            }
            Self::ZoleanSupercompilerBounty {
                bounty_account,
                submitter_owner,
                claimed_wcet_cycles,
                slbc_bytes,
                slrn_bytes,
                ratchet_cert_bytes,
            } => {
                out.push(2);
                out.extend_from_slice(bounty_account);
                out.extend_from_slice(submitter_owner);
                out.extend_from_slice(&claimed_wcet_cycles.to_le_bytes());
                push_len_bytes(&mut out, slbc_bytes);
                push_len_bytes(&mut out, slrn_bytes);
                push_len_bytes(&mut out, ratchet_cert_bytes);
            }
            Self::SovereignAgentTurn {
                agent_key,
                episode_nonce,
                reply_encrypt_pk,
                message_bytes,
            } => {
                out.push(3);
                out.extend_from_slice(agent_key);
                out.extend_from_slice(&episode_nonce.to_le_bytes());
                out.extend_from_slice(reply_encrypt_pk);
                push_len_bytes(&mut out, message_bytes);
            }
            Self::ObliviousHandleClaim {
                handle_commitment,
                owner_root,
                lease_epochs,
                claim_witness,
            } => {
                out.push(4);
                out.extend_from_slice(handle_commitment);
                out.extend_from_slice(owner_root);
                out.extend_from_slice(&lease_epochs.to_le_bytes());
                push_len_bytes(&mut out, claim_witness);
            }
        }
        out
    }

    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, GgmEnvelopeError> {
        if take_exact(&mut bytes, 8)? != b"SSQPLD01" {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let tag = take_exact(&mut bytes, 1)?[0];
        let payload = match tag {
            1 => {
                let escrow_note_cm: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let max_total_debit =
                    u64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                let min_fill_bps =
                    u16::from_le_bytes(take_exact(&mut bytes, 2)?.try_into().unwrap());
                let expiry_log_seq =
                    u64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                let count =
                    u32::from_le_bytes(take_exact(&mut bytes, 4)?.try_into().unwrap()) as usize;
                if count > bytes.len() / 52 {
                    return Err(GgmEnvelopeError::MalformedWireBytes);
                }
                let mut legs = Vec::with_capacity(count);
                for _ in 0..count {
                    let market_id: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                    let outcome_or_bin =
                        u32::from_le_bytes(take_exact(&mut bytes, 4)?.try_into().unwrap());
                    let signed_lots =
                        i64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                    let limit_price_q62 =
                        u64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                    legs.push(CombinatorialLeg {
                        market_id,
                        outcome_or_bin,
                        signed_lots,
                        limit_price_q62,
                    });
                }
                Self::CombinatorialIntent {
                    escrow_note_cm,
                    max_total_debit,
                    min_fill_bps,
                    expiry_log_seq,
                    legs,
                }
            }
            2 => {
                let bounty_account: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let submitter_owner: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let claimed_wcet_cycles =
                    u64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                let slbc_bytes = take_len_vec(&mut bytes)?;
                let slrn_bytes = take_len_vec(&mut bytes)?;
                let ratchet_cert_bytes = take_len_vec(&mut bytes)?;
                Self::ZoleanSupercompilerBounty {
                    bounty_account,
                    submitter_owner,
                    claimed_wcet_cycles,
                    slbc_bytes,
                    slrn_bytes,
                    ratchet_cert_bytes,
                }
            }
            3 => {
                let agent_key: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let episode_nonce =
                    u64::from_le_bytes(take_exact(&mut bytes, 8)?.try_into().unwrap());
                let reply_encrypt_pk: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let message_bytes = take_len_vec(&mut bytes)?;
                Self::SovereignAgentTurn {
                    agent_key,
                    episode_nonce,
                    reply_encrypt_pk,
                    message_bytes,
                }
            }
            4 => {
                let handle_commitment: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let owner_root: [u8; 32] = take_exact(&mut bytes, 32)?.try_into().unwrap();
                let lease_epochs =
                    u32::from_le_bytes(take_exact(&mut bytes, 4)?.try_into().unwrap());
                let claim_witness = take_len_vec(&mut bytes)?;
                Self::ObliviousHandleClaim {
                    handle_commitment,
                    owner_root,
                    lease_epochs,
                    claim_witness,
                }
            }
            _ => return Err(GgmEnvelopeError::MalformedWireBytes),
        };
        if !bytes.is_empty() {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        Ok(payload)
    }
}

// ============================================================================
// 6. Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ggm_single_use_envelopes_work_at_n4_n27_2062b_and_n64_2432b_with_strict_leave_out_secrecy() {
        // Exact header byte targets from Lock C.2:
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(4, 3), 1_888);
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(27, 19), 2_062);
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(64, 43), 2_432);

        for (n, t) in [(4usize, 3usize), (27, 19), (64, 43)] {
            let setup = Setup::new_single_use([0x51; 32], n).unwrap();
            let epoch = 7u64;
            let slab_id = 3u32;
            let tickets_per_slab = 8u32;

            let mut masters: Vec<GgmTicketMaster> = (0..n)
                .map(|i| {
                    let mut s = [0u8; 32];
                    s[0] = i as u8;
                    s[1] = n as u8;
                    GgmTicketMaster::from_seed(i, epoch, s)
                })
                .collect();
            let trees: Vec<TicketSlabTree> = masters
                .iter()
                .map(|m| m.build_slab_tree(&setup, slab_id, tickets_per_slab).unwrap())
                .collect();
            let slab_roots: Vec<Hash> = trees.iter().map(TicketSlabTree::root).collect();

            // Ticket 2 is included in the batch; Ticket 5 is excluded/censored!
            let cols_included: Vec<_> = trees.iter().map(|tr| tr.open_column(2).unwrap()).collect();
            let cols_excluded: Vec<_> = trees.iter().map(|tr| tr.open_column(5).unwrap()).collect();
            let u_included = verify_all_ticket_columns(
                &setup,
                epoch,
                slab_id,
                2,
                tickets_per_slab,
                &slab_roots,
                &cols_included,
            )
            .unwrap();
            let u_excluded = verify_all_ticket_columns(
                &setup,
                epoch,
                slab_id,
                5,
                tickets_per_slab,
                &slab_roots,
                &cols_excluded,
            )
            .unwrap();

            let bounty = SealedPayload::ZoleanSupercompilerBounty {
                bounty_account: [0xA1; 32],
                submitter_owner: [0xB2; 32],
                claimed_wcet_cycles: 4_096,
                slbc_bytes: vec![1, 2, 3, 4],
                slrn_bytes: vec![5, 6, 7],
                ratchet_cert_bytes: vec![8, 9],
            };
            let pt_bytes = bounty.to_bytes();
            let (env_inc, tape_inc) = seal_single_use_ticket(
                &setup,
                epoch,
                slab_id,
                2,
                t,
                &u_included,
                None,
                &pt_bytes,
                &[0x77; 32],
            )
            .unwrap();
            let (env_exc, _tape_exc) = seal_single_use_ticket(
                &setup,
                epoch,
                slab_id,
                5,
                t,
                &u_excluded,
                None,
                b"excluded secret order",
                &[0x88; 32],
            )
            .unwrap();

            assert_eq!(
                env_inc.ciphertext.len(),
                SingleUseTicketEnvelope::header_bytes_for(n, t) + GGM_AEAD_TAG_BYTES + pt_bytes.len()
            );
            assert_eq!(
                SingleUseTicketEnvelope::from_bytes(&env_inc.to_bytes()).unwrap(),
                env_inc
            );

            // Honest seats release & puncture Ticket 2, and puncture excluded Ticket 5 without releasing!
            let f = n - t; // corrupt minority
            let mut inc_releases = Vec::with_capacity(n);
            let mut corrupt_exc_releases = Vec::with_capacity(f);
            for (i, m) in masters.iter_mut().enumerate() {
                inc_releases.push(m.release_and_puncture(&setup, slab_id, 2).unwrap().into_release());
                // Second release of Ticket 2 is impossible (punctured & zeroized!):
                assert_eq!(
                    m.release_and_puncture(&setup, slab_id, 2),
                    Err(GgmEnvelopeError::TicketAlreadyPunctured {
                        slab_id,
                        ticket_j: 2
                    })
                );
                if i < f {
                    // Corrupt seat tries to extract excluded Ticket 5's key:
                    corrupt_exc_releases
                        .push(m.release_and_puncture(&setup, slab_id, 5).unwrap().into_release());
                } else {
                    // Honest seat punctures excluded Ticket 5 without releasing!
                    assert!(m.puncture_excluded(slab_id, 5));
                    assert!(m.is_punctured(slab_id, 5));
                }
            }

            // Ticket 2 opens cleanly from any `t` honest/participating releases, and reopens without keys!
            let (rec_tape, rec_pt) =
                open_single_use_ticket(&setup, t, &u_included, &env_inc, &inc_releases[..t])
                    .unwrap();
            assert_eq!(rec_tape, tape_inc);
            assert_eq!(SealedPayload::from_bytes(&rec_pt).unwrap(), bounty);
            assert_eq!(
                reopen_single_use_ticket(&setup, t, &u_included, &env_inc, &rec_tape).unwrap(),
                pt_bytes
            );

            // Excluded Ticket 5 stays 100% sealed:
            // 1) Corrupt seats alone have `f < t` keys -> TooFewReleases!
            assert!(matches!(
                open_single_use_ticket(&setup, t, &u_excluded, &env_exc, &corrupt_exc_releases),
                Err(GgmEnvelopeError::TooFewReleases { .. })
            ));
            // 2) Feeding Ticket 2's released keys against excluded Ticket 5's columns is rejected
            //    by `A^T x_{i,2} != u_{i,5}` -> InvalidRelease!
            let mut mixed = corrupt_exc_releases;
            mixed.extend_from_slice(&inc_releases[f..]);
            assert!(matches!(
                open_single_use_ticket(&setup, t, &u_excluded, &env_exc, &mixed),
                Err(GgmEnvelopeError::InvalidRelease(_))
            ));
        }
    }

    #[cfg(feature = "full")]
    #[test]
    fn chaumian_voprf_prefetched_ticket_and_all_sealed_payloads_roundtrip() {
        use super::chaumian_voprf::{
            TicketMintKeypair, create_blind_ticket_request, finalize_blind_ticket,
        };

        let mint = TicketMintKeypair::from_seed(&[0xC1; 32]);
        let (req, client_st) = create_blind_ticket_request(12, 4, [0xFA; 32], &[0x91; 32]);
        let resp = mint.issue_blind_ticket(&req, &[0x92; 32]).unwrap();

        // Tampering with DLEQ proof is caught by the client before unblinding!
        let mut bad_resp = resp;
        bad_resp.dleq_s[0] ^= 1;
        let (_, client_st_bad) = create_blind_ticket_request(12, 4, [0xFA; 32], &[0x91; 32]);
        assert_eq!(
            finalize_blind_ticket(&mint.pk, client_st_bad, &bad_resp),
            Err(GgmEnvelopeError::BlindTokenInvalid)
        );

        let token = finalize_blind_ticket(&mint.pk, client_st, &resp).unwrap();
        assert_eq!(
            PreFetchedTicket::from_bytes(&token.to_bytes()).unwrap(),
            token
        );

        let mut spent = SpentTicketSerialSet::new();
        mint.verify_and_redeem(12, 4, &token, &mut spent).unwrap();
        // Replaying the same unblinded serial is rejected!
        assert_eq!(
            mint.verify_and_redeem(12, 4, &token, &mut spent),
            Err(GgmEnvelopeError::BlindTokenSerialReused([0xFA; 32]))
        );

        // Verify round-trip of all four SealedPayload variants
        let payloads = [
            SealedPayload::CombinatorialIntent {
                escrow_note_cm: [1; 32],
                max_total_debit: 500_000,
                min_fill_bps: 10_000,
                expiry_log_seq: 99,
                legs: vec![
                    CombinatorialLeg {
                        market_id: [2; 32],
                        outcome_or_bin: 0,
                        signed_lots: 100,
                        limit_price_q62: 1 << 61,
                    },
                    CombinatorialLeg {
                        market_id: [3; 32],
                        outcome_or_bin: 1,
                        signed_lots: -100,
                        limit_price_q62: 1 << 61,
                    },
                ],
            },
            SealedPayload::ZoleanSupercompilerBounty {
                bounty_account: [4; 32],
                submitter_owner: [5; 32],
                claimed_wcet_cycles: 1_024,
                slbc_bytes: vec![0xAA; 16],
                slrn_bytes: vec![0xBB; 12],
                ratchet_cert_bytes: vec![0xCC; 24],
            },
            SealedPayload::SovereignAgentTurn {
                agent_key: [6; 32],
                episode_nonce: 77,
                reply_encrypt_pk: [7; 32],
                message_bytes: b"hello sovereign mind".to_vec(),
            },
            SealedPayload::ObliviousHandleClaim {
                handle_commitment: [8; 32],
                owner_root: [9; 32],
                lease_epochs: 12,
                claim_witness: vec![0xDD; 32],
            },
        ];
        for p in payloads {
            assert_eq!(SealedPayload::from_bytes(&p.to_bytes()).unwrap(), p);
        }
    }

    #[test]
    fn domain_cap_policy_rejects_vendor_and_operator_monopolies() {
        // N = 9 seats, threshold = 7: strict policy caps vendor <= 4, operator <= 3, pair <= 3.
        let policy = DomainCapPolicy::strict_for_threshold(7).unwrap();
        assert_eq!(policy.max_vendor_shares, 4);
        assert_eq!(policy.max_operator_shares, 3);

        let vendors = [
            SeatTeeVendor::AmdSevSnp,
            SeatTeeVendor::IntelTdx,
            SeatTeeVendor::AwsNitro,
        ];
        // Diverse 3x3 grid (3 vendors x 3 independent operators, 1 share each): passes!
        let diverse: Vec<SeatFailureDomain> = (0..9u16)
            .map(|i| {
                let mut op = [0u8; 32];
                op[0] = ((i / 3) + 1) as u8;
                SeatFailureDomain {
                    seat: i,
                    vendor: vendors[(i % 3) as usize],
                    operator_id: op,
                    shares: 1,
                }
            })
            .collect();
        let summary = policy.verify_roster(7, &diverse).unwrap();
        assert_eq!(summary.total_shares, 9);
        assert_eq!(summary.max_observed_vendor.1, 3);
        assert_eq!(summary.max_observed_operator_shares, 3);
        assert_eq!(summary.max_observed_pair_shares, 1);

        // Put 5 seats on Intel TDX -> rejected with VendorCapExceeded!
        let mut monoculture = diverse.clone();
        monoculture[0].vendor = SeatTeeVendor::IntelTdx;
        monoculture[2].vendor = SeatTeeVendor::IntelTdx;
        assert!(matches!(
            policy.verify_roster(7, &monoculture),
            Err(DomainCapError::VendorCapExceeded {
                vendor: SeatTeeVendor::IntelTdx,
                ..
            })
        ));

        // Put 4 seats under operator 1 across diverse vendors -> rejected with OperatorCapExceeded!
        let mut cloud_cartel = diverse;
        cloud_cartel[3].operator_id = cloud_cartel[0].operator_id;
        assert!(matches!(
            policy.verify_roster(7, &cloud_cartel),
            Err(DomainCapError::OperatorCapExceeded { .. })
        ));
    }

    /// A committee's seats, and the columns of the vault's slab that they committed.
    fn l1_forced_committee(n: usize, epoch: u64, window: u32) -> (Setup, Vec<GgmTicketMaster>, Vec<TicketSlabTree>, Vec<Hash>) {
        let setup = Setup::new_single_use([0x51; 32], n).unwrap();
        let masters: Vec<GgmTicketMaster> = (0..n)
            .map(|i| {
                let mut s = [0x1F; 32];
                s[0] = i as u8;
                s[1] = n as u8;
                GgmTicketMaster::from_seed(i, epoch, s)
            })
            .collect();
        let trees: Vec<TicketSlabTree> =
            masters.iter().map(|m| m.build_slab_tree(&setup, L1_FORCED_SLAB_ID, window).unwrap()).collect();
        let roots = trees.iter().map(TicketSlabTree::root).collect();
        (setup, masters, trees, roots)
    }

    /// The seats' columns of the ticket `seq` of the vault's slab, checked against the committed roots.
    fn l1_forced_columns(setup: &Setup, epoch: u64, seq: u32, window: u32, trees: &[TicketSlabTree], roots: &[Hash]) -> Vec<Vector> {
        let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(seq).unwrap()).collect();
        verify_all_ticket_columns(setup, epoch, L1_FORCED_SLAB_ID, seq, window, roots, &cols).unwrap()
    }

    #[test]
    fn l1_forced_seq_seals_and_opens_with_no_blind_ticket_token() {
        let (epoch, window, seq) = (7u64, 8u32, 5u32);
        for (n, t) in [(4usize, 3usize), (27, 19), (64, 43)] {
            let (setup, mut masters, trees, roots) = l1_forced_committee(n, epoch, window);
            let u = l1_forced_columns(&setup, epoch, seq, window, &trees, &roots);
            let order = SealedPayload::CombinatorialIntent {
                escrow_note_cm: [1; 32],
                max_total_debit: 500_000,
                min_fill_bps: 10_000,
                expiry_log_seq: 99,
                legs: vec![CombinatorialLeg { market_id: [2; 32], outcome_or_bin: 0, signed_lots: 100, limit_price_q62: 1 << 61 }],
            }
            .to_bytes();

            // The sender holds no token and asks nobody: the number and the columns are read from the vault.
            let (env, tape) = seal_for_l1_forced_seq(&setup, epoch, seq, t, &u, &order, &[0x77; 32]).unwrap();
            assert_eq!((env.slab_id, env.ticket_j, &env.blind_token), (L1_FORCED_SLAB_ID, seq, &None));
            let header = env.ciphertext.len() - GGM_AEAD_TAG_BYTES - order.len();
            assert_eq!(header, SingleUseTicketEnvelope::header_bytes_for(n, t));
            if (n, t) == (27, 19) {
                assert_eq!(header, 2_062);
            }
            assert_eq!(SingleUseTicketEnvelope::from_bytes(&env.to_bytes()).unwrap(), env);
            assert_eq!(verify_l1_forced_envelope(&setup, epoch, seq, t, window, &env), Ok(()));

            // Another number, another epoch, a number past the window, another slab.
            assert_eq!(
                verify_l1_forced_envelope(&setup, epoch, seq + 1, t, window, &env),
                Err(GgmEnvelopeError::L1ForcedSeqMismatch { expected: seq + 1, got: seq })
            );
            assert_eq!(
                verify_l1_forced_envelope(&setup, epoch + 1, seq, t, window, &env),
                Err(GgmEnvelopeError::L1ForcedEpochMismatch { expected: epoch + 1, got: epoch })
            );
            assert_eq!(
                verify_l1_forced_envelope(&setup, epoch, seq, t, seq, &env),
                Err(GgmEnvelopeError::TicketOutOfSlabRange { ticket_j: seq, tickets_per_slab: seq })
            );
            let mut elsewhere = env.clone();
            elsewhere.slab_id = 3;
            assert_eq!(
                verify_l1_forced_envelope(&setup, epoch, seq, t, window, &elsewhere),
                Err(GgmEnvelopeError::NotL1ForcedSlab { slab_id: 3 })
            );

            // Any `t` seats open it, each releasing the ticket of that number; one fewer do not.
            let releases: Vec<Release> = masters
                .iter_mut()
                .skip(n - t)
                .map(|m| m.release_and_puncture(&setup, L1_FORCED_SLAB_ID, seq).unwrap().into_release())
                .collect();
            let (got_tape, got) = open_l1_forced_envelope(&setup, epoch, seq, t, window, &u, &env, &releases).unwrap();
            assert_eq!((got_tape, &got), (tape, &order));
            assert_eq!(reopen_single_use_ticket(&setup, t, &u, &env, &tape).unwrap(), order);
            assert!(matches!(
                open_l1_forced_envelope(&setup, epoch, seq, t, window, &u, &env, &releases[..t - 1]),
                Err(GgmEnvelopeError::TooFewReleases { .. })
            ));

            // The number is in what the seal covers: the same bytes under the next number do not open.
            let mut moved = env.clone();
            moved.ticket_j = seq + 1;
            assert_ne!(env.token_aad(), [0u8; 32]);
            assert_ne!(env.token_aad(), moved.token_aad());
            assert_eq!(reopen_single_use_ticket(&setup, t, &u, &moved, &tape), Err(GgmEnvelopeError::Ciphertext));
        }
    }

    #[test]
    fn blind_ticket_tokens_on_the_l1_forced_slab_are_refused() {
        let (epoch, window, seq, t) = (7u64, 8u32, 2u32, 3usize);
        let (setup, _masters, trees, roots) = l1_forced_committee(4, epoch, window);
        let u = l1_forced_columns(&setup, epoch, seq, window, &trees, &roots);
        let token = PreFetchedTicket { epoch, slab_id: L1_FORCED_SLAB_ID, serial: [0xFA; 32], voprf_evaluation: [0xEE; 32] };
        let reserved = Err(GgmEnvelopeError::ReservedL1ForcedSlab);

        // The off-chain path seals nothing to the vault's slab, and takes no token of it for another slab.
        assert_eq!(
            seal_single_use_ticket(&setup, epoch, L1_FORCED_SLAB_ID, seq, t, &u, Some(token.clone()), b"order", &[9; 32]),
            reserved
        );
        assert_eq!(seal_single_use_ticket(&setup, epoch, L1_FORCED_SLAB_ID, seq, t, &u, None, b"order", &[9; 32]), reserved);
        assert_eq!(seal_single_use_ticket(&setup, epoch, 3, seq, t, &u, Some(token.clone()), b"order", &[9; 32]), reserved);
        assert_eq!(PreFetchedTicket::from_bytes(&token.to_bytes()), Err(GgmEnvelopeError::ReservedL1ForcedSlab));

        // An envelope of the vault's slab that shows a token, of whatever slab, is not read, taken or opened.
        let (env, tape) = seal_for_l1_forced_seq(&setup, epoch, seq, t, &u, b"order", &[9; 32]).unwrap();
        let mut forged = env.clone();
        forged.blind_token = Some(PreFetchedTicket { slab_id: 3, ..token });
        assert_eq!(SingleUseTicketEnvelope::from_bytes(&forged.to_bytes()), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert_eq!(verify_l1_forced_envelope(&setup, epoch, seq, t, window, &forged), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert_eq!(reopen_single_use_ticket(&setup, t, &u, &forged, &tape), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert_eq!(open_single_use_ticket(&setup, t, &u, &forged, &[]), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert_eq!(reopen_single_use_ticket(&setup, t, &u, &env, &tape).unwrap(), b"order");
    }

    #[cfg(feature = "full")]
    #[test]
    fn ticket_mint_neither_issues_nor_redeems_on_the_l1_forced_slab() {
        use super::chaumian_voprf::{TicketMintKeypair, create_blind_ticket_request, finalize_blind_ticket};

        let mint = TicketMintKeypair::from_seed(&[0xC1; 32]);
        let (req, client) = create_blind_ticket_request(12, L1_FORCED_SLAB_ID, [0xFA; 32], &[0x91; 32]);
        assert_eq!(mint.issue_blind_ticket(&req, &[0x92; 32]), Err(GgmEnvelopeError::ReservedL1ForcedSlab));

        // A client does not take a token of the vault's slab from a mint that signs one all the same.
        let (req_below, _) = create_blind_ticket_request(12, 4, [0xFA; 32], &[0x91; 32]);
        let resp = mint.issue_blind_ticket(&req_below, &[0x92; 32]).unwrap();
        assert_eq!(finalize_blind_ticket(&mint.pk, client, &resp), Err(GgmEnvelopeError::ReservedL1ForcedSlab));

        let token = PreFetchedTicket { epoch: 12, slab_id: L1_FORCED_SLAB_ID, serial: [0xFA; 32], voprf_evaluation: [0; 32] };
        let mut spent = SpentTicketSerialSet::new();
        assert_eq!(mint.verify_and_redeem(12, L1_FORCED_SLAB_ID, &token, &mut spent), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert_eq!(mint.verify_and_redeem(12, 4, &token, &mut spent), Err(GgmEnvelopeError::ReservedL1ForcedSlab));
        assert!(spent.is_empty());
    }

    #[test]
    fn l1_forced_seq_is_released_once_and_the_next_number_opens() {
        let (epoch, window, seq, n, t) = (7u64, 8u32, 5u32, 4usize, 3usize);
        let (setup, mut masters, trees, roots) = l1_forced_committee(n, epoch, window);
        let u = l1_forced_columns(&setup, epoch, seq, window, &trees, &roots);
        let u_next = l1_forced_columns(&setup, epoch, seq + 1, window, &trees, &roots);
        let (env, _) = seal_for_l1_forced_seq(&setup, epoch, seq, t, &u, b"first", &[1; 32]).unwrap();
        let (env_next, _) = seal_for_l1_forced_seq(&setup, epoch, seq + 1, t, &u_next, b"second", &[2; 32]).unwrap();

        let mut releases = Vec::with_capacity(n);
        for m in &mut masters {
            // A ticket of the off-chain path spent, and a whole slab of it retired: the log's tickets are as they were.
            assert!(m.puncture_excluded(3, seq));
            assert!(m.puncture_slab(4));
            assert!(!m.is_punctured(L1_FORCED_SLAB_ID, seq));

            releases.push(m.release_and_puncture(&setup, L1_FORCED_SLAB_ID, seq).unwrap().into_release());
            // A seat releases the ticket of a number once, and has nothing left of it to puncture.
            assert_eq!(
                m.release_and_puncture(&setup, L1_FORCED_SLAB_ID, seq),
                Err(GgmEnvelopeError::TicketAlreadyPunctured { slab_id: L1_FORCED_SLAB_ID, ticket_j: seq })
            );
            assert!(!m.puncture_excluded(L1_FORCED_SLAB_ID, seq));
            assert!(m.is_punctured(L1_FORCED_SLAB_ID, seq));
            // The next number's ticket, and tickets below the vault's slab, are as they were.
            assert!(!m.is_punctured(L1_FORCED_SLAB_ID, seq + 1));
            assert!(!m.is_punctured(3, seq + 1));
            assert!(!m.is_punctured(0, 0));
        }
        assert_eq!(open_l1_forced_envelope(&setup, epoch, seq, t, window, &u, &env, &releases[..t]).unwrap().1, b"first");

        // What was released for one number opens nothing under the next: neither the next entry, nor the first sent again.
        assert!(matches!(
            open_l1_forced_envelope(&setup, epoch, seq + 1, t, window, &u_next, &env_next, &releases[..t]),
            Err(GgmEnvelopeError::InvalidRelease(_))
        ));
        assert_eq!(
            open_l1_forced_envelope(&setup, epoch, seq + 1, t, window, &u_next, &env, &releases[..t]),
            Err(GgmEnvelopeError::L1ForcedSeqMismatch { expected: seq + 1, got: seq })
        );

        // The next number opens with its own releases.
        let next: Vec<Release> = masters
            .iter_mut()
            .map(|m| m.release_and_puncture(&setup, L1_FORCED_SLAB_ID, seq + 1).unwrap().into_release())
            .collect();
        assert_eq!(
            open_l1_forced_envelope(&setup, epoch, seq + 1, t, window, &u_next, &env_next, &next[n - t..]).unwrap().1,
            b"second"
        );
    }
}
