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
//! - At rank four, shared `1,792 B` `14`-bit `c_1 = A r + e_1` + `10 B/seat` Peikert `Z_{8q}` reconciliation wrap
//!   (`2,062 B` header at `N = 27`, `2,432 B` header at `N = 64`; and `24 B/seat` 8-lane Peikert
//!   Exact128 wrap when `t < 16`, giving `1,888 B` at `N = 4, t = 3` and working at **every `N >= 4`**!).
//! - Strict `S2` leave-out secrecy (`excluded_single_use_ticket_stays_sealed`): honest seats release
//!   and immediately puncture `(slab_id, ticket_j)` ONLY for tickets committed in the locked batch,
//!   and puncture excluded/expired tickets without releasing. What `f` corrupt seats then hold of an excluded ticket
//!   hides it for `f < t` under the 24-byte wrap, and for `f <= t - 8` under the 10-byte one, whose shares are a ramp:
//!   each past `t - 16` gives 16 of the seed's 256 bits ([`super::adaptive`]).
//!
//! ### What a set of keys reads, whichever keys they are
//! An envelope is read by `t` checked keys ([`check_ticket_release`], [`single_use_ticket_verdict`]): they find a tape, and the tape has to make the whole header again, the shared
//! `c_1` and the wrap of every seat, and its coins have to stay inside the reconciliation radius for every key that a seat's column admits ([`GGM_TICKET_KEY_BOUND`]). Then every
//! seat's checked key reads its own share of that tape, whatever key it is, so every `t` of them find the same tape: an envelope is valid with one plaintext under all of them, or
//! void under all of them. No probability is in it.
//!
//! A forced entry of L1's inbox is sealed to the ticket of its clock window ([`super::l1_window_ticket`]).

use std::collections::{BTreeMap, BTreeSet};

use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit, Nonce,
    aead::{Aead, Payload},
};
use dsig_field::keccak::keccak256_padded_batch;
use sha3::{Shake256, digest::{ExtendableOutput, Update, XofReader}};
use zeroize::{Zeroize, Zeroizing};

use super::{
    D, FullRelease, GGM_RANK, Hash, Poly, Release, Setup, Vector, adaptive,
    dirfree::check_release_within,
    ticket_lease::{LeasedBy, Owned, Signed, TicketLease, TicketName},
    field::interpolate,
    read, vectors,
    wire::{append_packed, compress, decompress, pack, unpack},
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
/// The largest coefficient of a ticket's key `x` and of its error `x'`: each is a sum of three ternary vectors. A release is a key of its seat's column when neither `z` nor
/// `u - A^T z` goes beyond it ([`check_ticket_release`]).
pub const GGM_TICKET_KEY_BOUND: i32 = 3;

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
/// and wipes every ancestor node where it lies, making re-derivation of the punctured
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

#[cfg(test)]
std::thread_local! {
    static TREE_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn ggm_children(parent: &[u8; 32]) -> [Zeroizing<[u8; 32]>; 2] {
    #[cfg(test)]
    TREE_STEPS.with(|steps| steps.set(steps.get() + 1));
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

/// The nodes that cover what `nodes` cover without the first `target_bits` bits of `path`, and whether `nodes` covered it.
///
/// Every value of `nodes` is wiped where it lies. A node moved out of a vector would leave its bytes in the vector's allocation, so
/// what stays is copied, into a vector that has room for all of it and never moves.
fn split_off(nodes: &mut [GgmPrefixNode], path: u64, target_bits: u8) -> (Vec<GgmPrefixNode>, bool) {
    // The nodes are disjoint, so one at most is split, into a sibling a level.
    let room = nodes.len() + usize::from(target_bits);
    let mut retained = Vec::with_capacity(room);
    let mut hit = false;
    for node in nodes {
        if !prefix_agrees(node.prefix, path, node.bits.min(target_bits)) {
            retained.push(GgmPrefixNode { bits: node.bits, prefix: node.prefix, value: Zeroizing::new(*node.value) });
        } else {
            hit = true;
            // Of a covering ancestor the siblings off the path stay. A node inside the punctured subtree has none.
            let mut cur = Zeroizing::new(*node.value);
            for d in node.bits..target_bits {
                let b = path_bit(path, d);
                let [left, right] = ggm_children(&cur);
                let (on_path, sibling) = if b == 0 { (left, right) } else { (right, left) };
                let prefix = (path & prefix_mask(d)) | (u64::from(b ^ 1) << (63 - d));
                retained.push(GgmPrefixNode { bits: d + 1, prefix, value: sibling });
                cur = on_path;
            }
        }
        node.value.zeroize();
    }
    debug_assert!(retained.len() <= room);
    (retained, hit)
}

fn sample_single_use_short_pair(
    setup: &Setup,
    epoch: u64,
    member: usize,
    slab_id: u32,
    ticket_j: u32,
    leaf_seed: &Hash,
    pair: &mut [Poly],
) {
    debug_assert_eq!(pair.len(), 2 * setup.k);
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
    // Draw all of x before any of its error, in polynomial and coefficient order.
    // Read a whole SHAKE256 rate at a time, carrying unused bytes across
    // coefficients and the boundary between the two vectors.
    let mut block = Zeroizing::new([0u8; RATE]);
    let mut pos = RATE;
    for value in pair.as_flattened_mut() {
        let mut acc = 0;
        for _ in 0..3 {
            loop {
                if pos == RATE {
                    rng.read(&mut *block);
                    pos = 0;
                }
                let v = block[pos];
                pos += 1;
                if v < 255 {
                    acc += (v % 3) as i32 - 1;
                    break;
                }
            }
        }
        *value = acc;
    }
}

const LEAF_TAG: &[u8] = b"ssq/ggm-ticket/u-leaf/v1";
const LANES: usize = 8;
const RATE: usize = 136;

/// Hash equal-sized leaf messages with the shared SIMD permutation. The
/// padded primitive accepts caller-provided suffixes. SHAKE256 and Keccak256
/// have the same rate and the first 32 bytes come from the same lanes.
struct LeafBatch {
    padded: Vec<u8>,
    size: usize,
    stride: usize,
}

impl LeafBatch {
    fn new(epoch: u64, member: usize, slab: u32, stride: usize) -> Self {
        let bytes = LEAF_TAG.len() + 20 + stride;
        let size = (bytes / RATE + 1) * RATE;
        let mut padded = vec![0; LANES * size];
        for msg in padded.chunks_exact_mut(size) {
            let mut at = 0;
            for part in [LEAF_TAG, &epoch.to_le_bytes(), &(member as u32).to_le_bytes(), &slab.to_le_bytes()] {
                msg[at..at + part.len()].copy_from_slice(part);
                at += part.len();
            }
            msg[bytes] = 0x1f;
            msg[size - 1] |= 0x80;
        }
        Self { padded, size, stride }
    }

    fn hash(&mut self, first: u32, packed: &[u8], visit: &mut impl FnMut(u32, Hash)) {
        let start = LEAF_TAG.len() + 20;
        for (i, (msg, col)) in self.padded.chunks_exact_mut(self.size).zip(packed.chunks_exact(self.stride)).enumerate() {
            msg[start - 4..start].copy_from_slice(&(first + i as u32).to_le_bytes());
            msg[start..start + self.stride].copy_from_slice(col);
        }
        let words = keccak256_padded_batch(&self.padded, self.size);
        for (i, digest) in words.iter().enumerate() {
            let mut hash = [0; 32];
            for (dest, word) in hash.chunks_exact_mut(8).zip(digest) {
                dest.copy_from_slice(&word.to_le_bytes());
            }
            visit(first + i as u32, hash);
        }
    }
}

/// The height of a slab's tree at most.
pub(super) const MAX_SLAB_HEIGHT: usize = 16;
/// The most tickets that a slab has.
pub const MOST_TICKETS: u32 = 1 << MAX_SLAB_HEIGHT;

/// Whether a slab can have so many tickets: a power of two up to [`MOST_TICKETS`].
pub const fn slab_holds(tickets: u32) -> bool {
    tickets.is_power_of_two() && tickets <= MOST_TICKETS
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
        self.subtree(slab_id, ticket_j, 64).map(|(_, seed)| seed)
    }

    // A prior puncture may leave only a smaller subtree starting at this ticket.
    fn subtree(&self, slab_id: u32, ticket_j: u32, depth: u8) -> Result<(u8, Zeroizing<Hash>), GgmEnvelopeError> {
        let path = ticket_path(slab_id, ticket_j);
        let node = self
            .nodes
            .iter()
            .find(|n| n.bits <= 64 && prefix_agrees(n.prefix, path, n.bits))
            .ok_or(GgmEnvelopeError::TicketAlreadyPunctured { slab_id, ticket_j })?;
        let depth = depth.max(node.bits);
        Ok((depth, ggm_descend(&node.value, path, node.bits, depth)))
    }

    /// Puncture a prefix of length `target_bits` (`64` for one ticket, `32` for an entire retired slab).
    fn puncture_prefix(&mut self, path: u64, target_bits: u8) -> bool {
        let (retained, hit) = split_off(&mut self.nodes, path, target_bits);
        self.nodes = retained;
        hit
    }

    fn check_slab(&self, setup: &Setup, tickets_per_slab: u32) -> Result<(), GgmEnvelopeError> {
        if self.member >= setup.n
            || !slab_holds(tickets_per_slab)
        {
            return Err(GgmEnvelopeError::Parameters);
        }
        Ok(())
    }

    fn append_column(&self, setup: &Setup, slab_id: u32, j: u32, leaf_seed: &Hash, pair: &mut [Poly], packed: &mut Vec<u8>) {
        sample_single_use_short_pair(setup, self.epoch, self.member, slab_id, j, leaf_seed, pair);
        let (x, column) = pair.split_at_mut(setup.k);
        setup.product_plus_in_place(x, column, true);
        x.as_flattened_mut().zeroize();
        append_packed(column.as_flattened().iter().copied(), setup.bits, packed);
    }

    pub(super) fn column_bytes(&self, setup: &Setup, slab_id: u32, j: u32) -> Result<Vec<u8>, GgmEnvelopeError> {
        let seed = self.derive_leaf(slab_id, j)?;
        let mut packed = Vec::new();
        let mut pair = Zeroizing::new(vec![[0; D]; 2 * setup.k]);
        self.append_column(setup, slab_id, j, &seed, &mut pair, &mut packed);
        Ok(packed)
    }

    // Walk an aligned power-of-two range. A prior puncture may leave just
    // a smaller subtree, in which case the next empty stack resumes at j.
    fn visit_range(
        &self, setup: &Setup, slab_id: u32, first: u32, tickets: u32,
        mut columns: Option<&mut [u8]>, mut visit: impl FnMut(u32, Hash),
    ) -> Result<(), GgmEnvelopeError> {
        let height = tickets.trailing_zeros() as u8;
        let mut right = Vec::with_capacity(height as usize);
        let stride = setup.k * D * setup.bits / 8;
        let mut pair = Zeroizing::new(vec![[0; D]; 2 * setup.k]);
        let batch_len = tickets.min(LANES as u32);
        let mut packed = Vec::with_capacity(batch_len as usize * stride);
        let mut batch = (batch_len == LANES as u32).then(|| LeafBatch::new(self.epoch, self.member, slab_id, stride));
        for start in (first..first + tickets).step_by(batch_len as usize) {
            packed.clear();
            for j in start..start + batch_len {
                let (mut depth, mut seed) = match right.pop() {
                    Some(next) => next,
                    None => self.subtree(slab_id, j, 64 - height)?,
                };
                while depth < 64 {
                    let [l, r] = ggm_children(&seed);
                    depth += 1;
                    right.push((depth, r));
                    seed = l;
                }
                self.append_column(setup, slab_id, j, &seed, &mut pair, &mut packed);
            }
            if let Some(buf) = &mut columns {
                let at = (start - first) as usize * stride;
                buf[at..at + packed.len()].copy_from_slice(&packed);
            }
            if let Some(batch) = &mut batch {
                batch.hash(start, &packed, &mut visit);
            } else {
                for (j, bytes) in (start..).zip(packed.chunks_exact(stride)) {
                    visit(j, ticket_u_leaf(self.epoch, self.member, slab_id, j, bytes));
                }
            }
        }
        Ok(())
    }

    /// Partition large jobs into aligned subtrees. One worker on wasm, at
    /// most eight elsewhere. Keep each worker's slice disjoint, and report
    /// the earliest missing ticket regardless of the order of completion.
    fn slab_parts<T: Send>(
        &self, setup: &Setup, count: u32, columns: Option<&mut [u8]>,
        work: impl Fn(u32, u32, Option<&mut [u8]>) -> Result<T, GgmEnvelopeError> + Sync,
    ) -> Result<Vec<T>, GgmEnvelopeError> {
        self.check_slab(setup, count)?;
        let limit = (count / 256).clamp(1, 8);
        let workers = if limit == 1 || cfg!(target_arch = "wasm32") {
            1
        } else {
            let cores = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
            1 << cores.min(limit).ilog2()
        };
        if workers == 1 {
            return Ok(vec![work(0, count, columns)?]);
        }
        let size = count / workers;
        let bytes = size as usize * setup.k * D * setup.bits / 8;
        let mut slices = columns.map(|buf| buf.chunks_exact_mut(bytes));
        let mut take = || slices.as_mut().and_then(|chunks| chunks.next());
        let work = &work;
        std::thread::scope(|scope| {
            let first = take();
            let jobs: Vec<_> = (1..workers).map(|i| {
                let buf = take();
                scope.spawn(move || work(i * size, size, buf))
            }).collect();
            let mut out = vec![work(0, size, first)?];
            for job in jobs {
                out.push(job.join().expect("slab worker")?);
            }
            Ok(out)
        })
    }

    /// Retain only a fixed batch of columns and one pending left subtree
    /// per height per worker. No full slab allocation for a manifest.
    pub fn build_slab_root(
        &self,
        setup: &Setup,
        slab_id: u32,
        tickets_per_slab: u32,
    ) -> Result<Hash, GgmEnvelopeError> {
        let mut roots = self.slab_parts(setup, tickets_per_slab, None, |first, count, _| {
            let mut pending = [[0; 32]; MAX_SLAB_HEIGHT + 1];
            self.visit_range(setup, slab_id, first, count, None, |j, mut hash| {
                let height = (j - first).trailing_ones() as usize;
                for left in &pending[..height] {
                    hash = ticket_tree_node(left, &hash);
                }
                pending[height] = hash;
            })?;
            Ok(pending[count.trailing_zeros() as usize])
        })?;
        while roots.len() > 1 {
            for i in 0..roots.len() / 2 {
                roots[i] = ticket_tree_node(&roots[2 * i], &roots[2 * i + 1]);
            }
            roots.truncate(roots.len() / 2);
        }
        Ok(roots[0])
    }

    /// Window proofs keep the Merkle heap but regenerate individual columns.
    pub(super) fn slab_hashes(
        &self,
        setup: &Setup,
        slab_id: u32,
        tickets: u32,
        columns: Option<&mut [u8]>,
    ) -> Result<Vec<Hash>, GgmEnvelopeError> {
        let parts = self.slab_parts(setup, tickets, columns, |first, size, buf| {
            let mut leaves = Vec::with_capacity(size as usize);
            self.visit_range(setup, slab_id, first, size, buf, |_, hash| leaves.push(hash))?;
            Ok(leaves)
        })?;
        let m = tickets as usize;
        let mut nodes = Vec::with_capacity(2 * m);
        nodes.resize(m, [0; 32]);
        for leaves in parts {
            nodes.extend(leaves);
        }
        for idx in (1..m).rev() {
            nodes[idx] = ticket_tree_node(&nodes[2 * idx], &nodes[2 * idx + 1]);
        }
        Ok(nodes)
    }

    /// Build the public [`TicketSlabTree`] of single-use columns `u_{i, 0..M}` for `slab_id`
    /// without puncturing any leaves.
    pub fn build_slab_tree(
        &self,
        setup: &Setup,
        slab_id: u32,
        tickets_per_slab: u32,
    ) -> Result<TicketSlabTree, GgmEnvelopeError> {
        self.check_slab(setup, tickets_per_slab)?;
        let stride = setup.k * D * setup.bits / 8;
        let mut columns_packed = vec![0; tickets_per_slab as usize * stride];
        let tree_nodes = self.slab_hashes(setup, slab_id, tickets_per_slab, Some(&mut columns_packed))?;
        Ok(TicketSlabTree {
            epoch: self.epoch,
            member: self.member,
            slab_id,
            tickets_per_slab,
            stride,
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
        let mut pair = Zeroizing::new(vec![[0; D]; 2 * setup.k]);
        sample_single_use_short_pair(setup, self.epoch, self.member, slab_id, ticket_j, &leaf_seed, &mut pair);
        let (x, x_err) = pair.split_at(setup.k);
        let ok = self.puncture_prefix(ticket_path(slab_id, ticket_j), 64);
        debug_assert!(ok);
        let z_bytes = pack(x.iter().flatten().map(|&v| v + 4), 4);
        let z_err_bytes = pack(x_err.iter().flatten().map(|&v| v + 4), 4);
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

pub(super) fn ticket_u_leaf(epoch: u64, member: usize, slab_id: u32, ticket_j: u32, u_packed: &[u8]) -> Hash {
    read(&mut xof(&[
        LEAF_TAG,
        &epoch.to_le_bytes(),
        &(member as u32).to_le_bytes(),
        &slab_id.to_le_bytes(),
        &ticket_j.to_le_bytes(),
        u_packed,
    ]))
}

pub(super) fn ticket_tree_node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"ssq/ggm-ticket/node/v1", left, right]))
}

pub(super) fn verify_ticket_merkle(mut hash: Hash, mut idx: usize, path: &[Hash]) -> Hash {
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
    stride: usize,
    columns_packed: Vec<u8>,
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
        let start = ticket_j as usize * self.stride;
        Ok(SingleUseTicketColumn {
            member: self.member,
            slab_id: self.slab_id,
            ticket_j,
            u_bytes: self.columns_packed[start..start + self.stride].to_vec(),
            path,
        })
    }
}

/// The root of a seat that a slab is made without: it has no keys of the slab's tickets, an envelope has no share for it, and nothing that it gives opens one. A slab has
/// as many seats with keys as open an envelope, at the least.
pub const NO_TICKET_KEYS: Hash = [0; 32];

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
    /// [`TicketSlabTree::root`] by seat, and [`NO_TICKET_KEYS`] for a seat that the slab is made without.
    pub roots: Vec<Hash>,
}

impl TicketSlab {
    /// The seats that have keys of it, in their order.
    pub fn seats(&self) -> impl Iterator<Item = usize> + '_ {
        self.roots.iter().enumerate().filter(|r| *r.1 != NO_TICKET_KEYS).map(|r| r.0)
    }

    /// Whether it is made without some seat.
    pub fn is_partial(&self) -> bool {
        self.roots.contains(&NO_TICKET_KEYS)
    }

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

/// Verify an opened [`SingleUseTicketColumn`] against `slab_root` and decode its `setup.k` polynomials.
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

/// Verify columns of `(epoch, slab_id, ticket_j)` against the committee's `slab_roots`: each is of a seat that has keys of the slab ([`NO_TICKET_KEYS`] has none), and no seat has two.
/// The key of a seat without a column here is the empty vector. So whoever seals to these keys seals to the seats whose columns it was given, which are as many as open an envelope or
/// nothing is sealed ([`seal_single_use_ticket`]), and whoever opens gives the columns of the seats that the envelope is sealed to ([`single_use_envelope_seats`]).
pub fn verify_all_ticket_columns(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    tickets_per_slab: u32,
    slab_roots: &[Hash],
    columns: &[SingleUseTicketColumn],
) -> Result<Vec<Vector>, GgmEnvelopeError> {
    if slab_roots.len() != setup.n {
        return Err(GgmEnvelopeError::Parameters);
    }
    let mut out: Vec<Option<Vector>> = vec![None; setup.n];
    for col in columns {
        if col.member >= setup.n || slab_roots[col.member] == NO_TICKET_KEYS {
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
    Ok(out.into_iter().map(Option::unwrap_or_default).collect())
}

/// The seats that `env` has a share for, of an envelope that `t` seats open: those whose place in its header is not empty. Its sender had their keys and no others
/// ([`seal_single_use_ticket`]), and the ticket's domain names the rest, so it opens with the keys of exactly these.
pub fn single_use_envelope_seats(setup: &Setup, t: usize, env: &SingleUseTicketEnvelope) -> Result<Vec<usize>, GgmEnvelopeError> {
    let profile = GgmWrapProfile::for_threshold(t);
    let c1 = profile.header_bytes_for_rank(setup.k, 0);
    let end = profile.header_bytes_for_rank(setup.k, setup.n);
    let wraps = env.ciphertext.get(c1..end).ok_or(GgmEnvelopeError::Ciphertext)?;
    Ok(profile.named_seats(wraps).collect())
}

/// Whether an envelope that `t` seats open can be sealed to `u_keys`: one key a seat, the empty vector for a seat without keys, and `t` seats with keys at the least.
pub(super) fn seals_to(setup: &Setup, t: usize, u_keys: &[Vector]) -> bool {
    let held = u_keys.iter().filter(|u| !u.is_empty()).count();
    (4..=5).contains(&setup.k) && setup.n >= 4 && t >= 2 && t <= held && u_keys.len() == setup.n && u_keys.iter().all(|u| u.is_empty() || u.len() == setup.k)
}

// ============================================================================
// 2. Single-Use `2.1–2.4 kB` Peikert Envelope Cipher (`N >= 4` Universal)
// ============================================================================

/// Wrap mode selected by the threshold. Sizes below are for rank four. Rank five adds 448 bytes.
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

    /// Indices of nonempty seat wraps following the shared column. Only complete wraps count.
    pub fn named_seats(self, wraps: &[u8]) -> impl Iterator<Item = usize> + '_ {
        wraps.chunks_exact(self.wrap_bytes()).enumerate().filter(|(_, w)| w.iter().any(|b| *b != 0)).map(|(i, _)| i)
    }

    /// Header length for the default single-use rank.
    pub const fn header_bytes(self, n: usize) -> usize {
        self.header_bytes_for_rank(GGM_RANK, n)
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

pub(super) fn ggm_ticket_domain(
    setup: &Setup,
    epoch: u64,
    slab_id: u32,
    ticket_j: u32,
    t: usize,
    profile: GgmWrapProfile,
    u_keys: &[Vector],
) -> Hash {
    let mut h = Shake256::default();
    h.update(b"ssq/ggm-ticket/domain/v1");
    h.update(&setup.domain);
    h.update(&epoch.to_le_bytes());
    h.update(&slab_id.to_le_bytes());
    h.update(&ticket_j.to_le_bytes());
    h.update(&(t as u32).to_le_bytes());
    h.update(&[profile as u8]);
    super::cipher::absorb_keys(&mut h, setup, u_keys);
    // Which seats have no key. Where all have one, nothing is added, and the domain is what it was before a slab could be made without a seat.
    if u_keys.iter().any(|u| u.is_empty()) {
        h.update(b"ssq/ggm-ticket/without/v1");
        for (i, _) in u_keys.iter().enumerate().filter(|u| u.1.is_empty()) {
            h.update(&(i as u32).to_le_bytes());
        }
    }
    read(&mut h.finalize_xof())
}

/// A single roster transcript spans the header, every sealing attempt and
/// the body. Opening uses the same transcript for recovery and re-encryption.
pub(super) struct TicketContext<'a> {
    setup: &'a Setup,
    t: usize,
    u_keys: &'a [Vector],
    profile: GgmWrapProfile,
    pub(super) id: Hash,
    pub(super) domain: Hash,
}

impl<'a> TicketContext<'a> {
    pub(super) fn new(setup: &'a Setup, epoch: u64, slab_id: u32, ticket_j: u32, t: usize, u_keys: &'a [Vector]) -> Self {
        let profile = GgmWrapProfile::for_threshold(t);
        let id = single_use_ticket_id(setup, epoch, slab_id, ticket_j);
        let domain = ggm_ticket_domain(setup, epoch, slab_id, ticket_j, t, profile, u_keys);
        Self { setup, t, u_keys, profile, id, domain }
    }

    fn canonical_tape(&self, seed: &Hash) -> Hash {
        match self.profile {
            GgmWrapProfile::Compact10 => *seed,
            GgmWrapProfile::SmallCommittee24 => expand_tape_from_seed16(&self.domain, &self.id, seed.first_chunk().expect("32 bytes")),
        }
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

/// The coins of a header, shown to whoever asks more of a tape than its header's bytes. The sender asks nothing (`()`).
pub(super) trait HeaderCoins {
    /// `r`, `e` and `c_1 = A r + e` before it is rounded.
    #[inline(always)]
    fn shared(&mut self, _setup: &Setup, _r: &[Poly], _e: &[Poly], _c1: &[Poly]) {}
    /// Of a seat with a key: the sender reconciles `dot + flood`, with `dither`.
    #[inline(always)]
    fn seat(
        &mut self,
        _member: usize,
        _dot: &[i64; adaptive::COMPACT_COORDS],
        _flood: &[i32; adaptive::COMPACT_COORDS],
        _dither: &[u8; adaptive::COMPACT_DITHER_BYTES],
    ) {
    }
}

impl HeaderCoins for () {}

/// How far any key that a column admits can be from what the sender reconciled. A seat computes `<c_1, z>`, the sender reconciled `<u, r> + flood`, and with `u = A^T z + z'` and
/// `c_1 = A r + delta (mod q)` the two differ by `<delta, z> - <z', r> - flood`. No coefficient of `z` or `z'` is beyond [`GGM_TICKET_KEY_BOUND`], so no coordinate of that is beyond
/// `bound * (|delta|_1 + |r|_1) + |flood|_inf`, whatever the key is: [`HeaderReach::reach`].
#[derive(Default)]
pub(super) struct HeaderReach {
    /// `|delta|_1 + |r|_1`, with `delta = e +` what the 14-bit rounding of `c_1` adds.
    short: i64,
    /// The largest `|flood|` of any seat's coordinate.
    flood: i64,
}

impl HeaderReach {
    fn observe_flood(&mut self, flood: &[i32; adaptive::COMPACT_COORDS]) {
        self.flood = flood.iter().fold(self.flood, |most, &v| most.max(i64::from(v.unsigned_abs())));
    }

    pub(super) fn reach(&self) -> i64 {
        GGM_TICKET_KEY_BOUND as i64 * self.short + self.flood
    }
}

impl HeaderCoins for HeaderReach {
    fn shared(&mut self, setup: &Setup, r: &[Poly], e: &[Poly], c1: &[Poly]) {
        let q = setup.ring.q;
        let rounding = |c: i32| {
            let d = (decompress(compress(c as i64, q, GGM_SHARED_C1_BITS), q, GGM_SHARED_C1_BITS) - c).rem_euclid(q);
            if d > q / 2 { d - q } else { d }
        };
        let delta: i64 = e.iter().flatten().zip(c1.iter().flatten()).map(|(&drawn, &c)| i64::from((drawn + rounding(c)).unsigned_abs())).sum();
        self.short = delta + r.iter().flatten().map(|&v| i64::from(v.unsigned_abs())).sum::<i64>();
    }

    fn seat(&mut self, _member: usize, _dot: &[i64; adaptive::COMPACT_COORDS], flood: &[i32; adaptive::COMPACT_COORDS], _dither: &[u8; adaptive::COMPACT_DITHER_BYTES]) {
        self.observe_flood(flood);
    }
}

#[cfg(test)]
fn build_ggm_header(
    setup: &Setup,
    domain: &Hash,
    id: &Hash,
    t: usize,
    profile: GgmWrapProfile,
    u_keys: &[Vector],
    tape: &[u8; GGM_TAPE_BYTES],
) -> Vec<u8> {
    ggm_header(setup, domain, id, t, profile, u_keys, tape, &mut ())
}

// Rank five adds 256 terms to each of the two sums in HeaderReach. At
// 64 seats it can take hundreds of candidates, even for ordinary keys.
// Bound the extra work on the sender only. The network's rank-four setup
// retains its original budget, as do L1 windows.
const GGM_SEAL_ATTEMPTS: u32 = 16;
const RANK_FIVE_SEAL_ATTEMPTS: u32 = 4_096;

type SeatDraw = ([i32; adaptive::COMPACT_COORDS], [u8; adaptive::COMPACT_DITHER_BYTES]);

/// Take the first tape inside the same radius the opener checks. Keep
/// the seed and retry order, including every previously successful seal.
pub(super) fn sealing_tape(
    ctx: &TicketContext<'_>,
    raw_seed: &[u8; GGM_TAPE_BYTES],
    radius: i64,
) -> Option<([u8; GGM_TAPE_BYTES], Vec<u8>)> {
    let wide = ctx.setup.k == 5;
    let attempts = if wide { RANK_FIVE_SEAL_ATTEMPTS } else { GGM_SEAL_ATTEMPTS };
    // Only seats with keys consume draws. Retain them across the check
    // for rank five, and stream them directly into the wraps at rank four.
    let held = if wide { ctx.u_keys.iter().filter(|key| !key.is_empty()).count() } else { 0 };
    let mut saved = Zeroizing::new(vec![([0; adaptive::COMPACT_COORDS], [0; adaptive::COMPACT_DITHER_BYTES]); held]);
    (0..attempts).find_map(|attempt| {
        let seed = if attempt == 0 { *raw_seed } else { read(&mut xof(&[b"ssq/ggm-ticket/reseal/v1", raw_seed, &attempt.to_le_bytes()])) };
        let tape = ctx.canonical_tape(&seed);
        let mut reach = HeaderReach::default();
        let (r, c1, mut draws) = draw_header(ctx, &tape, &mut reach);
        // The maximum can only increase. Skip interpolation and all seat
        // products for a candidate already outside the radius.
        if reach.reach() > radius {
            return None;
        }
        for draw in saved.iter_mut() {
            *draw = draws.next().expect("unbounded seat draws");
            reach.observe_flood(&draw.0);
            if reach.reach() > radius {
                return None;
            }
        }
        let header = wrap_header(ctx, &tape, r, c1, saved.iter().copied().chain(draws), &mut reach);
        (reach.reach() <= radius).then_some((tape, header))
    })
}

/// The header that `tape` makes: every coin of it is the tape's.
#[inline(always)]
pub(super) fn ggm_header<C: HeaderCoins>(
    setup: &Setup,
    domain: &Hash,
    id: &Hash,
    t: usize,
    profile: GgmWrapProfile,
    u_keys: &[Vector],
    tape: &[u8; GGM_TAPE_BYTES],
    coins: &mut C,
) -> Vec<u8> {
    let ctx = TicketContext { setup, t, u_keys, profile, id: *id, domain: *domain };
    let (r, c1, draws) = draw_header(&ctx, tape, coins);
    wrap_header(&ctx, tape, r, c1, draws, coins)
}

/// Both sealing and reconstruction draw r, e, then one (noise, dither) pair per occupied seat.
fn draw_header<C: HeaderCoins>(
    ctx: &TicketContext<'_>,
    tape: &Hash,
    coins: &mut C,
) -> (Vector, Vector, impl Iterator<Item = SeatDraw> + use<C>) {
    let TicketContext { setup, ref domain, ref id, .. } = *ctx;
    let mut rng = xof(&[b"ssq/ggm-ticket/coins/v1", domain, id, tape]);
    let std = 15.9 / libm::sqrt(std::f64::consts::TAU);
    let flood = adaptive::compact_flood_std(setup.n, setup.k);
    let mut sample_vec = || {
        let mut v = vec![[0i32; D]; setup.k];
        super::cipher::normals(&mut rng, std, v.as_flattened_mut());
        v
    };
    let r = sample_vec();
    let e = sample_vec();
    let c1 = setup.product_plus(&r, &e, false);
    coins.shared(setup, &r, &e, &c1);
    let seats = std::iter::repeat_with(move || {
        let mut noise = [0; adaptive::COMPACT_COORDS];
        super::cipher::normals(&mut rng, flood, &mut noise);
        (noise, read(&mut rng))
    });
    (r, c1, seats)
}

fn wrap_header(
    ctx: &TicketContext<'_>,
    tape: &Hash,
    r: Vector,
    c1: Vector,
    mut draws: impl Iterator<Item = SeatDraw>,
    coins: &mut impl HeaderCoins,
) -> Vec<u8> {
    let TicketContext { setup, t, u_keys, profile, ref domain, ref id } = *ctx;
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

    let q = setup.ring.q;
    let mut raw = pack(
        c1.into_iter()
            .flatten()
            .map(|x| compress(x as i64, q, GGM_SHARED_C1_BITS)),
        GGM_SHARED_C1_BITS,
    );
    raw.reserve(setup.n * profile.wrap_bytes());

    for (i, share) in shares.chunks_exact(width).enumerate() {
        // A seat without keys has no share: its place in the header is empty, and the polynomial's value there is thrown away.
        if u_keys[i].is_empty() {
            raw.resize(raw.len() + profile.wrap_bytes(), 0);
            continue;
        }
        let dot = adaptive::inner_stride4(&u_keys[i], &r);
        let (noise64, dither) = draws.next().expect("one draw per occupied seat");
        coins.seat(i, &dot, &noise64, &dither);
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

pub(super) fn ggm_aead_key(domain: &Hash, id: &Hash, tape: &[u8; GGM_TAPE_BYTES]) -> [u8; 32] {
    adaptive::rom_compact_aead_key(domain, id, tape)
}

pub(super) fn ggm_aad(domain: &Hash, id: &Hash, header: &[u8], extra_aad: &[u8]) -> Hash {
    read(&mut xof(&[
        b"ssq/ggm-ticket/aad/v1",
        domain,
        id,
        header,
        extra_aad,
    ]))
}

/// Canonical `2.1–2.4 kB` single-use GGM ticket envelope for off-chain submission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleUseTicketEnvelope {
    pub epoch: u64,
    pub slab_id: u32,
    pub ticket_j: u32,
    /// Optional Chaumian pre-fetched anonymous ticket token (`0 ms` click latency).
    pub blind_token: Option<PreFetchedTicket>,
    /// `header (448 * rank + N * wrap_bytes) || ChaCha20-Poly1305(SealedPayload, 16 B tag)`.
    pub ciphertext: Vec<u8>,
    /// Whose the ticket is, and its owner's word on this envelope ([`Self::is_owned`]). The members' keys of a ticket open every envelope under it, so one without this is opened for
    /// nobody: whoever gave the ticket could have given it to two, and read the first by having the second opened.
    pub owned: Option<Owned>,
}

impl SingleUseTicketEnvelope {
    /// Header bytes for the rank-four [`Setup::new_single_use`], excluding the AEAD tag.
    pub const fn header_bytes_for(n: usize, t: usize) -> usize {
        GgmWrapProfile::for_threshold(t).header_bytes(n)
    }

    /// Header bytes for either supported setup rank, excluding the AEAD tag.
    pub fn header_bytes_for_setup(setup: &Setup, t: usize) -> usize {
        GgmWrapProfile::for_threshold(t).header_bytes_for_rank(setup.k, setup.n)
    }

    pub fn token_aad(&self) -> [u8; 32] {
        self.blind_token.as_ref().map_or([0; 32], |token| token.serial)
    }

    /// The ticket that it is sealed under, in the network of `vault`.
    pub fn name(&self, vault: Hash) -> TicketName {
        TicketName { vault, epoch: self.epoch, slab_id: self.slab_id, ticket_j: self.ticket_j }
    }

    /// Its bytes without the owner's part: what the owner of its ticket signs ([`TicketName::envelope_word`]).
    pub fn bare_bytes(&self) -> Vec<u8> {
        self.bytes(None)
    }

    /// The same envelope as the owner of its ticket signs it: `lease` is the members' word that the ticket is the owner's, and `sign` signs with the owner's key. One envelope a
    /// ticket: the members' keys of it open every other.
    pub fn owned_by(mut self, vault: Hash, lease: TicketLease, sign: impl FnOnce(&[u8]) -> [u8; 64]) -> Self {
        let signature = sign(&self.name(vault).envelope_word(&self.bare_bytes()));
        self.owned = Some(Owned { lease, signature });
        self
    }

    /// Whether it is the envelope that the owner of its ticket sealed, in the network of `vault` whose seats `members` have: enough of them by `quorum` signed that the ticket is the owner's,
    /// and the owner signed these bytes. Nothing else is opened under a ticket.
    pub fn is_owned<'a>(&self, vault: Hash, members: &[Hash], quorum: impl Into<LeasedBy<'a>>, signed: Signed<'_>) -> bool {
        self.owned.as_ref().is_some_and(|o| o.is_of(&self.name(vault), &self.bare_bytes(), members, quorum, signed))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.bytes(self.owned.as_ref())
    }

    fn bytes(&self, owned: Option<&Owned>) -> Vec<u8> {
        let tok_bytes = self
            .blind_token
            .as_ref()
            .map_or_else(Vec::new, PreFetchedTicket::to_bytes);
        let mut out = Vec::with_capacity(8 + 8 + 4 + 4 + 1 + tok_bytes.len() + 4 + self.ciphertext.len());
        out.extend_from_slice(b"GGMSEAL1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.slab_id.to_le_bytes());
        out.extend_from_slice(&self.ticket_j.to_le_bytes());
        // Bit 0: a token. Bit 1: the owner's part, after the ciphertext.
        out.push(u8::from(self.blind_token.is_some()) | u8::from(owned.is_some()) << 1);
        out.extend_from_slice(&tok_bytes);
        out.extend_from_slice(&(self.ciphertext.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.ciphertext);
        if let Some(o) = owned {
            out.extend_from_slice(&o.to_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, GgmEnvelopeError> {
        if bytes.len() < 29 || &bytes[..8] != b"GGMSEAL1" {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let epoch = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let slab_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let ticket_j = u32::from_le_bytes(bytes[20..24].try_into().unwrap());
        let flags = bytes[24];
        let mut at = 25usize;
        if flags > 3 {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let blind_token = if flags & 1 == 1 {
            if bytes.len() < at + PreFetchedTicket::WIRE_BYTES + 4 {
                return Err(GgmEnvelopeError::MalformedWireBytes);
            }
            let tok = PreFetchedTicket::from_bytes(&bytes[at..at + PreFetchedTicket::WIRE_BYTES])?;
            at += PreFetchedTicket::WIRE_BYTES;
            Some(tok)
        } else {
            None
        };
        if bytes.len() < at + 4 {
            return Err(GgmEnvelopeError::MalformedWireBytes);
        }
        let ct_len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        at += 4;
        let (ciphertext, rest) = bytes[at..].split_at_checked(ct_len).ok_or(GgmEnvelopeError::MalformedWireBytes)?;
        let owned = match flags & 2 {
            0 if rest.is_empty() => None,
            2 => Some(Owned::from_bytes(rest).ok_or(GgmEnvelopeError::MalformedWireBytes)?),
            _ => return Err(GgmEnvelopeError::MalformedWireBytes),
        };
        Ok(Self {
            epoch,
            slab_id,
            ticket_j,
            blind_token,
            ciphertext: ciphertext.to_vec(),
            owned,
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
    if GgmWrapProfile::for_threshold(t) == GgmWrapProfile::Compact10 {
        return *raw_seed;
    }
    TicketContext::new(setup, epoch, slab_id, ticket_j, t, u_keys).canonical_tape(raw_seed)
}

/// Seal `plaintext` (typically [`SealedPayload::to_bytes`]) to single-use ticket `(slab_id, ticket_j)`
/// for committee size `N >= 4` and threshold `2 <= t <= N` (`Setup` rank 4 or 5). Prefer [`Setup::new_single_use`] for tickets.
/// Returns [`GgmEnvelopeError::Parameters`] if no tape fits in the bounded search (16 candidates at rank four, 4,096 at rank five).
/// A seat whose key is the empty vector has none
/// ([`NO_TICKET_KEYS`]): the envelope has no share for it, and `t` is at most the number of the others.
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
    if !seals_to(setup, t, u_keys) {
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
    let ctx = TicketContext::new(setup, epoch, slab_id, ticket_j, t, u_keys);
    let (tape, mut ct) = sealing_tape(&ctx, raw_seed, adaptive::reconcile_radius(setup.ring.q)).ok_or(GgmEnvelopeError::Parameters)?;
    let extra_aad = blind_token.as_ref().map_or([0; 32], |token| token.serial);
    let aead = ChaCha20Poly1305::new((&ggm_aead_key(&ctx.domain, &ctx.id, &tape)).into());
    let body = aead
        .encrypt(
            &Nonce::default(),
            Payload {
                msg: plaintext,
                aad: &ggm_aad(&ctx.domain, &ctx.id, &ct, &extra_aad),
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
            owned: None,
        },
        tape,
    ))
}

/// The plaintext of `env` if `tape` makes it: the whole header again, byte for byte (`c_1` and the wrap of every seat, also of the seats whose keys nobody gave), with coins
/// inside the reconciliation radius ([`HeaderReach`]), and the body under the tape's key with `extra_aad`. Then every `t` checked keys find this tape, and no other
/// ([`single_use_ticket_verdict`]). The caller has checked [`seals_to`].
fn ticket_plaintext_of_tape(
    ctx: &TicketContext<'_>,
    env: &SingleUseTicketEnvelope,
    extra_aad: &[u8],
    tape: &[u8; GGM_TAPE_BYTES],
) -> Option<Vec<u8>> {
    let TicketContext { setup, t, u_keys, profile, ref id, ref domain } = *ctx;
    let hdr_len = profile.header_bytes_for_rank(setup.k, setup.n);
    let (header, body) = env.ciphertext.split_at(hdr_len);
    // The tape that keys find is the one its first half expands to ([`ticket_tape_of_keys`]); another with the same half is found by nobody.
    if profile == GgmWrapProfile::SmallCommittee24 && expand_tape_from_seed16(domain, id, tape.first_chunk().expect("32 bytes")) != *tape {
        return None;
    }
    let mut reach = HeaderReach::default();
    if ggm_header(setup, domain, id, t, profile, u_keys, tape, &mut reach) != header || reach.reach() > adaptive::reconcile_radius(setup.ring.q) {
        return None;
    }
    let aead = ChaCha20Poly1305::new((&ggm_aead_key(domain, id, tape)).into());
    aead.decrypt(&Nonce::default(), Payload { msg: body, aad: &ggm_aad(domain, id, header, extra_aad) }).ok()
}

/// Deterministic public `reopen` of a [`SingleUseTicketEnvelope`] from its `32 B` `tape` alone
/// (`0` secret keys required; bit-exact Fujisaki–Okamoto header re-synthesis). A tape whose coins leave the reconciliation radius reopens nothing: no set of keys reads such
/// an envelope either ([`single_use_ticket_verdict`]).
pub fn reopen_single_use_ticket(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    tape: &[u8; GGM_TAPE_BYTES],
) -> Result<Vec<u8>, GgmEnvelopeError> {
    if !seals_to(setup, t, u_keys) {
        return Err(GgmEnvelopeError::Parameters);
    }
    if env.ciphertext.len() < SingleUseTicketEnvelope::header_bytes_for_setup(setup, t) + GGM_AEAD_TAG_BYTES {
        return Err(GgmEnvelopeError::Ciphertext);
    }
    let ctx = TicketContext::new(setup, env.epoch, env.slab_id, env.ticket_j, t, u_keys);
    ticket_plaintext_of_tape(&ctx, env, &env.token_aad(), tape).ok_or(GgmEnvelopeError::Ciphertext)
}

/// A release that its seat's column of the ticket admits. Only [`check_ticket_release`] makes one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedTicketRelease {
    member: usize,
    z: Vector,
}

impl CheckedTicketRelease {
    pub fn member(&self) -> usize {
        self.member
    }
}

/// `release` as a key of the column `u` of its seat: `z` with `u = A^T z + z' (mod q)` and no coefficient of `z` or `z'` beyond [`GGM_TICKET_KEY_BOUND`]. What a seat derives
/// from its tree is such a key ([`GgmTicketMaster::release_and_puncture`]). A seat whose column has no such key gives nothing that counts, as if it were silent.
pub fn check_ticket_release(setup: &Setup, u: &[Poly], release: &Release) -> Result<CheckedTicketRelease, GgmEnvelopeError> {
    check_release_within(setup, u, release, GGM_TICKET_KEY_BOUND)
        .map(|z| CheckedTicketRelease { member: release.member, z })
        .map_err(|_| GgmEnvelopeError::InvalidRelease(release.member))
}

/// What an envelope is, read with `t` checked keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GgmTicketVerdict {
    /// The tape that makes the envelope again, and what it sealed.
    Valid { tape: [u8; GGM_TAPE_BYTES], plaintext: Vec<u8> },
    /// No tape makes it. Nothing is read, by anybody.
    Void,
}

/// The tape that `keys` find in the header of `env`: each key reads its seat's share, and the shares are interpolated. `keys` are `t`, of distinct seats that have a key in
/// `u_keys`, and the header is whole.
fn ticket_tape_of_keys(ctx: &TicketContext<'_>, env: &SingleUseTicketEnvelope, keys: &[&CheckedTicketRelease]) -> [u8; GGM_TAPE_BYTES] {
    let TicketContext { setup, t, profile, ref id, ref domain, .. } = *ctx;
    let header = &env.ciphertext[..profile.header_bytes_for_rank(setup.k, setup.n)];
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
    for (key, share) in keys.iter().zip(shares.chunks_exact_mut(width)) {
        let i = key.member;
        xs.push((i + 1) as u16);
        let start = i * step;
        let dot = adaptive::inner_stride4(&c1, &key.z);
        let (hint_bytes, masked) = wraps[start..start + step]
            .split_first_chunk::<{ adaptive::COMPACT_HINT_BYTES }>()
            .expect("wrap bytes");
        let r_seed = adaptive::reconcile_open_64(&dot, hint_bytes, q);
        match profile {
            GgmWrapProfile::Compact10 => {
                let mask = adaptive::rom_compact_wrap_mask(domain, id, i, &r_seed);
                share[0] = u16::from_le_bytes([masked[0], masked[1]]) ^ mask;
            }
            GgmWrapProfile::SmallCommittee24 => {
                let mask = small24_wrap_mask(domain, id, i, &r_seed);
                for lane in 0..8 {
                    let lo = masked[2 * lane] ^ mask[2 * lane];
                    let hi = masked[2 * lane + 1] ^ mask[2 * lane + 1];
                    share[lane] = u16::from_le_bytes([lo, hi]);
                }
            }
        }
    }

    // The compact seed occupies 16 one-word rows, the small seed one eight-word row.
    let rows = match profile {
        GgmWrapProfile::Compact10 => 16,
        GgmWrapProfile::SmallCommittee24 => 1,
    };
    let targets = super::cipher::inputs_for(setup.n, rows);
    let mut bytes = interpolate(&xs, &shares, &targets, width).into_iter().flat_map(u16::to_le_bytes);
    match profile {
        GgmWrapProfile::Compact10 => std::array::from_fn(|_| bytes.next().expect("32 seed bytes")),
        GgmWrapProfile::SmallCommittee24 => {
            let seed = std::array::from_fn(|_| bytes.next().expect("16 seed bytes"));
            expand_tape_from_seed16(domain, id, &seed)
        }
    }
}

/// [`single_use_ticket_verdict`] with the body's authenticated data given by the caller.
pub(super) fn ticket_verdict(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    extra_aad: &[u8],
    releases: &[&CheckedTicketRelease],
) -> Result<GgmTicketVerdict, GgmEnvelopeError> {
    if !seals_to(setup, t, u_keys) || releases.len() > t {
        return Err(GgmEnvelopeError::Parameters);
    }
    if releases.len() < t {
        return Err(GgmEnvelopeError::TooFewReleases { got: releases.len(), need: t });
    }
    let mut seen = vec![false; setup.n];
    for r in releases {
        if r.member >= setup.n || u_keys[r.member].is_empty() {
            return Err(GgmEnvelopeError::InvalidRelease(r.member));
        }
        if std::mem::replace(&mut seen[r.member], true) {
            return Err(GgmEnvelopeError::DuplicateMember(r.member));
        }
    }
    if env.ciphertext.len() < SingleUseTicketEnvelope::header_bytes_for_setup(setup, t) + GGM_AEAD_TAG_BYTES {
        return Ok(GgmTicketVerdict::Void);
    }
    let ctx = TicketContext::new(setup, env.epoch, env.slab_id, env.ticket_j, t, u_keys);
    let tape = ticket_tape_of_keys(&ctx, env, releases);
    Ok(match ticket_plaintext_of_tape(&ctx, env, extra_aad, &tape) {
        Some(plaintext) => GgmTicketVerdict::Valid { tape, plaintext },
        None => GgmTicketVerdict::Void,
    })
}

/// What `env` is, read with exactly `t` releases of distinct seats, each checked against its seat's column in `u_keys` ([`check_ticket_release`]). An error is the caller's:
/// other parameters than the envelope's, or releases that are not such `t`. Nothing that a sender wrote is one: bytes that no tape makes are [`GgmTicketVerdict::Void`].
///
/// **Every such `t` releases give the same verdict.** Say one set finds a tape `T` and the verdict is valid. Then `T` makes the whole header, and its coins are inside the
/// reconciliation radius: with `c_1 = A r + delta (mod q)` and a checked key `z` of seat `i` (`u_i = A^T z + z'`, no coefficient of `z`, `z'` beyond
/// [`GGM_TICKET_KEY_BOUND`]), the seat's `<c_1, z>` is `<u_i, r> + <delta, z> - <z', r>`, at most [`adaptive::reconcile_radius`] from what the sender reconciled, in every
/// coordinate. So it reads the seed that masks its share ([`adaptive::reconcile_open_coord`]), and its share is the value of `T`'s polynomial at its seat. That holds for every
/// seat and every checked key of it, so any other `t` interpolate the same polynomial and find `T`, and what follows is a function of `T` and the envelope. A set whose verdict is
/// void therefore has no neighbour whose verdict is valid.
pub fn single_use_ticket_verdict(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    releases: &[CheckedTicketRelease],
) -> Result<GgmTicketVerdict, GgmEnvelopeError> {
    ticket_verdict(setup, t, u_keys, env, &env.token_aad(), &releases.iter().collect::<Vec<_>>())
}

/// Threshold-open a [`SingleUseTicketEnvelope`] using `>= t` single-use GGM releases for
/// `(env.slab_id, env.ticket_j)`, returning `(tape, plaintext)` iff re-encryption matches byte-for-byte. Every release is checked, so that a false one names its seat, and the
/// first `t` are read: which `t` makes no difference ([`single_use_ticket_verdict`]).
pub fn open_single_use_ticket(
    setup: &Setup,
    t: usize,
    u_keys: &[Vector],
    env: &SingleUseTicketEnvelope,
    releases: &[Release],
) -> Result<([u8; GGM_TAPE_BYTES], Vec<u8>), GgmEnvelopeError> {
    if !seals_to(setup, t, u_keys) {
        return Err(GgmEnvelopeError::Parameters);
    }
    if env.ciphertext.len() < SingleUseTicketEnvelope::header_bytes_for_setup(setup, t) + GGM_AEAD_TAG_BYTES {
        return Err(GgmEnvelopeError::Ciphertext);
    }

    let mut seen = vec![false; setup.n];
    let mut keys = Vec::with_capacity(t);
    for rel in releases {
        if rel.member >= setup.n || u_keys[rel.member].is_empty() {
            return Err(GgmEnvelopeError::InvalidRelease(rel.member));
        }
        if seen[rel.member] {
            return Err(GgmEnvelopeError::DuplicateMember(rel.member));
        }
        let key = check_ticket_release(setup, &u_keys[rel.member], rel)?;
        seen[rel.member] = true;
        if keys.len() < t {
            keys.push(key);
        }
    }
    if keys.len() < t {
        return Err(GgmEnvelopeError::TooFewReleases {
            got: keys.len(),
            need: t,
        });
    }
    match single_use_ticket_verdict(setup, t, u_keys, env, &keys)? {
        GgmTicketVerdict::Valid { tape, plaintext } => Ok((tape, plaintext)),
        GgmTicketVerdict::Void => Err(GgmEnvelopeError::Ciphertext),
    }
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

    use super::{GgmEnvelopeError, PreFetchedTicket, SpentTicketSerialSet, read, xof};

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
    fn window_root_matches_the_scalar_sampler() {
        // From the unbatched SHAKE reader and one leaf hash per column.
        let setup = Setup::new_single_use([0x23; 32], 64).unwrap();
        let master = GgmTicketMaster::from_seed(17, 9, [0x42; 32]);
        let tree = super::super::l1_window_ticket::L1WindowSeatTree::build(&setup, &master, 7, 1000, 0).unwrap();
        assert_eq!(tree.root(), [
            0xae, 0xd9, 0x50, 0x0d, 0xdb, 0xf8, 0xf7, 0xf1, 0x3d, 0x61, 0x9c, 0x7b, 0x36, 0x5c, 0xa2, 0xc9,
            0x93, 0x19, 0xf2, 0x4e, 0xa8, 0x14, 0x2a, 0xf8, 0x64, 0xf3, 0x76, 0x6f, 0xf3, 0x35, 0xb1, 0x20,
        ]);
    }

    #[test]
    fn slab_batches_match_individual_tickets_across_worker_boundaries() {
        for n in [4, 129, 513] {
            let setup = Setup::new_single_use([0x23; 32], n).unwrap();
            let mut master = GgmTicketMaster::from_seed(2, 9, [0x42; 32]);
            assert!(master.puncture_excluded(3, 2048));
            let count = if n == 4 { 512 } else { 16 };
            let tree = master.build_slab_tree(&setup, 3, count).unwrap();
            for j in 0..count {
                let bytes = master.column_bytes(&setup, 3, j).unwrap();
                let hash = ticket_u_leaf(9, 2, 3, j, &bytes);
                let column = tree.open_column(j).unwrap();
                assert_eq!(column.u_bytes, bytes);
                assert_eq!(verify_ticket_merkle(hash, j as usize, &column.path), tree.root());
            }
            assert_eq!(master.build_slab_root(&setup, 3, count), Ok(tree.root()));
            assert!(master.puncture_excluded(3, count - 1));
            assert!(master.puncture_excluded(3, 7));
            let error = GgmEnvelopeError::TicketAlreadyPunctured { slab_id: 3, ticket_j: 7 };
            assert_eq!(master.build_slab_root(&setup, 3, count), Err(error.clone()));
            assert_eq!(master.build_slab_tree(&setup, 3, count).unwrap_err(), error);
        }
    }

    #[test]
    fn a_puncture_wipes_the_nodes_it_was_given() {
        let mut nodes = GgmTicketMaster::from_seed(0, 1, [7; 32]).nodes;
        // A ticket out of the root, one beside it, one under another subtree, a slab with tickets gone from it, and one that is gone.
        for (path, bits, hit) in [
            (ticket_path(3, 5), 64, true),
            (ticket_path(3, 4), 64, true),
            (ticket_path(9, 0), 64, true),
            (ticket_path(3, 0), 32, true),
            (ticket_path(3, 5), 64, false),
        ] {
            let room = nodes.len() + usize::from(bits);
            let before: Vec<_> = nodes.iter().map(|n| (n.bits, n.prefix, *n.value)).collect();
            let (kept, was) = split_off(&mut nodes, path, bits);
            assert_eq!(was, hit);
            assert!(nodes.iter().all(|n| *n.value == [0; 32]), "a value stays in the old allocation");
            // It never moved: what a growing vector leaves behind is not wiped either.
            assert!(kept.len() <= room && kept.capacity() >= room);
            assert!(kept.iter().all(|n| !prefix_agrees(n.prefix, path, n.bits.min(bits))));
            // Each that stays is one that was there, or comes of one that was.
            for n in &kept {
                let (from, _, value) = before.iter().find(|b| b.0 <= n.bits && prefix_agrees(b.1, n.prefix, b.0)).unwrap();
                assert_eq!(*n.value, *ggm_descend(value, n.prefix, *from, n.bits));
            }
            nodes = kept;
        }
    }

    #[test]
    fn streamed_slab_roots_match_opening_trees() {
        let setup = Setup::new_single_use([0x23; 32], 64).unwrap();
        let mut master = GgmTicketMaster::from_seed(17, 9, [0x42; 32]);
        assert!(master.puncture_excluded(2, 7));
        for setup in [&setup, &Setup::new([0x23; 32], 64).unwrap()] {
            for (slab, count) in [(0, 1), (3, 2), (2, 4), (u32::MAX, 8), (3, 64)] {
                let tree = master.build_slab_tree(setup, slab, count).unwrap();
                assert_eq!(master.build_slab_root(setup, slab, count), Ok(tree.root()));
                assert_eq!(tree.columns_packed.len(), count as usize * setup.k * D * setup.bits / 8);
                for j in 0..count {
                    let opened = tree.open_column(j).unwrap();
                    let bytes = master.column_bytes(setup, slab, j).unwrap();
                    assert_eq!(opened.u_bytes, bytes);
                    let leaf = ticket_u_leaf(9, 17, slab, j, &bytes);
                    assert_eq!(verify_ticket_merkle(leaf, j as usize, &opened.path), tree.root());
                }
            }
        }
        assert_eq!(master.build_slab_tree(&setup, 2, 8).unwrap_err(), GgmEnvelopeError::TicketAlreadyPunctured { slab_id: 2, ticket_j: 7 });
        let fresh = GgmTicketMaster::from_seed(17, 9, [0x42; 32]);
        for count in [1u32, 8, 256] {
            let expected = 64 - count.trailing_zeros() as usize + count as usize - 1;
            TREE_STEPS.with(|steps| steps.set(0));
            let tree = fresh.build_slab_tree(&setup, 3, count).unwrap();
            TREE_STEPS.with(|steps| assert_eq!(steps.replace(0), expected));
            assert_eq!(fresh.build_slab_root(&setup, 3, count), Ok(tree.root()));
            TREE_STEPS.with(|steps| assert_eq!(steps.get(), expected));
        }
        for count in [0, 3, 1 << 17] {
            assert_eq!(master.build_slab_root(&setup, 3, count), Err(GgmEnvelopeError::Parameters));
        }
        assert!(master.puncture_excluded(3, 2));
        assert_eq!(
            master.build_slab_root(&setup, 3, 4),
            Err(GgmEnvelopeError::TicketAlreadyPunctured { slab_id: 3, ticket_j: 2 })
        );
    }

    /// An envelope brings its ticket's lease and its owner's word, after its ciphertext. The owner signs the bytes without that part, so the part changes nothing of what is signed;
    /// the same lease on another envelope, or another key's word on this one, makes it nobody's.
    #[test]
    fn an_envelope_brings_its_tickets_owner() {
        use ed25519_dalek::{Signer as _, SigningKey};
        let signed = |key: &Hash, word: &[u8], s: &[u8; 64]| {
            ed25519_dalek::VerifyingKey::from_bytes(key).is_ok_and(|k| k.verify_strict(word, &ed25519_dalek::Signature::from_bytes(s)).is_ok())
        };
        let (n, t, j, vault) = (4usize, 3usize, 5u32, [0x77; 32]);
        let setup = Setup::new_single_use([0x61; 32], n).unwrap();
        let seats: Vec<SigningKey> = (1..=n as u8).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let members: Vec<Hash> = seats.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let mut masters: Vec<_> = (0..n).map(|i| GgmTicketMaster::from_seed(i, 2, [i as u8 + 7; 32])).collect();
        let trees: Vec<_> = masters.iter_mut().map(|m| m.build_slab_tree(&setup, 1, 8).unwrap()).collect();
        let roots: Vec<Hash> = trees.iter().map(TicketSlabTree::root).collect();
        let columns: Vec<_> = trees.iter().map(|t| t.open_column(j).unwrap()).collect();
        let keys = verify_all_ticket_columns(&setup, 2, 1, j, 8, &roots, &columns).unwrap();
        let sealed = |what: &[u8], tape: u8| seal_single_use_ticket(&setup, 2, 1, j, t, &keys, None, what, &[tape; 32]).unwrap().0;
        let name = TicketName { vault, epoch: 2, slab_id: 1, ticket_j: j };
        let lease = |to: &SigningKey, who: std::ops::Range<usize>| {
            let owner = to.verifying_key().to_bytes();
            TicketLease { owner, signatures: who.map(|i| (i as u32, seats[i].sign(&name.lease_word(&owner)).to_bytes())).collect() }
        };
        let (alice, front) = (SigningKey::from_bytes(&[0xa1; 32]), SigningKey::from_bytes(&[0xf0; 32]));

        let bare = sealed(b"an order", 1);
        assert_eq!((bare.name(vault), bare.owned.as_ref(), bare.bare_bytes()), (name, None, bare.to_bytes()));
        assert_eq!(SingleUseTicketEnvelope::from_bytes(&bare.to_bytes()), Ok(bare.clone()));
        assert!(!bare.is_owned(vault, &members, 3, &signed));
        let mine = bare.clone().owned_by(vault, lease(&alice, 0..3), |w| alice.sign(w).to_bytes());
        assert!(mine.is_owned(vault, &members, 3, &signed));
        assert_eq!((mine.bare_bytes(), SingleUseTicketEnvelope::from_bytes(&mine.to_bytes())), (bare.to_bytes(), Ok(mine.clone())));
        // In another network, under another ticket, with one seat more asked for, or for another roster, it is not.
        assert!(!mine.is_owned([0x78; 32], &members, 3, &signed) && !mine.is_owned(vault, &members, 4, &signed) && !mine.is_owned(vault, &members[1..], 3, &signed));
        assert!(!SingleUseTicketEnvelope { ticket_j: j + 1, ..mine.clone() }.is_owned(vault, &members, 3, &signed));

        // Another envelope under the ticket: with the owner's part moved onto it, with the owner's lease and another key's word, and with the one seat that signs for a second key.
        let dummy = sealed(b"a dummy", 2);
        let moved = SingleUseTicketEnvelope { owned: mine.owned.clone(), ..dummy.clone() };
        let taken = dummy.clone().owned_by(vault, lease(&alice, 0..3), |w| front.sign(w).to_bytes());
        let alone = dummy.clone().owned_by(vault, lease(&front, 3..4), |w| front.sign(w).to_bytes());
        assert!([&moved, &taken, &alone].iter().all(|e| !e.is_owned(vault, &members, 3, &signed)));

        // The bytes: a flag that says more than is there or less, and anything after the owner's part.
        let wire = mine.to_bytes();
        assert_eq!(wire[24], 2);
        let mut flag = wire.clone();
        flag[24] = 0;
        assert_eq!(SingleUseTicketEnvelope::from_bytes(&flag), Err(GgmEnvelopeError::MalformedWireBytes));
        flag = bare.to_bytes();
        flag[24] = 2;
        assert_eq!(SingleUseTicketEnvelope::from_bytes(&flag), Err(GgmEnvelopeError::MalformedWireBytes));
        flag[24] = 4;
        assert_eq!(SingleUseTicketEnvelope::from_bytes(&flag), Err(GgmEnvelopeError::MalformedWireBytes));
        assert!(SingleUseTicketEnvelope::from_bytes(&[&wire[..], &[0]].concat()).is_err() && SingleUseTicketEnvelope::from_bytes(&wire[..wire.len() - 1]).is_err());
    }

    /// A slab that is made without some seats. An envelope under it is as long as one for all seats, has no share for those without keys, and is opened by as many of the others as open any
    /// envelope, and by no fewer, whatever a seat without keys gives. Its domain says which seats those are.
    #[test]
    fn a_slab_without_some_seats_is_opened_by_as_many_of_the_others() {
        for (n, t, rank, without) in [
            (4usize, 3usize, 4, vec![0usize]),
            (4, 3, 4, vec![2]),
            (7, 5, 4, vec![1, 6]),
            (27, 19, 4, vec![0, 3, 9, 26]),
            (7, 5, 5, vec![1, 6]),
            (27, 19, 5, vec![0, 3, 9, 26]),
        ] {
            let setup = Setup::with_rank([0x51; 32], n, rank).unwrap();
            let (epoch, slab, tickets, j) = (7u64, 3u32, 8u32, 2u32);
            let mut masters: Vec<_> = (0..n).map(|i| GgmTicketMaster::from_seed(i, epoch, [i as u8 + 1; 32])).collect();
            let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, slab, tickets).unwrap()).collect();
            let all: Vec<Hash> = trees.iter().map(TicketSlabTree::root).collect();
            let roots: Vec<Hash> = (0..n).map(|i| if without.contains(&i) { NO_TICKET_KEYS } else { all[i] }).collect();
            let of = TicketSlab { seed: [0x51; 32], epoch, slab_id: slab, tickets, threshold: t as u32, roots: roots.clone() };
            assert!(of.is_partial() && of.seats().count() == n - without.len() && of.seats().all(|i| !without.contains(&i)));
            let columns = |with: &[usize]| trees.iter().filter(|tr| with.contains(&tr.member())).map(|tr| tr.open_column(j).unwrap()).collect::<Vec<_>>();
            let held: Vec<usize> = of.seats().collect();

            // A column of a seat with keys gives its key, and no column is one of a seat without.
            let u = verify_all_ticket_columns(&setup, epoch, slab, j, tickets, &roots, &columns(&held)).unwrap();
            assert!((0..n).all(|i| u[i].is_empty() == without.contains(&i)));
            // Pin the concatenated roster transcript, including the optional missing-seat suffix.
            let profile = GgmWrapProfile::for_threshold(t);
            let check_domain = |keys: &[Vector], absent: &[usize]| {
                let mut bytes = setup.domain.to_vec();
                bytes.extend(epoch.to_le_bytes());
                bytes.extend(slab.to_le_bytes());
                bytes.extend(j.to_le_bytes());
                bytes.extend((t as u32).to_le_bytes());
                bytes.push(profile as u8);
                for key in keys {
                    bytes.extend(pack(key.iter().flatten().copied(), setup.bits));
                }
                if !absent.is_empty() {
                    bytes.extend_from_slice(b"ssq/ggm-ticket/without/v1");
                    for &i in absent {
                        bytes.extend((i as u32).to_le_bytes());
                    }
                }
                assert_eq!(ggm_ticket_domain(&setup, epoch, slab, j, t, profile, keys), read::<32>(&mut xof(&[b"ssq/ggm-ticket/domain/v1", &bytes])));
            };
            check_domain(&u, &without);
            let everybody: Vec<usize> = (0..n).collect();
            assert_eq!(verify_all_ticket_columns(&setup, epoch, slab, j, tickets, &roots, &columns(&everybody)), Err(GgmEnvelopeError::InvalidColumn(without[0])));
            let twice: Vec<_> = columns(&held).into_iter().chain(columns(&held[..1])).collect();
            assert_eq!(verify_all_ticket_columns(&setup, epoch, slab, j, tickets, &roots, &twice), Err(GgmEnvelopeError::DuplicateMember(held[0])));
            // Whoever has the columns of fewer seats has the keys of those: as many as open an envelope seal one, and fewer seal none.
            let few = verify_all_ticket_columns(&setup, epoch, slab, j, tickets, &roots, &columns(&held[..t - 1])).unwrap();
            assert_eq!(few.iter().filter(|k| !k.is_empty()).count(), t - 1);
            assert_eq!(seal_single_use_ticket(&setup, epoch, slab, j, t, &few, None, b"", &[0x33; 32]).map(|_| ()), Err(GgmEnvelopeError::Parameters));

            let (envelope, tape) = seal_single_use_ticket(&setup, epoch, slab, j, t, &u, None, b"a quorum's slab", &[0x33; 32]).unwrap();
            let header = SingleUseTicketEnvelope::header_bytes_for_setup(&setup, t);
            assert_eq!(envelope.ciphertext.len(), header + b"a quorum's slab".len() + GGM_AEAD_TAG_BYTES);
            // The envelope says whom it is sealed to, and one that is cut short says nothing.
            assert_eq!(single_use_envelope_seats(&setup, t, &envelope), Ok(held.clone()));
            let short = SingleUseTicketEnvelope { ciphertext: envelope.ciphertext[..header - 1].to_vec(), ..envelope.clone() };
            assert_eq!(single_use_envelope_seats(&setup, t, &short), Err(GgmEnvelopeError::Ciphertext));
            assert_eq!(reopen_single_use_ticket(&setup, t, &u, &envelope, &tape).unwrap(), b"a quorum's slab");
            // More seats than have keys open nothing: such an envelope is not made.
            assert_eq!(seal_single_use_ticket(&setup, epoch, slab, j, held.len() + 1, &u, None, b"", &[0x33; 32]).map(|_| ()), Err(GgmEnvelopeError::Parameters));

            let mut give = |i: usize| masters[i].release_and_puncture(&setup, slab, j).unwrap().into_release();
            let given: Vec<Release> = held.iter().map(|i| give(*i)).collect();
            let stray: Vec<Release> = without.iter().map(|i| give(*i)).collect();
            assert_eq!(open_single_use_ticket(&setup, t, &u, &envelope, &given[..t]).unwrap().1, b"a quorum's slab");
            assert_eq!(open_single_use_ticket(&setup, t, &u, &envelope, &given[held.len() - t..]).unwrap().1, b"a quorum's slab");
            assert_eq!(open_single_use_ticket(&setup, t, &u, &envelope, &given[..t - 1]).map(|_| ()), Err(GgmEnvelopeError::TooFewReleases { got: t - 1, need: t }));
            // What a seat without keys gives is none of the slab's, also beside fewer of the others than open it.
            let with_stray: Vec<Release> = given[..t - 1].iter().chain(&stray[..1]).cloned().collect();
            assert_eq!(open_single_use_ticket(&setup, t, &u, &envelope, &with_stray).map(|_| ()), Err(GgmEnvelopeError::InvalidRelease(without[0])));

            // The same keys with another seat left out, or with none, are another domain: nothing sealed for one is read for the other.
            let full = verify_all_ticket_columns(&setup, epoch, slab, j, tickets, &all, &columns(&everybody)).unwrap();
            check_domain(&full, &[]);
            assert!(open_single_use_ticket(&setup, t, &full, &envelope, &given[..t]).is_err());
            let (whole, _) = seal_single_use_ticket(&setup, epoch, slab, j, t, &full, None, b"a quorum's slab", &[0x33; 32]).unwrap();
            assert_ne!(whole.ciphertext, envelope.ciphertext);
            assert_eq!(single_use_envelope_seats(&setup, t, &whole), Ok(everybody.clone()));
        }
    }

    #[test]
    fn ggm_single_use_envelopes_work_at_n4_n27_2062b_and_n64_2432b_with_strict_leave_out_secrecy() {
        // Exact header byte targets from Lock C.2:
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(4, 3), 1_888);
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(27, 19), 2_062);
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(64, 43), 2_432);

        for (n, t, rank) in [(4, 3), (27, 19), (64, 43)].into_iter().flat_map(|(n, t)| [(n, t, 4), (n, t, 5)]) {
            let setup = Setup::with_rank([0x51; 32], n, rank).unwrap();
            let header = SingleUseTicketEnvelope::header_bytes_for_setup(&setup, t);
            assert_eq!(header, SingleUseTicketEnvelope::header_bytes_for(n, t) + (rank - 4) * 448);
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
            let (env_exc, tape_exc) = seal_single_use_ticket(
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

            // First passing candidates from full header construction, counting the original seed as zero.
            if rank == 5 && n == 64 {
                for (seed, attempt, tape) in [(0x77, 89u32, tape_inc), (0x88, 232u32, tape_exc)] {
                    assert_eq!(tape, read::<32>(&mut xof(&[b"ssq/ggm-ticket/reseal/v1", &[seed; 32], &attempt.to_le_bytes()])));
                }
            }
            assert_eq!(
                env_inc.ciphertext.len(),
                header + GGM_AEAD_TAG_BYTES + pt_bytes.len()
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

    /// `n` seats with keys of ticket `j` of a slab of four: the setup, the seats' trees, and the keys that a sender seals to.
    fn seats_of_a_ticket(n: usize, epoch: u64, slab: u32, j: u32) -> (Setup, Vec<GgmTicketMaster>, Vec<Vector>) {
        let setup = Setup::new_single_use([0x51; 32], n).unwrap();
        let masters: Vec<_> = (0..n).map(|i| GgmTicketMaster::from_seed(i, epoch, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, slab, 4).unwrap()).collect();
        let roots: Vec<Hash> = trees.iter().map(TicketSlabTree::root).collect();
        let columns: Vec<_> = trees.iter().map(|tr| tr.open_column(j).unwrap()).collect();
        let u = verify_all_ticket_columns(&setup, epoch, slab, j, 4, &roots, &columns).unwrap();
        (setup, masters, u)
    }

    /// Every way of taking `k` of `0..n`, ascending.
    fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
        fn go(from: usize, n: usize, k: usize, taken: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if taken.len() == k {
                return out.push(taken.clone());
            }
            for i in from..n {
                taken.push(i);
                go(i + 1, n, k, taken, out);
                taken.pop();
            }
        }
        let mut out = Vec::new();
        go(0, n, k, &mut Vec::new(), &mut out);
        out
    }

    /// One verdict an envelope, whichever seats' keys read it. A sealed envelope is valid with its plaintext under every set of `t` keys, in any order. An envelope whose
    /// wraps are as sealed for every seat but the last, and wrong there, is void under every set: also under the sets without the last seat, whose keys do find the tape,
    /// because the tape makes another wrap for that seat. Were the header compared at the wraps of the keys that read, such an envelope would be valid under some sets and void
    /// under the others.
    #[test]
    fn every_set_of_keys_reads_an_envelope_alike() {
        for (n, t) in [(4usize, 3usize), (7, 5), (27, 19)] {
            let (epoch, slab, j) = (7u64, 3u32, 1u32);
            let (setup, mut masters, u) = seats_of_a_ticket(n, epoch, slab, j);
            let (env, tape) = seal_single_use_ticket(&setup, epoch, slab, j, t, &u, None, b"one verdict", &[0x61; 32]).unwrap();
            let (other, _) = seal_single_use_ticket(&setup, epoch, slab, j, t, &u, None, b"one verdict", &[0x62; 32]).unwrap();
            let keys: Vec<CheckedTicketRelease> = masters
                .iter_mut()
                .map(|m| {
                    let given = m.release_and_puncture(&setup, slab, j).unwrap().into_release();
                    check_ticket_release(&setup, &u[given.member], &given).unwrap()
                })
                .collect();
            let sets = if n <= 7 {
                subsets(n, t)
            } else {
                vec![(0..t).collect(), (n - t..n).collect(), (0..n).filter(|i| i % 4 != 1).take(t).collect(), (0..n).rev().step_by(2).chain((0..n).filter(|i| i % 2 == 1)).take(t).collect()]
            };
            if n <= 7 {
                assert_eq!(sets.len(), if n == 4 { 4 } else { 21 });
            }
            let read = |env: &SingleUseTicketEnvelope, set: &[usize]| {
                single_use_ticket_verdict(&setup, t, &u, env, &set.iter().map(|i| keys[*i].clone()).collect::<Vec<_>>())
            };
            let valid = Ok(GgmTicketVerdict::Valid { tape, plaintext: b"one verdict".to_vec() });
            for set in &sets {
                assert_eq!(read(&env, set), valid, "n={n} {set:?}");
                let back: Vec<usize> = set.iter().rev().copied().collect();
                assert_eq!(read(&env, &back), valid, "n={n} {back:?}");
            }

            let step = GgmWrapProfile::for_threshold(t).wrap_bytes();
            let last = GGM_SHARED_C1_BYTES + (n - 1) * step;
            let wrong = |change: &dyn Fn(&mut [u8])| {
                let mut e = env.clone();
                change(&mut e.ciphertext[last..last + step]);
                e
            };
            let wrongs = [
                wrong(&|w| w[0] ^= 1),
                wrong(&|w| w[adaptive::COMPACT_HINT_BYTES] ^= 0x80),
                wrong(&|w| w.copy_from_slice(&other.ciphertext[last..last + step])),
                wrong(&|w| w.fill(0)),
            ];
            let honest: Vec<&CheckedTicketRelease> = keys[..t].iter().collect();
            for (which, wrong) in wrongs.iter().enumerate() {
                assert_ne!(wrong.ciphertext, env.ciphertext);
                assert_eq!(ticket_tape_of_keys(&TicketContext::new(&setup, epoch, slab, j, t, &u), wrong, &honest), tape, "n={n} wrong wrap {which}: the other seats' keys find the tape");
                for set in &sets {
                    assert_eq!(read(wrong, set), Ok(GgmTicketVerdict::Void), "n={n} wrong wrap {which} {set:?}");
                }
            }
            // And the shared part, the body, and an envelope cut short.
            let mut c1 = env.clone();
            c1.ciphertext[5] ^= 4;
            let mut body = env.clone();
            *body.ciphertext.last_mut().unwrap() ^= 1;
            let mut short = env.clone();
            short.ciphertext.truncate(last + step + GGM_AEAD_TAG_BYTES - 1);
            for set in &sets {
                for e in [&c1, &body, &short] {
                    assert_eq!(read(e, set), Ok(GgmTicketVerdict::Void));
                }
            }

            // What is not `t` keys of distinct seats is the caller's error, and no verdict.
            let all: Vec<usize> = (0..n).collect();
            assert_eq!(read(&env, &all[..t - 1]), Err(GgmEnvelopeError::TooFewReleases { got: t - 1, need: t }));
            assert_eq!(read(&env, &all[..t + 1]), Err(GgmEnvelopeError::Parameters));
            let mut twice = all[..t].to_vec();
            twice[t - 1] = 0;
            assert_eq!(read(&env, &twice), Err(GgmEnvelopeError::DuplicateMember(0)));
        }
    }

    /// Everything that a header's tape draws.
    #[derive(Default)]
    struct Drawn {
        r: Vector,
        delta: Vector,
        seats: Vec<(usize, [i64; adaptive::COMPACT_COORDS], [i32; adaptive::COMPACT_COORDS], [u8; adaptive::COMPACT_DITHER_BYTES])>,
        reach: HeaderReach,
    }

    impl HeaderCoins for Drawn {
        fn shared(&mut self, setup: &Setup, r: &[Poly], e: &[Poly], c1: &[Poly]) {
            self.reach.shared(setup, r, e, c1);
            let q = setup.ring.q;
            self.r = r.to_vec();
            self.delta = e
                .iter()
                .zip(c1)
                .map(|(e, c)| {
                    std::array::from_fn(|i| {
                        let d = (decompress(compress(c[i] as i64, q, GGM_SHARED_C1_BITS), q, GGM_SHARED_C1_BITS) - c[i]).rem_euclid(q);
                        e[i] + if d > q / 2 { d - q } else { d }
                    })
                })
                .collect();
        }

        fn seat(&mut self, member: usize, dot: &[i64; adaptive::COMPACT_COORDS], flood: &[i32; adaptive::COMPACT_COORDS], dither: &[u8; adaptive::COMPACT_DITHER_BYTES]) {
            self.reach.seat(member, dot, flood, dither);
            self.seats.push((member, *dot, *flood, *dither));
        }
    }

    /// The pair `(z, z')` with every coefficient `bound` or `-bound` (or zero), signed so that `<delta, z> - <z', r>` is `bound * (|delta|_1 + |r|_1)` at the stride-4
    /// coordinate `h`: as far as a key of that size can push it.
    fn pushed(delta: &[Poly], r: &[Poly], h: usize, bound: i32) -> (Vector, Vector) {
        let at = adaptive::COMPACT_STRIDE * h;
        let aligned = |against: &[Poly], sign: i32| -> Vector {
            against
                .iter()
                .map(|p| {
                    let mut out = [0; D];
                    for i in 0..D {
                        let wrap = if i <= at { 1 } else { -1 };
                        out[(D + at - i) % D] = sign * bound * wrap * p[i].signum();
                    }
                    out
                })
                .collect()
        };
        (aligned(delta, 1), aligned(r, -1))
    }

    /// The reconciliation boundary. A seat reads its share when what it computes, `<c_1, z>`, is within the radius of what the sender reconciled. For the keys that the
    /// seats do have, the difference is the `<delta, z> - <z', r> - flood` that [`HeaderReach`] bounds, coordinate by coordinate. For a key that pushes one coordinate as far
    /// as its size allows, a key of size 3 stays inside the reach and reads the sender's bits at every coordinate of every tape here, and a key of size 4, which the check
    /// of a release admitted before, reads other bits at some: with such a key one set of seats would find the tape and another would not. No column here has such a key (a
    /// header's coins are drawn from a hash of the columns), which is why this is arithmetic on the coins and no envelope.
    #[test]
    fn the_reach_of_a_tape_holds_every_key_of_three_and_a_key_of_four_passes_the_radius() {
        let (n, t, epoch, slab, j) = (4usize, 3usize, 7u64, 3u32, 2u32);
        let (setup, mut masters, u) = seats_of_a_ticket(n, epoch, slab, j);
        let q = setup.ring.q;
        let radius = adaptive::reconcile_radius(q);
        let profile = GgmWrapProfile::for_threshold(t);
        let id = single_use_ticket_id(&setup, epoch, slab, j);
        let domain = ggm_ticket_domain(&setup, epoch, slab, j, t, profile, &u);
        let given: Vec<FullRelease> = masters.iter_mut().map(|m| m.release_and_puncture(&setup, slab, j).unwrap()).collect();
        let short = |bytes: &[u8]| vectors(unpack(bytes, 4).map(|v| v - 4), setup.k);
        let norm1 = |v: &[Poly]| v.iter().flatten().map(|c| i64::from(c.unsigned_abs())).sum::<i64>();

        let (mut missed_at_four, mut widest, mut furthest) = (0usize, 0i64, 0i64);
        for seed in 0u8..12 {
            let tape = canonical_ggm_tape(&setup, epoch, slab, j, t, &u, &[seed; 32]);
            let mut drawn = Drawn::default();
            let header = ggm_header(&setup, &domain, &id, t, profile, &u, &tape, &mut drawn);
            assert_eq!(header, build_ggm_header(&setup, &domain, &id, t, profile, &u, &tape));
            let reach = drawn.reach.reach();
            let sum = norm1(&drawn.delta) + norm1(&drawn.r);
            assert_eq!(drawn.seats.len(), n);
            assert_eq!(reach, 3 * sum + drawn.seats.iter().flat_map(|s| s.2).map(|f| i64::from(f.unsigned_abs())).max().unwrap());
            assert!(reach <= radius, "tape {seed}: reach {reach} over {radius}");
            widest = widest.max(reach);
            let c1 = vectors(unpack(&header[..GGM_SHARED_C1_BYTES], GGM_SHARED_C1_BITS).map(|x| decompress(x, q, GGM_SHARED_C1_BITS)), setup.k);

            for (member, dot, flood, dither) in &drawn.seats {
                // The seat's own key: what it computes is where the bound's algebra puts it.
                let (z, z_err) = (short(&given[*member].z_bytes), short(&given[*member].z_err_bytes));
                assert!(z.iter().chain(&z_err).flatten().all(|c| c.abs() <= GGM_TICKET_KEY_BOUND));
                let computes = adaptive::inner_stride4(&c1, &z);
                let (dz, zr) = (adaptive::inner_stride4(&drawn.delta, &z), adaptive::inner_stride4(&z_err, &drawn.r));
                let betas: Vec<u8> = unpack(dither, 3).take(adaptive::COMPACT_COORDS).map(|b| b as u8).collect();
                for h in 0..adaptive::COMPACT_COORDS {
                    let reconciled = dot[h] + i64::from(flood[h]);
                    let off = dz[h] - zr[h] - i64::from(flood[h]);
                    assert_eq!((computes[h] - reconciled - off).rem_euclid(i64::from(q)), 0, "tape {seed} seat {member} coordinate {h}");
                    assert!(off.abs() <= reach);
                    furthest = furthest.max(off.abs());

                    // A key of each size that pushes this coordinate as far as it goes, either way.
                    let (hint, bits) = adaptive::reconcile_seal_coord(reconciled, betas[h], q);
                    assert_eq!(adaptive::reconcile_open_coord(computes[h], hint, q), bits);
                    for way in [1i64, -1] {
                        let at_three = way * 3 * sum - i64::from(flood[h]);
                        assert!(at_three.abs() <= reach);
                        assert_eq!(adaptive::reconcile_open_coord(reconciled + at_three, hint, q), bits, "tape {seed} seat {member} coordinate {h}");
                        let at_four = way * 4 * sum - i64::from(flood[h]);
                        if adaptive::reconcile_open_coord(reconciled + at_four, hint, q) != bits {
                            assert!(at_four.abs() > radius);
                            missed_at_four += 1;
                        }
                    }
                }
            }

            // Such keys are vectors: the pair for one coordinate, and its products.
            let h = (usize::from(seed) * 5 + 3) % adaptive::COMPACT_COORDS;
            for bound in [3, 4] {
                let (z, z_err) = pushed(&drawn.delta, &drawn.r, h, bound);
                assert!(z.iter().chain(&z_err).flatten().all(|c| c.abs() <= bound));
                assert_eq!(adaptive::inner_stride4(&drawn.delta, &z)[h] - adaptive::inner_stride4(&z_err, &drawn.r)[h], i64::from(bound) * sum);
            }
        }
        assert!(missed_at_four > 0, "no key of size 4 left the radius");
        println!("radius {radius}; widest reach of 12 tapes {widest}; furthest that a seat's own key was {furthest}; coordinates that a key of size 4 misread {missed_at_four}");
    }

    /// A release is a key of a ticket's column up to coefficients of 3. One of 4, in the key or in what it leaves of the column, is a key for the pairs of a batch
    /// ([`super::super::dirfree`]) and none here.
    #[test]
    fn a_release_beyond_three_is_no_key_of_a_ticket() {
        use super::super::dirfree::check_release_against_u;
        let setup = Setup::new_single_use([0x51; 32], 4).unwrap();
        let small: Vector = (0..setup.k).map(|p| std::array::from_fn(|i| ((7 * i + 3 * p) % 7) as i32 - 3)).collect();
        let none: Vector = vec![[0; D]; setup.k];
        let with_four = |v: &Vector| {
            let mut v = v.clone();
            v[1][17] = 4;
            v
        };
        let release = |z: &Vector| Release { member: 2, bytes: pack(z.iter().flatten().map(|&v| v + 4), 4) };
        for (z, z_err, admitted) in [(small.clone(), small.clone(), true), (small.clone(), none, true), (with_four(&small), small.clone(), false), (small.clone(), with_four(&small), false)] {
            let u = setup.product_plus(&z, &z_err, true);
            assert!(check_release_against_u(&setup, &u, &release(&z)).is_ok());
            assert_eq!(check_ticket_release(&setup, &u, &release(&z)).map(|k| k.member()), if admitted { Ok(2) } else { Err(GgmEnvelopeError::InvalidRelease(2)) });
        }
        // No key of a seat without a column.
        assert_eq!(check_ticket_release(&setup, &[], &release(&small)).map(|k| k.member()), Err(GgmEnvelopeError::InvalidRelease(2)));
    }

    /// With fewer than 16 seats to open it, a tape is the expansion of its first half, and that is the tape which keys find. A header made of a tape with the same half and
    /// another tail is made again by that tape, and by none that any keys find: it is void under keys, and so it reopens nothing.
    #[test]
    fn a_tape_that_no_keys_find_reopens_nothing() {
        let (n, t, epoch, slab, j) = (4usize, 3usize, 7u64, 3u32, 0u32);
        let (setup, mut masters, u) = seats_of_a_ticket(n, epoch, slab, j);
        let (env, tape) = seal_single_use_ticket(&setup, epoch, slab, j, t, &u, None, b"sealed", &[0x44; 32]).unwrap();
        let given: Vec<Release> = masters.iter_mut().map(|m| m.release_and_puncture(&setup, slab, j).unwrap().into_release()).collect();
        assert_eq!(reopen_single_use_ticket(&setup, t, &u, &env, &tape).unwrap(), b"sealed");
        assert_eq!(open_single_use_ticket(&setup, t, &u, &env, &given).unwrap(), (tape, b"sealed".to_vec()));

        let mut other = tape;
        other[31] ^= 1;
        let profile = GgmWrapProfile::for_threshold(t);
        let id = single_use_ticket_id(&setup, epoch, slab, j);
        let domain = ggm_ticket_domain(&setup, epoch, slab, j, t, profile, &u);
        let mut ciphertext = build_ggm_header(&setup, &domain, &id, t, profile, &u, &other);
        let aad = ggm_aad(&domain, &id, &ciphertext, &[0; 32]);
        let body = ChaCha20Poly1305::new((&ggm_aead_key(&domain, &id, &other)).into()).encrypt(&Nonce::default(), Payload { msg: b"sealed", aad: &aad }).unwrap();
        ciphertext.extend_from_slice(&body);
        let forged = SingleUseTicketEnvelope { ciphertext, ..env.clone() };
        assert_eq!(open_single_use_ticket(&setup, t, &u, &forged, &given), Err(GgmEnvelopeError::Ciphertext));
        assert_eq!(reopen_single_use_ticket(&setup, t, &u, &forged, &other), Err(GgmEnvelopeError::Ciphertext));
        assert_eq!(reopen_single_use_ticket(&setup, t, &u, &forged, &tape), Err(GgmEnvelopeError::Ciphertext));
    }
}
