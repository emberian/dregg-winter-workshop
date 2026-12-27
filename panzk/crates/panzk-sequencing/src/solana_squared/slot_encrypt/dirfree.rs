// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verification without the members' pairs, and pairs used by batches that have orders only.
//!
//! Each member commits to its admitted pairs of an epoch by one 32-byte
//! Merkle root ([`EpochTree::root`]). A verifier holds those N roots (4 KiB
//! at N = 128) and none of the pairs (1 MB a batch at N = 128).
//!
//! A batch without orders uses no pair and carries no bytes
//! ([`BatchTracker`]). A batch with at least one order uses the pair of
//! index `b`, the count of such batches before it:
//! * The t releasing members publish `(z_i, z'_i)` ([`FullRelease`]) with
//!   the Merkle path of `u_i` under `root_i`; the verifier computes
//!   `u_i = A^T z_i + z'_i (mod q)` and checks its leaf against `root_i`.
//! * Each of the `<= N - t` silent members needs an opened column
//!   ([`SilentColumn`]) of `u_j = a_j + c_j b_j` (half a pair) against
//!   `root_j`.
use super::{
    Admitted, Error, Hash, Mode, Release, Setup, Vector,
    block::{Entry, Invalid, KeyPart, Opened},
    cipher::{BlockCtx, tape_len_for},
    read,
    ring::{D, Poly},
    vectors,
    wire::{pack, unpack},
    xof,
};

/// A batch's slot, threshold, mode and identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotSpec {
    pub slot: u64,
    pub t: usize,
    pub mode: Mode,
    pub id: Hash,
}

const CHALLENGES: usize = 512;

/// The 9-bit name of the member's challenge, in `0..512`.
pub fn challenge_index(setup: &Setup, id: &Hash, member: usize) -> usize {
    let (shift, sign) = setup.code.challenge(id, member);
    shift | if sign > 0 { 256 } else { 0 }
}

fn monomial_of(index: usize) -> (usize, i32) {
    (index & 0xff, if (index >> 8) & 1 == 1 { 1 } else { -1 })
}

fn combine_pair(a: &[Poly], b: &[Poly], shift: usize, sign: i32, q: i32) -> Vector {
    a.iter()
        .zip(b)
        .map(|(pa, pb)| {
            std::array::from_fn(|h| {
                let v = pb[(D + h - shift) % D] * sign;
                let signed = pa[h] + if h < shift { -v } else { v };
                signed.rem_euclid(q)
            })
        })
        .collect()
}

fn u_leaf(batch: usize, c_idx: usize, u_packed: &[u8]) -> Hash {
    read(&mut xof(&[
        b"srpw/1/dirfree/u-leaf",
        &(batch as u32).to_le_bytes(),
        &(c_idx as u16).to_le_bytes(),
        u_packed,
    ]))
}

fn tree_node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"srpw/1/dirfree/node", left, right]))
}

fn empty_batch_leaf(batch: usize) -> Hash {
    read(&mut xof(&[
        b"srpw/1/dirfree/empty",
        &(batch as u32).to_le_bytes(),
    ]))
}

fn verify_merkle(mut hash: Hash, mut index: usize, path: &[Hash]) -> Hash {
    for sibling in path {
        hash = if index & 1 == 0 {
            tree_node(&hash, sibling)
        } else {
            tree_node(sibling, &hash)
        };
        index >>= 1;
    }
    hash
}

/// Hashes on the path of a key to its member's root, for an epoch of `epoch_slots` batches.
pub fn epoch_tree_depth(epoch_slots: usize) -> Option<usize> {
    if epoch_slots == 0 {
        return None;
    }
    let batch_cap = epoch_slots.next_power_of_two();
    Some((CHALLENGES.trailing_zeros() + batch_cap.trailing_zeros()) as usize)
}

/// Check an opened column of `(batch, id)` against its member's `root`: the member's public key `u_j` for the batch. Every verifier of a
/// column goes through here ([`BatchTracker::verify_slot`], [`public_keys`], [`succinct`](super::succinct)).
pub(crate) fn verify_silent_column(setup: &Setup, batch: usize, epoch_slots: usize, id: &Hash, root: &Hash, col: &SilentColumn) -> Result<Vector, DirFreeError> {
    let depth = epoch_tree_depth(epoch_slots).ok_or(DirFreeError::Parameters)?;
    let j = col.member;
    if j >= setup.n || col.u_bytes.len() != setup.k * D * setup.bits / 8 {
        return Err(DirFreeError::InvalidSilentColumn(j));
    }
    if batch >= epoch_slots {
        return Err(DirFreeError::BatchExhausted);
    }
    if col.path.len() != depth {
        return Err(DirFreeError::BadMerkleProof(j));
    }
    let u = vectors(unpack(&col.u_bytes, setup.bits), setup.k);
    if u.iter().flatten().any(|&v| v >= setup.ring.q) {
        return Err(DirFreeError::InvalidSilentColumn(j));
    }
    let c_idx = challenge_index(setup, id, j);
    let leaf = u_leaf(batch, c_idx, &col.u_bytes);
    if verify_merkle(leaf, batch * CHALLENGES + c_idx, &col.path) != *root {
        return Err(DirFreeError::BadMerkleProof(j));
    }
    Ok(u)
}

/// A releasing member's `(z_i, z'_i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FullRelease {
    pub member: usize,
    pub z_bytes: Vec<u8>,
    pub z_err_bytes: Vec<u8>,
}

impl FullRelease {
    pub fn into_release(self) -> Release {
        Release {
            member: self.member,
            bytes: self.z_bytes,
        }
    }
    pub fn to_release(&self) -> Release {
        Release {
            member: self.member,
            bytes: self.z_bytes.clone(),
        }
    }
}

/// `(z_i, z'_i)` with the Merkle path of its `u_i` to the member's epoch root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthenticatedRelease {
    pub release: FullRelease,
    pub path: Vec<Hash>,
}

impl AuthenticatedRelease {
    pub fn wire_len(&self) -> usize {
        2 + self.release.z_bytes.len() + self.release.z_err_bytes.len() + 32 * self.path.len()
    }
}

/// The column `u_j` of a silent member `j`, and its path to `root_j`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SilentColumn {
    pub member: usize,
    pub u_bytes: Vec<u8>,
    pub path: Vec<Hash>,
}

impl SilentColumn {
    pub fn wire_len(&self) -> usize {
        2 + self.u_bytes.len() + 32 * self.path.len()
    }
}

/// A member's Merkle tree of an epoch, which builders and senders hold; a
/// verifier needs its [`EpochTree::root`] alone.
pub struct EpochTree {
    member: usize,
    slots: usize,
    batch_cap: usize,
    bits: usize,
    q: i32,
    pairs: Vec<(Vector, Vector)>,
    /// Per batch `b < slots`: heap-ordered 512-leaf Merkle tree of `u(c)`.
    u_trees: Vec<Vec<Hash>>,
    /// Heap-ordered `batch_cap`-leaf outer Merkle tree over batches.
    batch_tree: Vec<Hash>,
}

impl EpochTree {
    pub fn new(setup: &Setup, admitted: &Admitted) -> Self {
        let slots = admitted.pairs.len();
        let batch_cap = slots.next_power_of_two();
        let bits = setup.bits;
        let q = setup.ring.q;
        let k = setup.k;
        let mut pairs = Vec::with_capacity(slots);
        let mut u_trees = Vec::with_capacity(slots);
        let mut batch_tree = vec![[0u8; 32]; 2 * batch_cap];

        for (b, raw) in admitted.pairs.iter().enumerate() {
            let mut vecs = vectors(unpack(raw, bits), 2 * k);
            let col_b = vecs.split_off(k);
            let col_a = vecs;
            let mut nodes = vec![[0u8; 32]; 2 * CHALLENGES];
            for c_idx in 0..CHALLENGES {
                let (shift, sign) = monomial_of(c_idx);
                let u = combine_pair(&col_a, &col_b, shift, sign, q);
                let packed = pack(u.into_iter().flatten(), bits);
                nodes[CHALLENGES + c_idx] = u_leaf(b, c_idx, &packed);
            }
            for idx in (1..CHALLENGES).rev() {
                nodes[idx] = tree_node(&nodes[2 * idx], &nodes[2 * idx + 1]);
            }
            batch_tree[batch_cap + b] = nodes[1];
            u_trees.push(nodes);
            pairs.push((col_a, col_b));
        }
        for b in slots..batch_cap {
            batch_tree[batch_cap + b] = empty_batch_leaf(b);
        }
        for idx in (1..batch_cap).rev() {
            batch_tree[idx] = tree_node(&batch_tree[2 * idx], &batch_tree[2 * idx + 1]);
        }
        Self {
            member: admitted.member,
            slots,
            batch_cap,
            bits,
            q,
            pairs,
            u_trees,
            batch_tree,
        }
    }

    /// The member's root of the epoch.
    pub fn root(&self) -> Hash {
        self.batch_tree[1]
    }

    /// Whether this is the tree of `admitted` as far as batch `batch` goes: the same member, as many batches, and the same pair there. Who
    /// takes trees made before beside registrations asks this, so that a root never vouches for another registration's pair.
    pub(crate) fn built_from(&self, admitted: &Admitted, batch: usize) -> bool {
        self.member == admitted.member && self.slots == admitted.pairs.len() && batch < self.slots && {
            let (a, b) = &self.pairs[batch];
            pack(a.iter().chain(b).flatten().copied(), self.bits) == admitted.pairs[batch]
        }
    }

    fn path_for(&self, batch: usize, c_idx: usize) -> Vec<Hash> {
        let mut path = Vec::new();
        let u_nodes = &self.u_trees[batch];
        let mut i = CHALLENGES + c_idx;
        while i > 1 {
            path.push(u_nodes[i ^ 1]);
            i >>= 1;
        }
        let mut j = self.batch_cap + batch;
        while j > 1 {
            path.push(self.batch_tree[j ^ 1]);
            j >>= 1;
        }
        path
    }

    /// Attach the Merkle path for `(batch, id)` to the member's `(z_i, z'_i)`.
    pub fn authenticate_release(
        &self,
        setup: &Setup,
        batch: usize,
        id: &Hash,
        release: FullRelease,
    ) -> Result<AuthenticatedRelease, Error> {
        if batch >= self.slots || release.member != self.member {
            return Err(Error::Parameters);
        }
        let c_idx = challenge_index(setup, id, self.member);
        Ok(AuthenticatedRelease {
            release,
            path: self.path_for(batch, c_idx),
        })
    }

    /// The member's column at `(batch, id)`, for when it does not release.
    pub fn open_silent_column(
        &self,
        setup: &Setup,
        batch: usize,
        id: &Hash,
    ) -> Result<SilentColumn, Error> {
        if batch >= self.slots {
            return Err(Error::Parameters);
        }
        let c_idx = challenge_index(setup, id, self.member);
        let (shift, sign) = monomial_of(c_idx);
        let (col_a, col_b) = &self.pairs[batch];
        let u = combine_pair(col_a, col_b, shift, sign, self.q);
        Ok(SilentColumn {
            member: self.member,
            u_bytes: pack(u.into_iter().flatten(), self.bits),
            path: self.path_for(batch, c_idx),
        })
    }
}

/// What a batch carries for a verifier with the roots alone: `Empty` (no
/// bytes, no pair used) when it has no orders, `Active` otherwise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DirectoryFreeWitness {
    Empty,
    Active {
        batch: usize,
        /// At least `t` releasing members' `(z_i, z'_i)`.
        releases: Vec<AuthenticatedRelease>,
        /// A column for each of the `N - |releases|` other members.
        silent: Vec<SilentColumn>,
        /// The batch's key part: tapes, and one key set where an order is void.
        part: KeyPart,
    },
}

impl DirectoryFreeWitness {
    /// Bytes of the releases and columns, without the key part.
    pub fn directory_witness_bytes(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Active {
                releases, silent, ..
            } => {
                releases.iter().map(AuthenticatedRelease::wire_len).sum::<usize>()
                    + silent.iter().map(SilentColumn::wire_len).sum::<usize>()
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DirFreeError {
    Parameters,
    EmptyWitnessOnActiveSlot,
    ActiveWitnessOnEmptySlot,
    WrongBatch { expected: usize, got: usize },
    BatchExhausted,
    DuplicateMember(usize),
    MissingMember(usize),
    TooFewReleases,
    InvalidRelease(usize),
    InvalidSilentColumn(usize),
    BadMerkleProof(usize),
    KeyPart(Invalid),
}

/// A verifier's state: the members' epoch roots (`32 * N` bytes) and the
/// count of batches that had orders.
#[derive(Clone, Debug)]
pub struct BatchTracker {
    roots: Vec<Hash>,
    slots: usize,
    next_batch: usize,
}

impl BatchTracker {
    pub fn new(roots: Vec<Hash>, epoch_slots: usize) -> Result<Self, DirFreeError> {
        if roots.is_empty() || epoch_slots == 0 {
            return Err(DirFreeError::Parameters);
        }
        Ok(Self {
            roots,
            slots: epoch_slots,
            next_batch: 0,
        })
    }

    /// Bytes held of the members' keys: `32 * N`.
    pub fn state_bytes(&self) -> usize {
        32 * self.roots.len()
    }

    /// Pairs used so far: one a batch that had orders.
    pub fn consumed_batches(&self) -> usize {
        self.next_batch
    }

    /// Check an opened column of `(batch, id)` against its member's root, and take its key.
    fn column(&self, setup: &Setup, id: &Hash, batch: usize, col: &SilentColumn, keys: &mut [Option<Vector>]) -> Result<(), DirFreeError> {
        let j = col.member;
        if j >= keys.len() {
            return Err(DirFreeError::InvalidSilentColumn(j));
        }
        if keys[j].is_some() {
            return Err(DirFreeError::DuplicateMember(j));
        }
        keys[j] = Some(verify_silent_column(setup, batch, self.slots, id, &self.roots[j], col)?);
        Ok(())
    }

    /// Check a batch's witness and key part against the roots. The count of
    /// used pairs moves exactly when the batch has orders and is accepted.
    pub fn verify_slot(
        &mut self,
        setup: &Setup,
        spec: &SlotSpec,
        cts: &[(u32, &[u8])],
        witness: &DirectoryFreeWitness,
    ) -> Result<Opened, DirFreeError> {
        let n = self.roots.len();
        if n != setup.n || spec.t > n || spec.t < 16 / spec.mode.width() {
            return Err(DirFreeError::Parameters);
        }
        if cts.is_empty() {
            return match witness {
                DirectoryFreeWitness::Empty => Ok(vec![]),
                DirectoryFreeWitness::Active { .. } => Err(DirFreeError::ActiveWitnessOnEmptySlot),
            };
        }
        let DirectoryFreeWitness::Active {
            batch,
            releases,
            silent,
            part,
        } = witness
        else {
            return Err(DirFreeError::EmptyWitnessOnActiveSlot);
        };
        if *batch != self.next_batch {
            return Err(DirFreeError::WrongBatch {
                expected: self.next_batch,
                got: *batch,
            });
        }
        if *batch >= self.slots {
            return Err(DirFreeError::BatchExhausted);
        }
        if releases.len() < spec.t {
            return Err(DirFreeError::TooFewReleases);
        }

        let mut u_keys: Vec<Option<Vector>> = vec![None; n];
        let rel_bytes = setup.k * D * 4 / 8;

        // u_i = A^T z_i + z'_i (mod q) for the releasing members.
        for auth in releases {
            let i = auth.release.member;
            if i >= n
                || auth.release.z_bytes.len() != rel_bytes
                || auth.release.z_err_bytes.len() != rel_bytes
            {
                return Err(DirFreeError::InvalidRelease(i));
            }
            if u_keys[i].is_some() {
                return Err(DirFreeError::DuplicateMember(i));
            }
            if Some(auth.path.len()) != epoch_tree_depth(self.slots) {
                return Err(DirFreeError::BadMerkleProof(i));
            }
            let z = vectors(unpack(&auth.release.z_bytes, 4).map(|v| v - 4), setup.k);
            let z_err = vectors(unpack(&auth.release.z_err_bytes, 4).map(|v| v - 4), setup.k);
            if z.iter().flatten().any(|&v| v > 4) || z_err.iter().flatten().any(|&v| v > 4) {
                return Err(DirFreeError::InvalidRelease(i));
            }
            let u = setup.product_plus(&z, &z_err, true);
            let u_packed = pack(u.iter().flatten().copied(), setup.bits);
            let c_idx = challenge_index(setup, &spec.id, i);
            let leaf = u_leaf(*batch, c_idx, &u_packed);
            let merkle_idx = (*batch * CHALLENGES) + c_idx;
            if verify_merkle(leaf, merkle_idx, &auth.path) != self.roots[i] {
                return Err(DirFreeError::BadMerkleProof(i));
            }
            u_keys[i] = Some(u);
        }

        // An opened column for each of the others.
        for col in silent {
            self.column(setup, &spec.id, *batch, col, &mut u_keys)?;
        }
        let all_u = all_of(u_keys)?;

        // The key part against u_0..u_{N-1}.
        let opened =
            check_key_part_with_u(setup, spec, &all_u, cts, part).map_err(DirFreeError::KeyPart)?;
        self.next_batch += 1;
        Ok(opened)
    }
}

/// Every member's key, or who is missing.
fn all_of(keys: Vec<Option<Vector>>) -> Result<Vec<Vector>, DirFreeError> {
    let one = |(i, u): (usize, Option<Vector>)| u.ok_or(DirFreeError::MissingMember(i));
    keys.into_iter().enumerate().map(one).collect()
}

/// The members' public keys for `(batch, id)`, from an opened column of each under its root.
pub(crate) fn public_keys(setup: &Setup, roots: &[Hash], epoch_slots: usize, id: &Hash, batch: usize, columns: &[SilentColumn]) -> Result<Vec<Vector>, DirFreeError> {
    let tracker = BatchTracker::new(roots.to_vec(), epoch_slots)?;
    if roots.len() != setup.n || batch >= epoch_slots {
        return Err(DirFreeError::Parameters);
    }
    // An absent seat cannot supply a column. An omitted *registered*
    // seat remains None and is refused by all_of.
    let mut keys: Vec<_> = roots.iter().map(|root| (*root == super::seal::ABSENT).then(Vec::new)).collect();
    for c in columns {
        tracker.column(setup, id, batch, c, &mut keys)?;
    }
    all_of(keys)
}

pub(crate) fn check_release_against_u(setup: &Setup, u: &[Poly], r: &Release) -> Result<Vector, Error> {
    check_release_within(setup, u, r, 4)
}

/// `r` as a key of `u`: its `z`, when no coefficient of `z` or of `u - A^T z (mod q)` is beyond `bound`.
pub(crate) fn check_release_within(setup: &Setup, u: &[Poly], r: &Release, bound: i32) -> Result<Vector, Error> {
    let i = r.member;
    if i >= setup.n || u.len() != setup.k || r.bytes.len() != setup.k * D * 4 / 8 {
        return Err(Error::InvalidRelease(i));
    }
    let z = vectors(unpack(&r.bytes, 4).map(|v| v - 4), setup.k);
    if z.iter().flatten().any(|&v| v.abs() > bound) {
        return Err(Error::InvalidRelease(i));
    }
    let az = setup.ring.apply(&setup.matrix, &z, true);
    if u.iter().flatten().zip(az.iter().flatten()).any(|(&a, &b)| {
        let d = (a - b).rem_euclid(setup.ring.q);
        d > bound && d < setup.ring.q - bound
    }) {
        return Err(Error::InvalidRelease(i));
    }
    Ok(z)
}

fn check_key_part_with_u(
    setup: &Setup,
    spec: &SlotSpec,
    u_keys: &[Vector],
    cts: &[(u32, &[u8])],
    part: &KeyPart,
) -> Result<Opened, Invalid> {
    if part.entries.len() != cts.len()
        || part
            .entries
            .iter()
            .zip(cts)
            .any(|(e, (tk, _))| e.ticket() != *tk)
    {
        return Err(Invalid::Tickets);
    }
    let void = part.entries.iter().any(|e| matches!(e, Entry::Void { .. }));
    let combined_keys = match (&part.keys, void) {
        (None, true) => return Err(Invalid::VoidWithoutKeys),
        (Some(_), false) => return Err(Invalid::KeysWithoutVoid),
        (None, false) => None,
        (Some(keys), true) => {
            if keys.len() != spec.t {
                return Err(Invalid::KeyCount);
            }
            let mut seen = vec![false; setup.n];
            let mut checked = Vec::with_capacity(spec.t);
            for r in keys {
                if r.member >= setup.n {
                    return Err(Invalid::Keys(Error::InvalidRelease(r.member)));
                }
                let z =
                    check_release_against_u(setup, &u_keys[r.member], r).map_err(Invalid::Keys)?;
                if seen[r.member] {
                    return Err(Invalid::Keys(Error::Duplicate(r.member)));
                }
                seen[r.member] = true;
                checked.push((r.member, z));
            }
            Some(checked)
        }
    };
    let ctx = BlockCtx::new(setup, spec.slot, spec.t, spec.mode, spec.id, u_keys);
    let expected_tape_len = tape_len_for(spec.t, spec.mode);
    let mut out = Vec::with_capacity(cts.len());
    for (e, &(ticket, ct)) in part.entries.iter().zip(cts) {
        match e {
            Entry::Opened { tape, .. } => {
                if tape.len() != expected_tape_len {
                    return Err(Invalid::Opened(ticket));
                }
                let tx = ctx.reopen(ct, tape).map_err(|_| Invalid::Opened(ticket))?;
                out.push((ticket, Some(tx)));
            }
            Entry::Void { .. } => {
                let keys = combined_keys.as_ref().expect("a void has a key set");
                if ctx.open(keys, ct).is_ok() {
                    return Err(Invalid::NotVoid(ticket));
                }
                out.push((ticket, None));
            }
        }
    }
    Ok(out)
}

/// The builder's witness for a batch, from the members' [`EpochTree`]s and the
/// releases that arrived: at least `t` valid ones when the batch has orders,
/// and nothing when it has none.
pub fn build_directory_free_witness(
    setup: &Setup,
    trees: &[EpochTree],
    admitted: &[Admitted],
    batch: usize,
    spec: &SlotSpec,
    cts: &[(u32, &[u8])],
    full_releases: &[FullRelease],
) -> Result<DirectoryFreeWitness, Error> {
    if cts.is_empty() {
        return Ok(DirectoryFreeWitness::Empty);
    }
    if trees.len() != setup.n || admitted.len() != setup.n {
        return Err(Error::Parameters);
    }
    let pairs: Vec<&[u8]> = admitted
        .iter()
        .map(|a| {
            a.pairs
                .get(batch)
                .map(Vec::as_slice)
                .ok_or(Error::Parameters)
        })
        .collect::<Result<_, _>>()?;
    let committee = setup.committee_of(spec.slot, &pairs, spec.t, spec.mode)?;

    let mut chosen_auth = Vec::with_capacity(spec.t);
    let mut chosen_short = Vec::with_capacity(spec.t);
    let mut is_releaser = vec![false; setup.n];
    for fr in full_releases {
        if chosen_auth.len() >= spec.t || fr.member >= setup.n || is_releaser[fr.member] {
            continue;
        }
        let short = fr.to_release();
        if committee.check(&spec.id, &short).is_ok() {
            // z' is u - A^T z exactly, or the leaf is another.
            if fr.z_err_bytes.len() != setup.k * D * 4 / 8 {
                continue;
            }
            let z = vectors(unpack(&fr.z_bytes, 4).map(|v| v - 4), setup.k);
            let z_err = vectors(unpack(&fr.z_err_bytes, 4).map(|v| v - 4), setup.k);
            if z_err.iter().flatten().any(|&v| v > 4) {
                continue;
            }
            if setup.product_plus(&z, &z_err, true) != committee.public_key(fr.member, &spec.id) {
                continue;
            }
            let auth =
                trees[fr.member].authenticate_release(setup, batch, &spec.id, fr.clone())?;
            is_releaser[fr.member] = true;
            chosen_auth.push(auth);
            chosen_short.push(short);
        }
    }
    if chosen_auth.len() < spec.t {
        return Err(Error::TooFew);
    }
    let mut silent = Vec::with_capacity(setup.n - chosen_auth.len());
    for (j, &rel) in is_releaser.iter().enumerate() {
        if !rel {
            silent.push(trees[j].open_silent_column(setup, batch, &spec.id)?);
        }
    }
    let part = committee.key_part(&spec.id, cts, &chosen_short)?;
    Ok(DirectoryFreeWitness::Active {
        batch,
        releases: chosen_auth,
        silent,
        part,
    })
}
