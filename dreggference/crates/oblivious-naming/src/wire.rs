// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bytes of a transaction, of a directory's root, and of a whole directory of global handles.

use super::*;

/// A cursor over bytes that somebody else made.
pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(a)
    }

    pub fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }

    pub fn u64(&mut self) -> Option<u64> {
        self.fixed().map(u64::from_le_bytes)
    }

    pub fn u32(&mut self) -> Option<u32> {
        self.fixed().map(u32::from_le_bytes)
    }

    fn part(&mut self, most: usize) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        if n > most { None } else { self.take(n) }
    }
}

/// The largest transaction. At 128 bits a uniform proof is 106 KB and checks in 14 ms, and one by `MicroVoleith` is 522 KB and checks in 153 ms.
pub const MAX_TX_BYTES: usize = 1 << 20;
const TX_MAGIC: &[u8; 8] = b"DRGNTX01";
const DIR_MAGIC: &[u8; 8] = b"DRGNDIR2";

impl ZeroRevealStatement {
    fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.name_key);
        for d in [&self.auth_root, &self.new_owner_auth_root, &self.directory_scope, &self.fee_nullifier, &self.record_ct_digest, &self.action_digest] {
            out.extend(d);
        }
        out.extend(self.lease_era.to_le_bytes());
        out.extend(self.action_kind.to_le_bytes());
    }

    fn read(r: &mut Reader<'_>) -> Option<Self> {
        Some(Self {
            name_key: r.fixed()?,
            auth_root: r.fixed()?,
            new_owner_auth_root: r.fixed()?,
            directory_scope: r.fixed()?,
            fee_nullifier: r.fixed()?,
            record_ct_digest: r.fixed()?,
            action_digest: r.fixed()?,
            lease_era: r.u64()?,
            action_kind: r.u64()?,
        })
    }
}

impl ZeroRevealTx {
    /// The statement, the sequence number it replaces, the sealed record, and the proof under a byte that says of which kind it is.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = TX_MAGIC.to_vec();
        self.statement.write(&mut out);
        out.extend(self.expected_record_seq.to_le_bytes());
        out.extend(self.sealed_record.to_bytes());
        match &self.proof {
            ZeroRevealProof::MicroVoleith { proof, .. } => {
                out.push(0);
                out.extend(proof.to_bytes());
            }
            ZeroRevealProof::UniformPlan { profile, proof } => {
                out.push(1 + *profile as u8);
                out.extend(proof.to_bytes());
            }
        }
        out
    }

    /// Back, for bytes that [`Self::to_bytes`] makes. The proof is not checked.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() > MAX_TX_BYTES {
            return None;
        }
        let mut r = Reader(b);
        if r.fixed()? != *TX_MAGIC {
            return None;
        }
        let (statement, expected_record_seq) = (ZeroRevealStatement::read(&mut r)?, r.u64()?);
        let sealed_record = SealedNamingRecord::from_bytes(r.take(SEALED_RECORD_WIRE_BYTES)?).ok()?;
        let proof = match r.take(1)?[0] {
            0 => {
                let proof = MicroVoleithProof::from_bytes(r.0)?;
                ZeroRevealProof::MicroVoleith { profile: proof.profile, proof }
            }
            k => {
                let profile = [BinZkProfile::Everyday80, BinZkProfile::Standard128].into_iter().find(|p| 1 + *p as u8 == k)?;
                ZeroRevealProof::UniformPlan { profile, proof: SlabCircuitProof::from_wire_bytes(r.0).ok()? }
            }
        };
        let tx = Self { statement, sealed_record, proof, expected_record_seq };
        (tx.to_bytes() == b).then_some(tx)
    }
}

impl DirectoryRoot {
    pub const BYTES: usize = 32 + 1 + DIGEST_BYTES + 8 + DIGEST_BYTES + 32 + 8 + 8;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.directory_scope.to_vec();
        out.push(self.depth as u8);
        out.extend(self.gap_root);
        out.extend(self.next_free_idx.to_le_bytes());
        out.extend(self.record_root);
        out.extend(self.forced_queue_root);
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.current_slot.to_le_bytes());
        out
    }

    /// The root that these parts make: whoever holds its digest from elsewhere compares [`Self::root_digest`].
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let (directory_scope, depth) = (r.fixed()?, r.take(1)?[0] as usize);
        let (gap_root, next_free_idx, record_root, forced_queue_root, epoch, current_slot) = (r.fixed()?, r.u64()?, r.fixed()?, r.fixed()?, r.u64()?, r.u64()?);
        ((4..=32).contains(&depth) && r.0.is_empty())
            .then(|| Self::of_parts(directory_scope, depth, gap_root, next_free_idx, record_root, forced_queue_root, epoch, current_slot))
    }
}

/// What a directory is made again from.
struct Parts {
    window: u64,
    nullifiers: Vec<[u8; 32]>,
    forced: Vec<ForcedInclusionItem>,
    uploads: Vec<forced::Upload>,
}

impl ObliviousDirectory {
    fn write_entries(&self, out: &mut Vec<u8>) {
        out.extend((self.entries_by_slot.len() as u32).to_le_bytes());
        self.entries_by_slot.values().for_each(|e| out.extend(e.to_bytes()));
    }

    /// All of a directory of global handles: what a node keeps. `None` for one that has names of another namespace, whose keys and discharges
    /// are not in it.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        if !self.scoped_public_kem_ct.is_empty() || self.entries_by_slot.values().any(|e| e.controller != [0; 32]) {
            return None;
        }
        let mut out = DIR_MAGIC.to_vec();
        out.extend(self.directory_scope);
        out.push(self.depth() as u8);
        for n in [self.force_inclusion_window, self.epoch, self.current_slot] {
            out.extend(n.to_le_bytes());
        }
        self.write_entries(&mut out);
        out.extend((self.spent_fee_nullifiers.len() as u32).to_le_bytes());
        self.spent_fee_nullifiers.iter().for_each(|n| out.extend(n));
        out.extend((self.forced_box.len() as u32).to_le_bytes());
        for i in &self.forced_box {
            let tx = i.tx.to_bytes();
            out.extend(i.enqueued_slot.to_le_bytes());
            out.extend(i.deadline_slot.to_le_bytes());
            out.extend((tx.len() as u32).to_le_bytes());
            out.extend(tx);
        }
        out.extend((self.uploads.len() as u32).to_le_bytes());
        self.uploads.iter().for_each(|u| u.write(&mut out));
        Some(out)
    }

    /// Read [`Self::to_bytes`]. Its proofs are not checked again: the caller compares the root.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        if r.fixed()? != *DIR_MAGIC {
            return None;
        }
        let (scope, depth) = (r.fixed()?, r.take(1)?[0] as usize);
        let (window, epoch, slot) = (r.u64()?, r.u64()?, r.u64()?);
        let entries = read_entries(&mut r)?;
        let nullifiers = (0..r.u32()?).map(|_| r.fixed()).collect::<Option<_>>()?;
        let forced = (0..r.u32()?)
            .map(|_| {
                let (enqueued_slot, deadline_slot) = (r.u64()?, r.u64()?);
                Some(ForcedInclusionItem { enqueued_slot, deadline_slot, tx: ZeroRevealTx::from_bytes(r.part(MAX_TX_BYTES)?)? })
            })
            .collect::<Option<_>>()?;
        let uploads = (0..r.u32()?).map(|_| forced::Upload::read(&mut r)).collect::<Option<_>>()?;
        if !r.0.is_empty() {
            return None;
        }
        Self::again(scope, depth, epoch, slot, entries, Parts { window, nullifiers, forced, uploads })
    }

    fn again(scope: [u8; 32], depth: usize, epoch: u64, slot: u64, entries: Vec<SealedDirectoryEntry>, p: Parts) -> Option<Self> {
        let mut d = Self::new(scope, depth, p.window).ok()?;
        for e in entries {
            // An entry's slot is the one that its registration took.
            if e.slot_idx != d.gap_tree.next_free_idx() || e.controller != [0; 32] {
                return None;
            }
            d.gap_tree.apply_batch(&[e.name_key]).ok()?;
            d.record_tree.set_leaf(e.slot_idx, e.leaf_hash());
            d.slot_by_name_key.insert(e.name_key, e.slot_idx);
            d.entries_by_slot.insert(e.slot_idx, e);
        }
        (d.epoch, d.current_slot) = (epoch, slot);
        d.spent_fee_nullifiers = p.nullifiers.into_iter().collect();
        d.forced_box = p.forced.into();
        d.uploads = p.uploads;
        Some(d)
    }

    /// The root and every entry: what a reader who takes the whole directory gets, and what anybody makes a mirror of their own from.
    pub fn published(&self) -> Vec<u8> {
        let mut out = self.directory_root().to_bytes();
        self.write_entries(&mut out);
        out
    }
}

fn read_entries(r: &mut Reader<'_>) -> Option<Vec<SealedDirectoryEntry>> {
    let n = r.u32()? as usize;
    // Bounded by the bytes there are, before anything is allocated.
    let b = r.take(n.checked_mul(SEALED_ENTRY_WIRE_BYTES)?)?;
    b.chunks_exact(SEALED_ENTRY_WIRE_BYTES).map(|e| SealedDirectoryEntry::from_bytes(e).ok()).collect()
}

/// A whole directory in a reader's hands. Looking up a name in it tells nobody anything.
pub struct WholeDirectory {
    root: DirectoryRoot,
    dir: ObliviousDirectory,
}

impl WholeDirectory {
    /// Read [`ObliviousDirectory::published`], and check it all against `root`, which the reader has from elsewhere.
    pub fn read(b: &[u8], root: &DirectoryRoot) -> Result<Self, NamingError> {
        let lies = || NamingError::LyingMirror("not the directory of this root".into());
        let mut r = Reader(b);
        if DirectoryRoot::from_bytes(r.take(DirectoryRoot::BYTES).ok_or_else(lies)?) != Some(*root) {
            return Err(lies());
        }
        let entries = read_entries(&mut r).filter(|_| r.0.is_empty()).ok_or_else(lies)?;
        let parts = Parts { window: 1, nullifiers: vec![], forced: vec![], uploads: vec![] };
        let dir = ObliviousDirectory::again(root.directory_scope, root.depth, root.epoch, root.current_slot, entries, parts).ok_or_else(lies)?;
        if dir.gap_tree.state_digest() != root.gap_state_digest || dir.record_tree.root() != root.record_root {
            return Err(lies());
        }
        Ok(Self { root: *root, dir })
    }

    /// The directory, to serve it to others.
    pub fn directory(&self) -> &ObliviousDirectory {
        &self.dir
    }

    /// The name's record, or the gap that shows there is none.
    pub fn lookup(&self, name: &str) -> Result<ObliviousLookupResult, NamingError> {
        let key = derive_name_key(name)?;
        let tree = &self.dir.gap_tree;
        let at = |slot_idx: u64| BucketGapItem { slot_idx, leaf: tree.leaf(slot_idx), gap_merkle_path: tree.merkle_path(slot_idx) };
        if let Some(&slot) = self.dir.slot_by_name_key.get(&key) {
            return verify_and_open_record_row(&record_row(&self.dir, slot), &self.root, name, &key, at(slot)).map(ObliviousLookupResult::Found);
        }
        let holds = |l: &GapLeaf| cmp_digest50(&l.lo, &key) == Ordering::Less && cmp_digest50(&key, &l.hi) == Ordering::Less;
        let slot = tree.live_leaves().iter().position(holds).ok_or(NamingError::PirDecodeFailed("a tree without the key's gap"))? as u64;
        let item = at(slot);
        let proof = GapNonExistenceProof { name_key: key, slot_idx: slot, gap_leaf: item.leaf, gap_merkle_path: item.gap_merkle_path };
        verify_non_existence_proof(&proof, &self.root)?;
        Ok(ObliviousLookupResult::NotFound(proof))
    }
}
