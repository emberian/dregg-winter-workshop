//! Public receipt replay relative to a locally trusted, already funded ledger.
//! The checkpoint pin authenticates the entire transcript. The journal head alone
//! cannot substitute for that pin, since it does not directly hash nullifiers.

use super::*;
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};

const MAGIC: &[u8; 8] = b"P5CELLS1";

fn hash(bytes: &[u8]) -> [u8; 32] {
    let mut output = [0; 32];
    turboshake256(bytes, 0x1f, &mut output);
    output
}

fn put_set<const N: usize>(w: &mut WireWriter, set: &HashSet<[u8; N]>) {
    let mut sorted: Vec<_> = set.iter().collect();
    sorted.sort_unstable();
    w.usize(sorted.len());
    for item in sorted {
        w.raw(item);
    }
}

// A balanced transfer has no delta for its asset. An absent balance and
// an explicit zero have identical semantics in both settlement and queries.
fn put_balances(w: &mut WireWriter, balances: &BTreeMap<BushelId, u128>) {
    let nonzero = balances.iter().filter(|(_, amount)| **amount != 0);
    w.usize(nonzero.clone().count());
    for (&asset, &amount) in nonzero {
        w.u64(asset);
        w.u128(amount);
    }
}

impl UnifiedPool5CellLedger {
    fn state_digest(&self) -> Result<[u8; 32], &'static str> {
        let mut w = WireWriter::new();
        w.raw(b"DRGPOOL5/CELLPORT/STATE/v1");
        w.raw(&self.pool_scope);
        w.usize(self.pool_tree.depth());
        w.u32(self.pool_tree.len());
        w.raw(&self.pool_root());
        w.usize(self.known_roots.len());
        for root in &self.known_roots {
            w.raw(root);
        }
        put_set(&mut w, &self.spent_nullifiers);
        put_set(&mut w, &self.existing_commitments);
        put_set(&mut w, &self.trusted_deposit_anchors);
        put_set(&mut w, &self.consumed_deposits);
        w.usize(self.registry.by_bushel.len());
        for (&asset, id) in &self.registry.by_bushel {
            w.u64(asset);
            w.raw(id);
        }
        put_balances(&mut w, &self.pool_supply);
        w.usize(self.cells.len());
        for (&(class, instance), cell) in &self.cells {
            let CellAuthorityPolicy::MlDsa44Key(pk) = &cell.authority else {
                return Err("Pool5 checkpoints require ML-DSA cell authorities");
            };
            w.u64(class);
            w.u64(instance);
            w.raw(pk);
            w.raw(&cell.umem_root);
            put_balances(&mut w, &cell.balances);
        }
        w.raw(&self.journal_head);
        Ok(hash(&w.bytes))
    }

    fn genesis_digest(&self) -> Result<[u8; 32], &'static str> {
        if !self.journal.is_empty() {
            return Err("Pool5 funded genesis already has cell turns");
        }
        self.state_digest()
    }

    /// Encode a bounded checkpoint of settled turns since a trusted deposit
    /// prefix. All anchors, assets and ML-DSA cells must be enrolled in that
    /// prefix. New deposits and changes of authority require a new base.
    pub fn checkpoint_bytes(&self, funded_genesis: &Self) -> Result<Vec<u8>, &'static str> {
        let count = |n: usize| u32::try_from(n).map_err(|_| "Pool5 checkpoint count");
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        w.raw(&funded_genesis.genesis_digest()?);
        w.raw(&self.state_digest()?);
        w.u32(count(self.journal.len())?);
        for r in &self.journal {
            w.u64(r.cell_id.0);
            w.u64(r.cell_id.1);
            w.raw(&r.post_state_commit);
            w.raw(&r.bus_commit48);
            w.u32(count(r.spent_nullifiers.len())?);
            for nf in &r.spent_nullifiers {
                w.raw(nf);
            }
            w.u32(count(r.minted_leaves.len())?);
            for (_, cm) in &r.minted_leaves {
                w.raw(cm);
            }
            w.u32(count(r.pool_leg_deltas.len())?);
            for delta in &r.pool_leg_deltas {
                w.u64(delta.asset);
                w.u64(delta.delta);
            }
            if w.bytes.len() > MAX_WIRE_BYTES {
                return Err("Pool5 checkpoint too large");
            }
        }
        // Refuse to write any ledger that this transcript cannot reconstruct.
        let bytes = w.finish();
        let recovered =
            Self::restore_checkpoint(funded_genesis, &bytes, Self::checkpoint_digest(&bytes))?;
        if recovered.journal != self.journal {
            return Err("Pool5 journal cannot be reconstructed");
        }
        Ok(bytes)
    }

    /// Digest of the entire versioned checkpoint including its funded base.
    pub fn checkpoint_digest(bytes: &[u8]) -> [u8; 32] {
        hash(bytes)
    }

    /// Recover *previously verified* public effects without note openings,
    /// authorizations or spend keys. The caller must supply an independently
    /// trusted current digest or authenticate the containing checkpoint first.
    /// A digest supplied by the same untrusted store cannot prevent forgery
    /// or rollback. Failure leaves the supplied base untouched.
    pub fn restore_checkpoint(
        funded_genesis: &Self,
        bytes: &[u8],
        expected: [u8; 32],
    ) -> Result<Self, &'static str> {
        let mut d = WireReader::new(bytes).map_err(|_| "Pool5 checkpoint too large")?;
        if Self::checkpoint_digest(bytes) != expected {
            return Err("Pool5 checkpoint digest mismatch");
        }
        if d.take(MAGIC.len()).ok() != Some(MAGIC.as_slice())
            || d.arr().ok() != Some(funded_genesis.genesis_digest()?)
        {
            return Err("wrong Pool5 checkpoint version or funded genesis");
        }
        let terminal = d.arr::<32>().map_err(|_| "missing Pool5 state digest")?;
        let turns = d
            .count(16 + 50 + 48 + 12, usize::MAX)
            .map_err(|_| "Pool5 turn count")?;
        let mut ledger = funded_genesis.clone();
        for _ in 0..turns {
            ledger
                .replay_turn(&mut d)
                .map_err(|_| "invalid Pool5 checkpoint turn")?;
        }
        d.end().map_err(|_| "trailing Pool5 checkpoint bytes")?;
        if ledger.state_digest()? != terminal {
            return Err("Pool5 state does not match the replayed turn journal");
        }
        Ok(ledger)
    }

    fn replay_turn(&mut self, d: &mut WireReader<'_>) -> Result<(), WireError> {
        let cell_id = (d.u64()?, d.u64()?);
        let cell = self
            .cells
            .get_mut(&cell_id)
            .ok_or(WireError::Invalid("cell"))?;
        let pre_state_commit = cell.umem_root;
        let post_state_commit = d.arr()?;
        let bus_commit48 = d.arr()?;
        let mut spent_nullifiers = Vec::new();
        for _ in 0..d.count(32, usize::MAX)? {
            let nf = d.arr()?;
            if is_zero_32(&nf) || !self.spent_nullifiers.insert(nf) {
                return Err(WireError::Invalid("nullifier"));
            }
            spent_nullifiers.push(nf);
        }
        let mut minted_leaves = Vec::new();
        for _ in 0..d.count(32, usize::MAX)? {
            let cm = d.arr()?;
            if !self.existing_commitments.insert(cm) {
                return Err(WireError::Invalid("duplicate commitment"));
            }
            let (idx, _) = self
                .pool_tree
                .insert(cm)
                .ok_or(WireError::Invalid("leaf"))?;
            minted_leaves.push((idx, cm));
        }
        let new_pool_root = self.pool_tree.root();
        if !minted_leaves.is_empty() && self.known_roots_set.insert(new_pool_root) {
            self.known_roots.push(new_pool_root);
        }
        // The pool leg records notes_in - notes_out, split into signed
        // i64 chunks. Positive chunks move supply into cell escrow.
        let mut pool_leg_deltas: Vec<AssetDelta> = Vec::new();
        for _ in 0..d.count(16, usize::MAX)? {
            let asset = d.u64()?;
            let delta = d.i64()?;
            if self.registry.to_pool5(asset).is_none() || matches!(delta, 0 | i64::MIN) {
                return Err(WireError::Invalid("asset delta"));
            }
            // balancing_pool_port_deltas emits assets in ascending order,
            // with every non-final limb equal to +/- i64::MAX.
            if let Some(prev) = pool_leg_deltas.last() {
                if prev.asset > asset
                    || (prev.asset == asset && prev.delta as i64 != delta.signum() * i64::MAX)
                {
                    return Err(WireError::Invalid("noncanonical asset deltas"));
                }
            }
            let balance = cell.balances.entry(asset).or_default();
            let supply = self.pool_supply.entry(asset).or_default();
            *balance = balance
                .checked_add_signed(i128::from(delta))
                .ok_or(WireError::Invalid("cell balance"))?;
            *supply = supply
                .checked_add_signed(-i128::from(delta))
                .ok_or(WireError::Invalid("pool supply"))?;
            pool_leg_deltas.push(AssetDelta {
                asset,
                delta: delta as u64,
            });
        }
        cell.umem_root = post_state_commit;
        self.append_receipt(Pool5CellPortReceipt {
            seq: self.journal.len() as u64,
            cell_id,
            pre_state_commit,
            post_state_commit,
            bus_commit48,
            spent_nullifiers,
            minted_leaves,
            new_pool_root,
            pool_leg_deltas,
            journal_head: [0; 32],
        });
        Ok(())
    }
}
