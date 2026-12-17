// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Transparent short Pool5 reservations. Use fresh per-lease owner roots,
//! PayWord, worker and timeout seeds. The sponsor sees the funded position,
//! both owner roots, amounts and output salts. Once it receives a packet it
//! can submit that settlement even after a disconnect. Never resume service
//! once a worker opening leaves custody. Losing the worker seed before close
//! loses collection authority. Back up the payer timeout seed separately.

use crate::coreceipt_flash::{pool5_nullifier_pda, pool5_pda};
pub use dreggference_wire::pool5_short::{ShortClose, ShortLease, WorkerLocks};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// Build one public close. A payer or sponsor can use this same instruction.
/// Authenticate the bank, lease, expected marker and pool root before signing.
pub fn ix_close(
    program: &Address,
    payer: &Address,
    pool_id: &[u8; 32],
    args: &ShortClose<'_>,
) -> Instruction {
    let marker = args.lease.nullifier(args.index);
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(pool5_pda(program, pool_id).0, false),
            AccountMeta::new(pool5_nullifier_pda(program, pool_id, &marker).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
            crate::coreceipt_flash::pool5_ledger_meta(program, pool_id),
        ],
        data: args.encode_bytes(),
    }
}

use dreggference_wire::{
    pool5::{pool5_scope, DrgPool5Note, SparsePool5Tree, POOL5_QUAD_DEPTH},
    pool5_short::{ShortReceipt, OP},
    pool_spend::quad_path_root,
};

#[derive(Clone, Copy, Debug)]
pub enum LeaseRole {
    Worker,
    Buyer,
}

/// An economic decision from an authenticated marker, even if no tree
/// mirror is currently available. It does not establish spendability.
#[derive(Clone, Copy)]
pub struct ClosedLease<'a> {
    lease: &'a ShortLease,
    index: u32,
    receipt: ShortReceipt,
    program: Address,
    pool_id: [u8; 32],
    slot: u64,
}

impl<'a> ClosedLease<'a> {
    /// Authenticate a live, non-executable account at the selected bank
    /// before calling. The owner, key and bytes must come from that read.
    /// The program and genesis must be pinned independently of the account.
    pub fn observe(
        lease: &'a ShortLease,
        index: u32,
        program: &Address,
        genesis: &[u8; 32],
        pool_id: &[u8; 32],
        marker: (&Address, &Address, &[u8]),
    ) -> Option<Self> {
        let (address, owner, bytes) = marker;
        let (record, receipt) = ShortReceipt::read(bytes)?;
        let nf = lease.nullifier(index);
        let (key, bump) = pool5_nullifier_pda(program, pool_id, &nf);
        let max_ticks = lease.terms().max_ticks;
        // Use exactly the program's zero-output suppression rule.
        let output_count = lease
            .outputs_at(index, receipt.tick)?
            .iter()
            .flatten()
            .count() as u32;
        if owner != program
            || *address != key
            || record.bump != bump
            || record.pool_id != *pool_id
            || record.nullifier != nf
            || pool5_scope(program.as_array(), genesis, pool_id) != lease.scope()
            || u64::from(receipt.tick) > max_ticks
            || receipt.tick == 0 && record.spent_slot < lease.terms().expiry_slot
            || receipt.first_output <= index
            || receipt.first_output.checked_add(output_count)? > 1 << (2 * POOL5_QUAD_DEPTH)
        {
            return None;
        }
        Some(Self {
            lease,
            index,
            receipt,
            slot: record.spent_slot,
            program: *program,
            pool_id: *pool_id,
        })
    }

    pub fn tick(&self) -> u8 {
        self.receipt.tick
    }
    pub fn slot(&self) -> u64 {
        self.slot
    }
    pub fn first_output(&self) -> u32 {
        self.receipt.first_output
    }

    /// Locate a wallet-owned output at the authenticated bank and require
    /// its spend marker to be absent there. Unknown status is not credit.
    /// The bank may change after this snapshot. The program still enforces
    /// single use. Prefer local lookups to avoid disclosing wallet interest.
    pub fn spendable(
        &self,
        role: LeaseRole,
        wallet: &crate::dreggfi_router::DreggFiClientWallet,
        root: &[u8; 32],
        tree: &SparsePool5Tree,
        marker_exists: impl FnOnce(&Address) -> Option<bool>,
    ) -> Option<(u32, DrgPool5Note)> {
        let [worker, buyer] = self.locate(root, tree)?;
        let (i, note) = match role {
            LeaseRole::Worker => worker,
            LeaseRole::Buyer => buyer,
        }?;
        if note.owner_root != wallet.owner_root() {
            return None;
        }
        let nf = wallet.compute_nullifier(&note.commitment(), u64::from(i), &self.lease.scope());
        let key = pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0;
        (marker_exists(&key) == Some(false)).then_some((i, note))
    }

    /// Restore a missing public close from the mirror immediately before
    /// insertion and a bank root immediately after. A gap in unrelated
    /// appends requires more history. The caller decides whether to clone
    /// the original mirror before attempting this reconstruction.
    pub fn restore_tree(
        &self,
        mut tree: SparsePool5Tree,
        root: &[u8; 32],
    ) -> Option<SparsePool5Tree> {
        if tree.len() != self.first_output() {
            return None;
        }
        for note in self
            .lease
            .outputs_at(self.index, self.tick())?
            .into_iter()
            .flatten()
        {
            tree.insert(note.commitment())?;
        }
        self.locate(root, &tree)?;
        Some(tree)
    }

    /// Verify the funding input and each nonzero output at a fresh root
    /// read independently from the agreed pool. Check each owner's output
    /// nullifier before treating the returned location as unspent.
    pub fn locate(
        &self,
        root: &[u8; 32],
        tree: &SparsePool5Tree,
    ) -> Option<[Option<(u32, DrgPool5Note)>; 2]> {
        if tree.root() != *root {
            return None;
        }
        locate(
            self.lease,
            self.index,
            self.tick(),
            self.first_output(),
            tree,
        )
    }
}

/// Recover [worker, buyer] with their real append positions, including
/// suppressed zero outputs. The caller authenticates successful execution
/// on the agreed deployment, its slot and first append index, and the tree
/// against a finalized bank. The close may have used an older known root.
/// Check output nullifiers separately before crediting any unspent balance.
pub fn recover_outputs(
    lease: &ShortLease,
    index: u32,
    slot: u64,
    executed_data: &[u8],
    first_output: u32,
    tree: &SparsePool5Tree,
) -> Option<[Option<(u32, DrgPool5Note)>; 2]> {
    let (&op, body) = executed_data.split_first()?;
    if op != OP || first_output <= index {
        return None;
    }
    let args = ShortClose::decode(body)?;
    if args.index != index || args.lease != *lease {
        return None;
    }
    args.check(&lease.scope(), slot)?;
    locate(lease, index, args.tick, first_output, tree)
}

fn locate(
    lease: &ShortLease,
    index: u32,
    tick: u8,
    first_output: u32,
    tree: &SparsePool5Tree,
) -> Option<[Option<(u32, DrgPool5Note)>; 2]> {
    if tree.depth() != POOL5_QUAD_DEPTH {
        return None;
    }
    let included = |at, note: DrgPool5Note| {
        let (path, root) = tree.opening(at)?;
        (quad_path_root(&note.commitment(), &path) == root).then_some(())
    };
    included(index, lease.note())?;
    let mut out = [None; 2];
    let mut next = first_output;
    for (dest, note) in out.iter_mut().zip(lease.outputs_at(index, tick)?) {
        if let Some(note) = note {
            included(next, note)?;
            *dest = Some((next, note));
            next = next.checked_add(1)?;
        }
    }
    Some(out)
}
