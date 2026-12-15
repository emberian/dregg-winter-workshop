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
        ],
        data: args.encode_bytes(),
    }
}

use dreggference_wire::{
    pool5::{DrgPool5Note, SparsePool5Tree, POOL5_QUAD_DEPTH},
    pool5_short::OP,
    pool_spend::quad_path_root,
};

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
    if op != OP || tree.depth() != POOL5_QUAD_DEPTH || first_output <= index {
        return None;
    }
    let args = ShortClose::decode(body)?;
    if args.index != index || args.lease != *lease {
        return None;
    }
    args.check(&lease.scope(), slot)?;
    let included = |at, note: DrgPool5Note| {
        let (path, root) = tree.opening(at)?;
        (quad_path_root(&note.commitment(), &path) == root).then_some(())
    };
    included(index, lease.note())?;
    let mut out = [None; 2];
    let mut next = first_output;
    for (dest, note) in out.iter_mut().zip(args.outputs()?) {
        if let Some(note) = note {
            included(next, note)?;
            *dest = Some((next, note));
            next = next.checked_add(1)?;
        }
    }
    Some(out)
}
