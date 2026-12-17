// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builders for chain publication of `DRGPOOL5` discovery frames (opcodes `122`, `123`). See
//! [`dreggference_wire::pool5_memo`]; `dreggference_node::pool5_events` reads them back.

use dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash;
use dreggference_wire::pool5_memo::{
    memo_content, write_chunks, PublishPool5MemoArgs, WritePool5MemoArgs, SEED_POOL5_MEMO,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::coreceipt_flash::pool5_pda;

/// The writer's memo buffer for `memo_hash` in `pool_id`.
pub fn pool5_memo_pda(program_id: &Address, pool_id: &[u8; 32], writer: &Address, memo_hash: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5_MEMO, pool_id, writer.as_ref(), memo_hash], program_id)
}

/// The `WRITE_POOL5_MEMO` instructions (chunks of at most `chunk` bytes, e.g.
/// [`dreggference_wire::pool5_memo::V1_WRITE_CHUNK`]) that stage `frames` for `writer`, in
/// order, then the `PUBLISH_POOL5_MEMO` that checks and logs them, with the memo hash.
pub fn ix_publish_pool5_frames(
    program_id: &Address,
    writer: &Address,
    pool_id: &[u8; 32],
    frames: &[&[u8]],
    chunk: usize,
) -> (Vec<Instruction>, Instruction, [u8; 32]) {
    let memo_hash = pool5_joinsplit_memo_hash(frames);
    let content = memo_content(frames);
    let (buffer, _) = pool5_memo_pda(program_id, pool_id, writer, &memo_hash);
    let writes = write_chunks(&content, chunk)
        .map(|(offset, chunk)| Instruction {
            program_id: *program_id,
            accounts: vec![
                AccountMeta::new(*writer, true),
                AccountMeta::new(buffer, false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data: WritePool5MemoArgs {
                pool_id: *pool_id,
                memo_hash,
                content_len: content.len() as u32,
                offset,
                chunk,
            }
            .encode(),
        })
        .collect();
    let publish = Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*writer, true),
            AccountMeta::new(buffer, false),
            AccountMeta::new_readonly(pool5_pda(program_id, pool_id).0, false),
        ],
        data: PublishPool5MemoArgs { pool_id: *pool_id, memo_hash }.encode_bytes().to_vec(),
    };
    (writes, publish, memo_hash)
}
