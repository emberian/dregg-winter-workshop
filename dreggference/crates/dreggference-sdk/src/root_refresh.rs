// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Submit a delayed Pool5 proof on a v1 transaction without a wallet round trip.

use dreggference_wire::{
    coreceipt_flash::{ix, SettleOrRefundPool5PayWordArgs, SpendPool5PrivateArgs},
    pool5::{refresh::RefreshError, ExecutePool5JoinSplitArgs, SparsePool5Tree},
};
use solana_instruction::Instruction;

/// Attach a freshly compiled prefix witness to an ordinary D12 consumer.
/// Use the public mirror's leaf count at proof creation. Both legs of an
/// ordered JoinSplit use that same root. The receipt and stage stay intact.
pub fn refresh_spend(
    consumer: &mut Instruction,
    mirror: &SparsePool5Tree,
    old_count: u32,
) -> Result<(), RefreshError> {
    let (&opcode, body) = consumer
        .data
        .split_first()
        .ok_or(RefreshError::WrongLength)?;
    let js = ExecutePool5JoinSplitArgs::BODY_LEN;
    let valid = match opcode {
        ix::SPEND_POOL5_PRIVATE => body.len() == SpendPool5PrivateArgs::BODY_LEN,
        ix::SETTLE_OR_REFUND_POOL5_PAYWORD => {
            body.len() == SettleOrRefundPool5PayWordArgs::BODY_LEN
        }
        ix::EXECUTE_POOL5_JOINSPLIT => {
            body.len() == js || (body.len() == 2 * js && body[..32] == body[js..js + 32])
        }
        _ => false,
    };
    if !valid {
        return Err(RefreshError::WrongLength);
    }
    // All three canonical encodings begin with the original statement root.
    let proof = mirror.prefix_proof(old_count, body[..32].try_into().unwrap())?;
    consumer.data.extend_from_slice(&proof);
    Ok(())
}

/// Attach one or both public prefix witnesses to an ordinary RFQ.
/// Counts follow the signed leg order. A shared root needs only one proof.
/// Errors leave the original instruction intact.
pub fn refresh_rfq(
    consumer: &mut Instruction,
    mirror: &SparsePool5Tree,
    counts: [Option<u32>; 2],
) -> Result<(), RefreshError> {
    use dreggference_wire::pool5::refresh::split_rfq_body;
    let (&opcode, body) = consumer
        .data
        .split_first()
        .ok_or(RefreshError::WrongLength)?;
    let (base, _) = split_rfq_body(body).ok_or(RefreshError::WrongLength)?;
    if opcode != ix::EXECUTE_POOL5_RFQ || body.len() != base.len() {
        return Err(RefreshError::WrongLength);
    }
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let mut suffix = vec![0u8];
    for (i, old) in counts.into_iter().enumerate() {
        let Some(old) = old else { continue };
        let start = 8 + width * i;
        let root = base[start..start + 32].try_into().unwrap();
        let proof = mirror.prefix_proof(old, root)?;
        if i == 1 && suffix[1..] == proof {
            continue;
        }
        suffix[0] |= 1 << i;
        suffix.extend_from_slice(&proof);
    }
    if suffix[0] == 0 {
        return Err(RefreshError::InvalidInterval);
    }
    consumer.data.extend_from_slice(&suffix);
    Ok(())
}
