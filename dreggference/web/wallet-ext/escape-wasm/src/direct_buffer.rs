// SPDX-License-Identifier: AGPL-3.0-or-later
//! A direct vault can read a large opening from a temporary account.
//! Match VaultClient::with_written and crossing::brought. The bridge
//! reads the bytes before closing the account in the same transaction.

use super::{Address, CALL_UNITS, HEAVY_UNITS, Ix, Meta, PlannedTx, SYSTEM_PROGRAM, WRITE_UNITS, find_program_address, pack_tx};
use dsig_solana_wire::{crossing, keccak::{HostKeccak256, Keccak256Oracle}, wire};

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Initialize {
    pub address: String,
    pub owner: String,
}

pub fn brought_from(at: usize, len: usize) -> Vec<u8> {
    [&[1][..], &((wire::VK_HEADER_BYTES + at) as u32).to_le_bytes(), &(len as u32).to_le_bytes()].concat()
}

pub fn address(bridge: &Address, payer: &Address, bytes: &[u8]) -> Address {
    find_program_address(&[wire::VK_SEED, payer, &HostKeccak256.keccak256(bytes)], bridge).0
}

pub fn with_written(
    txs: &mut Vec<PlannedTx>,
    bridge: &Address,
    payer: &Address,
    blockhash: &Address,
    bytes: &[u8],
    consume: impl FnOnce(Address) -> Ix,
) -> Result<(), String> {
    if !(44..=crossing::MAX_DATA).contains(&bytes.len()) {
        return Err(format!("The bridge cannot read an opening of {} bytes.", bytes.len()));
    }
    let buffer = address(bridge, payer, bytes);
    let accounts = || vec![Meta::signer(*payer), Meta::rw(buffer)];
    let init = Ix {
        program_id: *bridge,
        accounts: [accounts(), vec![Meta::ro(SYSTEM_PROGRAM)]].concat(),
        data: [&[wire::OP_INIT_VK][..], &HostKeccak256.keccak256(bytes), &(bytes.len() as u32).to_le_bytes()].concat(),
    };
    let mut begin = pack_tx("Open temporary proof buffer", payer, blockhash, &[init], CALL_UNITS)?;
    begin.initialize_buffer = Some(Initialize { address: hex::encode(buffer), owner: hex::encode(bridge) });
    txs.push(begin);
    for (i, chunk) in bytes.chunks(wire::MAX_CHUNK_LEGACY).enumerate() {
        let offset = (i * wire::MAX_CHUNK_LEGACY) as u32;
        let write = Ix {
            program_id: *bridge,
            accounts: accounts(),
            data: [&[wire::OP_WRITE_VK][..], &offset.to_le_bytes(), chunk].concat(),
        };
        txs.push(pack_tx(format!("Write proof buffer part {}", i + 1), payer, blockhash, &[write], WRITE_UNITS)?);
    }
    let close = Ix { program_id: *bridge, accounts: accounts(), data: wire::close_vk_ix_data().to_vec() };
    txs.push(pack_tx("Submit opening and reclaim buffer rent", payer, blockhash, &[consume(buffer), close], HEAVY_UNITS)?);
    Ok(())
}
