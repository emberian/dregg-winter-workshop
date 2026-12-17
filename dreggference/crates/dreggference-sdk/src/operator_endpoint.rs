// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder for `PUBLISH_OPERATOR_ENDPOINT` and the address of an operator's endpoint record
//! ([`dreggference_wire::operator_endpoint`]).

use dreggference_wire::operator_endpoint::{encode_publish, SEED_OPERATOR_ENDPOINT};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::operator_bond_pda;

/// `[b"endpoint", operator]`.
pub fn operator_endpoint_pda(program: &Address, operator: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_OPERATOR_ENDPOINT, operator.as_ref()], program)
}

/// Publish (or, with `entries` empty, close) `operator`'s endpoint record. `entries` is a
/// [`dreggference_wire::operator_endpoint::check_entries`] list built with
/// [`dreggference_wire::operator_endpoint::push_entry`].
pub fn ix_publish_operator_endpoint(program: &Address, operator: &Address, entries: &[u8]) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*operator, true),
            AccountMeta::new_readonly(operator_bond_pda(program, operator).0, false),
            AccountMeta::new(operator_endpoint_pda(program, operator).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: encode_publish(entries),
    }
}
