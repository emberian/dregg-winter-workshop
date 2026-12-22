// SPDX-License-Identifier: AGPL-3.0-or-later
//! The withdrawals the recorded receipts were proved for.

use dreggference_qwen_verify::claim::{evm_address, uint, Withdrawal};

fn withdrawal(id: u8, amount: u128, new_recipient: bool) -> Withdrawal {
    let ether = 1_000_000_000_000_000_000u128;
    Withdrawal {
        chain: uint(11_155_111),
        gate: evm_address(&[0x5e; 20]),
        id: uint(id as u128),
        recipient: evm_address(&[0xa0 + id; 20]),
        amount: amount * ether,
        free_balance: 1_000 * ether,
        new_recipient,
    }
}

/// 2 of 1,000 ether to a returning recipient.
pub fn ordinary() -> Withdrawal {
    withdrawal(1, 2, false)
}

/// 900 of 1,000 ether to a new recipient.
pub fn drain() -> Withdrawal {
    withdrawal(2, 900, true)
}
