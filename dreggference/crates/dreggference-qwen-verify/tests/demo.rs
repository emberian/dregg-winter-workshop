// SPDX-License-Identifier: AGPL-3.0-or-later
//! The withdrawals the recorded receipts were proved for.

use dreggference_qwen_verify::claim::Withdrawal;

fn withdrawal(id: u8, amount: u128, new_recipient: bool) -> Withdrawal {
    let ether = 1_000_000_000_000_000_000u128;
    let mut word = [0u8; 32];
    word[31] = id;
    Withdrawal {
        chain_id: 11_155_111,
        gate: [0x5e; 20],
        id: word,
        recipient: [0xa0 + id; 20],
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
