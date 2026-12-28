// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read a program account from the light client at a root observed independently on L1.

use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::step::{Root, settle::Opening, wide};
use serde_json::Value;
use solana_squared_node::book::Held;

/// The opening binds the record to the vault. The record in turn binds the owner, bytes and
/// whether the account came down from Solana or was created by a program on this ledger.
pub(super) fn program_account(v: &Value, key: &Root, state: &[u8]) -> Option<(u64, Held)> {
    let bytes = |field: &str| hex::decode(v[field].as_str()?).ok();
    let encoded = bytes("account_hex")?;
    let mut rest = encoded.as_slice();
    let account = Account::read(&mut rest).filter(|_| rest.is_empty())?;
    let opening = Opening::from_bytes(&bytes("opening_hex")?)?;
    if wide(&opening.root(key, &account)?).as_slice() != state {
        return None;
    }
    let Account::Svm { lamports, token: None, data } = account else { return None };
    let held = Held {
        owner: bytes("owner_hex")?.try_into().ok()?,
        data: bytes("data_hex")?,
        mark: v["number"].as_u64().or_else(|| v["number"].as_str()?.parse().ok())?,
    };
    (wide(&held.digest()) == data).then_some((lamports, held))
}
