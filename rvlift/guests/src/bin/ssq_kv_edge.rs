// SPDX-License-Identifier: AGPL-3.0-or-later
//! Minimal RV64IMC guest exercising explicit zero-value vs absence (`Some(0)` vs `None`) and
//! boundary keys (`0` and `u64::MAX`) on `StorageMap<u64, u64>`.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]

use rvguests::sdk::{Context, ContractError, KvStorage, StorageMap};

const TABLE: StorageMap<u64, u64> = StorageMap::new(*b"EDGEU641");

fn apply(ctx: &Context<1>, db: &mut impl KvStorage) -> Result<(), ContractError> {
    let key = match ctx.arg_u56() {
        0 => 0u64,
        1 => u64::MAX,
        k => k,
    };
    match ctx.op() {
        // op 1: insert explicit zero value (must distinguish Some(0) from None!)
        1 => TABLE.insert(db, key, 0u64),
        // op 2: require Some(0) and increment to 1
        2 => {
            if TABLE.get(db, key)? != Some(0u64) {
                return Err(ContractError::Refused);
            }
            TABLE.insert(db, key, 1u64)
        }
        // op 3: remove key (must transition back to None)
        3 => {
            if TABLE.get(db, key)?.is_none() {
                return Err(ContractError::Refused);
            }
            TABLE.remove(db, key)
        }
        // op 4: assert key is strictly absent (None)
        4 => {
            if TABLE.get(db, key)?.is_some() {
                return Err(ContractError::Refused);
            }
            Ok(())
        }
        _ => Err(ContractError::InvalidOp),
    }
}

fn run() -> usize {
    rvguests::portfolio_kv_contract::<2, 1>(apply)
}

rvguests::entry!(run);
