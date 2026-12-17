// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The workshop's confidential inference pool on Solana Devnet. The buyer
//! and worker wallet (`inference-tab`) and the fee sponsor
//! (`payword-settlement sponsor`) both take the deployment from here.
use super::FundingPool;
use crate::chain::payword::sbf_key_digest;
use dreggference_wire::{pool5::pool5_scope, protocol::NATIVE_SOL_MINT};
use solana_address::Address;

pub const RPC: &str = "https://api.devnet.solana.com";
pub const GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
pub const PROGRAM: &str = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a";
pub const VERIFIER: &str = "BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS";
/// Account holding the frozen D12 PayWord verification key.
pub const VK: &str = "2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9";
/// SHA-256 of `DreggFi/Devnet/workshop/2026-12-15/D12/SBF/v1`.
pub const POOL_ID: &str = "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a";

fn address(text: &str) -> Address {
    text.parse().expect("pinned address")
}

pub fn pool_id() -> [u8; 32] {
    std::array::from_fn(|i| u8::from_str_radix(&POOL_ID[2 * i..2 * i + 2], 16).expect("pinned id"))
}

pub fn vk() -> Address {
    address(VK)
}

/// Native SOL in the depth-12 pool, verified under the compiled PayWord key.
pub fn pool() -> FundingPool {
    let program = address(PROGRAM);
    let pool_id = pool_id();
    FundingPool {
        scope: pool5_scope(program.as_array(), address(GENESIS).as_array(), &pool_id),
        program,
        pool_id,
        asset: NATIVE_SOL_MINT,
        verifier: address(VERIFIER),
        payword_vk: sbf_key_digest(),
    }
}

#[test]
fn the_pool_is_the_one_the_retired_sponsor_script_pinned() {
    use sha2::{Digest, Sha256};
    let pool = pool();
    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    assert_eq!(
        hex(&pool.scope),
        "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034"
    );
    assert_eq!(
        pool.pool_id,
        <[u8; 32]>::from(Sha256::digest(b"DreggFi/Devnet/workshop/2026-12-15/D12/SBF/v1"))
    );
    pool.check_genesis(address(GENESIS).as_array()).unwrap();
}
