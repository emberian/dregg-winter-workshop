// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Solana deployment a role takes from its network description
//! (`DREGG_NETWORK`, section `solana`): RPC endpoint, cluster genesis, core
//! program, verifier, Pool5 pool id and the account holding the frozen
//! PayWord verification key. The buyer and worker wallet (`inference-tab`)
//! and the fee sponsor (`payword-settlement sponsor`) both read it here, so a
//! fresh deployment changes one file and no source.
use super::FundingPool;
use crate::{chain::payword::sbf_key_digest, network::Description};
use dreggference_wire::{pool5::pool5_scope, protocol::NATIVE_SOL_MINT};
use serde::Deserialize;
use solana_address::Address;

/// Native SOL in one Pool5 pool, verified under the compiled PayWord key.
#[derive(Clone)]
pub struct Deployment {
    pub rpc: String,
    pub genesis: Address,
    pub pool: FundingPool,
    /// Account holding the frozen D12 PayWord verification key.
    pub vk: Address,
    /// Account holding the frozen D12 spend verification key, which releases a
    /// retained exit ticket (`119`). Optional: only ticket releases read it.
    pub spend_vk: Option<Address>,
}

/// The fields of `solana` this module reads; the section may carry more
/// (deployed slot, image digests) for other readers.
#[derive(Deserialize)]
struct Section {
    rpc: String,
    genesis: String,
    program: String,
    verifier: String,
    pool_id: String,
    payword_vk: String,
    #[serde(default)]
    spend_vk: Option<String>,
}

fn address(field: &str, text: &str) -> Result<Address, String> {
    text.parse()
        .map_err(|_| format!("solana.{field}: not a base58 address"))
}

impl Deployment {
    /// The `solana` section of `description`.
    pub fn from_description(description: &Description) -> Result<Self, String> {
        let section = description
            .section("solana")?
            .ok_or_else(|| format!("{}: no solana section", description.path().display()))?;
        Self::from_section(section)
            .map_err(|e| format!("{}: {e}", description.path().display()))
    }

    /// The deployment named by the value of a description's `solana` section.
    pub fn from_section(section: serde_json::Value) -> Result<Self, String> {
        let s: Section = serde_json::from_value(section).map_err(|e| format!("solana: {e}"))?;
        let pool_id = hex::decode(&s.pool_id)
            .ok()
            .and_then(|b| <[u8; 32]>::try_from(b).ok())
            .ok_or("solana.pool_id: expected 32 bytes of hex")?;
        let program = address("program", &s.program)?;
        let genesis = address("genesis", &s.genesis)?;
        Ok(Self {
            rpc: s.rpc,
            genesis,
            pool: FundingPool {
                scope: pool5_scope(program.as_array(), genesis.as_array(), &pool_id),
                program,
                pool_id,
                asset: NATIVE_SOL_MINT,
                verifier: address("verifier", &s.verifier)?,
                payword_vk: sbf_key_digest(),
            },
            vk: address("payword_vk", &s.payword_vk)?,
            spend_vk: s
                .spend_vk
                .as_deref()
                .map(|a| address("spend_vk", a))
                .transpose()?,
        })
    }

    /// The deployment of the description named by `DREGG_NETWORK`.
    pub fn from_env() -> Result<Self, String> {
        let description = Description::from_env()?
            .ok_or_else(|| format!("{} names no network description", crate::network::ENV))?;
        Self::from_description(&description)
    }
}

/// The descriptions the site ships and the fixtures the Pool5 tests and binaries read.
#[test]
fn every_committed_description_with_a_solana_section_names_a_deployment() {
    let dreggference = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut read = 0;
    for dir in ["web/ops/network", "fixtures/network"] {
        for entry in std::fs::read_dir(dreggference.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            // The network's own manifest lies beside them.
            if path.extension().is_none_or(|e| e != "json") {
                continue;
            }
            let description = Description::read(&path, Some(std::path::Path::new("/run"))).unwrap();
            if description.section("solana").unwrap().is_none() {
                continue;
            }
            let deployment = Deployment::from_description(&description)
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            deployment
                .pool
                .check_genesis(deployment.genesis.as_array())
                .unwrap();
            read += 1;
        }
    }
    assert!(read > 0, "no committed description has a solana section");
}
