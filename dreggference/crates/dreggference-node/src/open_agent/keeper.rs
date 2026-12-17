// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The keeper's two ends of a thought bought from the market.
//!
//! **Placing it.** [`OpenRunOrder::file`] is the order a buyer agent hands its market client:
//! the episode's lease and `(client, server)` draw nonces, the buyer's spending grant to the
//! agent, the pin of the buyer's principal, and the path of the agent's key. `market-node`
//! reads it from `DREGG_OPEN_RUN` ([`OpenRunFile::read`]), presents the grant for the order it
//! funds, and buys the order's prompt (the episode's raw tokens, [`OpenRunOrder::prompt_csv`])
//! as an open run.
//!
//! **Reading it back.** [`BoughtThought::from_order`] takes the receipts the market client kept
//! in the order directory, one per step, after checking that the order was served by the worker
//! whose bonded key the keeper names. [`OpenAgent::keeper_step`](super::OpenAgent::keeper_step)
//! then checks each against the episode as for any [`Thinker`](super::Thinker).
use super::{BoughtThought, OpenRunOrder};
use dregg_authmesh::{GrantRecord, PrincipalPin};
use dreggference_wire::{mldsa44::MLDSA44_PK_LEN, receipt::sha256};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

type Word = [u8; 32];

/// The `DREGG_OPEN_RUN` file: `{"lease": HEX32, "draws": [[CLIENT_HEX32, SERVER_HEX32], ...],
/// "grant": HEX, "buyer": HEX32, "agent_key": PATH}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRunFile {
    pub lease: Word,
    pub draws: Vec<(Word, Word)>,
    /// The buyer's spending grant to the agent (`market-grant spend`).
    pub grant: GrantRecord,
    /// The pin of the buyer's principal, as the buyer's name resolves it.
    pub buyer: PrincipalPin,
    /// The agent's 32-byte principal key file.
    pub agent_key: PathBuf,
}

fn word(v: &Value, what: &str) -> Result<Word, String> {
    let bytes = hex::decode(v.as_str().ok_or_else(|| format!("open run: {what} missing"))?)
        .map_err(|_| format!("open run: {what} is not hex"))?;
    bytes.try_into().map_err(|_| format!("open run: {what} is not 32 bytes"))
}

impl OpenRunFile {
    pub fn to_json(&self) -> Value {
        json!({
            "lease": hex::encode(self.lease),
            "draws": self.draws.iter().map(|(c, s)| [hex::encode(c), hex::encode(s)]).collect::<Vec<_>>(),
            "grant": hex::encode(self.grant.to_bytes()),
            "buyer": hex::encode(self.buyer),
            "agent_key": self.agent_key,
        })
    }

    pub fn from_json(v: &Value) -> Result<Self, String> {
        let draws = v["draws"]
            .as_array()
            .ok_or("open run: draws missing")?
            .iter()
            .map(|pair| Ok((word(&pair[0], "client nonce")?, word(&pair[1], "server nonce")?)))
            .collect::<Result<Vec<_>, String>>()?;
        if draws.is_empty() {
            return Err("open run: no draws".into());
        }
        let grant = hex::decode(v["grant"].as_str().ok_or("open run: grant missing")?)
            .map_err(|_| "open run: grant is not hex")?;
        Ok(Self {
            lease: word(&v["lease"], "lease")?,
            draws,
            grant: GrantRecord::from_bytes(&grant).map_err(|e| format!("open run grant: {e:?}"))?,
            buyer: word(&v["buyer"], "buyer")?,
            agent_key: v["agent_key"].as_str().ok_or("open run: agent_key missing")?.into(),
        })
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::from_json(&serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?)
    }

    pub fn write(&self, path: &Path) -> Result<(), String> {
        let bytes = serde_json::to_vec_pretty(&self.to_json()).map_err(|e| e.to_string())?;
        std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
    }
}

impl OpenRunOrder {
    /// The order as the agent's market client takes it, under `grant` from the buyer pinned by
    /// `buyer`, presented with the agent key at `agent_key`.
    pub fn file(&self, grant: GrantRecord, buyer: PrincipalPin, agent_key: &Path) -> OpenRunFile {
        OpenRunFile { lease: self.lease, draws: self.draws.clone(), grant, buyer, agent_key: agent_key.to_owned() }
    }

    /// The prompt the order buys, as the comma-separated token ids `market-node` takes.
    pub fn prompt_csv(&self) -> String {
        self.tokens.iter().map(u32::to_string).collect::<Vec<_>>().join(",")
    }
}

impl BoughtThought {
    /// The `count` receipts the market client kept in the order directory `order`
    /// (`buyer-<operator>.step-<i>.receipt`), when the order's operator (`operator.pin`) is
    /// `worker`, the bonded key the keeper's host reads the receipts under.
    pub fn from_order(order: &Path, worker: &[u8; MLDSA44_PK_LEN], count: usize) -> Result<Self, String> {
        let hash = sha256(&[worker]);
        let pinned = std::fs::read(order.join("operator.pin")).map_err(|e| format!("order operator: {e}"))?;
        if pinned != hash {
            return Err("the order was served by another operator than the bonded worker".into());
        }
        let operator = bs58::encode(hash).into_string();
        let receipts = (0..count)
            .map(|step| {
                let path = order.join(format!("buyer-{operator}.step-{step}.receipt"));
                std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { receipts, worker: *worker })
    }
}
