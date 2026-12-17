// SPDX-License-Identifier: AGPL-3.0-or-later
//! The buyer's side of signed service offers ([`dreggference_wire::service_offer`]): find the
//! operators the registry lists, fetch each one's offer from the URL its endpoint record names,
//! and accept an offer only if the registry agrees with it.
//!
//! A buyer here knows the deployment (registry program and cluster genesis, from the network
//! description) and nothing about any operator. Keys, stake, model root and endpoints come from
//! the chain through `chain`, read at the commitment `chain` uses; the offer bytes may pass
//! through any gateway or cache, which can withhold an offer but not change one that verifies.
//!
//! The report a worker serves (`GET` on its offer URL) is a JSON object
//! `{"version":2,"status":…,"available":…,"observed_unix_s":…}`; a `ready` report adds
//! `"offer"`, the hex `DRGOFFR1` wire bytes, and `"serve_grant"`, the hex Authmesh record by
//! which the deployment's serving root lets the offer's signer serve its model
//! ([`crate::market_authority::serving`]). Only those signed bytes matter for a purchase.

use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_sdk::operator_endpoint::operator_endpoint_pda;
use dreggference_sdk::{model_pda, operator_bond_pda};
use dreggference_wire::operator_endpoint::{kind, OperatorEndpoint};
use dreggference_wire::service_offer::{ServiceOffer, SignedServiceOffer};
use serde_json::Value;
use solana_address::Address;

use crate::chain::ChainClient;
use crate::market_authority::serving;
use dregg_authmesh::{GrantRecord, PrincipalPin};
use crate::worker_discovery::registered_operators;

/// Largest worker report read.
pub const MAX_REPORT: usize = 16 << 10;

/// Why no offer was accepted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OfferRefusal {
    /// The worker reports itself unavailable; a later report may succeed.
    Unavailable,
    Refused(String),
}

impl std::fmt::Display for OfferRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unavailable => f.write_str("worker unavailable"),
            Self::Refused(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for OfferRefusal {}

fn refused(m: impl Into<String>) -> OfferRefusal {
    OfferRefusal::Refused(m.into())
}

fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(s.get(i..i + 2)?, 16).ok()).collect()
}

/// The registry a buyer reads (program and cluster genesis) and the serving root whose grant an
/// operator must hold for the model it offers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Registry {
    pub program: Address,
    pub genesis: [u8; 32],
    pub serve_root: PrincipalPin,
}

impl Registry {
    /// A network description's `solana` section (`program`, `genesis`, base58) and its
    /// `authority.serve_root` (64 hex digits: the pin of the serving root's principal).
    pub fn from_description(description: &Value) -> Result<Self, String> {
        let solana = &description["solana"];
        let addr = |k: &str| -> Result<Address, String> {
            solana[k].as_str().ok_or(format!("solana.{k} missing"))?.parse().map_err(|_| format!("solana.{k} is not base58"))
        };
        let serve_root = description["authority"]["serve_root"]
            .as_str()
            .and_then(unhex)
            .and_then(|b| b.try_into().ok())
            .ok_or("authority.serve_root missing or not 32 bytes of hex")?;
        Ok(Self { program: addr("program")?, genesis: addr("genesis")?.to_bytes(), serve_root })
    }

    /// Account data at `address` if the registry program owns it, else empty (which no registry
    /// record decodes from).
    fn read(&self, chain: &dyn ChainClient, address: &Address) -> Result<Vec<u8>, OfferRefusal> {
        let owner = chain.get_account_owner(address).map_err(|e| refused(format!("registry read: {e}")))?;
        if owner != Some(self.program) {
            return Ok(Vec::new());
        }
        Ok(chain
            .get_account_data(address)
            .map_err(|e| refused(format!("registry read: {e}")))?
            .unwrap_or_default())
    }

    /// The operator's endpoint record, if it has a well-formed one.
    pub fn endpoint(&self, chain: &dyn ChainClient, operator: &Address) -> Result<Option<OperatorEndpoint>, OfferRefusal> {
        Ok(OperatorEndpoint::unpack(&self.read(chain, &operator_endpoint_pda(&self.program, operator).0)?))
    }

    /// The signed offer `wire` if the registry agrees with it at `now_unix_s`: signed by the
    /// operator's registered `ML-DSA-44` key, from an operator with a verified identity and an
    /// active bond of at least `min_bond`, for a registered model, naming only endpoints the
    /// operator's record lists ([`SignedServiceOffer::verify_accounts`]). The serving grant is
    /// the caller's to check.
    pub fn verify(&self, chain: &dyn ChainClient, wire: &[u8], min_bond: u64, now_unix_s: u64) -> Result<SignedServiceOffer, OfferRefusal> {
        let claimed = SignedServiceOffer::from_bytes(wire).map_err(|e| refused(format!("offer: {e:?}")))?;
        let operator = Address::new_from_array(claimed.offer.operator);
        SignedServiceOffer::verify_accounts(
            wire,
            self.program.to_bytes(),
            self.genesis,
            min_bond,
            &self.read(chain, &node_id_pda(&self.program, &operator).0)?,
            &self.read(chain, &operator_bond_pda(&self.program, &operator).0)?,
            &self.read(chain, &model_pda(&self.program, claimed.offer.model_id).0)?,
            &self.read(chain, &operator_endpoint_pda(&self.program, &operator).0)?,
            now_unix_s,
        )
        .map_err(|e| refused(format!("offer refused by the registry: {e:?}")))
    }

    /// Accept a worker report at `now_unix_s` if it carries an offer the registry agrees with:
    /// signed by the operator's registered `ML-DSA-44` key, from an operator with a verified
    /// identity and an active bond of at least the program's `min_operator_bond`, for a
    /// registered model, naming only endpoints the operator's record lists, whose signer holds the
    /// serving root's grant to serve that model.
    pub fn accept_report(&self, chain: &dyn ChainClient, raw: &[u8], now_unix_s: u64) -> Result<SignedServiceOffer, OfferRefusal> {
        if raw.len() > MAX_REPORT {
            return Err(refused("oversized worker report"));
        }
        let report: Value = serde_json::from_slice(raw).map_err(|_| refused("worker report is not JSON"))?;
        if report["available"] != Value::Bool(true) || report["status"] != "ready" {
            return Err(OfferRefusal::Unavailable);
        }
        let wire = report["offer"]
            .as_str()
            .and_then(unhex)
            .ok_or_else(|| refused("ready report without a signed offer"))?;
        let min_bond = chain.fetch_config(&self.program).map_err(|e| refused(format!("registry config: {e}")))?.min_operator_bond;
        let signed = self.verify(chain, &wire, min_bond, now_unix_s)?;
        let grant = report["serve_grant"]
            .as_str()
            .and_then(unhex)
            .ok_or_else(|| refused("ready report without a serving grant"))?;
        let grant = GrantRecord::from_bytes(&grant).map_err(|e| refused(format!("serving grant: {e:?}")))?;
        serving(&signed, &grant, &self.serve_root, now_unix_s)
            .map_err(|e| refused(format!("serving grant refused: {e:?}")))?;
        Ok(signed)
    }

    /// Walk the registry roster, largest bond first, and return the first offer `fetch` brings
    /// back (given each operator's offer URL) that the registry accepts and `wanted` takes.
    /// `Unavailable` if every listed operator reported itself unavailable.
    pub fn discover(
        &self,
        chain: &dyn ChainClient,
        fetch: &mut dyn FnMut(&str) -> Result<Vec<u8>, String>,
        wanted: &dyn Fn(&ServiceOffer) -> bool,
        now_unix_s: u64,
    ) -> Result<SignedServiceOffer, OfferRefusal> {
        let min_bond = chain.fetch_config(&self.program).map_err(|e| refused(format!("registry config: {e}")))?.min_operator_bond;
        let mut roster = registered_operators(chain, &self.program, min_bond).map_err(|e| refused(format!("registry roster: {e}")))?;
        roster.sort_by(|a, b| b.bonded_amount.cmp(&a.bonded_amount).then(a.operator.cmp(&b.operator)));
        let mut reasons = Vec::new();
        for op in roster {
            let operator = Address::new_from_array(op.operator);
            let Some(record) = self.endpoint(chain, &operator)? else { continue };
            let Some(url) = record.first(kind::OFFER).and_then(|u| std::str::from_utf8(u).ok()) else { continue };
            let raw = match fetch(url) {
                Ok(raw) => raw,
                Err(e) => {
                    reasons.push(format!("{operator}: {e}"));
                    continue;
                }
            };
            match self.accept_report(chain, &raw, now_unix_s) {
                Ok(signed) if signed.offer.operator == op.operator && wanted(&signed.offer) => return Ok(signed),
                Ok(_) => reasons.push(format!("{operator}: terms not wanted")),
                Err(OfferRefusal::Unavailable) => {}
                Err(e) => reasons.push(format!("{operator}: {e}")),
            }
        }
        if reasons.is_empty() {
            Err(OfferRefusal::Unavailable)
        } else {
            Err(refused(reasons.join("; ")))
        }
    }
}

/// The standing offer of an operator no registry lists, for tests that sign market bids
/// ([`dreggference_sdk::provider_market::Offer::sign`]): the fixture deployment (program
/// `[1; 32]`, cluster `[2; 32]`, pool `[3; 32]`) and a session endpoint under the reserved
/// `.invalid` domain.
#[cfg(test)]
pub(crate) fn fixture_standing() -> ServiceOffer {
    let mut endpoints = Vec::new();
    dreggference_wire::operator_endpoint::push_entry(&mut endpoints, kind::SESSION, b"wss://operator.invalid/test")
        .expect("one short entry");
    ServiceOffer {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        operator: [5; 32],
        model_id: 1,
        model_root: [6; 32],
        model_sha256: [7; 32],
        endpoints,
        settlement: dreggference_wire::service_offer::Settlement::SolanaPool5 { pool: [3; 32], asset: [0; 32] },
        payee_owner: [8; 32],
        unit_price: 1,
        max_ticks: 1,
        ticks_per_token: 1,
        worker_ed448_pk: [9; 57],
        issued_unix_s: 1_800_000_000,
        expires_unix_s: 1_800_000_060,
        quote: None,
    }
}
