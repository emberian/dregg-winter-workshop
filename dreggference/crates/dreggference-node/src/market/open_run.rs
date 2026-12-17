//! The buyer's side of an open run (`market_rpc::OpenRun`): a buyer agent buys an order whose
//! receipts name a lease it fixed and whose every draw uses nonces it fixed, under its spending
//! grant from its buyer (`dreggference_node::market_authority`).
//!
//! `DREGG_OPEN_RUN` names a JSON file:
//! `{"lease": HEX32, "draws": [[CLIENT_HEX32, SERVER_HEX32], ...], "grant": HEX, "buyer": HEX32,
//! "agent_key": PATH}`. `grant` is the `market-grant spend` record, `buyer` the pin of the
//! buyer's principal (as the buyer's name resolves it), `agent_key` the agent's 32-byte key
//! file. A CommonsMind keeper writes it from `CommonsMindSpec::open_weights_lease` and
//! `open_weights_draw` for the episode.
use super::{sha256, ReservationRequest, Result};
use dreggference_node::market_authority::{plan_model, present, Purchase};
use dreggference_node::paid_service::market_rpc as wire;
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::provider_market::Acceptance;
use dreggference_wire::service_offer::authority::host_id;
use zeroize::Zeroizing;

type Word = [u8; 32];

pub(super) struct OpenRunSpec {
    pub(super) lease: Word,
    pub(super) draws: Vec<(Word, Word)>,
    grant: dregg_authmesh::GrantRecord,
    buyer: Word,
    agent: ReceiptPqKey,
}

fn unhex32(v: &serde_json::Value) -> Result<Word> {
    let s = v.as_str().ok_or("expected a hex string")?;
    let bytes = unhex(s)?;
    Ok(bytes.try_into().map_err(|_| "expected 32 bytes of hex")?)
}

fn unhex(s: &str) -> Result<Vec<u8>> {
    if s.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(s.get(i..i + 2).ok_or("bad hex")?, 16).map_err(|_| "bad hex".into()))
        .collect()
}

impl OpenRunSpec {
    /// The open run `DREGG_OPEN_RUN` names, if any.
    pub(super) fn from_env() -> Result<Option<Self>> {
        let Some(path) = std::env::var_os("DREGG_OPEN_RUN") else {
            return Ok(None);
        };
        let v: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
        let draws = v["draws"]
            .as_array()
            .ok_or("open run: draws missing")?
            .iter()
            .map(|pair| Ok((unhex32(&pair[0])?, unhex32(&pair[1])?)))
            .collect::<Result<Vec<_>>>()?;
        if draws.is_empty() {
            return Err("open run: no draws".into());
        }
        let grant = dregg_authmesh::GrantRecord::from_bytes(&unhex(v["grant"].as_str().ok_or("open run: grant missing")?)?)
            .map_err(|e| format!("open run grant: {e:?}"))?;
        let key = Zeroizing::new(std::fs::read(v["agent_key"].as_str().ok_or("open run: agent_key missing")?)?);
        let xi: Word = key.as_slice().try_into().map_err(|_| "open run: agent key is not 32 bytes")?;
        Ok(Some(Self {
            lease: unhex32(&v["lease"])?,
            draws,
            grant,
            buyer: unhex32(&v["buyer"])?,
            agent: ReceiptPqKey::from_xi(&xi),
        }))
    }

    /// The purchase this run is: the operator's acceptance as the offer, the run's lease with
    /// the reservation as the order, the reservation's amount. The operator computes the same
    /// from the reservation it admitted (`market::rpc::open_run`).
    pub(super) fn purchase(lease: &Word, reservation: &ReservationRequest, acceptance: &Acceptance) -> Result<Purchase> {
        Ok(Purchase {
            offer: sha256(&[acceptance]),
            model_id: plan_model(&reservation.plan.request.model_plan),
            order: sha256(&[b"dreggference/market/open-run/v1", lease, &sha256(&[&reservation.to_bytes()?])]),
            amount: reservation.terms.registered_amount().map_err(|e| format!("{e:?}"))?,
        })
    }

    /// The prompt's open run, with the agent's tag on its grant for this purchase.
    pub(super) fn message(&self, reservation: &ReservationRequest, acceptance: &Acceptance) -> Result<wire::OpenRun> {
        let domain = super::net().domain;
        let host = host_id(&domain.program, &domain.genesis);
        let purchase = Self::purchase(&self.lease, reservation, acceptance)?;
        let tag = present(&self.agent, &self.grant, &host, &purchase)?;
        Ok(wire::OpenRun {
            lease: self.lease,
            draws: self.draws.clone(),
            grant: self.grant.to_bytes(),
            buyer: self.buyer,
            agent: self.agent.pk().to_vec(),
            tag,
        })
    }
}
