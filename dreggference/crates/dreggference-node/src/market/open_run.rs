//! The buyer's side of an open run (`market_rpc::OpenRun`): a buyer agent buys an order whose
//! receipts name a lease it fixed and whose every draw uses nonces it fixed, under its spending
//! grant from its buyer (`dreggference_node::market_authority`).
//!
//! `DREGG_OPEN_RUN` names the keeper's order file
//! (`dreggference_node::open_agent::keeper::OpenRunFile`): the lease, the draws, the
//! `market-grant spend` record, the pin of the buyer's principal and the agent's key file. A
//! CommonsMind keeper writes it with `OpenRunOrder::file` for the episode.
use super::{sha256, ReservationRequest, Result};
use dreggference_node::market_authority::{present, Purchase};
use dreggference_node::open_agent::keeper::OpenRunFile;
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

impl OpenRunSpec {
    /// The open run `DREGG_OPEN_RUN` names, if any.
    pub(super) fn from_env() -> Result<Option<Self>> {
        let Some(path) = std::env::var_os("DREGG_OPEN_RUN") else {
            return Ok(None);
        };
        let file = OpenRunFile::read(std::path::Path::new(&path))?;
        let key = Zeroizing::new(std::fs::read(&file.agent_key)?);
        let xi = Zeroizing::new(<Word>::try_from(key.as_slice()).map_err(|_| "open run: agent key is not 32 bytes")?);
        Ok(Some(Self {
            lease: file.lease,
            draws: file.draws,
            grant: file.grant,
            buyer: file.buyer,
            agent: ReceiptPqKey::from_xi(&xi),
        }))
    }

    /// The purchase this run is: the operator's acceptance as the offer, the model of its bid,
    /// the run's lease with the reservation as the order, the reservation's amount. The operator computes the same
    /// from the reservation it admitted (`market::rpc::open_run`).
    pub(super) fn purchase(lease: &Word, reservation: &ReservationRequest, acceptance: &Acceptance) -> Result<Purchase> {
        Ok(Purchase {
            offer: sha256(&[acceptance]),
            model_id: reservation.offer.signed.offer.model_id,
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
