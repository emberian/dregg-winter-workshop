// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A market operator's bids: quoted `DRGOFFR1` offers
//! ([`dreggference_sdk::provider_market::SignedOffer`]) signed under its standing offer, each
//! served with the serving root's grant that lets the bid's signer serve the offer's model.
//!
//! **The operator** keeps, beside its state, the files the confidential supervisor keeps
//! (`dreggference-lease`'s `offer.json` terms): `worker.key`, its 57-byte `Ed448` seed, from
//! which its `ML-DSA-44` receipt and offer key derives ([`ReceiptPqKey::from_ed448`]);
//! `offer.json`, its registry entry (`operator`, its Solana bond key, and `model_id`,
//! `model_root`, `model_sha256`, as 64 hex digits or a number); and `serve.grant`, the serving
//! root's grant (`market-grant serve`). The deployment (program, cluster, pool) is the
//! network's. [`Seller::bid`] signs a lot as a bid valid for [`BID_TTL_S`] and refuses to sign
//! one its grant does not cover.
//!
//! **The buyer** accepts a [`ServedBid`] only if the grant lets the bid's signer serve the bid's
//! model from the serving root its network pins ([`ServedBid::check`]); the market then checks
//! the bid's signature, tender and pins.
use super::{serving, AuthorityError};
use crate::receipt_pq::ReceiptPqKey;
use dregg_authmesh::{GrantRecord, PrincipalPin, RecordError};
use dreggference_sdk::provider_market::{Offer, SignedOffer};
use dreggference_wire::{
    dregg_id::ed448::Ed448SigningKey,
    service_offer::{ServiceOffer, Settlement, SignedServiceOffer},
};
use std::path::Path;
use zeroize::Zeroizing;

/// How long a bid's signed window lasts.
pub const BID_TTL_S: u64 = 60;
/// The longest grant record a bid carries.
pub const MAX_GRANT: usize = 64 << 10;

/// A bid with its serving grant. Wire form: the bid's length (`u16`, little-endian), the bid
/// (`DRGOFFR1`), the grant record (`AMGRANT1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServedBid {
    pub bid: SignedOffer,
    pub grant: GrantRecord,
}

impl ServedBid {
    pub const MAX_LEN: usize = 2 + SignedServiceOffer::MAX_LEN + MAX_GRANT;

    pub fn to_bytes(&self) -> Vec<u8> {
        let bid = self.bid.to_bytes();
        let mut out = (bid.len() as u16).to_le_bytes().to_vec();
        out.extend_from_slice(&bid);
        out.extend_from_slice(&self.grant.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > Self::MAX_LEN {
            return Err("oversized bid".into());
        }
        let (len, rest) = bytes.split_first_chunk::<2>().ok_or("truncated bid")?;
        let (bid, grant) = rest
            .split_at_checked(usize::from(u16::from_le_bytes(*len)))
            .ok_or("truncated bid")?;
        Ok(Self {
            bid: SignedOffer::from_bytes(bid).map_err(|e| e.to_string())?,
            grant: GrantRecord::from_bytes(grant).map_err(|e| format!("serving grant: {e:?}"))?,
        })
    }

    /// Whether the grant lets the bid's signer serve the bid's model from `serve_root` at
    /// `now_unix_s` ([`serving`]).
    pub fn check(&self, serve_root: &PrincipalPin, now_unix_s: u64) -> Result<(), RecordError> {
        serving(&self.bid.signed, &self.grant, serve_root, now_unix_s).map(|_| ())
    }
}

/// An operator's standing terms and keys.
pub struct Seller {
    seed: Zeroizing<[u8; 57]>,
    key: ReceiptPqKey,
    standing: ServiceOffer,
    grant: GrantRecord,
    serve_root: PrincipalPin,
}

fn hex32(field: &str, v: &serde_json::Value) -> Result<[u8; 32], String> {
    let bytes = hex::decode(v.as_str().ok_or_else(|| format!("offer.json {field} missing"))?)
        .map_err(|_| format!("offer.json {field} is not hex"))?;
    bytes.try_into().map_err(|_| format!("offer.json {field} is not 32 bytes"))
}

impl Seller {
    /// An operator with `Ed448` seed `seed`, standing offer `standing` (its deployment,
    /// registry entry and endpoints; the lot and validity window are each bid's) and serving
    /// grant `grant` from the root pinned by `serve_root`. The standing offer's `worker_ed448_pk`
    /// is the seed's.
    pub fn new(seed: [u8; 57], mut standing: ServiceOffer, grant: GrantRecord, serve_root: PrincipalPin) -> Self {
        let identity = Ed448SigningKey::from_seed(seed);
        standing.worker_ed448_pk = identity.verifying_key().0;
        standing.quote = None;
        Self { key: ReceiptPqKey::from_ed448(&identity), seed: Zeroizing::new(seed), standing, grant, serve_root }
    }

    /// The operator kept in `dir` (`worker.key`, `offer.json`, `serve.grant`) for the Pool5
    /// pool `pool` of `program` on the cluster with genesis `genesis`, reached at `endpoints`
    /// ([`dreggference_wire::operator_endpoint`] entries).
    pub fn open(
        dir: &Path,
        (program, genesis, pool): ([u8; 32], [u8; 32], [u8; 32]),
        endpoints: Vec<u8>,
        serve_root: PrincipalPin,
    ) -> Result<Self, String> {
        let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| format!("{}: {e}", dir.join(name).display()));
        let seed = Zeroizing::new(read("worker.key")?);
        let seed: [u8; 57] = seed.as_slice().try_into().map_err(|_| "worker.key is not a 57-byte Ed448 seed")?;
        let terms: serde_json::Value = serde_json::from_slice(&read("offer.json")?).map_err(|e| format!("offer.json: {e}"))?;
        let grant = GrantRecord::from_bytes(&read("serve.grant")?).map_err(|e| format!("serve.grant: {e:?}"))?;
        let standing = ServiceOffer {
            program_id: program,
            cluster_genesis: genesis,
            operator: hex32("operator", &terms["operator"])?,
            model_id: terms["model_id"].as_u64().ok_or("offer.json model_id missing")?,
            model_root: hex32("model_root", &terms["model_root"])?,
            model_sha256: hex32("model_sha256", &terms["model_sha256"])?,
            endpoints,
            settlement: Settlement::SolanaPool5 { pool, asset: [0; 32] },
            payee_owner: [0; 32],
            unit_price: 1,
            max_ticks: 1,
            ticks_per_token: 1,
            worker_ed448_pk: [0; 57],
            issued_unix_s: 0,
            expires_unix_s: 0,
            quote: None,
        };
        Ok(Self::new(seed, standing, grant, serve_root))
    }

    /// The key that signs this operator's bids, receipts and reservation acceptances.
    pub fn key(&self) -> &ReceiptPqKey {
        &self.key
    }

    /// A second handle on [`Self::key`], for a worker that signs receipts with it.
    pub fn receipt_key(&self) -> ReceiptPqKey {
        ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(*self.seed))
    }

    /// `lot` as a bid signed at `now_unix_s`, with the serving grant. Refused if the grant does
    /// not let this key serve the standing offer's model then.
    pub fn bid(&self, lot: Offer, now_unix_s: u64) -> Result<ServedBid, AuthorityError> {
        let standing = ServiceOffer {
            issued_unix_s: now_unix_s,
            expires_unix_s: now_unix_s + BID_TTL_S,
            ..self.standing.clone()
        };
        let bid = lot
            .sign(standing, *self.key.pk(), |m, c| self.key.sign_message(m, c))
            .map_err(|_| AuthorityError::Signing)?;
        let served = ServedBid { bid, grant: self.grant.clone() };
        served.check(&self.serve_root, now_unix_s)?;
        Ok(served)
    }
}

impl Seller {
    /// An operator of the built-in workshop network (`market_network::Deployment::workshop`) with
    /// `Ed448` seed `seed`, reached at `endpoints`: the fixture deployment (program `[1; 32]`,
    /// cluster `[2; 32]`, pool `[3; 32]`), model 1, and a grant to serve it until `expires_unix_s`
    /// from the network's fixture serving root ([`super::workshop_serve_root`]).
    pub fn workshop(seed: [u8; 57], endpoints: Vec<u8>, expires_unix_s: u64) -> Result<Self, AuthorityError> {
        let root = super::workshop_serve_root();
        let host = dreggference_wire::service_offer::authority::host_id(&[1; 32], &[2; 32]);
        let key = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed));
        let grant = super::serve_grant(&root, &host, key.pk(), 1, expires_unix_s)?;
        let operator = super::sha256(&[b"dreggference/workshop/operator", key.pk()]);
        Ok(Self::new(seed, workshop_standing(operator, endpoints), grant, super::pin(root.pk())))
    }
}

/// The standing offer of operator `operator` (its Solana key) of the built-in workshop network,
/// reached at `endpoints`: the fixture deployment (program `[1; 32]`, cluster `[2; 32]`, pool
/// `[3; 32]`) and model 1. Each bid fills in its lot, window and signer.
pub fn workshop_standing(operator: [u8; 32], endpoints: Vec<u8>) -> ServiceOffer {
    ServiceOffer {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        operator,
        model_id: 1,
        model_root: [4; 32],
        model_sha256: [5; 32],
        endpoints,
        settlement: Settlement::SolanaPool5 { pool: [3; 32], asset: [0; 32] },
        payee_owner: [0; 32],
        unit_price: 1,
        max_ticks: 1,
        ticks_per_token: 1,
        worker_ed448_pk: [0; 57],
        issued_unix_s: 0,
        expires_unix_s: 0,
        quote: None,
    }
}

/// The endpoint list of an operator reached at the Unix socket `path` on the buyer's host.
pub fn local_endpoint(path: &str) -> Result<Vec<u8>, String> {
    let mut entries = Vec::new();
    dreggference_wire::operator_endpoint::push_entry(
        &mut entries,
        dreggference_wire::operator_endpoint::kind::LOCAL,
        path.as_bytes(),
    )
    .ok_or("socket path too long for an endpoint entry")?;
    Ok(entries)
}
