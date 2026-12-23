// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed service offers (`DRGOFFR1`): what an operator sells, signed by the key the registry
//! holds for it, checked by the buyer against the registry.
//!
//! An offer names the deployment (program id and cluster genesis of the registry), the operator
//! (its Solana bond key), the model (the `ModelRecord` id and root, and the SHA-256 of the file
//! the worker loads), the endpoints a buyer connects to, the settlement (a Solana Pool5 pool or
//! an Ethereum escrow), the payee, the price terms and a validity window. The operator signs the
//! canonical encoding with its `ML-DSA-44` receipt key under the FIPS 204 context
//! [`MLDSA44_CTX`].
//!
//! That key is the one `OperatorNodeIdentity.mldsa44_pk_hash` pins (registered with an `Ed448`
//! proof of possession that binds the hash), the key the worker's stream receipts are signed
//! with, and the key an Authmesh principal is derived from. It is post-quantum, and the buyer
//! already verifies signatures under it, natively and in the browser. A buyer that accepts an
//! offer through [`SignedServiceOffer::verify`] needs nothing pinned about the operator: the
//! operator's keys, stake, model and endpoints all come from the registry accounts the caller
//! read, and the offer must agree with each of them.
//!
//! Wire form: `body || mldsa44_pk (1312 B) || signature (2420 B)`, where `body` is
//! [`ServiceOffer::encode`]. The signed message is `body || mldsa44_pk`.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ed448_slash::OperatorNodeIdentity;
use crate::mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use crate::operator_endpoint::{check_entries, kind, Entries, OperatorEndpoint};
use crate::protocol::{ModelRecord, OperatorBond};
use crate::receipt::sha256;
use dregg_id::ed448::PUBLIC_KEY_LEN as ED448_PK_LEN;

/// Wire magic and version.
pub const MAGIC: &[u8; 8] = b"DRGOFFR1";
/// FIPS 204 context of the offer signature.
pub const MLDSA44_CTX: &[u8] = b"dreggference/service-offer-v1";
/// Longest validity window an offer may claim (`expires - issued`).
pub const MAX_LIFETIME_S: u64 = 120;
/// How far an offer's issue time may run ahead of the verifier's clock.
pub const MAX_FUTURE_SKEW_S: u64 = 30;

/// How the buyer pays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Settlement {
    /// A shielded payment in the Solana Pool5 pool whose pool id is `pool`, denominated in `asset`.
    SolanaPool5 { pool: [u8; 32], asset: [u8; 32] },
    /// An Ethereum inference escrow at `escrow` on `chain_id` whose immutable `worker` is the
    /// address that signs this operator's vouchers, with its voucher kernel `p12`.
    Ethereum {
        chain_id: u64,
        escrow: [u8; 20],
        worker: [u8; 20],
        p12: [u8; 20],
        early_ticks: u8,
        asset: [u8; 32],
    },
}

/// The signed fields of an offer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServiceOffer {
    /// The registry program the operator is enrolled in.
    pub program_id: [u8; 32],
    /// Genesis hash of the Solana cluster that program runs on.
    pub cluster_genesis: [u8; 32],
    /// The operator's Solana key (owner of its bond and identity).
    pub operator: [u8; 32],
    pub model_id: u64,
    /// `ModelRecord.ptq1_merkle_root` of `model_id`.
    pub model_root: [u8; 32],
    /// SHA-256 of the model file the worker serves.
    pub model_sha256: [u8; 32],
    /// Endpoints in the [`crate::operator_endpoint`] entry format; each must be listed in the
    /// operator's endpoint record, and at least one reaches the worker ([`kind::reaches`]: a
    /// session URL or an iroh endpoint id).
    pub endpoints: Vec<u8>,
    pub settlement: Settlement,
    /// Pool5 owner root (or Ethereum `workerOwner`) the payments go to.
    pub payee_owner: [u8; 32],
    /// Price of one tick in the settlement asset's base unit.
    pub unit_price: u128,
    pub max_ticks: u16,
    pub ticks_per_token: u16,
    /// The worker's `Ed448` receipt key; the registry's `ed448_pk`.
    pub worker_ed448_pk: [u8; ED448_PK_LEN],
    pub issued_unix_s: u64,
    pub expires_unix_s: u64,
    /// A market bid: the buyer tender this offer answers, for that tender only. `None` for a
    /// standing offer.
    pub quote: Option<Quote>,
}

/// The tender a market bid answers (`dreggference_sdk::provider_market::Request`) and the
/// operator's schedule for it. The bid's lot is the offer's own terms: `max_ticks` ticks at
/// `unit_price`, paid to `payee_owner` in the Pool5 settlement's asset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quote {
    /// The buyer's one-use tender id.
    pub request: [u8; 32],
    /// The execution plan digest the tender names.
    pub model_plan: [u8; 32],
    /// The sampling, execution and disclosure policy digest the tender names.
    pub policy: [u8; 32],
    /// The Pool5 scope the tender's channels are funded in.
    pub scope: [u8; 32],
    /// The buyer's refund owner root.
    pub buyer: [u8; 32],
    /// Exclusive completion slot and channel expiry.
    pub deadline: u64,
    /// The first slot the operator can serve.
    pub ready_at: u64,
    pub slots_per_tick: u64,
}

/// An offer with its signer's public key and signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedServiceOffer {
    pub offer: ServiceOffer,
    pub mldsa44_pk: [u8; MLDSA44_PK_LEN],
    pub signature: [u8; MLDSA44_SIG_LEN],
}

/// Why an offer is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OfferError {
    Malformed(&'static str),
    Signature,
    /// The offer is for another program or cluster.
    Deployment,
    /// The registry has no verified identity for the operator, or its keys differ.
    Identity,
    /// The operator's bond is missing, inactive, unbonding or below the floor.
    Bond,
    /// The model record differs from the offer.
    Model,
    /// The offer names an endpoint the operator's record does not list, or none that reaches it.
    Endpoint,
    /// Outside its validity window at the verifier's time.
    Expired,
}

struct Reader<'a> {
    src: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], OfferError> {
        let (head, rest) = self.src.split_at_checked(n).ok_or(OfferError::Malformed("truncated"))?;
        self.src = rest;
        Ok(head)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], OfferError> {
        Ok(self.take(N)?.try_into().expect("length checked"))
    }
    fn u8(&mut self) -> Result<u8, OfferError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, OfferError> {
        Ok(u16::from_le_bytes(self.array()?))
    }
    fn u64(&mut self) -> Result<u64, OfferError> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    fn u128(&mut self) -> Result<u128, OfferError> {
        Ok(u128::from_le_bytes(self.array()?))
    }
}

impl ServiceOffer {
    /// Canonical body: every field in declaration order, integers little-endian, the endpoint
    /// list as `len u16 | entries`, the settlement as a tag byte (`0` Pool5, `1` Ethereum) and
    /// its fields, the quote as a tag byte (`0` none, `1` a quote) and its fields.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(512);
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.program_id);
        out.extend_from_slice(&self.cluster_genesis);
        out.extend_from_slice(&self.operator);
        out.extend_from_slice(&self.model_id.to_le_bytes());
        out.extend_from_slice(&self.model_root);
        out.extend_from_slice(&self.model_sha256);
        out.extend_from_slice(&(self.endpoints.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.endpoints);
        match self.settlement {
            Settlement::SolanaPool5 { pool, asset } => {
                out.push(0);
                out.extend_from_slice(&pool);
                out.extend_from_slice(&asset);
            }
            Settlement::Ethereum { chain_id, escrow, worker, p12, early_ticks, asset } => {
                out.push(1);
                out.extend_from_slice(&chain_id.to_le_bytes());
                out.extend_from_slice(&escrow);
                out.extend_from_slice(&worker);
                out.extend_from_slice(&p12);
                out.push(early_ticks);
                out.extend_from_slice(&asset);
            }
        }
        out.extend_from_slice(&self.payee_owner);
        out.extend_from_slice(&self.unit_price.to_le_bytes());
        out.extend_from_slice(&self.max_ticks.to_le_bytes());
        out.extend_from_slice(&self.ticks_per_token.to_le_bytes());
        out.extend_from_slice(&self.worker_ed448_pk);
        out.extend_from_slice(&self.issued_unix_s.to_le_bytes());
        out.extend_from_slice(&self.expires_unix_s.to_le_bytes());
        match &self.quote {
            None => out.push(0),
            Some(q) => {
                out.push(1);
                for word in [&q.request, &q.model_plan, &q.policy, &q.scope, &q.buyer] {
                    out.extend_from_slice(word);
                }
                for n in [q.deadline, q.ready_at, q.slots_per_tick] {
                    out.extend_from_slice(&n.to_le_bytes());
                }
            }
        }
        out
    }

    fn decode(r: &mut Reader<'_>) -> Result<Self, OfferError> {
        if r.take(8)? != MAGIC {
            return Err(OfferError::Malformed("not a DRGOFFR1 offer"));
        }
        let program_id = r.array()?;
        let cluster_genesis = r.array()?;
        let operator = r.array()?;
        let model_id = r.u64()?;
        let model_root = r.array()?;
        let model_sha256 = r.array()?;
        let n = r.u16()? as usize;
        let endpoints = r.take(n)?.to_vec();
        let settlement = match r.u8()? {
            0 => Settlement::SolanaPool5 { pool: r.array()?, asset: r.array()? },
            1 => Settlement::Ethereum {
                chain_id: r.u64()?,
                escrow: r.array()?,
                worker: r.array()?,
                p12: r.array()?,
                early_ticks: r.u8()?,
                asset: r.array()?,
            },
            _ => return Err(OfferError::Malformed("unknown settlement")),
        };
        let offer = Self {
            program_id,
            cluster_genesis,
            operator,
            model_id,
            model_root,
            model_sha256,
            endpoints,
            settlement,
            payee_owner: r.array()?,
            unit_price: r.u128()?,
            max_ticks: r.u16()?,
            ticks_per_token: r.u16()?,
            worker_ed448_pk: r.array()?,
            issued_unix_s: r.u64()?,
            expires_unix_s: r.u64()?,
            quote: match r.u8()? {
                0 => None,
                1 => Some(Quote {
                    request: r.array()?,
                    model_plan: r.array()?,
                    policy: r.array()?,
                    scope: r.array()?,
                    buyer: r.array()?,
                    deadline: r.u64()?,
                    ready_at: r.u64()?,
                    slots_per_tick: r.u64()?,
                }),
                _ => return Err(OfferError::Malformed("unknown quote tag")),
            },
        };
        offer.check_shape()?;
        Ok(offer)
    }

    fn check_shape(&self) -> Result<(), OfferError> {
        check_entries(&self.endpoints).map_err(|_| OfferError::Malformed("endpoint list"))?;
        if !self.endpoints().any(|(k, _)| kind::reaches(k)) {
            return Err(OfferError::Endpoint);
        }
        if self.unit_price == 0
            || self.max_ticks == 0
            || self.ticks_per_token == 0
            || self.max_ticks % self.ticks_per_token != 0
        {
            return Err(OfferError::Malformed("price terms"));
        }
        if self.expires_unix_s <= self.issued_unix_s
            || self.expires_unix_s - self.issued_unix_s > MAX_LIFETIME_S
        {
            return Err(OfferError::Malformed("validity window"));
        }
        if let Some(q) = &self.quote {
            if !matches!(self.settlement, Settlement::SolanaPool5 { .. })
                || u64::try_from(self.unit_price).is_err()
                || [q.request, q.model_plan, q.policy, q.scope, q.buyer].contains(&[0; 32])
                || q.buyer == self.payee_owner
                || q.slots_per_tick == 0
                || q.ready_at >= q.deadline
            {
                return Err(OfferError::Malformed("quote"));
            }
        }
        Ok(())
    }

    /// `(kind, bytes)` of each endpoint.
    pub fn endpoints(&self) -> Entries<'_> {
        Entries::new(&self.endpoints)
    }

    /// The first session endpoint.
    pub fn session(&self) -> Option<&str> {
        self.endpoints()
            .find(|(k, _)| *k == kind::SESSION)
            .and_then(|(_, b)| core::str::from_utf8(b).ok())
    }

    /// The worker's iroh route, if the offer carries one (kinds 2, 4 and 5). On an accepted
    /// offer every entry is one the operator's on-chain endpoint record lists.
    pub fn route(&self) -> Option<Result<crate::operator_endpoint::Route, crate::operator_endpoint::RouteError>> {
        self.endpoints()
            .any(|(k, _)| k == kind::IROH_ID)
            .then(|| crate::operator_endpoint::Route::from_entries(&self.endpoints))
    }
}

/// The registry accounts an offer is checked against, as read from the chain at the operator's
/// addresses (`[b"nodeid", operator]`, `[b"operator", operator]`, `[b"model", model_id]`,
/// `[b"endpoint", operator]`) under an account owner the caller checked is `program_id`.
pub struct Registry<'a> {
    pub program_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
    /// Least bond the buyer accepts behind an operator.
    pub min_bond: u64,
    pub identity: &'a OperatorNodeIdentity,
    pub bond: &'a OperatorBond,
    pub model: &'a ModelRecord,
    pub endpoint: &'a OperatorEndpoint,
}

impl SignedServiceOffer {
    /// The longest wire form: the longest endpoint list, an Ethereum settlement and a quote.
    pub const MAX_LEN: usize = 8
        + 3 * 32
        + 8
        + 2 * 32
        + 2
        + crate::operator_endpoint::MAX_ENTRIES_LEN
        + (1 + 8 + 3 * 20 + 1 + 32)
        + 32
        + 16
        + 2
        + 2
        + ED448_PK_LEN
        + 2 * 8
        + (1 + 5 * 32 + 3 * 8)
        + MLDSA44_PK_LEN
        + MLDSA44_SIG_LEN;

    /// The message the signature covers: `body || mldsa44_pk`.
    pub fn message(offer: &ServiceOffer, mldsa44_pk: &[u8; MLDSA44_PK_LEN]) -> Vec<u8> {
        let mut msg = offer.encode();
        msg.extend_from_slice(mldsa44_pk);
        msg
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Self::message(&self.offer, &self.mldsa44_pk);
        out.extend_from_slice(&self.signature);
        out
    }

    /// Decode the wire form; the signature is not checked here.
    pub fn from_bytes(src: &[u8]) -> Result<Self, OfferError> {
        let mut r = Reader { src };
        let offer = ServiceOffer::decode(&mut r)?;
        let mldsa44_pk = r.array()?;
        let signature = r.array()?;
        if !r.src.is_empty() {
            return Err(OfferError::Malformed("trailing bytes"));
        }
        Ok(Self { offer, mldsa44_pk, signature })
    }

    /// `SHA-256` of the signing key: what `OperatorNodeIdentity.mldsa44_pk_hash` must equal.
    pub fn mldsa44_pk_hash(&self) -> [u8; 32] {
        sha256(&[&self.mldsa44_pk])
    }

    /// The signature alone, with no registry check.
    pub fn verify_signature(&self) -> Result<(), OfferError> {
        let msg = Self::message(&self.offer, &self.mldsa44_pk);
        if mldsa44_verify(&self.mldsa44_pk, &msg, MLDSA44_CTX, &self.signature) {
            Ok(())
        } else {
            Err(OfferError::Signature)
        }
    }

    /// Accept the offer at `now_unix_s` only if it is signed by the operator's registered
    /// `ML-DSA-44` key and agrees with every registry account: the deployment, the operator's
    /// verified identity (both receipt keys), an active bond of at least `min_bond` that is not
    /// unbonding, the model record, and the endpoint record listing every endpoint it names.
    pub fn verify(&self, reg: &Registry<'_>, now_unix_s: u64) -> Result<&ServiceOffer, OfferError> {
        let o = &self.offer;
        o.check_shape()?;
        if o.program_id != reg.program_id || o.cluster_genesis != reg.cluster_genesis {
            return Err(OfferError::Deployment);
        }
        let id = reg.identity;
        if id.operator != o.operator
            || id.verified != 1
            || id.mldsa44_pk_hash == [0u8; 32]
            || id.mldsa44_pk_hash != self.mldsa44_pk_hash()
            || id.ed448_pk != o.worker_ed448_pk
        {
            return Err(OfferError::Identity);
        }
        let bond = reg.bond;
        if bond.operator != o.operator
            || bond.active == 0
            || bond.unbonding_amount != 0
            || bond.bonded_amount < reg.min_bond
        {
            return Err(OfferError::Bond);
        }
        if reg.model.model_id != o.model_id || reg.model.ptq1_merkle_root != o.model_root {
            return Err(OfferError::Model);
        }
        if reg.endpoint.operator != o.operator
            || o.endpoints().any(|(k, b)| !reg.endpoint.lists(k, b))
        {
            return Err(OfferError::Endpoint);
        }
        if o.issued_unix_s > now_unix_s.saturating_add(MAX_FUTURE_SKEW_S)
            || now_unix_s >= o.expires_unix_s
        {
            return Err(OfferError::Expired);
        }
        self.verify_signature()?;
        Ok(o)
    }

    /// [`Self::verify`] over raw account data, decoding each account first.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_accounts(
        wire: &[u8],
        program_id: [u8; 32],
        cluster_genesis: [u8; 32],
        min_bond: u64,
        identity: &[u8],
        bond: &[u8],
        model: &[u8],
        endpoint: &[u8],
        now_unix_s: u64,
    ) -> Result<Self, OfferError> {
        let signed = Self::from_bytes(wire)?;
        let identity = OperatorNodeIdentity::unpack(identity).ok_or(OfferError::Identity)?;
        let bond = OperatorBond::unpack(bond).ok_or(OfferError::Bond)?;
        let model = ModelRecord::unpack(model).ok_or(OfferError::Model)?;
        let endpoint = OperatorEndpoint::unpack(endpoint).ok_or(OfferError::Endpoint)?;
        let reg = Registry {
            program_id,
            cluster_genesis,
            min_bond,
            identity: &identity,
            bond: &bond,
            model: &model,
            endpoint: &endpoint,
        };
        signed.verify(&reg, now_unix_s)?;
        Ok(signed)
    }

    /// The accepted offer as a JSON object, binary fields in lowercase hex, for the buyer's
    /// screens and its order file. Only call it on an offer [`Self::verify`] accepted.
    pub fn describe_json(&self) -> String {
        let o = &self.offer;
        let mut endpoints = String::new();
        for (i, (k, b)) in o.endpoints().enumerate() {
            let sep = if i == 0 { "" } else { "," };
            match core::str::from_utf8(b) {
                Ok(s) if kind::is_url(k) => {
                    endpoints.push_str(&format!("{sep}{{\"kind\":{k},\"url\":\"{s}\"}}"))
                }
                _ => endpoints.push_str(&format!("{sep}{{\"kind\":{k},\"hex\":\"{}\"}}", hex(b))),
            }
        }
        let quote = match &o.quote {
            None => "null".into(),
            Some(q) => format!(
                "{{\"request\":\"{}\",\"model_plan\":\"{}\",\"policy\":\"{}\",\"scope\":\"{}\",\"buyer\":\"{}\",\"deadline\":{},\"ready_at\":{},\"slots_per_tick\":{}}}",
                hex(&q.request),
                hex(&q.model_plan),
                hex(&q.policy),
                hex(&q.scope),
                hex(&q.buyer),
                q.deadline,
                q.ready_at,
                q.slots_per_tick
            ),
        };
        let settlement = match o.settlement {
            Settlement::SolanaPool5 { pool, asset } => {
                format!("\"settlement\":\"solana-pool5\",\"pool\":\"{}\",\"asset\":\"{}\"", hex(&pool), hex(&asset))
            }
            Settlement::Ethereum { chain_id, escrow, worker, p12, early_ticks, asset } => format!(
                "\"settlement\":\"ethereum\",\"chain_id\":{chain_id},\"pool\":\"0x{}\",\"worker\":\"0x{}\",\"p12\":\"0x{}\",\"early_ticks\":{early_ticks},\"asset\":\"{}\"",
                hex(&escrow),
                hex(&worker),
                hex(&p12),
                hex(&asset)
            ),
        };
        format!(
            "{{\"format\":\"DRGOFFR1\",\"program_id\":\"{}\",\"cluster_genesis\":\"{}\",\"operator\":\"{}\",\"model_id\":{},\"model_root\":\"{}\",\"model_sha256\":\"{}\",\"endpoint\":\"{}\",\"endpoints\":[{endpoints}],{settlement},\"worker_owner\":\"{}\",\"unit_price\":\"{}\",\"max_ticks\":{},\"ticks_per_token\":{},\"worker_ed448_pk\":\"{}\",\"worker_mldsa44_hash\":\"{}\",\"issued_unix_s\":{},\"expires_unix_s\":{},\"quote\":{quote}}}",
            hex(&o.program_id),
            hex(&o.cluster_genesis),
            hex(&o.operator),
            o.model_id,
            hex(&o.model_root),
            hex(&o.model_sha256),
            o.session().unwrap_or(""),
            hex(&o.payee_owner),
            o.unit_price,
            o.max_ticks,
            o.ticks_per_token,
            hex(&o.worker_ed448_pk),
            hex(&self.mldsa44_pk_hash()),
            o.issued_unix_s,
            o.expires_unix_s,
        )
    }
}

/// Who may serve and who may buy: the Authmesh objects and operations of a market deployment.
///
/// An operator's authority to serve a model is an Authmesh grant (`dregg_authmesh::GrantRecord`)
/// from the deployment's serving root (the model registrar's `ML-DSA-44` principal, pinned in the
/// network description) to the principal of the key that signs the operator's offers, conferring
/// [`authority::SERVE`] on [`authority::serve_target`] of the offer's model. A buyer agent's
/// authority to spend is a grant from its principal (the buyer) to the agent's key, conferring
/// [`authority::PURCHASE`] on [`authority::spend_target`] of the model it buys, with the cap as
/// the grant's slice. Tags are bound to the deployment by [`authority::host_id`]. Eras are UNIX
/// seconds on the verifier's clock, the clock offers are already checked against.
pub mod authority {
    use super::{sha256, ServiceOffer, SignedServiceOffer};
    use alloc::vec::Vec;

    /// The Authmesh bushel whose objects are the models of a deployment, for serving.
    pub const SERVE_BUSHEL: u64 = u64::from_le_bytes(*b"DRGSERV1");
    /// The Authmesh bushel whose objects are the models of a deployment, for buying.
    pub const SPEND_BUSHEL: u64 = u64::from_le_bytes(*b"DRGSPND1");
    /// Operation bit: serve the model and sign offers for it.
    pub const SERVE: u32 = 0;
    /// Operation bit: pay for inference of the model, debiting the grant's slice.
    pub const PURCHASE: u32 = 0;

    /// The deployment every market grant's tags are bound to: the registry program and the
    /// genesis hash of the cluster it runs on.
    pub fn host_id(program_id: &[u8; 32], cluster_genesis: &[u8; 32]) -> [u8; 32] {
        sha256(&[b"dreggference/market-authority/v1".as_slice(), program_id, cluster_genesis])
    }

    pub fn serve_target(model_id: u64) -> (u64, u64) {
        (SERVE_BUSHEL, model_id)
    }

    pub fn spend_target(model_id: u64) -> (u64, u64) {
        (SPEND_BUSHEL, model_id)
    }

    impl ServiceOffer {
        /// The deployment the offer's serving grant must be bound to.
        pub fn authority_host(&self) -> [u8; 32] {
            host_id(&self.program_id, &self.cluster_genesis)
        }
    }

    /// What an offer's serving grant must give its signer (`mldsa44_pk`): [`SERVE`] on
    /// [`serve_target`] of the offer's model, at the offer's deployment, for the offer's own
    /// bytes. Every verifier checks a grant record against it with
    /// `dregg_authmesh::GrantRecord::grant_to(&host, serve_root, &signed.mldsa44_pk, target,
    /// SERVE, &message, now)`: the node (`market_authority::serving`) and the browser buyer's
    /// vault module.
    pub struct ServingClaim {
        pub host: [u8; 32],
        pub target: (u64, u64),
        pub message: Vec<u8>,
    }

    impl SignedServiceOffer {
        pub fn serving_claim(&self) -> ServingClaim {
            ServingClaim {
                host: self.offer.authority_host(),
                target: serve_target(self.offer.model_id),
                message: self.to_bytes(),
            }
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    const D: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push(D[(b >> 4) as usize] as char);
        s.push(D[(b & 15) as usize] as char);
    }
    s
}

/// The operator's offer signer: the `ML-DSA-44` key a worker with this `Ed448` seed signs its
/// receipts under (`dark-pouw/dpw-receipt.h` derives it the same way).
#[cfg(feature = "pq-sign")]
pub struct OfferSigner {
    pk: [u8; MLDSA44_PK_LEN],
    sk: dsig_mldsa::MlDsaSigningKey,
}

#[cfg(feature = "pq-sign")]
impl OfferSigner {
    pub fn from_ed448_seed(seed: &[u8; ED448_PK_LEN]) -> Self {
        use crate::mldsa44::{derive_mldsa44_seed, WORKER_MLDSA44_SEED_DOMAIN};
        let xi = derive_mldsa44_seed(WORKER_MLDSA44_SEED_DOMAIN, seed);
        let (pk, sk) = dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &xi);
        Self { pk: pk.try_into().expect("ML-DSA-44 public key is 1312 B"), sk }
    }

    pub fn pk(&self) -> &[u8; MLDSA44_PK_LEN] {
        &self.pk
    }

    pub fn sign(&self, offer: ServiceOffer) -> Result<SignedServiceOffer, OfferError> {
        offer.check_shape()?;
        let msg = SignedServiceOffer::message(&offer, &self.pk);
        let sig = dsig_mldsa::ml_dsa_sign_deterministic(&self.sk, &msg, MLDSA44_CTX)
            .ok_or(OfferError::Signature)?;
        Ok(SignedServiceOffer {
            offer,
            mldsa44_pk: self.pk,
            signature: sig.try_into().map_err(|_| OfferError::Signature)?,
        })
    }
}

#[cfg(all(test, feature = "pq-sign"))]
mod tests {
    use super::*;
    use crate::operator_endpoint::{push_entry, MAX_ENTRIES_LEN};

    const SEED: [u8; ED448_PK_LEN] = [0x5a; ED448_PK_LEN];
    const NOW: u64 = 1_800_000_000;

    fn endpoints() -> Vec<u8> {
        let mut e = Vec::new();
        push_entry(&mut e, kind::SESSION, b"wss://op.example/bonsai").unwrap();
        e
    }

    fn offer() -> ServiceOffer {
        ServiceOffer {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            operator: [3; 32],
            model_id: 1,
            model_root: [4; 32],
            model_sha256: [5; 32],
            endpoints: endpoints(),
            settlement: Settlement::SolanaPool5 { pool: [6; 32], asset: [0; 32] },
            payee_owner: [7; 32],
            unit_price: 1,
            max_ticks: 16,
            ticks_per_token: 4,
            worker_ed448_pk: [8; ED448_PK_LEN],
            issued_unix_s: NOW,
            expires_unix_s: NOW + 60,
            quote: None,
        }
    }

    struct Accounts {
        identity: OperatorNodeIdentity,
        bond: OperatorBond,
        model: ModelRecord,
        endpoint: OperatorEndpoint,
    }

    fn accounts(signer: &OfferSigner) -> Accounts {
        let mut entries = Vec::new();
        push_entry(&mut entries, kind::OFFER, b"https://op.example/v1/inference/offer").unwrap();
        entries.extend_from_slice(&endpoints());
        let mut endpoint = OperatorEndpoint {
            operator: [3; 32],
            published_slot: 1,
            bump: 255,
            len: entries.len() as u16,
            entries: [0; MAX_ENTRIES_LEN],
        };
        endpoint.entries[..entries.len()].copy_from_slice(&entries);
        Accounts {
            identity: OperatorNodeIdentity {
                operator: [3; 32],
                operator_id: [9; 32],
                ed448_pk: [8; ED448_PK_LEN],
                x448_pk: [0; 56],
                pq_root: [0; 32],
                verified: 1,
                bump: 255,
                mldsa44_pk_hash: sha256(&[signer.pk()]),
                prev_operator_id: [0; 32],
                prev_ed448_pk: [0; ED448_PK_LEN],
                prev_pq_root: [0; 32],
                prev_mldsa44_pk_hash: [0; 32],
                rotated_at_slot: 0,
                prev_valid_until_slot: 0,
                generation: 0,
            },
            bond: OperatorBond {
                operator: [3; 32],
                vault: [0; 32],
                bonded_amount: 10,
                unbonding_amount: 0,
                unbond_requested_slot: 0,
                unbond_ready_slot: 0,
                withdraw_locked_until_slot: 0,
                epochs_clean: 0,
                reputation_weight: 0,
                slashed_count: 0,
                active_challenges: 0,
                active_disputes: 0,
                total_slashed: 0,
                auto_compound: 0,
                active: 1,
                bump: 255,
                vault_bump: 255,
                last_clean_epoch: 0,
            },
            model: ModelRecord {
                model_id: 1,
                registrar: [0; 32],
                ptq1_merkle_root: [4; 32],
                dim_m: 0,
                dim_k: 0,
                dim_n: 0,
                dim_r: 0,
                num_layers: 1,
                block_admissible_flag: 0,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
                bump: 255,
                w_mat_root: [0; 32],
                h_mat_root: [0; 32],
                case_a_len: 0,
                scale_mode: 0,
                scale_shift_s: 0,
            },
            endpoint,
        }
    }

    fn registry(a: &Accounts) -> Registry<'_> {
        Registry {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            min_bond: 10,
            identity: &a.identity,
            bond: &a.bond,
            model: &a.model,
            endpoint: &a.endpoint,
        }
    }

    #[test]
    fn registered_signer_offer_is_accepted_through_the_wire_form() {
        let signer = OfferSigner::from_ed448_seed(&SEED);
        let signed = signer.sign(offer()).unwrap();
        let back = SignedServiceOffer::from_bytes(&signed.to_bytes()).unwrap();
        assert_eq!(back, signed);
        let a = accounts(&signer);
        assert_eq!(back.verify(&registry(&a), NOW + 1).unwrap(), &offer());
        assert_eq!(back.offer.session(), Some("wss://op.example/bonsai"));

        // The same through raw account bytes.
        let mut id = [0u8; OperatorNodeIdentity::LEN];
        a.identity.pack(&mut id).unwrap();
        let mut bond = [0u8; OperatorBond::LEN];
        a.bond.pack(&mut bond).unwrap();
        let mut model = [0u8; ModelRecord::LEN];
        a.model.pack(&mut model).unwrap();
        let mut ep = [0u8; OperatorEndpoint::LEN];
        a.endpoint.pack(&mut ep).unwrap();
        let ok = SignedServiceOffer::verify_accounts(
            &signed.to_bytes(), [1; 32], [2; 32], 10, &id, &bond, &model, &ep, NOW,
        );
        assert!(ok.is_ok());
        assert!(back.describe_json().contains("\"endpoint\":\"wss://op.example/bonsai\""));
    }

    #[test]
    fn each_registry_disagreement_refuses_the_offer() {
        let signer = OfferSigner::from_ed448_seed(&SEED);
        let signed = signer.sign(offer()).unwrap();
        let check = |edit: &dyn Fn(&mut Accounts), want: OfferError| {
            let mut a = accounts(&signer);
            edit(&mut a);
            assert_eq!(signed.verify(&registry(&a), NOW), Err(want));
        };
        check(&|a| a.identity.verified = 0, OfferError::Identity);
        check(&|a| a.identity.mldsa44_pk_hash = [0xee; 32], OfferError::Identity);
        check(&|a| a.identity.ed448_pk = [0xee; ED448_PK_LEN], OfferError::Identity);
        check(&|a| a.identity.operator = [0xee; 32], OfferError::Identity);
        check(&|a| a.bond.active = 0, OfferError::Bond);
        check(&|a| a.bond.unbonding_amount = 1, OfferError::Bond);
        check(&|a| a.bond.bonded_amount = 9, OfferError::Bond);
        check(&|a| a.model.ptq1_merkle_root = [0xee; 32], OfferError::Model);
        check(&|a| { let n = a.endpoint.len as usize; a.endpoint.entries[n - 1] ^= 1 }, OfferError::Endpoint);

        let a = accounts(&signer);
        let mut other = registry(&a);
        other.cluster_genesis = [0xee; 32];
        assert_eq!(signed.verify(&other, NOW), Err(OfferError::Deployment));
        assert_eq!(signed.verify(&registry(&a), NOW + 60), Err(OfferError::Expired));
        assert_eq!(signed.verify(&registry(&a), NOW - MAX_FUTURE_SKEW_S - 1), Err(OfferError::Expired));
    }

    #[test]
    fn a_changed_signed_field_or_another_key_fails_the_signature() {
        let signer = OfferSigner::from_ed448_seed(&SEED);
        let a = accounts(&signer);
        let mut signed = signer.sign(offer()).unwrap();
        signed.offer.unit_price = 2;
        assert_eq!(signed.verify(&registry(&a), NOW), Err(OfferError::Signature));

        // A key that is not the registered one is refused before its signature matters.
        let other = OfferSigner::from_ed448_seed(&[0x11; ED448_PK_LEN]);
        let theirs = other.sign(offer()).unwrap();
        assert_eq!(theirs.verify_signature(), Ok(()));
        assert_eq!(theirs.verify(&registry(&a), NOW), Err(OfferError::Identity));

        let mut wire = signer.sign(offer()).unwrap().to_bytes();
        wire.push(0);
        assert!(SignedServiceOffer::from_bytes(&wire).is_err());
    }

    /// A market bid is the same signed offer answering one tender: the quote is part of what the
    /// operator signs, and it is refused unless it settles in a Pool5 pool on a schedule that
    /// ends before the tender's deadline.
    #[test]
    fn a_quote_is_signed_with_the_offer_and_answers_one_tender() {
        let signer = OfferSigner::from_ed448_seed(&SEED);
        let quote = Quote {
            request: [0x31; 32],
            model_plan: [0x32; 32],
            policy: [0x33; 32],
            scope: [0x34; 32],
            buyer: [0x35; 32],
            deadline: 500,
            ready_at: 20,
            slots_per_tick: 1,
        };
        let bid = ServiceOffer { quote: Some(quote), ..offer() };
        let signed = signer.sign(bid.clone()).unwrap();
        let back = SignedServiceOffer::from_bytes(&signed.to_bytes()).unwrap();
        assert_eq!(back, signed);
        assert_eq!(back.verify(&registry(&accounts(&signer)), NOW), Ok(&bid));
        assert!(signed.to_bytes().len() <= SignedServiceOffer::MAX_LEN);
        assert!(back.describe_json().contains("\"quote\":{\"request\":\"3131"));
        assert!(signer.sign(offer()).unwrap().describe_json().ends_with("\"quote\":null}"));

        // Answering another tender is another message.
        let mut moved = signed.clone();
        moved.offer.quote = Some(Quote { request: [0x41; 32], ..quote });
        assert_eq!(moved.verify_signature(), Err(OfferError::Signature));

        let shape = |q: Quote, settlement: Settlement| {
            signer.sign(ServiceOffer { quote: Some(q), settlement, ..offer() }).map(|_| ())
        };
        let pool = offer().settlement;
        let eth = Settlement::Ethereum {
            chain_id: 1,
            escrow: [1; 20],
            worker: [2; 20],
            p12: [3; 20],
            early_ticks: 0,
            asset: [0; 32],
        };
        assert_eq!(shape(quote, pool), Ok(()));
        for (q, s) in [
            (quote, eth),
            (Quote { ready_at: 500, ..quote }, pool),
            (Quote { slots_per_tick: 0, ..quote }, pool),
            (Quote { buyer: [7; 32], ..quote }, pool),
            (Quote { policy: [0; 32], ..quote }, pool),
        ] {
            assert_eq!(shape(q, s), Err(OfferError::Malformed("quote")));
        }
    }

    #[test]
    fn escrow_code_identity_ignores_only_the_immutable_ranges() {
        let ranges = [(4, 32), (40, 20)];
        let code: Vec<u8> = (0..80u8).collect();
        let mut other = code.clone();
        other[10] ^= 0xff; // inside the first immutable
        other[59] ^= 0xff; // last byte of the second
        let masked = escrow_masked_code_hash(&code, &ranges).unwrap();
        assert_eq!(escrow_masked_code_hash(&other, &ranges), Some(masked));
        other[60] ^= 0xff; // just past it
        assert_ne!(escrow_masked_code_hash(&other, &ranges), Some(masked));
        let mut zeroed = code.clone();
        zeroed[4..36].fill(0);
        zeroed[40..60].fill(0);
        assert_eq!(masked, dsig_field::keccak::keccak256(&zeroed));
        assert_eq!(escrow_masked_code_hash(&code, &[(70, 11)]), None);
    }
}

/// The code identity of an Ethereum inference escrow (`InferenceLease`): keccak256 of its
/// runtime with every immutable byte range zeroed. Escrows for different operators differ only
/// in their immutables (kernel, worker, owner, model, price), so one masked hash, published in
/// the deployment's `inference-deployment.json` (`escrowCode`), names the code of all of them.
/// A buyer reads the escrow named in a verified offer with `eth_getCode` and checks it here,
/// then reads the five immutables through the escrow's getters.
pub fn escrow_masked_code_hash(runtime: &[u8], immutables: &[(u32, u32)]) -> Option<[u8; 32]> {
    let mut code = runtime.to_vec();
    for &(start, length) in immutables {
        let end = (start as usize).checked_add(length as usize)?;
        code.get_mut(start as usize..end)?.fill(0);
    }
    Some(dsig_field::keccak::keccak256(&code))
}
