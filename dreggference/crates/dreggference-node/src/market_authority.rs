// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Who may serve and who may spend in the market, as Authmesh grants checked by
//! `dregg_authmesh` ([`dreggference_wire::service_offer::authority`] names the objects).
//!
//! **Principals.** Every party is the principal of an `ML-DSA-44` key
//! (`PrincipalGenesis::of_key`): an operator is the key that signs its offers (the key the
//! registry's `OperatorNodeIdentity.mldsa44_pk_hash` pins), a buyer and its agent are their own
//! keys. A scoped name resolves to one of them: its record's `owner_cap_commit` is the key's
//! 32-byte pin (`dreggference_sdk::oblivious_naming::principal_pin`,
//! `ResolvedNameRecord::principal`).
//!
//! **Serving.** The deployment's serving root (the model registrar's principal, pinned by the
//! network description's `authority.serve_root`) grants an operator principal `SERVE` on a
//! model with [`serve_grant`]. The operator carries the record beside its signed offer; a buyer,
//! the gateway and the operator's own supervisor accept the offer only when [`serving`] says the
//! record gives the offer's signer `SERVE` on the offer's model now.
//!
//! **Spending.** A buyer grants its agent `PURCHASE` on a model (or every model) with a cap with
//! [`spend_grant`]. For each purchase the agent tags a presentation of that record for the
//! [`Purchase`] ([`present`]), and the party that takes the payment admits it with
//! [`PurchaseBook::admit`]: `Verifier::authorize`, the policy gate, then `Meter::debit` of the
//! amount against the grant's cap given what that party has already admitted under it. The cap
//! itself is held by funding: the agent's allowance notes are worth exactly the cap, so the sum
//! of its purchases everywhere stays inside it by the pool's conservation; the book is the
//! counterparty's accounting and its refusal of a purchase past the cap or after expiry.

use std::collections::{BTreeMap, BTreeSet};

use dregg_authmesh::{
    digest50, AuthCtx, AuthGrant, Digest50, GrantRecord, GrantScope, HostId, Meter, PrincipalGenesis, PrincipalPin, RecordError,
    Target, MLDSA44_AUTH_CONTEXT,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dreggference_wire::receipt::sha256;
use dreggference_wire::service_offer::authority::{PURCHASE, SERVE, SPEND_BUSHEL};
use dreggference_wire::service_offer::authority;

/// The Authmesh object a model is served as: model ids are registry indices, named by
/// [`dregg_authmesh::ObjectName::index`].
pub fn serve_target(model_id: u64) -> Target {
    let (bushel, model) = authority::serve_target(model_id);
    Target::index(bushel, model)
}

/// The Authmesh object a model is bought as.
pub fn spend_target(model_id: u64) -> Target {
    let (bushel, model) = authority::spend_target(model_id);
    Target::index(bushel, model)
}
use dreggference_wire::service_offer::SignedServiceOffer;
use serde::{Deserialize, Serialize};

use crate::receipt_pq::ReceiptPqKey;

pub type PublicKey = [u8; MLDSA44_PK_LEN];

/// Why a grant was not issued or a purchase not admitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuthorityError {
    Signing,
    Record(RecordError),
    /// The purchase would take the grant's meter past its cap, or is for nothing.
    OverCap { spent: u64, cap: u64, amount: u64 },
}

impl std::fmt::Display for AuthorityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Signing => f.write_str("grant signing failed"),
            Self::Record(e) => write!(f, "grant refused: {e:?}"),
            Self::OverCap { spent, cap, amount } => {
                write!(f, "purchase of {amount} refused: {spent} of the grant's {cap} already spent")
            }
        }
    }
}

impl std::error::Error for AuthorityError {}

impl From<RecordError> for AuthorityError {
    fn from(e: RecordError) -> Self {
        Self::Record(e)
    }
}

/// The pin of `key`'s principal: what a scoped name record and the network description carry.
pub fn pin(key: &PublicKey) -> PrincipalPin {
    PrincipalGenesis::of_key(key).pin()
}

/// Delegate `child` from the tip of `record` (the root's own grant for an empty record), signed
/// by `issuer`, the holder of that tip, for the deployment `host`.
pub fn delegate(record: &mut GrantRecord, issuer: &ReceiptPqKey, host: &HostId, child: AuthGrant) -> Result<(), AuthorityError> {
    let root = record.root().unwrap_or_else(|| PrincipalGenesis::of_key(issuer.pk()).id());
    let message = record.delegation_message(host, root, &child);
    let tag = issuer.sign_message(&message, MLDSA44_AUTH_CONTEXT).ok_or(AuthorityError::Signing)?;
    record.push(*issuer.pk(), child, tag.to_vec());
    Ok(())
}

/// The serving root's grant to the operator whose offers `operator` signs: `SERVE` on
/// `model_id` until `expires_unix_s`.
pub fn serve_grant(root: &ReceiptPqKey, host: &HostId, operator: &PublicKey, model_id: u64, expires_unix_s: u64) -> Result<GrantRecord, AuthorityError> {
    let mut record = GrantRecord::default();
    delegate(
        &mut record,
        root,
        host,
        AuthGrant {
            root: PrincipalGenesis::of_key(root.pk()).id(),
            holder: PrincipalGenesis::of_key(operator).id(),
            scope: GrantScope::on(serve_target(model_id)),
            ops_mask: 1 << SERVE,
            offset: 0,
            cap: 0,
            expiry_era: expires_unix_s,
            caveats: Vec::new(),
        },
    )?;
    Ok(record)
}

/// Whether `record` gives the signer of `signed` `SERVE` on the offer's model, from the root
/// pinned by `serve_root`, at `now_unix_s`. The offer's signature is the operator's tag here; the
/// caller checks it ([`SignedServiceOffer::verify`]).
pub fn serving(signed: &SignedServiceOffer, record: &GrantRecord, serve_root: &PrincipalPin, now_unix_s: u64) -> Result<AuthCtx, RecordError> {
    let claim = signed.serving_claim();
    let (bushel, model) = claim.target;
    record.grant_to(&claim.host, serve_root, &signed.mldsa44_pk, Target::index(bushel, model), SERVE, &claim.message, now_unix_s)
}

/// A buyer's grant to its agent: `PURCHASE` on `model_id` (every model for `None`), spending at
/// most `cap` in the settlement asset's base unit, until `expires_unix_s`.
pub fn spend_grant(
    buyer: &ReceiptPqKey,
    host: &HostId,
    agent: &PublicKey,
    model_id: Option<u64>,
    cap: u64,
    expires_unix_s: u64,
) -> Result<GrantRecord, AuthorityError> {
    let mut record = GrantRecord::default();
    let scope = match model_id {
        Some(m) => GrantScope::on(spend_target(m)),
        None => GrantScope::Bushel(SPEND_BUSHEL),
    };
    delegate(
        &mut record,
        buyer,
        host,
        AuthGrant {
            root: PrincipalGenesis::of_key(buyer.pk()).id(),
            holder: PrincipalGenesis::of_key(agent).id(),
            scope,
            ops_mask: 1 << PURCHASE,
            offset: 0,
            cap,
            expiry_era: expires_unix_s,
            caveats: Vec::new(),
        },
    )?;
    Ok(record)
}

/// The serving root of the built-in workshop network
/// (`market_network::Deployment::workshop`): a fixture key, as every key of that network is.
pub fn workshop_serve_root() -> ReceiptPqKey {
    ReceiptPqKey::from_xi(&[0x52; 32])
}

/// One purchase an agent makes under its spending grant: `amount` paid for the order `order`
/// under the offer whose wire bytes hash to `offer`, for `model_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Purchase {
    pub offer: [u8; 32],
    pub model_id: u64,
    pub order: [u8; 32],
    pub amount: u64,
}

impl Purchase {
    /// A purchase of `amount` for `order` under the signed offer `signed`.
    pub fn of_offer(signed: &SignedServiceOffer, order: [u8; 32], amount: u64) -> Self {
        Self { offer: sha256(&[&signed.to_bytes()]), model_id: signed.offer.model_id, order, amount }
    }

    /// The action an agent presents its grant for.
    pub fn action(&self) -> Digest50 {
        digest50(
            b"dreggference/market/purchase/v1",
            &[&self.offer, &self.model_id.to_le_bytes(), &self.order, &self.amount.to_le_bytes()],
        )
    }
}

/// The agent's tag on its presentation of `record` for `purchase` to deployment `host`.
pub fn present(agent: &ReceiptPqKey, record: &GrantRecord, host: &HostId, purchase: &Purchase) -> Result<Vec<u8>, AuthorityError> {
    let message = record
        .presentation_message(host, agent.pk(), spend_target(purchase.model_id), purchase.action())
        .ok_or(AuthorityError::Record(RecordError::Malformed("empty record")))?;
    Ok(agent.sign_message(&message, MLDSA44_AUTH_CONTEXT).ok_or(AuthorityError::Signing)?.to_vec())
}

/// A counterparty's record of what it has admitted under each spending grant, keyed by the
/// SHA-256 of the grant's bytes, and of the purchases it admitted, so a purchase presented
/// again (a buyer resuming the same order) is answered without a second debit.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PurchaseBook {
    spent: BTreeMap<[u8; 32], u64>,
    admitted: BTreeSet<[u8; 32]>,
}

impl PurchaseBook {
    /// What has been admitted under `grant`.
    pub fn spent(&self, grant: &AuthGrant) -> u64 {
        self.spent.get(&sha256(&[&grant.bytes()])).copied().unwrap_or(0)
    }

    /// Admit `purchase` by the agent `agent` under `record`, rooted at the buyer pinned by
    /// `buyer`, tagged `tag`, at `now_unix_s` on deployment `host`: the presentation verifies,
    /// the grant confers `PURCHASE` on the model for the buyer and has not expired, and the
    /// amount fits what is left of its cap. Returns what is left after it. A refused purchase
    /// changes nothing.
    #[allow(clippy::too_many_arguments)]
    pub fn admit(
        &mut self,
        host: &HostId,
        buyer: &PrincipalPin,
        agent: &PublicKey,
        record: &GrantRecord,
        purchase: &Purchase,
        tag: &[u8],
        now_unix_s: u64,
    ) -> Result<u64, AuthorityError> {
        let ctx =
            record.authorize(host, buyer, agent, spend_target(purchase.model_id), PURCHASE, purchase.action(), tag, now_unix_s)?;
        let grant = ctx.grant();
        let key = sha256(&[&grant.bytes()]);
        let spent = self.spent.get(&key).copied().unwrap_or(0);
        let once = sha256(&[&key, &purchase.action()]);
        if self.admitted.contains(&once) {
            return Ok(grant.cap.saturating_sub(spent));
        }
        let mut meter = Meter::at(spent);
        if !meter.debit(grant, purchase.amount) {
            return Err(AuthorityError::OverCap { spent, cap: grant.cap, amount: purchase.amount });
        }
        self.spent.insert(key, meter.spent());
        self.admitted.insert(once);
        Ok(grant.cap - meter.spent())
    }
}


mod bid;
pub use bid::{local_endpoint, workshop_standing, Seller, ServedBid, BID_TTL_S};

#[cfg(test)]
mod tests;
