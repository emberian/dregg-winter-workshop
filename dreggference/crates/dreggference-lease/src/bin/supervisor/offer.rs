//! The signed service offer (`DRGOFFR1`, [`dreggference_wire::service_offer`]).
//!
//! The supervisor signs its offer with the worker's `ML-DSA-44` receipt key, derived from the
//! `Ed448` seed in `worker.key` exactly as the worker derives it, and checked at startup against
//! the keys the running worker reports in its HELLO. The operator's `offer.json` names the
//! registry entry the offer is checked against:
//!
//! * `program_id`, `cluster_genesis`, `operator`: the registry program, its cluster's genesis
//!   hash and the operator's Solana bond key (64 lowercase hexadecimal digits each);
//! * `model_id`, `model_root`: the registered model and its `ModelRecord` root;
//! * `session_url`: the `wss://` endpoint buyers connect to. The operator's on-chain endpoint
//!   record must list it (`dreggference-node enrol --session-url`).
//! * `route` (optional): the worker's iroh route, as `reach-bridge serve` prints it
//!   (`iroh://ID?relay=...`, [`dreggference_wire::operator_endpoint::Route`]). Its entries go
//!   into the offer beside the session URL, and the endpoint record must list them as well
//!   (`dreggference-node enrol --route`).
//! * `serve_root`: the pin of the deployment's serving root (64 hex digits), the principal whose
//!   Authmesh grant lets this operator serve the model.
//!
//! Beside `offer.json` the operator keeps `serve.grant`: the serving root's grant
//! (`dregg_authmesh::GrantRecord`, issued with `market-grant serve`) giving the principal of the
//! offer key [`authority::SERVE`] on the model. The supervisor signs no offer the grant does not
//! cover at the check time, and a ready report carries the grant beside the offer for the buyer
//! and the gateway to check in turn.
//!
//! The offer is re-signed after each successful bank check and is valid for
//! [`OFFER_TTL_S`] from that check. The gateway and any relay in between only pass its bytes on:
//! a buyer reads the operator's keys, bond, model and endpoints from the chain, so nothing a
//! relay changes survives verification.

use super::*;
use dreggference_wire::dregg_id::ed448::{Ed448SigningKey, PUBLIC_KEY_LEN};
use dreggference_wire::operator_endpoint::{kind, push_entry};
use dregg_authmesh::{GrantRecord, PrincipalPin};
use dreggference_wire::service_offer::authority::{self, serve_target};
use dreggference_wire::service_offer::{OfferSigner, ServiceOffer, Settlement};
use serde::Deserialize;

/// How long after the bank check that backs it an offer stays valid.
pub const OFFER_TTL_S: u64 = 60;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Terms {
    program_id: String,
    cluster_genesis: String,
    operator: String,
    model_id: u64,
    model_root: String,
    session_url: String,
    #[serde(default)]
    route: Option<String>,
    serve_root: String,
}

/// What the supervisor sells and the key it signs with.
pub struct Seller {
    signer: OfferSigner,
    ed448_pk: [u8; PUBLIC_KEY_LEN],
    program_id: [u8; 32],
    cluster_genesis: [u8; 32],
    operator: [u8; 32],
    model_id: u64,
    model_root: [u8; 32],
    endpoints: Vec<u8>,
    serve_root: PrincipalPin,
    /// `serve.grant`, read once, and its hex for the report.
    grant: GrantRecord,
    grant_hex: String,
    /// The last signed offer and the check time it was issued at.
    signed: Mutex<Option<(u64, String)>>,
}

/// The fields of an offer the bank decides.
pub struct BankTerms {
    pub settlement: Settlement,
    pub payee_owner: [u8; 32],
    pub unit_price: u128,
    pub max_ticks: u16,
}

impl Seller {
    /// Read `offer.json` and derive the signing key from `key` (the 57-byte worker seed).
    pub fn open(root: &Path, key: &Path) -> Result<Self> {
        let terms: Terms = serde_json::from_slice(&fs::read(root.join("offer.json"))?)
            .context("offer.json")?;
        private_file(key, 57)?;
        let seed: [u8; PUBLIC_KEY_LEN] =
            fs::read(key)?.try_into().map_err(|_| anyhow::anyhow!("worker key is not 57 bytes"))?;
        let serve_root = sponsor::unhex(&terms.serve_root).context("offer.json serve_root")?;
        let grant_bytes = fs::read(root.join("serve.grant")).context("serve.grant")?;
        let grant = GrantRecord::from_bytes(&grant_bytes).map_err(|e| anyhow::anyhow!("serve.grant: {e:?}"))?;
        let mut endpoints = Vec::new();
        ensure!(
            terms.session_url.starts_with("wss://")
                && push_entry(&mut endpoints, kind::SESSION, terms.session_url.as_bytes()).is_some()
                && dreggference_wire::operator_endpoint::check_entries(&endpoints).is_ok(),
            "offer.json session_url must be a wss:// URL of at most 255 bytes"
        );
        if let Some(route) = &terms.route {
            let route = dreggference_wire::operator_endpoint::Route::parse(route)
                .map_err(|e| anyhow::anyhow!("offer.json route: {e:?}"))?;
            endpoints.extend(route.to_entries());
            ensure!(
                dreggference_wire::operator_endpoint::check_entries(&endpoints).is_ok(),
                "offer.json session_url and route exceed one endpoint list"
            );
        }
        Ok(Self {
            ed448_pk: Ed448SigningKey::from_seed(seed).verifying_key().0,
            signer: OfferSigner::from_ed448_seed(&seed),
            program_id: sponsor::unhex(&terms.program_id).context("offer.json program_id")?,
            cluster_genesis: sponsor::unhex(&terms.cluster_genesis).context("offer.json cluster_genesis")?,
            operator: sponsor::unhex(&terms.operator).context("offer.json operator")?,
            model_id: terms.model_id,
            model_root: sponsor::unhex(&terms.model_root).context("offer.json model_root")?,
            endpoints,
            serve_root,
            grant,
            grant_hex: hex::encode(&grant_bytes),
            signed: Mutex::new(None),
        })
    }

    /// The serving grant a ready report carries, in hex.
    pub fn serve_grant(&self) -> &str {
        &self.grant_hex
    }

    /// Whether the worker's HELLO reports the keys this seller signs for.
    pub fn matches(&self, pins: &Value) -> bool {
        pins["worker_ed448_pk"] == hex::encode(self.ed448_pk)
            && pins["worker_mldsa44_hash"] == hex::encode(Sha256::digest(self.signer.pk()))
    }

    /// The hex wire form of the offer issued at `checked`, signing it once per check.
    pub fn signed(&self, checked: u64, bank: BankTerms) -> Result<String> {
        let mut cache = self.signed.lock().unwrap();
        if let Some((at, wire)) = cache.as_ref() {
            if *at == checked {
                return Ok(wire.clone());
            }
        }
        let offer = ServiceOffer {
            program_id: self.program_id,
            cluster_genesis: self.cluster_genesis,
            operator: self.operator,
            model_id: self.model_id,
            model_root: self.model_root,
            model_sha256: sponsor::unhex(MODEL_SHA).context("model digest")?,
            endpoints: self.endpoints.clone(),
            settlement: bank.settlement,
            payee_owner: bank.payee_owner,
            unit_price: bank.unit_price,
            max_ticks: bank.max_ticks,
            ticks_per_token: TICKS_PER_TOKEN as u16,
            worker_ed448_pk: self.ed448_pk,
            issued_unix_s: checked,
            expires_unix_s: checked + OFFER_TTL_S,
        };
        let signed = self.signer.sign(offer).map_err(|e| anyhow::anyhow!("offer not signable: {e:?}"))?;
        let wire = signed.to_bytes();
        self.grant
            .grant_to(
                &signed.offer.authority_host(),
                &self.serve_root,
                self.signer.pk(),
                serve_target(self.model_id),
                authority::SERVE,
                &wire,
                checked,
            )
            .map_err(|e| anyhow::anyhow!("serve.grant does not let this key serve model {}: {e:?}", self.model_id))?;
        let wire = hex::encode(wire);
        *cache = Some((checked, wire.clone()));
        Ok(wire)
    }
}

/// The serving root of the test deployment.
#[cfg(test)]
fn test_root() -> ([u8; 1312], qsag_cred::MlDsaSigningKey) {
    let (pk, sk) = qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &[0x52; 32]);
    (pk.try_into().unwrap(), sk)
}

/// An `offer.json` for test operators: a registry entry nothing on a cluster holds.
#[cfg(test)]
pub fn test_terms() -> Value {
    let root = dregg_authmesh::PrincipalGenesis::of_key(&test_root().0).pin();
    json!({
        "program_id": "01".repeat(32), "cluster_genesis": "02".repeat(32), "operator": "03".repeat(32),
        "model_id": 1, "model_root": "04".repeat(32), "session_url": "wss://worker.example/bonsai",
        "serve_root": hex::encode(root),
    })
}

/// Write `root/serve.grant`: the test serving root's grant to the key of `root/worker.key`, for
/// the model of [`test_terms`], until `expires_unix_s`.
#[cfg(test)]
pub fn put_test_grant(root: &Path, expires_unix_s: u64) {
    use dregg_authmesh::{AuthGrant, GrantScope, PrincipalGenesis, MLDSA44_AUTH_CONTEXT};
    let seed: [u8; PUBLIC_KEY_LEN] = fs::read(root.join("worker.key")).unwrap().try_into().unwrap();
    let operator = OfferSigner::from_ed448_seed(&seed);
    let (root_pk, root_sk) = test_root();
    let root_id = PrincipalGenesis::of_key(&root_pk).id();
    let (bushel, model) = serve_target(1);
    let child = AuthGrant {
        root: root_id,
        holder: PrincipalGenesis::of_key(operator.pk()).id(),
        scope: GrantScope::Object(bushel, model),
        ops_mask: 1 << authority::SERVE,
        offset: 0,
        cap: 0,
        expiry_era: expires_unix_s,
        caveats: Vec::new(),
    };
    let mut record = GrantRecord::default();
    let message = record.delegation_message(&authority::host_id(&[1; 32], &[2; 32]), root_id, &child);
    let tag = qsag_cred::ml_dsa_sign_deterministic(&root_sk, &message, MLDSA44_AUTH_CONTEXT).unwrap();
    record.push(root_pk, child, tag);
    let path = root.join("serve.grant");
    fs::write(&path, record.to_bytes()).unwrap();
    fs::set_permissions(&path, std::os::unix::fs::PermissionsExt::from_mode(0o600)).unwrap();
}

/// Decode the signed offer of a `ready` report and check its signature.
#[cfg(test)]
pub fn read_signed(report: &Value) -> Result<dreggference_wire::service_offer::SignedServiceOffer> {
    use dreggference_wire::service_offer::SignedServiceOffer;
    let wire = hex::decode(report["offer"].as_str().context("no signed offer")?)?;
    let signed = SignedServiceOffer::from_bytes(&wire).map_err(|e| anyhow::anyhow!("{e:?}"))?;
    signed.verify_signature().map_err(|e| anyhow::anyhow!("{e:?}"))?;
    Ok(signed)
}
