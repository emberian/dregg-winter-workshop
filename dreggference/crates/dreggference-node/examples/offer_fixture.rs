//! Signed service offers (`DRGOFFR1`) and the registry accounts that accept them, for the web
//! buyer's browser harnesses (`dreggference/web/scripts/offer-fixture.mjs`). Nothing here is a
//! second implementation: offers are signed by `OfferSigner` (the supervisor's signer), the
//! accounts are packed by the program's own layouts at the addresses `dreggference_sdk` derives,
//! and the test below accepts both through `SignedServiceOffer::verify_accounts`, the function
//! the browser's vault module (`dw_verify_offer`) runs.
//!
//! `offer_fixture sign < spec.json` signs each offer the spec lists and prints the registry of
//! the operator whose worker seed the spec names:
//!
//! ```json
//! {"program_id": "<base58>", "cluster_genesis": "<base58>", "seed": "<57 B hex>",
//!  "operator": "<32 B hex>", "model_id": 1, "model_root": "<32 B hex>",
//!  "listed": [{"kind": "offer", "url": "https://…"}, {"kind": "session", "url": "wss://…"}],
//!  "bond": 1000, "min_bond": 1000,
//!  "offers": [{"issued_unix_s": 1800000000, "expires_unix_s": 1800000060,
//!              "model_sha256": "<hex>", "settlement": {"pool": "<hex>", "asset": "<hex>"},
//!              "payee_owner": "<hex>", "unit_price": "1", "max_ticks": 16, "ticks_per_token": 4}]}
//! ```
//!
//! An Ethereum settlement is `{"chain_id", "escrow", "worker", "p12" (0x addresses),
//! "early_ticks", "asset"}`. An offer names the listed entries that reach the worker unless it
//! gives its own `endpoints`, and may override `seed`, `program_id`, `cluster_genesis`,
//! `operator`, `model_id` and `model_root` to describe an offer the registry does not hold.
//!
//! `offer_fixture enrol < {"offer": "<hex>", "offer_url": "https://…", "bond", "min_bond"}`
//! prints the registry that enrols the signer of an offer a running worker served (its keys,
//! a bond, the model record it names and an endpoint record listing its endpoints), and the
//! offer's fields as `describe` (`SignedServiceOffer::describe_json`).
//!
//! Output: `{"addresses": [config, nodeid, bond, model, endpoint] (base58), "accounts": [base64
//! ×5], "offers": [hex …], "operator", "worker_ed448_pk", "worker_mldsa44_hash"}` (the enrolled
//! operator's key and receipt keys, hex), the accounts in the order
//! `web/src/buyer/registry-offer.ts` reads.

use std::io::Read;

use base64::Engine;
use dregg_id::ed448::Ed448SigningKey;
use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_sdk::operator_endpoint::operator_endpoint_pda;
use dreggference_sdk::{config_pda, model_pda, operator_bond_pda};
use dreggference_wire::ed448_slash::OperatorNodeIdentity;
use dreggference_wire::operator_endpoint::{kind, push_entry, OperatorEndpoint, MAX_ENTRIES_LEN};
use dreggference_wire::protocol::{ModelRecord, OperatorBond, ProtocolConfig};
use dreggference_wire::service_offer::{OfferSigner, ServiceOffer, Settlement, SignedServiceOffer};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_address::Address;

type Result<T> = std::result::Result<T, String>;

fn unhex(s: &str) -> Result<Vec<u8>> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() % 2 != 0 {
        return Err(format!("odd-length hex {s:?}"));
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| e.to_string())).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn bytes<const N: usize>(v: &Value, key: &str) -> Result<[u8; N]> {
    let s = v[key].as_str().ok_or(format!("{key} missing"))?;
    unhex(s)?.try_into().map_err(|_| format!("{key} is not {N} bytes"))
}

fn base58(v: &Value, key: &str) -> Result<[u8; 32]> {
    let s = v[key].as_str().ok_or(format!("{key} missing"))?;
    Ok(s.parse::<Address>().map_err(|_| format!("{key} is not base58"))?.to_bytes())
}

fn uint(v: &Value, key: &str) -> Result<u64> {
    v[key].as_u64().ok_or(format!("{key} missing or not an integer"))
}

fn entry_kind(name: &Value) -> Result<u8> {
    if let Some(n) = name.as_u64() {
        return u8::try_from(n).map_err(|_| "entry kind above 255".into());
    }
    Ok(match name.as_str().ok_or("entry kind missing")? {
        "offer" => kind::OFFER,
        "iroh_id" => kind::IROH_ID,
        "onion" => kind::ONION,
        "iroh_relay" => kind::IROH_RELAY,
        "udp" => kind::UDP,
        "session" => kind::SESSION,
        other => return Err(format!("unknown entry kind {other:?}")),
    })
}

/// Entries in the `kind | len | bytes` form from `[{"kind", "url" | "hex"}]`.
fn entries(list: &Value) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    for e in list.as_array().ok_or("entry list is not an array")? {
        let body = match (e["url"].as_str(), e["hex"].as_str()) {
            (Some(url), None) => url.as_bytes().to_vec(),
            (None, Some(h)) => unhex(h)?,
            _ => return Err("an entry has exactly one of url, hex".into()),
        };
        push_entry(&mut out, entry_kind(&e["kind"])?, &body).ok_or("entry list too long")?;
    }
    Ok(out)
}

/// What the registry holds for one operator.
struct Enrolled {
    program: Address,
    operator: [u8; 32],
    ed448_pk: [u8; 57],
    mldsa44_pk_hash: [u8; 32],
    model_id: u64,
    model_root: [u8; 32],
    listed: Vec<u8>,
    bond: u64,
    min_bond: u64,
}

impl Enrolled {
    /// The five accounts `registry-offer.ts` reads and their addresses.
    fn accounts(&self) -> Result<(Vec<String>, Vec<Vec<u8>>)> {
        let p = &self.program;
        let op = Address::new_from_array(self.operator);
        let (config_at, config_bump) = config_pda(p);
        let (id_at, id_bump) = node_id_pda(p, &op);
        let (bond_at, bond_bump) = operator_bond_pda(p, &op);
        let (model_at, model_bump) = model_pda(p, self.model_id);
        let (ep_at, ep_bump) = operator_endpoint_pda(p, &op);

        let mut config = vec![0u8; ProtocolConfig::LEN];
        ProtocolConfig {
            authority: [0x11; 32],
            dregg_mint: [0x12; 32],
            builder_treasury: [0x13; 32],
            col_dispute_program_id: [0x14; 32],
            treasury_bps: 0,
            slash_bps: 0,
            unbond_slots: ProtocolConfig::min_required_unbond_slots(0).ok_or("unbond slots")?,
            challenge_window_slots: 0,
            max_bond_cap: u64::MAX,
            min_operator_bond: self.min_bond,
            dregg_decimals: 9,
            bump: config_bump,
        }
        .pack(&mut config)
        .ok_or("config")?;

        let mut identity = vec![0u8; OperatorNodeIdentity::LEN];
        OperatorNodeIdentity {
            operator: self.operator,
            operator_id: Sha256::digest(self.ed448_pk).into(),
            ed448_pk: self.ed448_pk,
            x448_pk: [0; 56],
            pq_root: [0; 32],
            verified: 1,
            bump: id_bump,
            mldsa44_pk_hash: self.mldsa44_pk_hash,
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; 57],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: 0,
            prev_valid_until_slot: 0,
            generation: 0,
        }
        .pack(&mut identity)
        .ok_or("identity")?;

        let mut bond = vec![0u8; OperatorBond::LEN];
        OperatorBond {
            operator: self.operator,
            vault: [0x15; 32],
            bonded_amount: self.bond,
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
            bump: bond_bump,
            vault_bump: 255,
            last_clean_epoch: 0,
        }
        .pack(&mut bond)
        .ok_or("bond")?;

        let mut model = vec![0u8; ModelRecord::LEN];
        ModelRecord {
            model_id: self.model_id,
            registrar: [0x16; 32],
            ptq1_merkle_root: self.model_root,
            dim_m: 0,
            dim_k: 0,
            dim_n: 0,
            dim_r: 0,
            num_layers: 1,
            block_admissible_flag: 0,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump: model_bump,
            w_mat_root: [0; 32],
            h_mat_root: [0; 32],
            case_a_len: 0,
            scale_mode: 0,
            scale_shift_s: 0,
        }
        .pack(&mut model)
        .ok_or("model")?;

        if self.listed.len() > MAX_ENTRIES_LEN {
            return Err("endpoint record too long".into());
        }
        let mut record = OperatorEndpoint {
            operator: self.operator,
            published_slot: 1,
            bump: ep_bump,
            len: self.listed.len() as u16,
            entries: [0; MAX_ENTRIES_LEN],
        };
        record.entries[..self.listed.len()].copy_from_slice(&self.listed);
        let mut endpoint = vec![0u8; OperatorEndpoint::LEN];
        record.pack(&mut endpoint).ok_or("endpoint")?;

        let addresses = [config_at, id_at, bond_at, model_at, ep_at].iter().map(|a| a.to_string()).collect();
        Ok((addresses, vec![config, identity, bond, model, endpoint]))
    }

    fn json(&self, offers: Vec<String>) -> Result<Value> {
        let (addresses, accounts) = self.accounts()?;
        let b64 = base64::engine::general_purpose::STANDARD;
        Ok(json!({
            "addresses": addresses,
            "accounts": accounts.iter().map(|a| b64.encode(a)).collect::<Vec<_>>(),
            "offers": offers,
            "operator": hex(&self.operator),
            "worker_ed448_pk": hex(&self.ed448_pk),
            "worker_mldsa44_hash": hex(&self.mldsa44_pk_hash),
        }))
    }
}

fn settlement(s: &Value) -> Result<Settlement> {
    let asset = bytes::<32>(s, "asset")?;
    if s.get("chain_id").is_some() {
        return Ok(Settlement::Ethereum {
            chain_id: uint(s, "chain_id")?,
            escrow: bytes(s, "escrow")?,
            worker: bytes(s, "worker")?,
            p12: bytes(s, "p12")?,
            early_ticks: u8::try_from(uint(s, "early_ticks")?).map_err(|_| "early_ticks")?,
            asset,
        });
    }
    Ok(Settlement::SolanaPool5 { pool: bytes(s, "pool")?, asset })
}

fn seed(v: &Value) -> Result<[u8; 57]> {
    bytes(v, "seed")
}

/// Sign every offer in `spec` and describe the registry of the operator `spec.seed` names.
fn sign(spec: &Value) -> Result<Value> {
    let operator_seed = seed(spec)?;
    let operator_signer = OfferSigner::from_ed448_seed(&operator_seed);
    let listed = entries(&spec["listed"])?;
    let enrolled = Enrolled {
        program: Address::new_from_array(base58(spec, "program_id")?),
        operator: bytes(spec, "operator")?,
        ed448_pk: Ed448SigningKey::from_seed(operator_seed).verifying_key().0,
        mldsa44_pk_hash: Sha256::digest(operator_signer.pk()).into(),
        model_id: uint(spec, "model_id")?,
        model_root: bytes(spec, "model_root")?,
        listed: listed.clone(),
        bond: uint(spec, "bond")?,
        min_bond: uint(spec, "min_bond")?,
    };
    let reaching: Vec<u8> = {
        let mut out = Vec::new();
        for (k, b) in dreggference_wire::operator_endpoint::Entries::new(&listed) {
            if k != kind::OFFER {
                push_entry(&mut out, k, b).ok_or("endpoints")?;
            }
        }
        out
    };
    let mut offers = Vec::new();
    for (i, o) in spec["offers"].as_array().ok_or("offers is not an array")?.iter().enumerate() {
        let or = |key: &str| if o.get(key).is_some() { o } else { spec };
        let signer_seed = seed(or("seed"))?;
        let offer = ServiceOffer {
            program_id: base58(or("program_id"), "program_id")?,
            cluster_genesis: base58(or("cluster_genesis"), "cluster_genesis")?,
            operator: bytes(or("operator"), "operator")?,
            model_id: uint(or("model_id"), "model_id")?,
            model_root: bytes(or("model_root"), "model_root")?,
            model_sha256: bytes(o, "model_sha256")?,
            endpoints: match o.get("endpoints") {
                Some(e) => entries(e)?,
                None => reaching.clone(),
            },
            settlement: settlement(&o["settlement"])?,
            payee_owner: bytes(o, "payee_owner")?,
            unit_price: o["unit_price"].as_str().ok_or("unit_price is a decimal string")?.parse().map_err(|_| "unit_price")?,
            max_ticks: u16::try_from(uint(o, "max_ticks")?).map_err(|_| "max_ticks")?,
            ticks_per_token: u16::try_from(uint(o, "ticks_per_token")?).map_err(|_| "ticks_per_token")?,
            worker_ed448_pk: Ed448SigningKey::from_seed(signer_seed).verifying_key().0,
            issued_unix_s: uint(o, "issued_unix_s")?,
            expires_unix_s: uint(o, "expires_unix_s")?,
            quote: None,
        };
        let signed = OfferSigner::from_ed448_seed(&signer_seed)
            .sign(offer)
            .map_err(|e| format!("offer {i} is not signable: {e:?}"))?;
        offers.push(hex(&signed.to_bytes()));
    }
    enrolled.json(offers)
}

/// The registry that enrols the signer of `req.offer`.
fn enrol(req: &Value) -> Result<Value> {
    let wire = unhex(req["offer"].as_str().ok_or("offer missing")?)?;
    let signed = SignedServiceOffer::from_bytes(&wire).map_err(|e| format!("offer: {e:?}"))?;
    signed.verify_signature().map_err(|e| format!("offer: {e:?}"))?;
    let o = &signed.offer;
    let mut listed = Vec::new();
    if let Some(url) = req["offer_url"].as_str() {
        push_entry(&mut listed, kind::OFFER, url.as_bytes()).ok_or("offer_url")?;
    }
    listed.extend_from_slice(&o.endpoints);
    let mut out = Enrolled {
        program: Address::new_from_array(o.program_id),
        operator: o.operator,
        ed448_pk: o.worker_ed448_pk,
        mldsa44_pk_hash: signed.mldsa44_pk_hash(),
        model_id: o.model_id,
        model_root: o.model_root,
        listed,
        bond: uint(req, "bond")?,
        min_bond: uint(req, "min_bond")?,
    }
    .json(Vec::new())?;
    out["describe"] = serde_json::from_str(&signed.describe_json()).map_err(|e| e.to_string())?;
    Ok(out)
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).expect("stdin");
    let out = serde_json::from_str::<Value>(&input).map_err(|e| e.to_string()).and_then(|v| match mode.as_str() {
        "sign" => sign(&v),
        "enrol" => enrol(&v),
        _ => Err("usage: offer_fixture sign|enrol < request.json".into()),
    });
    match out {
        Ok(v) => println!("{v}"),
        Err(e) => {
            eprintln!("offer_fixture: {e}");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::service_offer::OfferError;

    const NOW: u64 = 1_800_000_000;

    fn spec() -> Value {
        json!({
            "program_id": "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a",
            "cluster_genesis": "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
            "seed": "5a".repeat(57), "operator": "03".repeat(32),
            "model_id": 1, "model_root": "04".repeat(32),
            "listed": [{"kind": "offer", "url": "https://op.example/v1/inference/offer"},
                       {"kind": "session", "url": "wss://op.example/bonsai"}],
            "bond": 1000, "min_bond": 1000,
            "offers": [
                {"issued_unix_s": NOW, "expires_unix_s": NOW + 60, "model_sha256": "05".repeat(32),
                 "settlement": {"pool": "06".repeat(32), "asset": "00".repeat(32)},
                 "payee_owner": "07".repeat(32), "unit_price": "1", "max_ticks": 16, "ticks_per_token": 4},
                {"issued_unix_s": NOW, "expires_unix_s": NOW + 60, "model_sha256": "05".repeat(32),
                 "settlement": {"chain_id": 11155111, "escrow": "0x".to_owned() + &"aa".repeat(20),
                                "worker": "0x".to_owned() + &"bb".repeat(20), "p12": "0x".to_owned() + &"cc".repeat(20),
                                "early_ticks": 4, "asset": "00".repeat(32)},
                 "payee_owner": "07".repeat(32), "unit_price": "1000000000000", "max_ticks": 16, "ticks_per_token": 4},
                {"issued_unix_s": NOW, "expires_unix_s": NOW + 60, "model_sha256": "05".repeat(32), "seed": "11".repeat(57),
                 "settlement": {"pool": "06".repeat(32), "asset": "00".repeat(32)},
                 "payee_owner": "07".repeat(32), "unit_price": "1", "max_ticks": 16, "ticks_per_token": 4},
                {"issued_unix_s": NOW, "expires_unix_s": NOW + 60, "model_sha256": "05".repeat(32),
                 "endpoints": [{"kind": "session", "url": "wss://elsewhere.example/bonsai"}],
                 "settlement": {"pool": "06".repeat(32), "asset": "00".repeat(32)},
                 "payee_owner": "07".repeat(32), "unit_price": "1", "max_ticks": 16, "ticks_per_token": 4},
            ],
        })
    }

    /// What the browser's `dw_verify_offer` does with the fixture: the config's floor, the four
    /// operator accounts, the program and genesis the page was built for.
    fn browser_check(out: &Value, offer: &str, now: u64) -> std::result::Result<SignedServiceOffer, OfferError> {
        let b64 = base64::engine::general_purpose::STANDARD;
        let a: Vec<Vec<u8>> =
            out["accounts"].as_array().unwrap().iter().map(|s| b64.decode(s.as_str().unwrap()).unwrap()).collect();
        let config = ProtocolConfig::unpack(&a[0]).unwrap();
        let program: Address = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a".parse().unwrap();
        let genesis: Address = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG".parse().unwrap();
        SignedServiceOffer::verify_accounts(
            &unhex(offer).unwrap(),
            program.to_bytes(),
            genesis.to_bytes(),
            config.min_operator_bond,
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            now,
        )
    }

    #[test]
    fn signed_fixture_offers_meet_the_registry_the_fixture_packs() {
        let out = sign(&spec()).unwrap();
        let offers: Vec<&str> = out["offers"].as_array().unwrap().iter().map(|o| o.as_str().unwrap()).collect();
        let pool5 = browser_check(&out, offers[0], NOW + 1).unwrap();
        assert_eq!(pool5.offer.session(), Some("wss://op.example/bonsai"));
        let eth = browser_check(&out, offers[1], NOW + 1).unwrap();
        assert!(matches!(eth.offer.settlement, Settlement::Ethereum { chain_id: 11155111, early_ticks: 4, .. }));
        assert_eq!(browser_check(&out, offers[2], NOW + 1).unwrap_err(), OfferError::Identity);
        assert_eq!(browser_check(&out, offers[3], NOW + 1).unwrap_err(), OfferError::Endpoint);
        assert_eq!(browser_check(&out, offers[0], NOW + 60).unwrap_err(), OfferError::Expired);

        // The addresses are the PDAs the page derives for this operator and model.
        let program: Address = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a".parse().unwrap();
        let op = Address::new_from_array([3; 32]);
        assert_eq!(out["addresses"][1], node_id_pda(&program, &op).0.to_string());
        assert_eq!(out["addresses"][4], operator_endpoint_pda(&program, &op).0.to_string());

        // Enrolling the signer of a served offer gives a registry that accepts it.
        let enrolled = enrol(&json!({"offer": offers[0], "offer_url": "https://op.example/v1/inference/offer",
                                     "bond": 1000, "min_bond": 1000}))
        .unwrap();
        assert_eq!(enrolled["addresses"], out["addresses"]);
        assert_eq!(enrolled["describe"]["worker_owner"], "07".repeat(32));
        assert_eq!(enrolled["worker_mldsa44_hash"], out["worker_mldsa44_hash"]);
        assert_eq!(out["worker_mldsa44_hash"], hex(&pool5.mldsa44_pk_hash()));
        assert_eq!(browser_check(&enrolled, offers[0], NOW + 1).unwrap(), pool5);
        assert_eq!(browser_check(&enrolled, offers[2], NOW + 1).unwrap_err(), OfferError::Identity);
    }
}
