// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `POST /v1/lab/ble/demo`: one `DRGBLE1` round trip on the real
//! [`dsig_dark_coord::cuckoo_module_ble`] construction.
//!
//! Per request: fresh `CuckooBleCurator`, `keygen_os` keypairs for `alice` and her Cuckoo roommate
//! `bob`, air-gapped `encrypt_airgapped` of a fresh 32-byte `k_note` to `alice`, the hiding
//! `Phi71LnpLiteZk` DA escrow receipt (`DaIntermediatedBleEscrow::prove` /
//! `verify_with_registration`), `decrypt_local` as `alice`, and `bob`'s attempts on her ciphertext.
//!
//! `DRGBLE1` transports exactly 32 bytes. The request message (up to 256 B) is sealed under
//! AES-128-GCM (`dsig_realcrypto::aes128_gcm`) with key `k_note[0..16]`, IV `k_note[16..28]` and
//! the 96-byte on-chain anchor as associated data; `k_note` is fresh per request, so the IV never
//! repeats under one key. The crate defines no message DEM of its own; this is the lab's wrapper.
//!
//! `bob` is a real roommate: his identity is `bob#<n>` for the least `n` whose first Cuckoo
//! candidate slot is one of `alice`'s two alternate candidate slots, so he occupies a slot `alice`'s
//! ciphertext also encrypts along. The search result is cached per (tier, depth).

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use dsig_dark_coord::cuckoo_module_ble::{
    candidate_slots, decrypt_local, decrypt_path_unchecked, encrypt_airgapped, keygen_os,
    CuckooBleContext, CuckooBleCurator, DaIntermediatedBleEscrow, CUCKOO_CHOICES, MAX_TREE_DEPTH,
    ON_CHAIN_BLE_ANCHOR_BYTES,
};
use dsig_realcrypto::aes128_gcm::Aes128Gcm;
use rand_core::{OsRng, RngCore};
use rayon::prelude::*;
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use serde_json::{json, Value};

use super::{bad_request, bool_field, hex, ms_since, str_field};

/// Ternary tree depth driven by the lab (`3^12 = 531,441` leaf slots, the module's maximum).
pub const LAB_BLE_DEPTH: usize = MAX_TREE_DEPTH;

/// Longest accepted demo message.
pub const MAX_BLE_MESSAGE_BYTES: usize = 256;

/// Recipient identity.
pub const ALICE_ID: &str = "alice";

/// Prefix of the roommate identity (`bob#<n>`).
pub const BOB_PREFIX: &str = "bob";

const DEFAULT_MESSAGE: &str = "hello alice: sealed air-gapped to your Cuckoo slot";

/// Upper bound on the roommate search (expected about `3^12 / 2` candidates).
const BOB_SEARCH_LIMIT: u64 = 50_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Tier {
    Everyday80,
    Standard128,
}

impl Tier {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "everyday80" => Some(Self::Everyday80),
            "standard128" => Some(Self::Standard128),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Everyday80 => "everyday80",
            Self::Standard128 => "standard128",
        }
    }

    fn crs_seed(self) -> [u8; 32] {
        let mut seed = [0u8; 32];
        let h = blake3::hash(format!("dreggference-lab/ble/crs/{}", self.label()).as_bytes());
        seed.copy_from_slice(h.as_bytes());
        seed
    }
}

const DEFAULT_TIER: Tier = Tier::Everyday80;

/// Cached contexts: matrix expansion and the lazily built LNP-Lite CRS are paid once per tier.
static CONTEXTS: OnceLock<Mutex<HashMap<Tier, CuckooBleContext>>> = OnceLock::new();

/// Cached roommate identity per (tier, depth): `(bob id, alice choice index bob occupies)`.
static ROOMMATES: OnceLock<Mutex<HashMap<(Tier, usize), (String, usize)>>> = OnceLock::new();

fn context_for(tier: Tier) -> Result<(CuckooBleContext, f64, bool), String> {
    let map = CONTEXTS.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(ctx) = map.lock().unwrap_or_else(|e| e.into_inner()).get(&tier) {
        return Ok((ctx.clone(), 0.0, true));
    }
    let t = Instant::now();
    let ctx = match tier {
        Tier::Everyday80 => CuckooBleContext::everyday80(LAB_BLE_DEPTH, tier.crs_seed()),
        Tier::Standard128 => CuckooBleContext::standard128(LAB_BLE_DEPTH, tier.crs_seed()),
    }
    .map_err(|e| format!("CuckooBleContext::{}({LAB_BLE_DEPTH}): {e:?}", tier.label()))?;
    let ms = ms_since(t);
    map.lock().unwrap_or_else(|e| e.into_inner()).insert(tier, ctx.clone());
    Ok((ctx, ms, false))
}

fn roommate_for(tier: Tier, depth: usize) -> Result<(String, usize, f64, bool), String> {
    let map = ROOMMATES.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some((id, choice)) = map.lock().unwrap_or_else(|e| e.into_inner()).get(&(tier, depth)) {
        return Ok((id.clone(), *choice, 0.0, true));
    }
    let t = Instant::now();
    let alice = candidate_slots(depth, ALICE_ID.as_bytes()).map_err(|e| format!("{e:?}"))?;
    let found = (0..BOB_SEARCH_LIMIT).into_par_iter().find_first(|n| {
        let id = format!("{BOB_PREFIX}#{n}");
        candidate_slots(depth, id.as_bytes())
            .map(|c| c[0] == alice[1] || c[0] == alice[2])
            .unwrap_or(false)
    });
    let n = found.ok_or_else(|| "no roommate identity within the search bound".to_string())?;
    let id = format!("{BOB_PREFIX}#{n}");
    let bob0 = candidate_slots(depth, id.as_bytes()).map_err(|e| format!("{e:?}"))?[0];
    let choice = alice.iter().position(|&s| s == bob0).expect("search predicate");
    let ms = ms_since(t);
    map.lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert((tier, depth), (id.clone(), choice));
    Ok((id, choice, ms, false))
}

fn random32() -> [u8; 32] {
    let mut b = [0u8; 32];
    OsRng.fill_bytes(&mut b);
    b
}

fn dem(k_note: &[u8; 32]) -> (Aes128Gcm, [u8; 12]) {
    let key: [u8; 16] = k_note[0..16].try_into().expect("16 bytes");
    let iv: [u8; 12] = k_note[16..28].try_into().expect("12 bytes");
    (Aes128Gcm::new(&key), iv)
}

/// Opens the DEM under a (possibly wrong) recovered `k_note`.
fn dem_open(k_note: &[u8; 32], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Option<Vec<u8>> {
    let (aead, iv) = dem(k_note);
    aead.open(&iv, aad, ct, tag)
}

/// Handler for `POST /v1/lab/ble/demo`.
pub fn handle_demo(body: &Value) -> (u16, Value) {
    let message = match body.get("message") {
        None | Some(Value::Null) => DEFAULT_MESSAGE.to_string(),
        Some(Value::String(s)) => s.clone(),
        Some(_) => return bad_request("message must be a string"),
    };
    if message.len() > MAX_BLE_MESSAGE_BYTES {
        return bad_request(format!(
            "message is {} B; the lab accepts at most {MAX_BLE_MESSAGE_BYTES} B",
            message.len()
        ));
    }
    let tier = match str_field(body, "tier") {
        None => DEFAULT_TIER,
        Some(s) => match Tier::parse(s) {
            Some(t) => t,
            None => return bad_request(format!("unknown tier {s:?} (everyday80|standard128)")),
        },
    };
    let corrupt = bool_field(body, "corrupt_roommate");
    match run_demo(tier, &message, corrupt, bool_field(body, "include_artifacts")) {
        Ok(v) => (200, v),
        Err(e) => (500, json!({"error": e})),
    }
}

fn run_demo(tier: Tier, message: &str, corrupt: bool, artifacts: bool) -> Result<Value, String> {
    let (ctx, context_ms, context_cached) = context_for(tier)?;
    let p = *ctx.params();
    let depth = p.depth;
    let (bob_id, bob_alice_choice, search_ms, search_cached) = roommate_for(tier, depth)?;
    let alice_id = ALICE_ID.as_bytes();

    // Keys and registration.
    let t = Instant::now();
    let (sk_alice, pk_alice) = keygen_os(&ctx).map_err(|e| format!("keygen_os(alice): {e:?}"))?;
    let (sk_bob, pk_bob) = keygen_os(&ctx).map_err(|e| format!("keygen_os(bob): {e:?}"))?;
    let keygen_ms = ms_since(t);

    let t = Instant::now();
    let mut curator = CuckooBleCurator::new(ctx.clone());
    let reg_alice = curator
        .register(alice_id, &pk_alice)
        .map_err(|e| format!("register(alice): {e:?}"))?;
    let reg_bob = curator
        .register(bob_id.as_bytes(), &pk_bob)
        .map_err(|e| format!("register({bob_id}): {e:?}"))?;
    let register_ms = ms_since(t);
    let root = reg_bob.root.clone();
    let wit_alice = curator.witness_for(alice_id).map_err(|e| format!("witness_for(alice): {e:?}"))?;
    let wit_bob = curator
        .witness_for(bob_id.as_bytes())
        .map_err(|e| format!("witness_for(bob): {e:?}"))?;
    let alice_cands = candidate_slots(depth, alice_id).map_err(|e| format!("{e:?}"))?;
    let bob_cands = candidate_slots(depth, bob_id.as_bytes()).map_err(|e| format!("{e:?}"))?;
    let is_roommate = alice_cands.get(bob_alice_choice) == Some(&reg_bob.slot);

    // Encrypt `k_note` air-gapped (sender holds only the CRS seed and the root).
    let k_note = random32();
    let rho = random32();
    let enc_seed = random32();
    let t = Instant::now();
    let ct = encrypt_airgapped(&ctx, &root, alice_id, &k_note, enc_seed)
        .map_err(|e| format!("encrypt_airgapped: {e:?}"))?;
    let encrypt_ms = ms_since(t);
    let ct_bytes = ct.to_bytes();

    // Hiding DA escrow receipt over all three candidate paths.
    let t = Instant::now();
    let (anchor, ct_escrow, receipt) =
        DaIntermediatedBleEscrow::prove(&ctx, &root, alice_id, &k_note, &rho, enc_seed)
            .map_err(|e| format!("DaIntermediatedBleEscrow::prove: {e:?}"))?;
    let prove_ms = ms_since(t);
    let escrow_ct_matches = ct_escrow == ct;
    let anchor_bytes = anchor.to_bytes();

    let t = Instant::now();
    let verified = DaIntermediatedBleEscrow::verify_with_registration(
        &ctx,
        &root,
        alice_id,
        &wit_alice,
        &anchor,
        &ct_bytes,
        &receipt,
    );
    let verify_ms = ms_since(t);
    let (proof_verified, verify_error) = match &verified {
        Ok(_) => (true, Value::Null),
        Err(e) => (false, json!(format!("{e:?}"))),
    };

    // Message DEM under `k_note`, bound to the anchor.
    let (aead, iv) = dem(&k_note);
    let (dem_ct, dem_tag) = aead.seal(&iv, &anchor_bytes, message.as_bytes());

    // Alice decrypts the escrow-verified ciphertext.
    let ct_for_alice = verified.as_ref().unwrap_or(&ct);
    let t = Instant::now();
    let alice_res = decrypt_local(&ctx, &sk_alice, &wit_alice, ct_for_alice);
    let decrypt_ms = ms_since(t);
    let (alice_k_ok, alice_plain) = match &alice_res {
        Ok(k) => (*k == k_note, dem_open(k, &anchor_bytes, &dem_ct, &dem_tag)),
        Err(_) => (false, None),
    };
    let decrypted_ok = alice_k_ok && alice_plain.as_deref() == Some(message.as_bytes());

    // Bob through the standard API: refused on identity-tag mismatch.
    let bob_std = decrypt_local(&ctx, &sk_bob, &wit_bob, &ct);
    let mut attempts = vec![json!({
        "attempt": "decrypt_local(bob_sk, bob_witness, alice_ct)",
        "outcome": match &bob_std { Ok(_) => "decrypted".to_string(), Err(e) => format!("refused: {e:?}") },
    })];
    let mut bob_leak = matches!(&bob_std, Ok(k) if *k == k_note);
    let bob_outcome;

    if corrupt {
        // Corrupted bob, key material: raw path decryption of alice's path at his own slot with his
        // real key and witness, skipping the tag check.
        let raw = decrypt_path_unchecked(&ctx, &sk_bob, &wit_bob, &ct.paths[bob_alice_choice]);
        let (raw_desc, raw_leak) = match &raw {
            Ok(k) => {
                let opens = dem_open(k, &anchor_bytes, &dem_ct, &dem_tag).is_some();
                let leak = *k == k_note || opens;
                (
                    json!({
                        "recovered_k_note_hex": hex(k),
                        "equals_alice_k_note": *k == k_note,
                        "aes_gcm_opens": opens,
                    }),
                    leak,
                )
            }
            Err(e) => (json!({"error": format!("{e:?}")}), false),
        };
        attempts.push(json!({
            "attempt": format!("decrypt_path_unchecked(bob_sk, bob_witness, alice_ct.paths[{bob_alice_choice}])"),
            "outcome": raw_desc,
        }));
        bob_leak |= raw_leak;

        // Corrupted bob, slot material: a witness claiming alice's identity at bob's slot.
        let mut forged = wit_bob.clone();
        forged.id = alice_id.to_vec();
        forged.choice_index = bob_alice_choice;
        let forged_std = decrypt_local(&ctx, &sk_bob, &forged, &ct);
        attempts.push(json!({
            "attempt": "decrypt_local(bob_sk, witness{id: alice, slot: bob's}, alice_ct)",
            "outcome": match &forged_std { Ok(_) => "decrypted".to_string(), Err(e) => format!("refused: {e:?}") },
        }));
        bob_leak |= matches!(&forged_std, Ok(k) if *k == k_note);
        let forged_raw = decrypt_path_unchecked(&ctx, &sk_bob, &forged, &ct.paths[bob_alice_choice]);
        let forged_raw_leak = matches!(&forged_raw, Ok(k) if *k == k_note
            || dem_open(k, &anchor_bytes, &dem_ct, &dem_tag).is_some());
        attempts.push(json!({
            "attempt": format!("decrypt_path_unchecked(bob_sk, forged_witness, alice_ct.paths[{bob_alice_choice}])"),
            "outcome": match &forged_raw {
                Ok(k) => json!({"recovered_k_note_hex": hex(k), "equals_alice_k_note": *k == k_note}),
                Err(e) => json!({"error": format!("{e:?}")}),
            },
        }));
        bob_leak |= forged_raw_leak;
        bob_outcome = if bob_leak {
            "decrypted"
        } else if raw.is_ok() {
            "garbage"
        } else {
            "refused"
        };
    } else {
        bob_outcome = if bob_leak { "decrypted" } else { "refused" };
    }

    // Alice again, after bob's attempts.
    let alice_again = decrypt_local(&ctx, &sk_alice, &wit_alice, ct_for_alice);
    let alice_again_ok = matches!(&alice_again, Ok(k) if *k == k_note);
    let alice_isolated = decrypted_ok && alice_again_ok && !bob_leak;

    let detail = if corrupt {
        format!(
            "bob ({bob_id}) holds alice's candidate slot {} (alice choice {bob_alice_choice}); with his key and \
             witness he runs raw path decryption on that path of alice's ciphertext and also forges a witness \
             claiming alice's identity at his slot; alice decrypts again afterwards: {}",
            reg_bob.slot,
            if alice_again_ok { "ok" } else { "FAILED" }
        )
    } else {
        format!(
            "bob ({bob_id}) holds alice's candidate slot {} (alice choice {bob_alice_choice}); the standard \
             decrypt_local refuses his witness on alice's ciphertext",
            reg_bob.slot
        )
    };

    let mut report = json!({
        "construction": "DRGBLE1 3-choice ternary Cuckoo Module-BLE over Ring71",
        "tier": tier.label(),
        "params": {
            "depth": depth,
            "capacity": p.capacity(),
            "kappa": p.kappa,
            "eta": p.eta_r,
            "keygen_beta": p.keygen_beta,
            "enc_beta": p.enc_beta,
            "leaf_beta": p.leaf_beta,
            "quantum_core_svp_bits": p.quantum_core_svp_bits(),
            "smudge_bound": p.smudge_bound,
        },
        "context_ms": context_ms,
        "context_cached": context_cached,
        "anchor_bytes": anchor_bytes.len(),
        "anchor_bytes_const": ON_CHAIN_BLE_ANCHOR_BYTES,
        "anchor_hex": hex(&anchor_bytes),
        "ciphertext_bytes": ct_bytes.len(),
        "ciphertext_bytes_expected": p.ciphertext_wire_bytes(),
        "proof_bytes": receipt.wire_bytes(),
        "proof_paths": CUCKOO_CHOICES,
        "keygen_ms": keygen_ms,
        "register_ms": register_ms,
        "encrypt_ms": encrypt_ms,
        "prove_ms": prove_ms,
        "verify_ms": verify_ms,
        "decrypt_ms": decrypt_ms,
        "decrypted_ok": decrypted_ok,
        "decrypted_message": alice_plain.as_deref().map(String::from_utf8_lossy),
        "k_note_recovered": alice_k_ok,
        "proof_verified": proof_verified,
        "verify_error": verify_error,
        "escrow_ciphertext_matches_encrypt": escrow_ct_matches,
        "directory_root_digest_hex": hex(&root.digest32()),
        "dem": {
            "aead": "AES-128-GCM (dsig_realcrypto)",
            "key": "k_note[0..16]",
            "iv": "k_note[16..28]",
            "aad": "on-chain anchor (96 B)",
            "message_bytes": message.len(),
            "dem_bytes": dem_ct.len() + dem_tag.len(),
        },
        "cuckoo": {
            "choices": CUCKOO_CHOICES,
            "depth": depth,
            "alice": {
                "id": ALICE_ID,
                "candidate_slots": alice_cands,
                "slot": reg_alice.slot,
                "choice_index": reg_alice.choice_index,
                "evictions": reg_alice.evictions,
            },
            "bob": {
                "id": bob_id,
                "candidate_slots": bob_cands,
                "slot": reg_bob.slot,
                "choice_index": reg_bob.choice_index,
                "evictions": reg_bob.evictions,
            },
            "slots_used": [reg_alice.slot, reg_bob.slot],
            "registered": curator.len(),
            "total_evictions": curator.total_evictions(),
            "roommate_search_ms": search_ms,
            "roommate_search_cached": search_cached,
        },
        "roommate": {
            "name": BOB_PREFIX,
            "id": bob_id,
            "is_cuckoo_roommate": is_roommate,
            "occupies_alice_choice": bob_alice_choice,
            "corrupted": corrupt,
            "bob_decrypt_alice": bob_outcome,
            "attempts": attempts,
            "alice_isolated": alice_isolated,
            "alice_decrypts_after": alice_again_ok,
            "detail": detail,
        },
        "notes": "DRGBLE1 carries a 32-byte k_note; the message is sealed under AES-128-GCM keyed from \
                  k_note (lab wrapper, not part of the module). encrypt_ms times encrypt_airgapped alone; \
                  prove_ms includes the escrow prover's own deterministic re-encryption.",
    });
    if artifacts {
        report["proof_b64"] = Value::String(BASE64.encode(receipt.to_bytes()));
        report["ciphertext_b64"] = Value::String(BASE64.encode(ct_bytes));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn demo_round_trip_and_isolation() {
        let (status, v) = handle_demo(&json!({"message": "lab test message", "include_artifacts": true}));
        assert_eq!(status, 200, "{v}");
        let proof = BASE64.decode(v["proof_b64"].as_str().unwrap()).unwrap();
        let ciphertext = BASE64.decode(v["ciphertext_b64"].as_str().unwrap()).unwrap();
        assert_eq!(proof.len(), v["proof_bytes"].as_u64().unwrap() as usize);
        assert_eq!(ciphertext.len(), v["ciphertext_bytes"].as_u64().unwrap() as usize);
        assert!(dsig_dark_coord::cuckoo_module_ble::DaEscrowReceipt::from_bytes(&proof).is_ok());
        assert_eq!(v["anchor_bytes"], 96);
        assert_eq!(v["decrypted_ok"], true);
        assert_eq!(v["proof_verified"], true);
        assert_eq!(v["roommate"]["is_cuckoo_roommate"], true);
        assert_eq!(v["roommate"]["bob_decrypt_alice"], "refused");
        assert_eq!(v["roommate"]["alice_isolated"], true);
        assert_eq!(v["cuckoo"]["depth"], LAB_BLE_DEPTH);
        assert_eq!(v["ciphertext_bytes"], v["ciphertext_bytes_expected"]);
    }

    #[test]
    fn corrupted_roommate_through_router() {
        let (status, v) = super::super::route_waiting(
            "POST",
            "/v1/lab/ble/demo",
            br#"{"corrupt_roommate": true}"#,
        );
        assert_eq!(status, 200, "{v}");
        eprintln!("ble corrupt demo: {v}");
        assert_eq!(v["route"], "/v1/lab/ble/demo");
        assert_eq!(v["roommate"]["corrupted"], true);
        assert_eq!(v["roommate"]["bob_decrypt_alice"], "garbage");
        assert_eq!(v["roommate"]["alice_isolated"], true);
        assert_eq!(v["decrypted_ok"], true);
    }

    #[test]
    fn rejects_bad_inputs() {
        let long = "x".repeat(MAX_BLE_MESSAGE_BYTES + 1);
        assert_eq!(handle_demo(&json!({"message": long})).0, 400);
        assert_eq!(handle_demo(&json!({"message": 7})).0, 400);
        assert_eq!(handle_demo(&json!({"tier": "weak"})).0, 400);
    }
}
