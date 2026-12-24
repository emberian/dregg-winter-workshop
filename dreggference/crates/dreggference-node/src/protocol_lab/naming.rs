// SPDX-License-Identifier: AGPL-3.0-or-later
//! `POST /v1/lab/naming/register` and `POST /v1/lab/naming/pir-query` on the real
//! [`dreggference_sdk::oblivious_naming`] construction.
//!
//! The lab keeps its own [`ObliviousDirectory`] (depth [`LAB_DIR_DEPTH`], its own directory scope),
//! separate from the daemon's directory, which is rebuilt from a persisted replay log and must not
//! be mutated by an unauthenticated route. Registrations are capped at [`MAX_LAB_REGISTRATIONS`];
//! `{"reset": true}` (or `{"action": "reset"}`) starts a fresh directory.
//!
//! Registration by mode:
//! - `global_handle`: the 1-step zero-reveal path. `prove_zero_reveal_action` (MicroVoleith
//!   `Fast128` over the pinned `OBLIVIOUS_NAME_SLBC` circuit), `verify_zero_reveal_action`, then
//!   `ObliviousDirectory::apply_tx` (which verifies again before mutating).
//! - `scoped_secret` / `scoped_public`: `register_scoped_secret` / `register_scoped_public`. The
//!   zero-reveal circuit proves `name_key = derive_name_key(name)` (the global-handle derivation),
//!   so the SDK registers these modes by authenticated insertion with no proof.
//! - `web_attested`: `register_web_attested` needs a `VerifiedWebAttestation`, which only a
//!   `pqtlsn` receipt yields (`VerifiedWebAttestation::verify_receipt`): the request carries
//!   `pqtlsn_receipt_b64` (a receipt of `GET /.well-known/dregg.json` on the domain), the notary's
//!   `seat_pins_hex`, the DER roots its certificate chain must validate to
//!   (`trust_anchors_der_b64`), and the `pk_prf_hex` / `owner_cap_commit_hex` whose owner root the
//!   page states. The record is registered under that owner root. Without a receipt the route answers
//!   422 with the reason. The page is read from the receipt's disclosed `SATS_0`, so whoever
//!   checks the receipt sees the whole response.
//!
//! `POST /v1/lab/naming/directory` reads what the directory itself publishes and changes nothing:
//! the finalized roots, the epoch, the count, and for each occupied slot its 50-byte key, record
//! sequence, lease era and sealed record width. Names are not part of it.
//!
//! Every registration finalizes an epoch. `pir-query` compiles a production `Everyday80`
//! [`EpochPirMirror`] of the finalized root (cached per root digest), stages a fresh OS-entropy
//! [`EpochPirClient`], and runs the 2-phase lookup.

use std::sync::Mutex;
use std::time::Instant;

use dark_pouw::stream_reinspire::{BsgsSubringConfig, BsgsSubringResponse, Q_STREAM};
use dark_pouw::xof::SeedSource;
use dregg_onion::hornet::{AffineSurbMode, ClientCircuit, RelayNode, HOPS, SURB_E2E_TAG_LEN};
use dreggference_sdk::oblivious_naming::{
    derive_fee_nullifier, derive_owner_auth_root, derive_scoped_public_name_key,
    derive_scoped_secret_name_key, derive_web_attested_name_key, prove_zero_reveal_action,
    validate_canonical_name, validate_web_domain, verify_non_existence_proof,
    verify_zero_reveal_action, DirectoryRoot, EpochPirClient, EpochPirMirror, NamingError,
    NamingRecord, NamingScopeMode, ObliviousDirectory, ObliviousLookupResult, ResolvedNameRecord,
    SealedNamingRecord, VerifiedWebAttestation, ZeroRevealProof, ZeroRevealProofBackend, ZeroRevealTx,
    ZeroRevealWitnessInput, ACTION_REGISTER,
};
use dsig_field::keccak::DIGEST_BYTES;
use dsig_realcrypto::mlkem1024::{self, DK_BYTES as MLKEM1024_DK_BYTES, EK_BYTES as MLKEM1024_EK_BYTES};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::micro_voleith::MicroVoleithProfile;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_passkey::prf_custody::compute_owner_root;
use rand_core::{OsRng, RngCore};
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use serde_json::{json, Value};
use zeroize::Zeroizing;

use super::{bad_request, bool_field, hex, ms_since, str_field};

/// Depth of the lab directory (`2^8` slots, as the daemon's own directory).
pub const LAB_DIR_DEPTH: usize = 8;
/// Forced-inclusion window of the lab directory (as the daemon's).
pub const LAB_FORCE_INCLUSION_WINDOW: u64 = 64;
/// Registrations accepted before the lab answers 409 (reset to continue).
pub const MAX_LAB_REGISTRATIONS: usize = 32;
/// Range-bucket bits of the EpochPIR gap table (`16` buckets).
pub const LAB_PIR_BUCKET_BITS: u8 = 4;

type NameKey = [u8; DIGEST_BYTES];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ModeKind {
    ScopedSecret,
    ScopedPublic,
    WebAttested,
    GlobalHandle,
}

impl ModeKind {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "scoped_secret" => Some(Self::ScopedSecret),
            "scoped_public" => Some(Self::ScopedPublic),
            "web_attested" => Some(Self::WebAttested),
            "global_handle" => Some(Self::GlobalHandle),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::ScopedSecret => "scoped_secret",
            Self::ScopedPublic => "scoped_public",
            Self::WebAttested => "web_attested",
            Self::GlobalHandle => "global_handle",
        }
    }
}

struct CachedMirror {
    root_digest: [u8; 32],
    mirror: EpochPirMirror,
}

struct NamingLab {
    generation: u64,
    dir: ObliviousDirectory,
    owner: FaceIdPrfCustody,
    guardian_root: [u8; 32],
    owner_auth_root: [u8; 32],
    reader_ek: [u8; MLKEM1024_EK_BYTES],
    reader_dk: Zeroizing<[u8; MLKEM1024_DK_BYTES]>,
    surb: Vec<u8>,
    next_fee_nonce: u64,
    pir_crs: [u8; 32],
    mirror: Option<CachedMirror>,
    setup_ms: f64,
}

static LAB: Mutex<Option<NamingLab>> = Mutex::new(None);
static GENERATION: Mutex<u64> = Mutex::new(0);

fn random32() -> [u8; 32] {
    let mut b = [0u8; 32];
    OsRng.fill_bytes(&mut b);
    b
}

fn derive32(label: &str, generation: u64) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(label.as_bytes());
    h.update(&generation.to_le_bytes());
    *h.finalize().as_bytes()
}

impl NamingLab {
    fn new() -> Result<Self, String> {
        let t = Instant::now();
        let generation = {
            let mut g = GENERATION.lock().unwrap_or_else(|e| e.into_inner());
            *g += 1;
            *g
        };
        let scope = derive32("dreggference-lab/naming/scope/v1", generation);
        let mut dir = ObliviousDirectory::new(scope, LAB_DIR_DEPTH, LAB_FORCE_INCLUSION_WINDOW)
            .map_err(|e| format!("ObliviousDirectory::new: {e:?}"))?;
        dir.finalize_epoch(0).map_err(|e| format!("genesis finalize_epoch: {e:?}"))?;
        let mut prf = random32();
        prf[0] |= 1;
        let owner = FaceIdPrfCustody::from_prf_secret(prf).map_err(|e| format!("FaceIdPrfCustody: {e:?}"))?;
        let guardian_root = random32();
        let owner_auth_root = derive_owner_auth_root(owner.sk_spend(), &guardian_root);
        let reader = mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&random32(), &random32());
        let relays: [RelayNode; HOPS] = [RelayNode::new(900), RelayNode::new(901), RelayNode::new(902)];
        let circuit = ClientCircuit::setup(&relays, 999, 1, 0, 100)
            .map_err(|e| format!("ClientCircuit::setup: {e:?}"))?;
        let (surb, _state) =
            circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 7, SURB_E2E_TAG_LEN + 64);
        Ok(Self {
            generation,
            dir,
            owner,
            guardian_root,
            owner_auth_root,
            reader_ek: *reader.encapsulation_key(),
            reader_dk: reader.to_bytes(),
            surb: surb.to_bytes(),
            next_fee_nonce: 1,
            pir_crs: derive32("dreggference-lab/naming/pir-crs/v1", generation),
            mirror: None,
            setup_ms: ms_since(t),
        })
    }

    fn record(&self) -> NamingRecord {
        NamingRecord {
            ek_mlkem1024: *self.owner.mlkem1024_encapsulation_key(),
            pk_prf: self.owner.pk_prf(),
            onion_intro_surb: self.surb.clone(),
            onion_surb_mode: AffineSurbMode::SingleMac,
            // `compute_owner_root(pk_prf, owner_cap_commit) == owner_auth_root`, as WebAttested requires.
            owner_cap_commit: self.guardian_root,
            lease_era: self.dir.epoch(),
            record_seq: 0,
            solana2: None,
        }
    }

    fn take_fee_nonce(&mut self) -> u64 {
        let n = self.next_fee_nonce;
        self.next_fee_nonce += 1;
        n
    }

    fn trusted_root(&self) -> DirectoryRoot {
        self.dir.last_finalized_root().unwrap_or_else(|| self.dir.directory_root())
    }

    fn summary(&self) -> Value {
        let root = self.trusted_root();
        json!({
            "generation": self.generation,
            "directory_scope_hex": hex(&self.dir.directory_scope()),
            "directory_root_hex": hex(&root.root_digest),
            "gap_root_hex": hex(&root.gap_root),
            "record_root_hex": hex(&root.record_root),
            "epoch": root.epoch,
            "current_slot": root.current_slot,
            "depth": self.dir.depth(),
            "registered_count": self.dir.registered_count(),
            "capacity": MAX_LAB_REGISTRATIONS,
            "owner_auth_root_hex": hex(&self.owner_auth_root),
        })
    }
}

fn parse_hex32(s: &str) -> Option<[u8; 32]> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

fn naming_status(e: &NamingError) -> u16 {
    match e {
        NamingError::NameAlreadyRegistered | NamingError::FeeNullifierAlreadySpent => 409,
        NamingError::InvalidCanonicalName(_) | NamingError::InvalidScopeMode(_) => 400,
        _ => 422,
    }
}

fn naming_err(stage: &str, e: NamingError) -> (u16, Value) {
    (naming_status(&e), json!({"error": format!("{stage}: {e:?}"), "stage": stage}))
}

fn with_lab<R>(f: impl FnOnce(&mut NamingLab) -> R) -> Result<R, String> {
    let mut guard = LAB.lock().unwrap_or_else(|e| e.into_inner());
    if guard.is_none() {
        *guard = Some(NamingLab::new()?);
    }
    Ok(f(guard.as_mut().expect("initialized")))
}

/// Request fields shared by both routes.
struct ModeRequest {
    kind: ModeKind,
    name: String,
    domain: Option<String>,
    secret: Option<[u8; 32]>,
    owner_root: Option<[u8; 32]>,
}

fn parse_mode_request(body: &Value) -> Result<ModeRequest, (u16, Value)> {
    let mode = str_field(body, "mode").ok_or_else(|| {
        bad_request("mode is required (scoped_secret|scoped_public|web_attested|global_handle)")
    })?;
    let kind = ModeKind::parse(mode).ok_or_else(|| {
        bad_request(format!(
            "unknown mode {mode:?} (scoped_secret|scoped_public|web_attested|global_handle)"
        ))
    })?;
    let name = str_field(body, "name").ok_or_else(|| bad_request("name (string) is required"))?;
    let domain = str_field(body, "domain").map(str::to_string);
    let secret = match str_field(body, "scope_secret_hex") {
        None => None,
        Some(s) => Some(parse_hex32(s).ok_or_else(|| bad_request("scope_secret_hex must be 64 hex chars"))?),
    };
    let owner_root = match str_field(body, "owner_root_hex") {
        None => None,
        Some(s) => Some(parse_hex32(s).ok_or_else(|| bad_request("owner_root_hex must be 64 hex chars"))?),
    };
    match kind {
        ModeKind::WebAttested => {
            let d = domain.as_deref().unwrap_or(name);
            validate_web_domain(d).map_err(|e| bad_request(format!("validate_web_domain({d:?}): {e:?}")))?;
        }
        _ => validate_canonical_name(name.as_bytes())
            .map_err(|e| bad_request(format!("validate_canonical_name({name:?}): {e:?}")))?,
    }
    Ok(ModeRequest { kind, name: name.to_string(), domain, secret, owner_root })
}

impl ModeRequest {
    fn web_domain(&self) -> &str {
        self.domain.as_deref().unwrap_or(&self.name)
    }

    fn scope_mode(&self, lab: &NamingLab) -> Result<NamingScopeMode, (u16, Value)> {
        Ok(match self.kind {
            ModeKind::ScopedSecret => NamingScopeMode::ScopedSecret {
                secret_salt: self
                    .secret
                    .ok_or_else(|| bad_request("scoped_secret lookups need scope_secret_hex"))?,
                label: self.name.clone(),
            },
            ModeKind::ScopedPublic => NamingScopeMode::ScopedPublic {
                owner_root: self.owner_root.unwrap_or(lab.owner_auth_root),
                label: self.name.clone(),
            },
            ModeKind::WebAttested => NamingScopeMode::WebAttested { domain: self.web_domain().to_string() },
            ModeKind::GlobalHandle => NamingScopeMode::GlobalHandle { handle: self.name.clone() },
        })
    }
}

/// Handler for `POST /v1/lab/naming/register`.
pub fn handle_register(body: &Value) -> (u16, Value) {
    if bool_field(body, "reset") || str_field(body, "action") == Some("reset") {
        let mut guard = LAB.lock().unwrap_or_else(|e| e.into_inner());
        return match NamingLab::new() {
            Ok(lab) => {
                let mut v = lab.summary();
                v["action"] = json!("reset");
                v["setup_ms"] = json!(lab.setup_ms);
                *guard = Some(lab);
                (200, v)
            }
            Err(e) => (500, json!({"error": e})),
        };
    }
    let req = match parse_mode_request(body) {
        Ok(r) => r,
        Err(resp) => return resp,
    };
    let web_claim = match req.kind {
        ModeKind::WebAttested => match parse_web_claim(body) {
            Ok(c) => c,
            Err(resp) => return resp,
        },
        _ => None,
    };
    match with_lab(|lab| register_in(lab, &req, web_claim.as_ref(), bool_field(body, "include_artifacts"))) {
        Ok(resp) => resp,
        Err(e) => (500, json!({"error": e})),
    }
}

/// Handler for `POST /v1/lab/naming/directory`: the published state of the lab directory.
pub fn handle_directory(_body: &Value) -> (u16, Value) {
    let read = with_lab(|lab| {
        let slots: Vec<Value> = (0..=MAX_LAB_REGISTRATIONS as u64)
            .filter_map(|slot| lab.dir.entry_at_slot(slot))
            .map(|e| {
                json!({
                    "slot_idx": e.slot_idx,
                    "name_key_hex": hex(&e.name_key),
                    "record_seq": e.record_seq,
                    "lease_era": e.lease_era,
                    "sealed_record_bytes": e.sealed_record.to_bytes().len(),
                })
            })
            .collect();
        let mut v = lab.summary();
        v["slots"] = json!(slots);
        v
    });
    match read {
        Ok(v) => (200, v),
        Err(e) => (500, json!({"error": e})),
    }
}

/// What a `web_attested` registration brings: a `pqtlsn` receipt of the domain's well-known page,
/// the notary's seat pins, the roots the domain's chain must validate to, and the record keys whose
/// owner root the page states.
struct WebClaim {
    receipt: Vec<u8>,
    seat_pins: Vec<[u8; 32]>,
    trust_anchors: Vec<Vec<u8>>,
    pk_prf: [u8; 32],
    owner_cap_commit: [u8; 32],
}

/// The well-known page a web-attested domain states its owner root on.
pub const WEB_OWNER_PATH: &str = "/.well-known/dregg.json";

fn parse_web_claim(body: &Value) -> Result<Option<WebClaim>, (u16, Value)> {
    let Some(receipt_b64) = str_field(body, "pqtlsn_receipt_b64") else { return Ok(None) };
    let receipt = BASE64.decode(receipt_b64).map_err(|e| bad_request(format!("pqtlsn_receipt_b64: {e}")))?;
    let seat_pins = body
        .get("seat_pins_hex")
        .and_then(Value::as_array)
        .ok_or_else(|| bad_request("seat_pins_hex (array of 64-hex seat pins) is required with a receipt"))?
        .iter()
        .map(|v| v.as_str().and_then(parse_hex32).ok_or_else(|| bad_request("each seat pin must be 64 hex chars")))
        .collect::<Result<Vec<_>, _>>()?;
    let trust_anchors = body
        .get("trust_anchors_der_b64")
        .and_then(Value::as_array)
        .ok_or_else(|| bad_request("trust_anchors_der_b64 (array of base64 DER roots) is required with a receipt"))?
        .iter()
        .map(|v| v.as_str().and_then(|s| BASE64.decode(s).ok()).ok_or_else(|| bad_request("each trust anchor must be base64 DER")))
        .collect::<Result<Vec<_>, _>>()?;
    let hex32 = |field: &str| {
        str_field(body, field)
            .and_then(parse_hex32)
            .ok_or_else(|| bad_request(format!("{field} must be 64 hex chars")))
    };
    Ok(Some(WebClaim { receipt, seat_pins, trust_anchors, pk_prf: hex32("pk_prf_hex")?, owner_cap_commit: hex32("owner_cap_commit_hex")? }))
}

fn register_in(lab: &mut NamingLab, req: &ModeRequest, web_claim: Option<&WebClaim>, artifacts: bool) -> (u16, Value) {
    if lab.dir.registered_count() >= MAX_LAB_REGISTRATIONS {
        let mut v = lab.summary();
        v["error"] = json!(format!(
            "lab directory holds {MAX_LAB_REGISTRATIONS} registrations (the lab cap); send {{\"reset\": true}}"
        ));
        return (409, v);
    }
    let scope = lab.dir.directory_scope();
    let record = lab.record();
    let owner_auth_root = lab.owner_auth_root;
    let sk_spend = *lab.owner.sk_spend();
    let mut extra = serde_json::Map::new();
    let mut prove_ms = 0.0;
    let mut verify_ms = 0.0;
    let mut proof_bytes = 0usize;
    let apply_ms: f64;
    let name_key: NameKey;
    let slot_idx: u64;
    let scope_mode: NamingScopeMode;
    let mut notes = Vec::<String>::new();

    match req.kind {
        ModeKind::GlobalHandle => {
            let name = req.name.as_str();
            let sealed = match SealedNamingRecord::seal(name, &scope, &owner_auth_root, &record) {
                Ok(s) => s,
                Err(e) => return naming_err("SealedNamingRecord::seal", e),
            };
            let input = ZeroRevealWitnessInput {
                canonical_name: Zeroizing::new(name.as_bytes().to_vec()),
                sk_spend: Zeroizing::new(sk_spend),
                guardian_policy_root: lab.guardian_root,
                directory_scope: scope,
                new_owner_auth_root: owner_auth_root,
                record_ct_digest: sealed.ct_digest(),
                fee_nonce: lab.take_fee_nonce(),
                lease_era: record.lease_era,
                action_kind: ACTION_REGISTER,
            };
            let backend = ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128);
            let t = Instant::now();
            let (statement, proof) = match prove_zero_reveal_action(&input, backend) {
                Ok(x) => x,
                Err(e) => return naming_err("prove_zero_reveal_action", e),
            };
            prove_ms = ms_since(t);
            proof_bytes = proof.byte_len();
            let t = Instant::now();
            if let Err(e) = verify_zero_reveal_action(&statement, &proof, &[backend]) {
                return naming_err("verify_zero_reveal_action", e);
            }
            verify_ms = ms_since(t);
            name_key = statement.name_key;
            scope_mode = NamingScopeMode::GlobalHandle { handle: req.name.clone() };
            extra.insert("proof_backend".into(), json!(format!("{backend:?}")));
            extra.insert("fee_nullifier_hex".into(), json!(hex(&statement.fee_nullifier)));
            extra.insert("action_digest_hex".into(), json!(hex(&statement.action_digest)));
            extra.insert("public_io_words".into(), json!(statement.to_pub_io().len()));
            extra.insert("sealed_record_bytes".into(), json!(sealed.to_bytes().len()));
            if artifacts {
                // Only the proof and public I/O. The witness includes the lab owner's spend key.
                let wire = match &proof {
                    ZeroRevealProof::MicroVoleith { proof, .. } => proof.to_bytes(),
                    ZeroRevealProof::UniformPlan { proof, .. } => proof.to_bytes(),
                };
                let io: Vec<u8> = statement.to_pub_io().iter().flat_map(|w| w.to_le_bytes()).collect();
                extra.insert("proof_b64".into(), Value::String(BASE64.encode(wire)));
                extra.insert("public_io_le_b64".into(), Value::String(BASE64.encode(io)));
            }
            let tx = ZeroRevealTx { statement, sealed_record: sealed, proof, expected_record_seq: 0 };
            extra.insert("tx_digest_hex".into(), json!(hex(&tx.tx_digest())));
            let t = Instant::now();
            slot_idx = match lab.dir.apply_tx(&tx, &[backend]) {
                Ok(s) => s,
                Err(e) => return naming_err("ObliviousDirectory::apply_tx", e),
            };
            apply_ms = ms_since(t);
            notes.push("apply_tx re-verifies the proof before mutating; apply_ms includes that check".into());
        }
        ModeKind::ScopedSecret => {
            let (salt, generated) = match req.secret {
                Some(s) => (s, false),
                None => (random32(), true),
            };
            name_key = match derive_scoped_secret_name_key(&salt, &req.name) {
                Ok(k) => k,
                Err(e) => return naming_err("derive_scoped_secret_name_key", e),
            };
            let nf = derive_fee_nullifier(&sk_spend, &scope, &name_key, lab.take_fee_nonce(), ACTION_REGISTER);
            let t = Instant::now();
            slot_idx = match lab.dir.register_scoped_secret(&salt, &req.name, owner_auth_root, &record, nf) {
                Ok(s) => s,
                Err(e) => return naming_err("ObliviousDirectory::register_scoped_secret", e),
            };
            apply_ms = ms_since(t);
            scope_mode = NamingScopeMode::ScopedSecret { secret_salt: salt, label: req.name.clone() };
            extra.insert("scope_secret_hex".into(), json!(hex(&salt)));
            extra.insert("scope_secret_generated".into(), json!(generated));
            notes.push(
                "no zero-reveal proof: the circuit binds the global-handle key derivation; the SDK registers \
                 scoped modes by authenticated insertion"
                    .into(),
            );
        }
        ModeKind::ScopedPublic => {
            let owner_root = req.owner_root.unwrap_or(owner_auth_root);
            name_key = match derive_scoped_public_name_key(&owner_root, &req.name) {
                Ok(k) => k,
                Err(e) => return naming_err("derive_scoped_public_name_key", e),
            };
            let nf = derive_fee_nullifier(&sk_spend, &scope, &name_key, lab.take_fee_nonce(), ACTION_REGISTER);
            let reader_ek = lab.reader_ek;
            let t = Instant::now();
            let (slot, kem_ct) =
                match lab.dir.register_scoped_public(&owner_root, &req.name, owner_auth_root, &reader_ek, &record, nf) {
                    Ok(x) => x,
                    Err(e) => return naming_err("ObliviousDirectory::register_scoped_public", e),
                };
            apply_ms = ms_since(t);
            slot_idx = slot;
            scope_mode = NamingScopeMode::ScopedPublic { owner_root, label: req.name.clone() };
            extra.insert("owner_root_hex".into(), json!(hex(&owner_root)));
            extra.insert("reader_kem_ct_bytes".into(), json!(kem_ct.len()));
            extra.insert("reader_ek_sha256_hex".into(), json!(hex(&sha256(&reader_ek))));
            notes.push(
                "no zero-reveal proof: the circuit binds the global-handle key derivation; the record is sealed \
                 to the lab reader's ML-KEM-1024 key"
                    .into(),
            );
        }
        ModeKind::WebAttested => {
            let domain = req.web_domain();
            let Some(claim) = web_claim else {
                return (
                    422,
                    json!({
                        "error": "register_web_attested requires a VerifiedWebAttestation, which only a pqtlsn receipt \
                                  yields; the lab runs no TLS session",
                        "mode": "web_attested",
                        "domain": domain,
                        "notes": format!("send pqtlsn_receipt_b64 (a receipt of GET {WEB_OWNER_PATH} on the domain, whose \
                                  JSON states owner_auth_root), seat_pins_hex (the notary's seat pins), \
                                  trust_anchors_der_b64 (the DER roots its chain must validate to) and the \
                                  pk_prf_hex / owner_cap_commit_hex whose owner root the page states"),
                    }),
                );
            };
            let web_owner = compute_owner_root(&claim.pk_prf, &claim.owner_cap_commit);
            let t = Instant::now();
            let att = match VerifiedWebAttestation::verify_receipt(
                domain,
                web_owner,
                &claim.receipt,
                &claim.seat_pins,
                &claim.trust_anchors,
                WEB_OWNER_PATH,
                "owner_auth_root",
                0,
            ) {
                Ok(a) => a,
                Err(e) => return naming_err("VerifiedWebAttestation::verify_receipt", e),
            };
            verify_ms = ms_since(t);
            name_key = match derive_web_attested_name_key(domain) {
                Ok(k) => k,
                Err(e) => return naming_err("derive_web_attested_name_key", e),
            };
            let web_record = NamingRecord { pk_prf: claim.pk_prf, owner_cap_commit: claim.owner_cap_commit, ..record.clone() };
            let t = Instant::now();
            slot_idx = match lab.dir.register_web_attested(&att, &web_record) {
                Ok(s) => s,
                Err(e) => return naming_err("ObliviousDirectory::register_web_attested", e),
            };
            apply_ms = ms_since(t);
            scope_mode = NamingScopeMode::WebAttested { domain: domain.to_string() };
            extra.insert("domain".into(), json!(domain));
            extra.insert(
                "attestation".into(),
                json!({
                    "verifier": "VerifiedWebAttestation::verify_receipt",
                    "owner_auth_root_hex": hex(&web_owner),
                    "named_group": att.named_group(),
                    "statement_digest_hex": hex(&att.statement_digest()),
                    "attestation_nullifier_hex": hex(&att.attestation_nullifier()),
                }),
            );
            notes.push(
                "web attestation from a pqtlsn receipt checked under the given seat pins and roots; the page is \
                 read from the receipt's disclosed SATS_0"
                    .into(),
            );
        }
    }

    let next_slot = lab.dir.current_slot() + 1;
    let t = Instant::now();
    let root = match lab.dir.finalize_epoch(next_slot) {
        Ok(r) => r,
        Err(e) => return naming_err("ObliviousDirectory::finalize_epoch", e),
    };
    let finalize_ms = ms_since(t);

    let mut v = json!({
        "mode": req.kind.label(),
        "name": req.name,
        "name_key_hex": hex(&name_key),
        "slot_idx": slot_idx,
        "directory_root_hex": hex(&root.root_digest),
        "gap_root_hex": hex(&root.gap_root),
        "record_root_hex": hex(&root.record_root),
        "directory_scope_hex": hex(&root.directory_scope),
        "epoch": root.epoch,
        "current_slot": root.current_slot,
        "registered_count": lab.dir.registered_count(),
        "capacity": MAX_LAB_REGISTRATIONS,
        "offline_dictionary_resistance": scope_mode.has_offline_dictionary_resistance(),
        "display_label": scope_mode.display_label(),
        "prove_ms": prove_ms,
        "verify_ms": verify_ms,
        "apply_ms": apply_ms,
        "finalize_ms": finalize_ms,
        "proof_bytes": proof_bytes,
        "owner_auth_root_hex": hex(&owner_auth_root),
        "lease_era": record.lease_era,
        "notes": notes.join("; "),
    });
    if let Value::Object(map) = &mut v {
        map.extend(extra);
    }
    (200, v)
}

/// Handler for `POST /v1/lab/naming/pir-query`.
pub fn handle_pir_query(body: &Value) -> (u16, Value) {
    let req = match parse_mode_request(body) {
        Ok(r) => r,
        Err(resp) => return resp,
    };
    let tamper = bool_field(body, "tamper");
    if tamper && req.kind != ModeKind::GlobalHandle {
        return bad_request(
            "tamper maps onto EpochPirClient::lookup_name_with_tamper, which exists only for global_handle lookups",
        );
    }
    match with_lab(|lab| pir_query_in(lab, &req, tamper)) {
        Ok(resp) => resp,
        Err(e) => (500, json!({"error": e})),
    }
}

fn record_summary(r: &ResolvedNameRecord) -> Value {
    json!({
        "label": r.canonical_name,
        "slot_idx": r.slot_idx,
        "owner_auth_root_hex": hex(&r.owner_auth_root),
        "pk_prf_hex": hex(&r.record.pk_prf),
        "dir_id_hex": hex(&r.record.dir_id()),
        "ek_mlkem1024_bytes": r.record.ek_mlkem1024.len(),
        "ek_mlkem1024_sha256_hex": hex(&sha256(&r.record.ek_mlkem1024)),
        "onion_surb_mode": format!("{:?}", r.record.onion_surb_mode),
        "onion_surb_bytes": r.record.onion_intro_surb.len(),
        "owner_cap_commit_hex": hex(&r.record.owner_cap_commit),
        "lease_era": r.record.lease_era,
        "record_seq": r.record.record_seq,
        "gap_merkle_path_len": r.gap_merkle_path.len(),
        "gap_merkle_path_hex": r.gap_merkle_path.iter().map(|s| hex(s)).collect::<Vec<_>>(),
        "record_merkle_path_hex": r.record_merkle_path.iter().map(|s| hex(s)).collect::<Vec<_>>(),
        "record_merkle_path_len": r.record_merkle_path.len(),
    })
}

fn pir_query_in(lab: &mut NamingLab, req: &ModeRequest, tamper: bool) -> (u16, Value) {
    let mode = match req.scope_mode(lab) {
        Ok(m) => m,
        Err(resp) => return resp,
    };
    let name_key = match mode.derive_name_key() {
        Ok(k) => k,
        Err(e) => return naming_err("NamingScopeMode::derive_name_key", e),
    };
    let trusted_root = lab.trusted_root();
    let cfg = BsgsSubringConfig::everyday80();

    let cached = matches!(&lab.mirror, Some(m) if m.root_digest == trusted_root.root_digest);
    let mut compile_ms = 0.0;
    if !cached {
        let t = Instant::now();
        let mirror = match EpochPirMirror::compile_snapshot(
            &lab.dir,
            cfg,
            LAB_PIR_BUCKET_BITS,
            lab.pir_crs,
            &SeedSource::OsEntropy,
        ) {
            Ok(m) => m,
            Err(e) => return naming_err("EpochPirMirror::compile_snapshot", e),
        };
        compile_ms = ms_since(t);
        lab.mirror = Some(CachedMirror { root_digest: trusted_root.root_digest, mirror });
    }
    let mirror = &lab.mirror.as_ref().expect("compiled").mirror;
    if mirror.directory_root != trusted_root {
        return (500, json!({"error": "cached mirror root differs from the finalized directory root"}));
    }

    let mut client = match EpochPirClient::new(cfg, lab.pir_crs, &SeedSource::OsEntropy) {
        Ok(c) => c,
        Err(e) => return naming_err("EpochPirClient::new", e),
    };
    let t = Instant::now();
    let (pre_gap, pre_rec) = match mirror.prestage_client(&client) {
        Ok(x) => x,
        Err(e) => return naming_err("EpochPirMirror::prestage_client", e),
    };
    let prestage_ms = ms_since(t);

    let mut base = json!({
        "mode": req.kind.label(),
        "name": req.name,
        "name_key_hex": hex(&name_key),
        "directory_root_hex": hex(&trusted_root.root_digest),
        "gap_root_hex": hex(&trusted_root.gap_root),
        "record_root_hex": hex(&trusted_root.record_root),
        "depth": trusted_root.depth,
        "next_free_idx": trusted_root.next_free_idx,
        "epoch": trusted_root.epoch,
        "registered_count": lab.dir.registered_count(),
        "compile_ms": compile_ms,
        "compile_cached": cached,
        "prestage_ms": prestage_ms,
        "pir_profile": "everyday80 (BsgsSubringConfig::everyday80, production)",
        "bucket_bits": LAB_PIR_BUCKET_BITS,
        "gap_row_bytes": mirror.gap_row_bytes,
        "record_row_bytes": mirror.record_row_bytes,
        "gap_table_rows": mirror.gap_params().k,
        "record_table_rows": mirror.record_params().k,
        "offline_dictionary_resistance": mode.has_offline_dictionary_resistance(),
    });

    if tamper {
        let sk_before = client.sk_reads();
        let hook = |resp: &mut BsgsSubringResponse| {
            resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
        };
        let t = Instant::now();
        let res = client.lookup_name_with_tamper(&mirror, &pre_gap, &pre_rec, &trusted_root, &req.name, Some(&hook));
        let pir_ms = ms_since(t);
        let sk_after = client.sk_reads();
        let (result, rejection) = match &res {
            Err(e) => ("rejected", json!(format!("{e:?}"))),
            Ok(ObliviousLookupResult::Found(_)) => ("hit", Value::Null),
            Ok(ObliviousLookupResult::NotFound(_)) => ("gap_miss", Value::Null),
        };
        let fields = json!({
            "result": result,
            "gap_lo_hex": Value::Null,
            "gap_hi_hex": Value::Null,
            "pir_ms": pir_ms,
            "non_existence_verified": false,
            "record": Value::Null,
            "sk_reads": sk_after,
            "tamper": {
                "applied": true,
                "hook": "phase-1 response b_star[0] += 1 mod Q_STREAM",
                "rejected": res.is_err(),
                "rejection": rejection,
                "sk_reads_before": sk_before,
                "sk_reads_after": sk_after,
            },
        });
        merge(&mut base, fields);
        return (200, base);
    }

    // Phase two privately fetches the reader ciphertext with the record.
    let reader = match &mode {
        NamingScopeMode::ScopedPublic { .. } => Some(&*lab.reader_dk),
        _ => None,
    };

    let t = Instant::now();
    let res = client.lookup_mode(&mirror, &pre_gap, &pre_rec, &trusted_root, &mode, reader);
    let pir_ms = ms_since(t);
    let fields = match res {
        Ok(ObliviousLookupResult::Found(r)) => json!({
            "result": "hit",
            "gap_lo_hex": Value::Null,
            "gap_hi_hex": Value::Null,
            "pir_ms": pir_ms,
            "non_existence_verified": false,
            "record": record_summary(&r),
            "sk_reads": client.sk_reads(),
        }),
        Ok(ObliviousLookupResult::NotFound(proof)) => {
            let t = Instant::now();
            let verdict = verify_non_existence_proof(&proof, &trusted_root);
            let nx_ms = ms_since(t);
            json!({
                "result": "gap_miss",
                "gap_lo_hex": hex(&proof.gap_leaf.lo),
                "gap_hi_hex": hex(&proof.gap_leaf.hi),
                "gap_slot_idx": proof.slot_idx,
                "gap_merkle_path_hex": proof.gap_merkle_path.iter().map(|s| hex(s)).collect::<Vec<_>>(),
                "pir_ms": pir_ms,
                "non_existence_verified": verdict.is_ok(),
                "non_existence_error": verdict.err().map(|e| format!("{e:?}")),
                "non_existence_verify_ms": nx_ms,
                "record": Value::Null,
                "sk_reads": client.sk_reads(),
            })
        }
        Err(e) => {
            let mut v = json!({
                "error": format!("EpochPirClient::lookup_mode: {e:?}"),
                "pir_ms": pir_ms,
                "sk_reads": client.sk_reads(),
            });
            merge(&mut v, base);
            return (naming_status(&e), v);
        }
    };
    merge(&mut base, fields);
    (200, base)
}

fn merge(into: &mut Value, from: Value) {
    if let (Value::Object(a), Value::Object(b)) = (into, from) {
        a.extend(b);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::oblivious_naming::derive_name_key;

    /// One test drives the shared lab state in sequence (tests run in parallel otherwise).
    #[test]
    fn register_and_query_all_modes() {
        let (s, v) = handle_register(&json!({"reset": true}));
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["registered_count"], 0);

        // GlobalHandle: prove + verify + apply.
        let (s, v) = handle_register(&json!({"mode": "global_handle", "name": "alice", "include_artifacts": true}));
        assert_eq!(s, 200, "{v}");
        let wire = BASE64.decode(v["proof_b64"].as_str().unwrap()).unwrap();
        assert_eq!(wire.len(), v["proof_bytes"].as_u64().unwrap() as usize);
        assert!(dsig_slab::micro_voleith::MicroVoleithProof::from_bytes(&wire).is_some());
        let io = BASE64.decode(v["public_io_le_b64"].as_str().unwrap()).unwrap();
        assert_eq!(io.len(), 8 * v["public_io_words"].as_u64().unwrap() as usize);
        assert!(v["proof_bytes"].as_u64().unwrap() > 0);
        assert_eq!(v["offline_dictionary_resistance"], false);
        assert_eq!(v["registered_count"], 1);
        let slot_alice = v["slot_idx"].as_u64().unwrap();

        // Duplicate name: refused by the directory.
        let (s, v) = handle_register(&json!({"mode": "global_handle", "name": "alice"}));
        assert_eq!(s, 409, "{v}");

        // ScopedSecret with a generated salt.
        let (s, v) = handle_register(&json!({"mode": "scoped_secret", "name": "drop-box"}));
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["offline_dictionary_resistance"], true);
        assert_eq!(v["proof_bytes"], 0);
        assert!(v.get("proof_b64").is_none());
        let salt = v["scope_secret_hex"].as_str().unwrap().to_string();

        // ScopedPublic.
        let (s, v) = handle_register(&json!({"mode": "scoped_public", "name": "inbox"}));
        assert_eq!(s, 200, "{v}");

        // WebAttested: refused without a receipt, registered with the `web-owner` fixture (a pqtlsn
        // receipt of `alice.test` stating the owner root of `pk_prf = [0x43; 32]`,
        // `owner_cap_commit = [0x44; 32]`).
        let (s, v) = handle_register(&json!({"mode": "web_attested", "name": "alice.test"}));
        assert_eq!(s, 422, "{v}");
        assert!(v["notes"].is_string());
        let fixture = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/");
        let receipt = std::fs::read(format!("{fixture}web-owner.pqtlsn")).unwrap();
        let pins: Vec<String> = std::fs::read_to_string(format!("{fixture}web-owner.pins.hex"))
            .unwrap()
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .map(str::to_string)
            .collect();
        let root = std::fs::read(format!("{fixture}web-owner.root.der")).unwrap();
        let claim = |domain: &str| {
            json!({
                "mode": "web_attested",
                "name": domain,
                "pqtlsn_receipt_b64": BASE64.encode(&receipt),
                "seat_pins_hex": pins,
                "trust_anchors_der_b64": [BASE64.encode(&root)],
                "pk_prf_hex": hex(&[0x43; 32]),
                "owner_cap_commit_hex": hex(&[0x44; 32]),
            })
        };
        let (s, v) = handle_register(&claim("bob.test"));
        assert_eq!(s, 422, "a receipt of alice.test does not attest bob.test: {v}");
        let (s, v) = handle_register(&claim("alice.test"));
        assert_eq!(s, 200, "{v}");
        eprintln!("register web_attested: {v}");

        // The directory read lists every occupied slot by key, and the key of a registered
        // name is the one its registration reported.
        let (s, dir) = super::super::route_waiting("POST", "/v1/lab/naming/directory", b"");
        assert_eq!(s, 200, "{dir}");
        let slots = dir["slots"].as_array().unwrap();
        assert_eq!(slots.len() as u64, dir["registered_count"].as_u64().unwrap());
        assert_eq!(slots.len(), 4);
        let alice_key = derive_name_key("alice").unwrap();
        assert!(slots.iter().any(|e| e["slot_idx"].as_u64() == Some(slot_alice)
            && e["name_key_hex"].as_str() == Some(hex(&alice_key).as_str())));
        assert!(!dir.to_string().contains("\"alice\""));

        // Hit with record decode (through the router).
        let (s, v) = super::super::route_waiting(
            "POST",
            "/v1/lab/naming/pir-query",
            br#"{"mode": "global_handle", "name": "alice"}"#,
        );
        assert_eq!(s, 200, "{v}");
        eprintln!("pir hit: {v}");
        assert_eq!(v["result"], "hit");
        assert_eq!(v["record"]["slot_idx"].as_u64().unwrap(), slot_alice);
        assert_eq!(v["compile_cached"], false);
        assert_eq!(v["route"], "/v1/lab/naming/pir-query");

        // Miss with verified gap proof; the mirror is cached for the same root.
        let (s, v) = handle_pir_query(&json!({"mode": "global_handle", "name": "satoshi"}));
        assert_eq!(s, 200, "{v}");
        eprintln!("pir miss: {v}");
        assert_eq!(v["result"], "gap_miss");
        assert_eq!(v["non_existence_verified"], true);
        assert!(v["gap_lo_hex"].is_string());
        assert_eq!(v["gap_merkle_path_hex"].as_array().unwrap().len(), LAB_DIR_DEPTH);
        assert_eq!(v["compile_cached"], true);
        assert_eq!(v["compile_ms"], 0.0);

        // Scoped modes resolve; a wrong salt is a gap miss.
        let (s, v) = handle_pir_query(&json!({"mode": "scoped_secret", "name": "drop-box", "scope_secret_hex": salt}));
        assert_eq!((s, v["result"].as_str()), (200, Some("hit")), "{v}");
        let wrong = "ee".repeat(32);
        let (s, v) = handle_pir_query(&json!({"mode": "scoped_secret", "name": "drop-box", "scope_secret_hex": wrong}));
        assert_eq!((s, v["result"].as_str()), (200, Some("gap_miss")), "{v}");
        let (s, v) = handle_pir_query(&json!({"mode": "scoped_public", "name": "inbox"}));
        assert_eq!((s, v["result"].as_str()), (200, Some("hit")), "{v}");
        let (s, v) = handle_pir_query(&json!({"mode": "web_attested", "name": "alice.test"}));
        assert_eq!((s, v["result"].as_str()), (200, Some("hit")), "{v}");

        // Tampered mirror response: rejected before any secret-key read.
        let (s, v) = handle_pir_query(&json!({"mode": "global_handle", "name": "alice", "tamper": true}));
        assert_eq!(s, 200, "{v}");
        eprintln!("pir tamper: {v}");
        assert_eq!(v["result"], "rejected");
        assert_eq!(v["tamper"]["rejected"], true);
        assert_eq!(v["tamper"]["sk_reads_before"], v["tamper"]["sk_reads_after"]);

        // Cap: fill to the limit, then 409.
        let count = v["registered_count"].as_u64().unwrap() as usize;
        for i in count..MAX_LAB_REGISTRATIONS {
            let (s, v) = handle_register(&json!({"mode": "scoped_secret", "name": format!("fill-{i}")}));
            assert_eq!(s, 200, "{v}");
        }
        let (s, v) = handle_register(&json!({"mode": "scoped_secret", "name": "one-too-many"}));
        assert_eq!(s, 409, "{v}");
        let (s, v) = handle_register(&json!({"action": "reset"}));
        assert_eq!((s, v["registered_count"].as_u64()), (200, Some(0)), "{v}");
    }

    #[test]
    fn rejects_bad_requests() {
        assert_eq!(handle_register(&json!({"mode": "nope", "name": "alice"})).0, 400);
        assert_eq!(handle_register(&json!({"name": "alice"})).0, 400);
        assert_eq!(handle_register(&json!({"mode": "global_handle"})).0, 400);
        assert_eq!(handle_register(&json!({"mode": "global_handle", "name": "Bad_Name"})).0, 400);
        assert_eq!(handle_register(&json!({"mode": "scoped_secret", "name": "abc", "scope_secret_hex": "zz"})).0, 400);
        assert_eq!(handle_pir_query(&json!({"mode": "scoped_secret", "name": "abc"})).0, 400);
        assert_eq!(handle_pir_query(&json!({"mode": "scoped_public", "name": "abc", "tamper": true})).0, 400);
        let (s, _) = super::super::route_waiting("POST", "/v1/lab/naming/register", br#"{"mode": 3}"#);
        assert_eq!(s, 400);
    }
}
