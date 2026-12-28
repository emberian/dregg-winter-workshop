// SPDX-License-Identifier: AGPL-3.0-or-later
//! Experimental local responders. All snapshot and approval data comes from
//! GetNames at the certified tip. A caller cannot supply a board approval.
//!
//! # Isolated test deployment
//!
//! Bind the wallet listener to loopback, set a nonempty role auth token
//! and set `SSQ_NAMES_V2=enabled`. Use fresh test keys only. This does
//! not enable the experimental TOPRF on an external interface.
//! Keep the directory under the role WAL private. Provision one seat per
//! process. The host supplies its own exclusively held scheduled-release
//! seat to [`crate::net::spawn_daemon_with_release_seat`]. Preserve its WAL
//! and checkpoint when restarting. A test blind seat needs `seat.bin`
//! from `ToprfSeat::export_private`, `rate.json` decoded by [`PrivateSeat`]
//! and a pre-created append-only `spent.bin` in `names-v2/`. Put
//! `ToprfPublicParams::to_bytes()` in `params.bin` and its 50-byte
//! commitment in `committee.pin`. Never reset
//! the ticket log under an existing issuer. Do not retain master seeds.
//! The seat and committee files are those of the rank-twelve function
//! (`DRGSEC04`, `DRGVK004`); tickets keep their format (`RT03`). Store the
//! public issuer pin in rate.json. Each spent record is a u32 little-endian
//! length and a bound token.
//!
//! # Wire protocol
//!
//! Scoped registrations carry the opening after the owner signature and
//! omit attestation. A global lease has the hex GlobalToken authorization of
//! the registration statement as its attestation, and is paid from an account
//! of this ledger by the `lease_payment` in the operation. The same operation
//! goes in by L1's queue in the parts of oblivious_naming::forced::upload.
//!
//! For a web operation publish the lowercase hex challenge in the public
//! profile. For github.com use bio and for bsky.network use description.
//! A domain serves the challenge field at /.well-known/dregg/<handle>.json.
//! The attestation string holds WebProof JSON. Encode the TLS transcript
//! and the Mode E opening proof in standard padded base64. By default
//! the transcript is the ZTS1 encoding of a selectively disclosed exchange.
//! A deployment with public_profile_roots instead requires an authenticated
//! pqtlsn-receipt/6. Its response is fully public. Use only public profiles.
//! A claim supplies the same evidence and opens the sender policy only at
//! redemption. Relay and certificate policy lifetimes are deployment terms.
//! The sender must use a fresh independent salt for every lock.
//!
//! A sender choosing expires_at keeps the gift seed. From that slot the
//! sender can submit Refund with the tag and original discovery record if
//! no approval was issued. Old invoices without a deadline remain valid.
//! POST ask/<snapshot>/register once with the evaluation key, then
//! ask/<snapshot>/<hex reader id>/<ordinal> with selections only, in
//! order starting at zero. A new snapshot requires a new registration.
//! POST ask/<snapshot>/opening with a raw key for a public Merkle answer.
//! This last method reveals the lookup key to the mirror.
//!
//! * POST a [`crate::names::v2::Op`] as JSON to `/names/v2/submit`.
//!   Sign the setup using the manifest authority.
//! * Check the account that GET `/names` returns under a certified header.
//!   Only then open the directory against it ([`crate::names::v2::Pins::read`]).
//!   The snapshot of GET `/names/v2/snapshot` is of that directory where its
//!   state is the one in the account.
//! * Both clients send one binary request for the gap, header and padded
//!   sidecar tables to POST `/names/v2/ask/<snapshot>`. The native aliases
//!   are `tables` and `query/<snapshot>`. The client consumes the pending
//!   verifier once, including on a rejected response. The verified reply
//!   includes the sidecar. No request carries a record or blob digest.
//! * GET `toprf` returns the public committee. POST a metered request to
//!   `toprf/<toprfKeyCommit>/<dirStateCommit>` at each seat. All path digests are hex.
//! * GET `escrow/<tag>` for the lock JSON (including the encrypted
//!   seed). GET `approval/<nullifier>` for the raw approval digest.
//!   These lookups disclose their identifiers to the serving node.
//! * POST the raw ML-DSA-65 ledger signature to `release/<nullifier>`.
//!   The attester checks finalized state and signs the 32 bytes named by
//!   `approvalDigests[nullifier]` under `APPROVAL_CTX`. The seat pins its
//!   ledger key at provision. It rechecks the threshold TLS exchange and
//!   the public profile challenge against the certified request.
//!   The reply is a [`Share`] sealed for the claimant. A complaint at
//!   `blame/<nullifier>` discloses the ephemeral key to this test server.
//! * POST a [`crate::book::custody::Request`] as JSON to `/custody`.
//!   Keep the returned opening for the next turn and check the committed
//!   account state. Only SOL transfers and the configured policy are supported.
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::Path;
use std::sync::Arc;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use oblivious_naming::remote::compact::CompactServer;
use oblivious_naming::vpir::VpirSnapshot;
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::*;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use super::{Mutex, lock};
use crate::names::v2::{Approval, Hash, Lock, Setup, bytes, err};

struct Mirror {
    pins: Hash,
    native: CompactServer,
    openings: oblivious_naming::vpir::Openings,
    readers: std::collections::VecDeque<([u8; 16], oblivious_naming::remote::active::Registered)>,
}

impl Mirror {
    fn build(v: &Value, setup: &Setup) -> Result<Self, String> {
        let scope = field(v, "scope")?;
        let state = field(v, "dirStateCommit")?;
        let rows = v["records"].as_array().ok_or("no records")?.iter().map(|e| {
            hex::decode(e.as_str().ok_or("not a record")?).map_err(err)
        }).collect::<Result<Vec<_>, String>>()?;
        let data = VpirSnapshot::from_account(scope, &field(v, "preimage")?, rows).map_err(err)?;
        if data.dir_state_commit().map_err(err)? != state { return Err("wrong directory state".into()); }
        let native = CompactServer::from_snapshot(&data, setup.committee()?.as_ref()).map_err(err)?;
        let pins = sha256(&native.descriptor);
        if pins != snapshot(v)? { return Err("mirror disagrees with the certified snapshot".into()); }
        let openings = data.into_openings().map_err(err)?;
        Ok(Self { pins, native, openings, readers: Default::default() })
    }

    fn answer(&mut self, suffix: &str, body: &[u8]) -> Result<Vec<u8>, String> {
        let (digest, route) = suffix.split_once('/').map_or((suffix, None), |(d, r)| (d, Some(r)));
        if bytes::<32>(digest)? != self.pins { return Err("stale snapshot".into()); }
        match route {
            None => self.native.answer(body).map_err(err),
            Some("opening") => self.openings.answer(body.try_into().map_err(|_| "expected a lookup key")?).map_err(err),
            Some("register") => {
                let id = super::id_of(&self.pins, body);
                if self.readers.iter().any(|(old, _)| *old == id) { return Err("key already registered".into()); }
                let reader = self.native.register(body).map_err(err)?;
                if self.readers.len() == super::READERS { self.readers.pop_front(); }
                self.readers.push_back((id, reader));
                Ok(id.to_vec())
            }
            Some(route) => {
                let (id, ordinal) = route.split_once('/').ok_or("missing query number")?;
                let id = bytes::<16>(id)?;
                let (_, reader) = self.readers.iter_mut().find(|(old, _)| *old == id).ok_or("unknown reader")?;
                if ordinal != reader.ordinal().to_string() { return Err("out of order query".into()); }
                reader.answer(body).map_err(err)
            }
        }
    }
}

/// Read-only cached descriptor and stateless 3-table vPIR mirror for public
/// `GET /names/v2/snapshot` and `POST /names/v2/ask/<64-hex>` routes on any
/// node (including `light-client`, which has no private blind seat in `Local`).
/// Never serves cleartext `/opening` or stateful reader sessions.
#[derive(Default)]
pub struct PublicMirror {
    descriptor: Mutex<Option<(Hash, Vec<u8>)>>,
    mirror: Mutex<Option<Arc<(Hash, CompactServer)>>>,
    work: Mutex<()>,
}

impl PublicMirror {
    pub fn cached_snapshot(&self, v: &Value) -> bool {
        snapshot(v).ok().is_some_and(|pins| {
            lock(&self.descriptor).as_ref().is_some_and(|(h, _)| *h == pins)
                || lock(&self.mirror).as_ref().is_some_and(|m| m.0 == pins)
        })
    }

    pub fn cached_mirror(&self, v: &Value) -> bool {
        snapshot(v).ok().is_some_and(|pins| lock(&self.mirror).as_ref().is_some_and(|m| m.0 == pins))
    }

    pub fn snapshot(&self, v: &Value) -> Result<Vec<u8>, String> {
        let pins = snapshot(v)?;
        if let Some((_, bytes)) = lock(&self.descriptor).as_ref().filter(|(h, _)| *h == pins) {
            return Ok(bytes.clone());
        }
        if let Some(m) = lock(&self.mirror).as_ref().filter(|m| m.0 == pins) {
            let bytes = m.1.descriptor.clone();
            *lock(&self.descriptor) = Some((pins, bytes.clone()));
            return Ok(bytes);
        }
        let _one = lock(&self.work);
        if let Some((_, bytes)) = lock(&self.descriptor).as_ref().filter(|(h, _)| *h == pins) {
            return Ok(bytes.clone());
        }
        if let Some(m) = lock(&self.mirror).as_ref().filter(|m| m.0 == pins) {
            let bytes = m.1.descriptor.clone();
            *lock(&self.descriptor) = Some((pins, bytes.clone()));
            return Ok(bytes);
        }
        let scope = field(v, "scope")?;
        let state = field(v, "dirStateCommit")?;
        let preimage = field(v, "preimage")?;
        let setup: Setup = serde_json::from_value(v["setup"].clone()).map_err(err)?;
        let rows = v["records"]
            .as_array()
            .ok_or("no records")?
            .iter()
            .map(|e| hex::decode(e.as_str().ok_or("not a record")?).map_err(err))
            .collect::<Result<Vec<_>, String>>()?;
        let described = CompactServer::describe(scope, &preimage, setup.committee()?.as_ref(), &rows).map_err(err)?;
        if described.state != state || sha256(&described.descriptor) != pins {
            return Err("mirror disagrees with the certified snapshot".into());
        }
        *lock(&self.descriptor) = Some((pins, described.descriptor.clone()));
        Ok(described.descriptor)
    }

    pub fn ask(&self, v: &Value, digest: &str, body: &[u8]) -> Result<Vec<u8>, super::No> {
        let asked = bytes::<32>(digest).map_err(super::No::Bad)?;
        let pins = snapshot(v).map_err(super::No::Bad)?;
        if asked != pins {
            return Err(super::No::Again);
        }
        let server = if let Some(m) = lock(&self.mirror).as_ref().filter(|m| m.0 == pins) {
            m.clone()
        } else {
            let _one = lock(&self.work);
            if let Some(m) = lock(&self.mirror).as_ref().filter(|m| m.0 == pins) {
                m.clone()
            } else {
                let setup: Setup = serde_json::from_value(v["setup"].clone()).map_err(|e| super::No::Bad(err(e)))?;
                let built = Mirror::build(v, &setup).map_err(super::No::Bad)?;
                *lock(&self.descriptor) = Some((built.pins, built.native.descriptor.clone()));
                let entry = Arc::new((built.pins, built.native));
                *lock(&self.mirror) = Some(entry.clone());
                entry
            }
        };
        server.1.answer(body).map_err(|e| super::No::Bad(err(e)))
    }
}

fn field<const N: usize>(v: &Value, key: &str) -> Result<[u8; N], String> {
    bytes(v[key].as_str().ok_or("missing digest")?)
}

fn snapshot(v: &Value) -> Result<Hash, String> {
    field(v, "snapshot")
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrivateSeat {
    /// RateIssuer::issuer_pin(), the public verification key commitment.
    issuer: Hash,
    /// Allowed seats. Each signed grant selects a threshold subset.
    quorum: Vec<u16>,
    #[serde(default)]
    paywords: Vec<(Hash, Hash, u64)>,
}

struct BlindSeat {
    seat: ToprfSeat,
    params: ToprfPublicParams,
    quorum: Vec<u16>,
    meter: RateTokenAdmission,
    spent: Option<File>,
    pending: std::collections::VecDeque<Hash>,
}

impl BlindSeat {
    /// The issuer enrolls the chains and provisions an *existing* empty log.
    /// Never replace a missing or damaged log with a fresh allowance.
    fn open(dir: &Path, params: ToprfPublicParams) -> Result<Self, String> {
        let cfg: PrivateSeat = serde_json::from_slice(&fs::read(dir.join("rate.json")).map_err(err)?).map_err(err)?;
        if cfg.issuer == [0; 32] { return Err("empty ticket issuer pin".into()); }
        let mut private = fs::read(dir.join("seat.bin")).map_err(err)?;
        let seat = ToprfSeat::from_private(&params, &private);
        private.fill(0);
        let seat = seat.ok_or("seat does not match the committed key")?;
        params.quorum(&cfg.quorum).map_err(err)?;
        if !cfg.quorum.contains(&seat.seat_id()) { return Err("seat outside configured quorum".into()); }
        let mut meter = RateTokenAdmission::new(params.epoch(), cfg.issuer);
        let mut ids = std::collections::BTreeSet::new();
        for (id, tip, n) in cfg.paywords {
            if n == 0 || !ids.insert(id) { return Err("invalid PayWord enrollment".into()); }
            meter.enroll_payword_chain(id, tip, n);
        }
        let mut spent = File::options().read(true).append(true).open(dir.join("spent.bin")).map_err(err)?;
        spent.try_lock().map_err(err)?;
        let mut size = [0; 4];
        while spent.read(&mut size[..1]).map_err(err)? != 0 {
            spent.read_exact(&mut size[1..]).map_err(err)?;
            let len = u32::from_le_bytes(size) as usize;
            if len == 0 || len > BoundRateToken::MAX_BYTES { return Err("invalid ticket length".into()); }
            let mut b = vec![0; len];
            spent.read_exact(&mut b).map_err(err)?;
            let token = BoundRateToken::from_bytes(&b).ok_or("invalid ticket log")?;
            let seats = token.seats();
            if seats.len() < usize::from(params.threshold()) || seats.iter().any(|s| !cfg.quorum.contains(s)) {
                return Err("ticket log has another seat set".into());
            }
            meter.restore(&token, seat.seat_id(), &seats).map_err(err)?;
        }
        Ok(Self { seat, params, quorum: cfg.quorum, meter, spent: Some(spent), pending: Default::default() })
    }

    fn evaluate(&mut self, b: &[u8]) -> Result<Vec<u8>, String> {
        let req = ToprfBlindRequest::from_bytes(b).ok_or("bad blind request")?;
        if self.spent.is_none() { return Err("reopen the ticket log".into()); }
        let seats = req.rate_token.seats();
        if seats.iter().any(|s| !self.quorum.contains(s)) { return Err("seat outside configured quorum".into()); }
        let share = self.seat.evaluate_metered(&self.params, &req, &seats, &mut self.meter, |token| {
            // A failed or partial write fences this responder until restart.
            let failed = ToprfError::RateLimitRejected("ticket log unavailable");
            let mut file = self.spent.take().ok_or_else(|| failed.clone())?;
            let token = token.to_bytes();
            let size = (token.len() as u32).to_le_bytes();
            file.write_all(&size).and_then(|_| file.write_all(&token))
                .and_then(|_| file.sync_all()).map_err(|_| failed)?;
            self.spent = Some(file);
            Ok(())
        }).map_err(err)?;
        let wire = share.to_bytes();
        if self.pending.len() == 256 { self.pending.pop_front(); }
        self.pending.push_back(sha256(&wire));
        Ok(wire)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Share {
    pub seat: u32,
    pub commitment: String,
    pub pk_digest: Hash,
    pub kem: String,
    pub siv: Hash,
    pub body: String,
    pub signature: String,
}

impl Share {
    pub fn open(&self, r: &ModeEClaimRequest) -> Result<ModeESealedShare, String> {
        Ok(ModeESealedShare {
            commitment_56: bytes(&self.commitment)?, seat_mldsa_pk_digest: self.pk_digest,
            seat: self.seat, slot_tag: r.slot_tag, claim_policy_commit: r.claim_policy_commit,
            claim_nullifier: r.claim_nullifier, ek_r: r.ek_r, kem_ct: bytes(&self.kem)?, siv: self.siv,
            body: hex::decode(&self.body).map_err(err)?, signature: hex::decode(&self.signature).map_err(err)?,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Complaint { key: String, share: Share }

pub struct Local {
    provision: Option<(Hash, [u8; 50])>,
    // Serialize admission before collecting a proof body. Otherwise the
    // transport can buffer a full frame for every connection to one seat.
    pub(crate) evaluation: std::sync::Arc<tokio::sync::Semaphore>,
    dir: std::path::PathBuf,
    mirror: Mutex<Option<Mirror>>,
    blind: Mutex<Option<BlindSeat>>,
    release: Mutex<Option<SilentPreOnboardSeat>>,
}

impl Local {
    pub fn new(dir: &Path, seat: Option<SilentPreOnboardSeat>) -> Self {
        Self { provision: None, evaluation: std::sync::Arc::new(tokio::sync::Semaphore::new(1)), dir: dir.to_owned(), mirror: Mutex::default(), blind: Mutex::default(), release: Mutex::new(seat) }
    }

    /// Verify the private subshares and replay the exclusively locked log
    /// before starting the listener. The certified account must independently
    /// name this same committee on every subsequent request.
    pub(crate) fn provisioned(dir: &Path, scope: Hash, seat: Option<SilentPreOnboardSeat>) -> Result<Self, String> {
        let pin: [u8; 50] = fs::read(dir.join("committee.pin")).map_err(err)?.try_into()
            .map_err(|_| "wrong committee pin length")?;
        let params = ToprfPublicParams::from_pinned_bytes(&fs::read(dir.join("params.bin")).map_err(err)?, &pin)
            .ok_or("invalid provisioned committee")?;
        if params.threshold() < 2 { return Err("a provisioned directory needs multiple seats".into()); }
        let blind = BlindSeat::open(dir, params)?;
        let mut local = Self::new(dir, seat);
        local.provision = Some((scope, pin));
        local.blind = Mutex::new(Some(blind));
        Ok(local)
    }

    /// GetNames reads a single certified view: the directory's state and committee have to be the ones that the account in it commits to.
    pub(crate) fn check_view(&self, view: &Value) -> Result<(), String> {
        let Some((scope, pin)) = self.provision else { return Ok(()) };
        if view["account"].is_null() { return Err("missing directory opening".into()); }
        // A commitment here is of 32 bytes, and the ledger's field for one is of 50.
        let mut state = [0; 50];
        state[..32].copy_from_slice(&field::<32>(&view["account"], "commitment_hex")?);
        let pins = crate::names::v2::Pins::read(view, &scope, &state)?;
        if pins.committee != pin { return Err("another directory committee".into()); }
        Ok(())
    }

    pub fn cached(&self, v: &Value) -> bool {
        lock(&self.mirror).as_ref().is_some_and(|m| snapshot(v) == Ok(m.pins))
    }

    fn mode_e(&self, v: &Value, setup: &Setup, path: &str, body: &[u8]) -> Result<Vec<u8>, String> {
        let (op, id) = path.split_once('/').ok_or("missing claim id")?;
        let nf: Hash = bytes(id)?;
        let claims: Vec<Approval> = serde_json::from_value(v["approved"].clone()).map_err(err)?;
        let claim = claims.into_iter().find(|c| c.nf == nf).ok_or("no such outstanding certified approval")?;
        let req = claim.request()?;
        let verifier = claim.verifier(&field(v, "scope")?, setup)?;
        let seat_of = |member| setup.schedules.iter().find_map(|s| {
            let c = decode_schedule_commitment_56(&bytes(&s.commitment).ok()?);
            (c.member == member).then_some((c, hex::decode(&s.auth_pk).ok()?))
        }).ok_or("seat not in this schedule");
        if op == "blame" {
            let report: Complaint = serde_json::from_slice(body).map_err(err)?;
            let share = report.share.open(&req)?;
            let (commit, vk) = seat_of(share.seat)?;
            let result = ModeEBlameJudge::verify_blame(&bytes(&report.key)?, &req.ek_r, req.slot_tag, &req.claim_policy_commit, &commit, &vk, &share);
            return Ok(match result {
                BlameVerdict::ValidShare(_) => json!({"valid": true}),
                BlameVerdict::ConvictedSeat { seat } => json!({"convicted": seat}),
                BlameVerdict::InvalidComplaint => json!({"invalid": true}),
            }.to_string().into_bytes());
        }
        if op != "release" || body.len() != dsig_realcrypto::mldsa65::SIG_BYTES {
            return Err("expected the ledger ML-DSA-65 approval signature".into());
        }
        // Reconstruct the matching lock and approval from the certified view.
        // No part of the request body selects the lock or the recipient.
        let locks: Vec<Lock> = serde_json::from_value(v["locks"].clone()).map_err(err)?;
        let escrow = locks.into_iter().find(|l| bytes::<41>(&l.tag).ok() == Some(req.slot_tag.encode()))
            .ok_or("missing certified escrow")?;
        let mut board = PreOnboardIncarnationBoard::default();
        board.lock_escrow(escrow.gate, escrow.incarnation, escrow.anchor()?, escrow.refund_terms()?).map_err(err)?;
        board.approve_claim(req, &verifier).map_err(err)?;
        let cert = board.approved_certificate(&nf, body).map_err(err)?;
        let mut guard = lock(&self.release);
        let seat = guard.as_mut().ok_or("no release seat")?;
        let (commit, pk) = seat_of(seat.member())?;
        if seat.commitment() != commit || pk != seat.auth_pk_bytes() { return Err("another schedule".into()); }
        let s = seat.seal_mode_e_release(&cert, &verifier, &mut XofRng::from_os().map_err(err)?).map_err(err)?;
        serde_json::to_vec(&Share {
            seat: s.seat, commitment: hex::encode(s.commitment_56), pk_digest: s.seat_mldsa_pk_digest,
            kem: hex::encode(s.kem_ct), siv: s.siv, body: hex::encode(s.body), signature: hex::encode(s.signature),
        }).map_err(err)
    }

    pub(crate) fn public_blind(&self, id: u16, pin: &[u8], frame: &[u8]) -> Result<Vec<u8>, String> {
        let mut guard = lock(&self.blind);
        let s = guard.as_mut().ok_or("missing directory seat")?;
        if s.seat.seat_id() != id || s.params.key_commit() != pin { return Err("different seat or committee".into()); }
        if frame.starts_with(b"DRGISS04") {
            let digest = sha256(s.seat.issued_share(frame).ok_or("missing share")?);
            let i = s.pending.iter().position(|x| x == &digest).ok_or("no pending evaluation")?;
            s.pending.remove(i);
            s.seat.certify(&s.params, frame).map_err(err)
        } else if frame.len() <= MAX_REQUEST_BYTES { s.evaluate(frame) }
        else { Err("oversized evaluation".into()) }
    }

    pub(crate) fn serve(&self, v: &Value, path: &str, body: &[u8]) -> Result<Vec<u8>, String> {
        if let Some(id) = path.strip_prefix("escrow/") {
            let tag = bytes::<41>(id)?;
            let locks: Vec<Lock> = serde_json::from_value(v["locks"].clone()).map_err(err)?;
            let escrow = locks.into_iter().find(|l| bytes::<41>(&l.tag).ok() == Some(tag)).ok_or("no such escrow")?;
            return serde_json::to_vec(&escrow).map_err(err);
        }
        if let Some(id) = path.strip_prefix("approval/") {
            let nf = bytes::<32>(id)?;
            let value = v["approvalDigests"][hex::encode(nf)].as_str().ok_or("no such approval")?;
            return Ok(bytes::<32>(value)?.to_vec());
        }
        if path.starts_with("release/") || path.starts_with("blame/") {
            let setup: Setup = serde_json::from_value(v["setup"].clone()).map_err(err)?;
            return self.mode_e(v, &setup, path, body);
        }
        if path == "toprf" || path.starts_with("toprf/") {
            let committee = field(v, "toprfKeyCommit")?;
            if let Some((_, pin)) = self.provision {
                if committee != pin { return Err("another TOPRF epoch".into()); }
                if path == "toprf" {
                    return Ok(lock(&self.blind).as_ref().ok_or("missing seat")?.params.to_bytes());
                }
            } else if path == "toprf" {
                let setup: Setup = serde_json::from_value(v["setup"].clone()).map_err(err)?;
                let params = setup.committee()?.ok_or("no committee")?;
                if *params.key_commit() != committee { return Err("uncommitted committee".into()); }
                return Ok(params.to_bytes());
            }
            let pin = path.strip_prefix("toprf/").ok_or("missing commitment")?;
            let pin = if self.provision.is_some() {
                let (pin, state) = pin.split_once('/').ok_or("missing directory pin")?;
                if bytes::<50>(state)? != field(v, "dirStateCommit")? { return Err("stale directory".into()); }
                pin
            } else { pin };
            if bytes::<50>(pin)? != committee { return Err("wrong TOPRF commitment".into()); }
            let mut blind = lock(&self.blind);
            if blind.is_none() {
                let setup: Setup = serde_json::from_value(v["setup"].clone()).map_err(err)?;
                let params = setup.committee()?.ok_or("no committee")?;
                if *params.key_commit() != committee { return Err("uncommitted committee".into()); }
                *blind = Some(BlindSeat::open(&self.dir, params)?);
            }
            let seat = blind.as_mut().ok_or("missing seat")?;
            if *seat.params.key_commit() != committee { return Err("another TOPRF epoch".into()); }
            return seat.evaluate(body);
        }
        let mut guard = lock(&self.mirror);
        let pins = snapshot(v)?;
        if guard.as_ref().is_none_or(|m| m.pins != pins) {
            let setup = serde_json::from_value(v["setup"].clone()).map_err(err)?;
            *guard = Some(Mirror::build(v, &setup)?);
        }
        let m = guard.as_mut().unwrap();
        match path {
            "snapshot" | "tables" => Ok(m.native.descriptor.clone()),
            _ => {
                let (kind, digest) = path.split_once('/').ok_or("missing digest")?;
                match kind {
                    "ask" | "query" => m.answer(digest, body),
                    _ => Err("unknown or stale snapshot".into()),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer as _, SigningKey};
    use oblivious_naming::living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot};
    use oblivious_naming::remote::active::Records;
    use oblivious_naming::vpir::{COMPACT_RECORD_ROW_BYTES, CompactRecordHeaderRow, seal_living_record};

    #[test]
    fn public_mirror_serves_certified_snapshot_and_stateless_vpir_and_flags_stale_digest() {
        let scope = [0x42u8; 32];
        let auth_sk = SigningKey::from_bytes(&[0x11u8; 32]);
        let authority = auth_sk.verifying_key().to_bytes();
        let setup = Setup {
            lease: None,
            authority,
            web: None,
            toprf_key_commit: hex::encode([0u8; 50]),
            params: String::new(),
            threshold: 0,
            schedules: vec![],
        };
        let sig = hex::encode(auth_sk.sign(&setup.message(&scope)).to_bytes());
        let cfg = crate::names::v2::Op::Configure { setup, signature: sig }.encode();

        let genesis = panzk_zkvm::solana_squared::oblivious_directory_account::Directory::genesis([0; 50], panzk_zkvm::solana_squared::oblivious_directory_account::FORCE_WINDOW);
        let mut state = crate::names::v2::State::genesis(genesis);
        state.apply(&scope, &authority, 1, &cfg, crate::names::v2::Came::Batch, &mut vec![]).unwrap();

        let owner_sk = ml_dsa::ExpandedSigningKey::<ml_dsa::MlDsa44>::from_seed(&ml_dsa::Seed::from([0x22u8; 32]));
        let owner_pk = owner_sk.verifying_key().encode();
        let pin = oblivious_naming::principal_pin(&owner_pk);
        let loc = NameLocator::ScopedPublic { owner_root: pin, path: "alice".into() };
        let (name_key, enc_key) = loc.derive_zero_committee_keys().unwrap();
        let living = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: pin,
            edge_label: None,
            slots: vec![
                RoutedCapSlot::ExternalChainVoucher { chain_id: 501, scheme_tag: 1, external_addr: [0xaa; 32], vk_digest: [0; 32] },
                RoutedCapSlot::ExternalChainVoucher { chain_id: 501, scheme_tag: 2, external_addr: [0xbb; 32], vk_digest: [0; 32] },
            ],
        };
        let sealed = seal_living_record(&enc_key, &scope, &name_key, loc.mode_tag(), 0, 500, &living, [0x33u8; 24]).unwrap();
        // Under a public scope the owner's one signature is on the statement that the directory's program checks.
        let stmt = crate::names::v2::locator_message(&scope, &[0; 50], &sealed).unwrap();
        let mldsa_sig = owner_sk.sign_deterministic(&stmt, panzk_zkvm::solana_squared::oblivious_directory_account::SPUB_REGISTER_CONTEXT).unwrap().encode();
        let mut wire_sig = Vec::new();
        wire_sig.extend_from_slice(&owner_pk);
        wire_sig.extend_from_slice(&mldsa_sig);
        wire_sig.extend_from_slice(&loc.scope_opening().unwrap().prove(&stmt));
        let reg = serde_json::from_value::<crate::names::v2::Op>(json!({
            "op": "register",
            "record": hex::encode(&sealed),
            "signature": hex::encode(&wire_sig),
            "attestation": null,
        }))
        .unwrap()
        .encode();
        state.apply(&scope, &authority, 1, &reg, crate::names::v2::Came::Batch, &mut vec![]).unwrap();

        let v2_meta = state.metadata(&scope, true).unwrap();
        let snap_hex = v2_meta["snapshot"].as_str().unwrap().to_owned();
        let mirror = PublicMirror::default();
        assert!(!mirror.cached_snapshot(&v2_meta));
        let desc = mirror.snapshot(&v2_meta).unwrap();
        assert_eq!(hex::encode(sha256(&desc)), snap_hex);
        assert!(mirror.cached_snapshot(&v2_meta));
        // Second call hits the cache even without `records`/`setup` (metadata(false)).
        let light_meta = state.metadata(&scope, false).unwrap();
        assert_eq!(mirror.snapshot(&light_meta).unwrap(), desc);

        // Stateless 3-table vPIR query resolves the sealed living record.
        let records = Records::read(&desc, &bytes::<32>(&snap_hex).unwrap(), &scope).unwrap();
        let (query, pending) = records.ask(&name_key, &[0x44u8; 32]).unwrap();
        let reply = mirror.ask(&v2_meta, &snap_hex, &query).unwrap();
        assert!(mirror.cached_mirror(&light_meta));
        let raw = pending.finish(&reply).unwrap().unwrap();
        let (hdr, blob) = raw.split_at(COMPACT_RECORD_ROW_BYTES);
        let opened = CompactRecordHeaderRow::from_bytes(hdr).unwrap().open_living(blob, &enc_key, &scope).unwrap();
        assert_eq!(opened, living);

        // Stale snapshot digest returns `No::Again` (HTTP 409) for automatic browser retry.
        assert_eq!(mirror.ask(&v2_meta, &"00".repeat(32), &query), Err(crate::names_desk::No::Again));
        // Malformed digest returns `No::Bad` (HTTP 400).
        assert!(matches!(mirror.ask(&v2_meta, "not-hex", &query), Err(crate::names_desk::No::Bad(_))));
    }
}
