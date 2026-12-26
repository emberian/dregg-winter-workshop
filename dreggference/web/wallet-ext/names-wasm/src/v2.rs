// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-use v2 reader. Keep the blind, locator keys and pending PIR inside WASM.
//! All u64s crossing JSON use decimal strings. A snapshot pin comes from the
//! caller, independently of the party supplying the snapshot and the replies.
use super::{Answer, bytes};
use oblivious_naming::{
    ledger,
    living::{LivingPrincipalRecord, MAX_LIVING_RECORD_BYTES, NameLocator, RoutedCapSlot, SealedLivingRecord},
    remote::active::{Asked, Records},
    toprf::{RateToken, ToprfBlindState, ToprfClient, ToprfPublicParams, ToprfSeatShare},
    vpir::{
        COMPACT_RECORD_ROW_BYTES, CapabilityBlobStore, CompactRecordHeaderRow, ROW_FLAG_HAS_BLOB, ROW_FLAG_LIVING_RECORD,
        open_living_record_from_header_row, pack_living_record_header_row,
    },
};
use serde::Deserialize;
use serde_json::{Value, json};
use zeroize::{Zeroize, Zeroizing};

const BAD: &str = "The naming data does not check.";
const ORDER: &str = "Start a new name lookup.";

#[derive(Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub(super) enum Locator {
    ScopedSecret { salt: String, path: String },
    ScopedPublic { owner: String, path: String },
    GlobalHandle { handle: String },
    WebAttested { origin: String, handle: String },
}

impl Locator {
    fn parse(self) -> Result<NameLocator, String> {
        let loc = match self {
            Self::ScopedSecret { salt, path } => {
                NameLocator::ScopedSecret { salt256: bytes("salt", &Zeroizing::new(salt))?, path }
            }
            Self::ScopedPublic { owner, path } => NameLocator::ScopedPublic { owner_root: bytes("owner", &owner)?, path },
            Self::GlobalHandle { handle } => NameLocator::GlobalHandle { handle },
            Self::WebAttested { origin, handle } => NameLocator::WebAttested { origin, handle },
        };
        loc.validate().map_err(|_| "Invalid name or path.")?;
        Ok(loc)
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
pub(super) enum Call {
    Begin {
        locator: Locator,
        instance: String,
        route: Option<String>,
        pin: Option<String>,
        committee: Option<String>,
        token: Option<String>,
        random: String,
    },
    Unblind,
    Seal {
        slot: String,
        expiry: String,
        nonce: String,
    },
    Open,
    Ask {
        random: String,
    },
    Finish,
    Cancel,
}

struct Target {
    mode: u8,
    scope: [u8; 32],
    owner: Option<[u8; 32]>,
    route: Option<String>,
    epoch: u64,
}

struct Ready {
    target: Target,
    name_key: [u8; 50],
    key: Zeroizing<[u8; 32]>,
}

enum Step {
    Blind(Target, ToprfPublicParams, ToprfBlindState),
    Ready(Ready),
    Asked(Ready, Asked),
}

#[derive(Default)]
pub(super) struct Reader {
    step: Option<Box<Step>>,
    records: Option<Records>,
}

fn status(step: &str, blob: Vec<u8>) -> Answer {
    (json!({ "step": step }), blob)
}

impl Reader {
    pub(super) fn call(&mut self, call: Call, blob: &[u8]) -> Result<Answer, String> {
        let mut turn = std::mem::take(self);
        let result = turn.advance(call, blob)?;
        if turn.step.is_some() {
            *self = turn;
        }
        Ok(result)
    }

    fn advance(&mut self, call: Call, blob: &[u8]) -> Result<Answer, String> {
        match call {
            Call::Cancel => {
                *self = Self::default();
                Ok(status("closed", vec![]))
            }
            Call::Begin { locator, instance, route, pin, committee, token, random } => {
                *self = Self::default();
                let scope = ledger::scope(&bytes("instance", &instance)?);
                let mut loc = locator.parse()?;
                let mode = loc.mode_tag();
                let owner = match &loc {
                    NameLocator::ScopedPublic { owner_root, .. } => Some(*owner_root),
                    _ => None,
                };
                if let Some(pin) = pin {
                    if committee.is_some() {
                        return Err(BAD.into());
                    }
                    self.records = Some(Records::read(blob, &bytes("snapshot", &pin)?, &scope).ok_or(BAD)?);
                } else if committee.is_none() && !blob.is_empty() {
                    return Err(BAD.into());
                }
                let target = Target { mode, scope, owner, route, epoch: self.records.as_ref().map_or(0, |r| r.epoch) };
                if loc.requires_toprf() {
                    let params = match committee {
                        Some(c) => ToprfPublicParams::from_pinned_bytes(blob, &bytes("committee", &c)?),
                        None => self.records.as_mut().and_then(|r| r.committee.take()),
                    }
                    .ok_or("A pinned committee is required.")?;
                    let token =
                        hex::decode(Zeroizing::new(token.ok_or("A rate ticket is required.")?).as_bytes()).map_err(|_| BAD)?;
                    let token = RateToken::from_bytes(&Zeroizing::new(token)).ok_or(BAD)?;
                    let (domain, input) = loc.toprf_scope_and_input().map_err(|_| BAD)?;
                    let random = Zeroizing::new(bytes("randomness", &Zeroizing::new(random))?);
                    let (request, blind) =
                        ToprfClient::blind_deterministic(&params, &domain, &input, token, &random).map_err(|_| BAD)?;
                    self.step = Some(Box::new(Step::Blind(target, params, blind)));
                    Ok(status("blind", request.to_bytes()))
                } else {
                    if committee.is_some() || token.is_some() {
                        return Err(BAD.into());
                    }
                    let (name_key, key) = loc.derive_zero_committee_keys().map_err(|_| BAD)?;
                    if let NameLocator::ScopedSecret { salt256, .. } = &mut loc {
                        salt256.zeroize();
                    }
                    self.step = Some(Box::new(Step::Ready(Ready { target, name_key, key })));
                    Ok(status("ready", vec![]))
                }
            }
            Call::Unblind => {
                let Step::Blind(target, params, blind) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                let shares = ToprfSeatShare::read_shares(blob).ok_or(BAD)?;
                let quorum: Vec<_> = shares.iter().map(|s| s.seat_id).collect();
                let mut keys = ToprfClient::unblind(&params, &blind, &quorum, &shares).map_err(|_| BAD)?;
                keys.rounded_z4_packed.zeroize();
                self.step = Some(Box::new(Step::Ready(Ready { target, name_key: keys.name_key, key: keys.k_enc })));
                Ok(status("ready", vec![]))
            }
            Call::Ask { random } => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                let random = Zeroizing::new(bytes("randomness", &Zeroizing::new(random))?);
                let (wire, query) = self.records.take().ok_or(ORDER)?.ask(&ready.name_key, &random).map_err(|_| BAD)?;
                self.step = Some(Box::new(Step::Asked(ready, query)));
                Ok(status("query", wire))
            }
            Call::Finish => {
                let Step::Asked(ready, query) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                match query.finish(blob).map_err(|_| BAD)? {
                    None => Ok(status("absent", vec![])),
                    Some(row) => ready.open(&row, true),
                }
            }
            Call::Seal { slot, expiry, nonce } => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                let record = LivingPrincipalRecord::from_canonical_bytes(blob).map_err(|_| BAD)?;
                if ready.target.owner.is_some_and(|o| o != record.principal_pin) {
                    return Err(BAD.into());
                }
                let expiry = expiry.parse::<u64>().map_err(|_| BAD)?;
                if expiry < ready.target.epoch {
                    return Err(BAD.into());
                }
                let sealed = SealedLivingRecord::seal_with_nonce(
                    &ready.key,
                    &ready.target.scope,
                    &ready.name_key,
                    &record.principal_pin,
                    expiry,
                    &record,
                    bytes("nonce", &nonce)?,
                )
                .map_err(|_| BAD)?;
                let mut store = CapabilityBlobStore::new();
                let row = pack_living_record_header_row(
                    slot.parse().map_err(|_| BAD)?,
                    ready.target.mode,
                    ready.name_key,
                    record.record_seq,
                    expiry,
                    record.principal_pin,
                    &sealed,
                    &mut store,
                );
                let mut out = row.to_bytes();
                if row.flags & ROW_FLAG_HAS_BLOB != 0 {
                    out.extend(sealed.ciphertext);
                }
                Ok(status("sealed", out))
            }
            Call::Open => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                if self.records.is_some() {
                    return Err(ORDER.into());
                }
                ready.open(blob, false)
            }
        }
    }
}

impl Ready {
    fn open(self, b: &[u8], pinned: bool) -> Result<Answer, String> {
        let (row, blob) = b.split_at_checked(COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?;
        let h = CompactRecordHeaderRow::from_bytes(row).map_err(|_| BAD)?;
        let t = self.target;
        if h.present != 1
            || h.name_key != self.name_key
            || h.mode_tag != t.mode
            || h.lease_expiry < t.epoch
            || t.owner.is_some_and(|o| o != h.owner_principal_commit)
        {
            return Err(BAD.into());
        }
        let mut store = CapabilityBlobStore::new();
        if h.flags == ROW_FLAG_LIVING_RECORD {
            let len = u32::from_le_bytes(h.inline_aead_ct[..4].try_into().unwrap()) as usize;
            if !blob.is_empty()
                || h.blob_digest != [0; 32]
                || !matches!(len, 64 | 128)
                || h.inline_aead_ct[4 + len..].iter().any(|&b| b != 0)
            {
                return Err(BAD.into());
            }
        } else if h.flags != (ROW_FLAG_LIVING_RECORD | ROW_FLAG_HAS_BLOB)
            || blob.len() <= 128
            || blob.len() > MAX_LIVING_RECORD_BYTES + 64
            || h.inline_aead_ct.iter().any(|&b| b != 0)
            || store.put(blob.to_vec()) != h.blob_digest
        {
            return Err(BAD.into());
        }
        let rec = open_living_record_from_header_row(&h, &store, &self.key, &t.scope).map_err(|_| BAD)?;
        if rec.principal_pin != h.owner_principal_commit {
            return Err(BAD.into());
        }
        let slots: Vec<_> = rec.slots.iter().map(|s| s.route_key()).collect();
        let endpoint = t.route.as_deref().map(|route| select(&rec, route)).transpose()?;
        Ok((
            json!({ "step": "opened", "pinned": pinned, "principal": hex::encode(rec.principal_pin),
            "sequence": rec.record_seq.to_string(), "expiry": h.lease_expiry.to_string(),
            "routes": slots, "endpoint": endpoint }),
            vec![],
        ))
    }
}

// A chain voucher has a numeric chain and scheme. Never infer one from an
// address, and never select the first of two competing schemes.
fn select(rec: &LivingPrincipalRecord, route: &str) -> Result<Value, String> {
    let key = if let Some(segment) = route.strip_prefix("sub/") { format!("sub:{segment}") } else { route.to_owned() };
    // The canonical decoder rejects duplicate route keys.
    let slot = rec.find_slot(&key).ok_or("This record has no such route.")?;
    use RoutedCapSlot::*;
    Ok(match slot {
        ShieldedPay { mlkem1024_ek_digest, fmd_detect_tag, pool_home } => json!({
            "keyDigest": hex::encode(mlkem1024_ek_digest), "detectionTag": hex::encode(fmd_detect_tag), "pool": hex::encode(pool_home) }),
        WalletAuthority { charter_home, charter_digest } => json!({
            "charter": hex::encode(charter_home), "digest": hex::encode(charter_digest) }),
        ExternalChainVoucher { chain_id, scheme_tag, external_addr, vk_digest } => json!({
            "chain": chain_id.to_string(), "scheme": scheme_tag.to_string(), "address": hex::encode(external_addr), "verifier": hex::encode(vk_digest) }),
        AgentSoonPort { agent_home, constraint_book_vk, ops_mask } => json!({
            "agent": hex::encode(agent_home), "verifier": hex::encode(constraint_book_vk), "operations": ops_mask.to_string() }),
        AnonymousGuardianSchedule { commitment_bytes } => json!({ "commitment": hex::encode(commitment_bytes) }),
        SubDirectoryMount { child_owner_root, attenuated_ops_mask, .. } => json!({
            "child": hex::encode(child_owner_root), "operations": attenuated_ops_mask.to_string() }),
    })
}
