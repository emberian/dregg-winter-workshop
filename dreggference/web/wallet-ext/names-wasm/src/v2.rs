// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-use v2 reader. Keep the blind, locator keys and pending PIR inside WASM.
//! All u64s crossing JSON use decimal strings. A snapshot pin comes from the
//! caller, independently of the party supplying the snapshot and the replies.
use super::{Answer, bytes, tree};
use oblivious_naming::{
    frame::Frame,
    ledger,
    living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot},
    receipt,
    remote::active::{Asked, Records},
    toprf::{RateToken, ToprfBlindState, ToprfClient, ToprfPublicParams, ToprfSeatShare},
    vpir::{COMPACT_RECORD_ROW_BYTES, CompactRecordHeaderRow, seal_living_record},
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
            Self::ScopedPublic { owner, path } => {
                NameLocator::ScopedPublic { owner_root: bytes("owner", &owner)?, path }
            }
            Self::GlobalHandle { handle } => NameLocator::GlobalHandle { handle },
            Self::WebAttested { origin, handle } => NameLocator::WebAttested { origin, handle },
        };
        loc.validate().map_err(|_| "Invalid name or path.")?;
        Ok(loc)
    }
}

/// Start a v2 lookup or sealing exchange. Includes node-supplied directory/committee
/// pins and rate tokens, so unknown future node metadata fields (such as `proofMode`)
/// are ignored while required fields and the nested `locator` stay strictly validated.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct BeginInput {
    locator: Locator,
    instance: String,
    route: Option<String>,
    pin: Option<String>,
    committee: Option<String>,
    token: Option<String>,
    grant: Option<String>,
    random: String,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct BoundFrameInput {
    directory: String,
    meta: String,
    studio: String,
    doors: String,
    config: String,
    authority: String,
    dir_authority: String,
    cred_shape: String,
    edit_pin: String,
    gate_pin: String,
    studio_pin: String,
    mail_root: String,
    v2_chain: String,
    live_count: String,
    next_free: String,
    meta_slot: String,
    mail_count: String,
    grace_slots: String,
    treasury: String,
    lamports: String,
    slots: String,
}

type Root = [u64; 4];
const ZERO_ROOT: Root = [0; 4];

fn words32(b: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn compress(a: &Root, b: &Root) -> Root {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(a);
    s[4..8].copy_from_slice(b);
    s[8] = 0x1F;
    s[16] = 1 << 63;
    dsig_field::keccak::keccak_p12(&mut s);
    [s[0], s[1], s[2], s[3]]
}

fn chain_roots(l: &[Root]) -> Root {
    l.iter().fold(ZERO_ROOT, |x, y| compress(&x, y))
}

fn roster_commitment(p: &ToprfPublicParams, blob: &[u8]) -> Option<Root> {
    const VECTOR_BYTES: usize = 8 * 12 * 256;
    const PK_LEN: usize = dreggference_wire::mldsa44::MLDSA44_PK_LEN;
    let threshold = p.threshold();
    let n = usize::from(p.total_seats());
    if !p.certifies() || threshold < 2 || usize::from(threshold) > n || n > 10 {
        return None;
    }
    let offset = 20usize
        .checked_add(VECTOR_BYTES)?
        .checked_add(p.subsets().checked_mul(2 + VECTOR_BYTES)?)?;
    let receipt = blob.get(offset..)?;
    if receipt.len() != n.checked_mul(PK_LEN)? {
        return None;
    }
    let mut blocks = [ZERO_ROOT; 11];
    blocks[0] = [u64::from(threshold), n as u64, 0, 0];
    for (slot, pk) in blocks[1..].iter_mut().zip(receipt.chunks_exact(PK_LEN)) {
        let mut dig = [0u8; 32];
        dsig_field::keccak::turboshake256(pk, 0x1f, &mut dig);
        *slot = words32(&dig);
    }
    Some(chain_roots(&blocks))
}

impl BoundFrameInput {
    fn root(what: &str, h: &str) -> Result<Root, String> {
        Ok(words32(&bytes::<32>(what, h)?))
    }

    pub(super) fn verify_frame(&self, state: &[u8; 32]) -> Result<(), String> {
        let directory = Self::root("directory", &self.directory)?;
        let studio = Self::root("studio", &self.studio)?;
        let doors = Self::root("doors", &self.doors)?;
        let config = Self::root("config", &self.config)?;
        let authority = Self::root("authority", &self.authority)?;
        let dir_authority = Self::root("dirAuthority", &self.dir_authority)?;
        let cred_shape = Self::root("credShape", &self.cred_shape)?;
        let edit_pin = Self::root("editPin", &self.edit_pin)?;
        let gate_pin = Self::root("gatePin", &self.gate_pin)?;
        let studio_pin = Self::root("studioPin", &self.studio_pin)?;
        let live_count: u64 = self.live_count.parse().map_err(|_| BAD)?;
        let next_free: u64 = self.next_free.parse().map_err(|_| BAD)?;
        let _: u64 = self.meta_slot.parse().map_err(|_| BAD)?;
        let _: u64 = self.mail_count.parse().map_err(|_| BAD)?;
        let _: u64 = self.grace_slots.parse().map_err(|_| BAD)?;
        let _ = Self::root("meta", &self.meta)?;
        let _ = Self::root("mailRoot", &self.mail_root)?;
        let _ = Self::root("v2Chain", &self.v2_chain)?;
        if next_free != live_count.checked_add(1).ok_or(BAD)?
            || chain_roots(&[dir_authority, cred_shape]) != authority
            || chain_roots(&[authority, edit_pin, gate_pin, studio_pin]) != config
            || chain_roots(&[directory, studio, doors, config]) != words32(state)
        {
            return Err(BAD.into());
        }
        Ok(())
    }

    fn verify_terms(
        &self,
        state: &[u8; 32],
        scope: &[u8; 32],
        pre: &[u8],
        top: &[u8; 50],
        params: &ToprfPublicParams,
        params_blob: &[u8],
    ) -> Result<(Frame, [u8; 50]), String> {
        self.verify_frame(state)?;
        let treasury = bytes::<32>("treasury", &self.treasury)?;
        let price: u64 = self.lamports.parse().map_err(|_| BAD)?;
        let max_term: u64 = self.slots.parse().map_err(|_| BAD)?;
        if pre.len() != 397 || !pre.starts_with(b"DRGDIR/STATE/v3") || pre[313..331] != [0u8; 18] {
            return Err(BAD.into());
        }
        let roster = roster_commitment(params, params_blob).ok_or(BAD)?;
        let grace_slots: u64 = self.grace_slots.parse().map_err(|_| BAD)?;
        let b = |what: &str, h: &str| bytes::<32>(what, h);
        let n = |h: &str| h.parse::<u64>().map_err(|_| BAD);
        let frame = Frame {
            studio: b("studio", &self.studio)?, doors: b("doors", &self.doors)?, cred_shape: b("credShape", &self.cred_shape)?,
            edit_pin: b("editPin", &self.edit_pin)?, gate_pin: b("gatePin", &self.gate_pin)?, studio_pin: b("studioPin", &self.studio_pin)?,
            treasury, price, max_term, grace_slots, roster: std::array::from_fn(|i| roster[i / 8].to_le_bytes()[i % 8]),
            mail_root: b("mailRoot", &self.mail_root)?, v2_chain: b("v2Chain", &self.v2_chain)?,
            next_free: n(&self.next_free)?, live_count: n(&self.live_count)?, meta_slot: n(&self.meta_slot)?, mail_count: n(&self.mail_count)?,
        };
        let raw: &[u8; 397] = pre.try_into().map_err(|_| BAD)?;
        if pre[215..265] != top[..] || frame.commitment(scope, raw) != Some(*state) {
            return Err(BAD.into());
        }
        let commit = dir_hash(&[pre]);
        // The node says this part too, and is held to it.
        if compress(&words32(&commit[..32].try_into().unwrap()), &Self::root("meta", &self.meta)?) != Self::root("directory", &self.directory)? {
            return Err(BAD.into());
        }
        Ok((frame, commit))
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
pub(super) enum Call {
    /// Take the committee, the blob, and what a lease costs. `v2` is what the node says of the directory, and `bound_frame` opens the state that [`super::Call::Root`] took.
    Terms { v2: Value, bound_frame: BoundFrameInput },
    Ticket { random: String, seats: Vec<u16> },
    /// The same as `Begin` for a handle that this committee has evaluated for this reader before: ready at once, and nobody is asked again. Any other is `unknown`.
    Recall(BeginInput),
    Begin(BeginInput),
    Issue { random: String },
    Certified,
    Unblind,
    /// Consume an unblinded result with a DRGNV2J1 wallet job. Only
    /// the signed record and public proofs leave the reader.
    Register,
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
    /// From the name that is ready, down `path` in the pinned snapshot, which has every sealed record: nothing is asked of anybody. The answer's blob is the receipt. Of a handle by itself it is said
    /// as well what the user calls whoever has it.
    Walk(tree::WalkInput),
    /// Check the receipt in the blob under a batch's header, which the caller vouches for.
    Check { header: String },
    Cancel,
}

pub(super) struct Target {
    pub mode: u8,
    pub scope: [u8; 32],
    pub instance: [u8; 32],
    /// Of a name that shows: the name.
    pub named: Option<NameLocator>,
    owner: Option<[u8; 32]>,
    route: Option<String>,
    epoch: u64,
    /// The directory's, where a snapshot is pinned.
    slot: Option<u64>,
}

pub(super) struct Evaluation {
    /// What the key of the name can be made of again.
    pub asked: receipt::Asked,
    global: Option<oblivious_naming::toprf::GlobalToken>,
    web_tag: Option<[u8; 50]>,
    top: [u8; 50],
    handle: Zeroizing<String>,
}

pub(super) struct Ready {
    pub evaluation: Option<Evaluation>,
    pub target: Target,
    pub name_key: [u8; 50],
    pub key: Zeroizing<[u8; 32]>,
}

enum Step {
    Ticket(Zeroizing<[u8;32]>, Vec<u16>),
    Issuing(Ready, ToprfPublicParams),
    Blind(Target, ToprfPublicParams, ToprfBlindState, Zeroizing<String>, Vec<u16>, [u8; 32]),
    Ready(Ready),
    Asked(Ready, Asked),
}

/// What the committee's evaluation of a handle gave. Its key is the same for as long as the committee is, so a second look at a name costs its seats nothing.
struct Known {
    scope: [u8; 32],
    top: [u8; 50],
    handle: Zeroizing<String>,
    asked: receipt::Asked,
    name_key: [u8; 50],
    key: Zeroizing<[u8; 32]>,
}

/// So many handles are remembered, the last ones. Each is a megabyte, for a receipt has the seats' answers in it.
const REMEMBERS: usize = 8;

/// A handle that a look-up came to the end of.
pub(super) struct Seen {
    pub name_key: [u8; 50],
    pub handle: String,
    /// Whose it is, and the number of their record. `None`: nobody has it.
    pub owner: Option<([u8; 32], u64)>,
    /// The slot of the directory that says so.
    pub slot: u64,
}

#[derive(Clone, Debug)]
struct BoundPin {
    scope: [u8; 32],
    state: [u8; 32],
    /// Certified `dir_hash(&preimage)` verified by `Call::Terms` against `Frame::commitment() == state`.
    dir_commit: Option<[u8; 50]>,
    /// The account's commitment opened, checked with it.
    frame: Option<Frame>,
}

#[derive(Default)]
pub(super) struct Reader {
    step: Option<Box<Step>>,
    records: Option<Records>,
    bound: Option<BoundPin>,
    pub(super) seen: Option<Seen>,
    /// The handles evaluated last, the newest at the end.
    known: Vec<Known>,
    /// N1: highest certified `preimage` slot seen per directory scope on bound networks;
    /// kept across `Cancel` and new `Root` calls so a dishonest node cannot roll back to an older certified owner.
    bound_slots: std::collections::BTreeMap<[u8; 32], u64>,
}

fn status(step: &str, blob: Vec<u8>) -> Answer {
    (json!({ "step": step }), blob)
}

impl Reader {
    pub(super) fn set_bound(&mut self, scope: [u8; 32], state: [u8; 32]) {
        let keep = self
            .bound
            .as_ref()
            .filter(|b| b.scope == scope && b.state == state)
            .cloned();
        self.bound = keep.or(Some(BoundPin { scope, state, dir_commit: None, frame: None }));
    }

    pub(super) fn call(&mut self, call: Call, blob: &[u8]) -> Result<Answer, String> {
        let mut turn = Self {
            step: self.step.take(),
            records: self.records.take(),
            bound: self.bound.clone(),
            bound_slots: self.bound_slots.clone(),
            seen: None,
            known: std::mem::take(&mut self.known),
        };
        let result = turn.advance(call, blob);
        // What was evaluated is true whatever became of this call.
        self.known = std::mem::take(&mut turn.known);
        let result = result?;
        self.bound = turn.bound;
        self.bound_slots = turn.bound_slots;
        self.seen = turn.seen;
        if turn.step.is_some() {
            self.step = turn.step;
            self.records = turn.records;
        }
        Ok(result)
    }

    /// The records of the snapshot `pin`, which are of the directory that the account commits to: `Call::Terms` has opened that.
    fn pinned(&self, blob: &[u8], pin: &str, scope: &[u8; 32]) -> Result<Records, String> {
        let certified = self.bound.as_ref().filter(|b| b.scope == *scope).and_then(|b| b.dir_commit);
        let records = Records::read(blob, &bytes("snapshot", pin)?, scope).ok_or(BAD)?;
        match certified {
            Some(c) if records.matches_account(&c) => Ok(records),
            _ => Err(BAD.into()),
        }
    }

    fn remember(&mut self, r: &Ready) {
        let Some(e) = r.evaluation.as_ref().filter(|_| r.target.mode == 2) else { return };
        self.known.retain(|k| k.scope != r.target.scope || k.handle != e.handle);
        if self.known.len() >= REMEMBERS {
            self.known.remove(0);
        }
        self.known.push(Known { scope: r.target.scope, top: e.top, handle: e.handle.clone(), asked: e.asked.clone(), name_key: r.name_key, key: r.key.clone() });
    }

    fn advance(&mut self, call: Call, blob: &[u8]) -> Result<Answer, String> {
        match call {
            Call::Cancel => {
                self.step = None;
                self.records = None;
                Ok(status("closed", vec![]))
            }
            Call::Terms { v2, bound_frame } => {
                // Every term here is one that the account commits to. Never read fees from mirror JSON.
                let Some(BoundPin { scope, state, .. }) = self.bound.clone() else { return Err(ORDER.into()) };
                let field = |s: &str| hex::decode(v2[s].as_str().ok_or(BAD)?).map_err(|_| BAD);
                let pre = field("preimage")?;
                let top = bytes("committee", v2["toprfKeyCommit"].as_str().ok_or(BAD)?)?;
                if pre.len() != 397 || pre[215..265] != top || field("scope")? != scope { return Err(BAD.into()); }
                let p = ToprfPublicParams::from_pinned_bytes(blob, &top).filter(|p| p.certifies()).ok_or(BAD)?;
                let number = |v: &Value| v.as_str().map_or_else(|| v.as_u64(), |s| s.parse().ok()).ok_or(BAD);
                let (frame, dir_commit) = bound_frame.verify_terms(&state, &scope, &pre, &top, &p, blob)?;
                let slot = u64::from_le_bytes(pre[381..389].try_into().unwrap());
                if self.bound_slots.get(&scope).is_some_and(|&high| slot < high) {
                    return Err("The node shows an older directory of names than it did before.".into());
                }
                self.bound_slots.insert(scope, slot);
                self.bound = Some(BoundPin { scope, state, dir_commit: Some(dir_commit), frame: Some(frame.clone()) });
                Ok((json!({
                    "committee": hex::encode(top), "threshold": p.threshold(), "total": p.total_seats(),
                    "slot": slot.to_string(), "nextSlot": number(&v2["nextSlot"])?.to_string(), "web": v2["web"] == true,
                    "treasury": hex::encode(frame.treasury), "lamports": frame.price.to_string(), "slots": frame.max_term.to_string(), "graceSlots": frame.grace_slots.to_string(),
                }), vec![]))
            }
            Call::Ticket { random, seats } => {
                let seed = Zeroizing::new(bytes("owner randomness",&Zeroizing::new(random))?);
                let owner = RateToken::owner(&seed);
                self.step = Some(Box::new(Step::Ticket(seed,seats)));
                Ok(status("owner",owner))
            }
            Call::Recall(BeginInput { locator, instance, route, pin, .. }) => {
                self.step = None;
                let (scope, loc) = (ledger::scope(&bytes("instance", &instance)?), locator.parse()?);
                let NameLocator::GlobalHandle { handle } = &loc else { return Err(BAD.into()) };
                let records = self.pinned(blob, &pin.ok_or(BAD)?, &scope)?;
                let top = records.committee.as_ref().map(|c| *c.key_commit());
                let Some(k) = self.known.iter().find(|k| k.scope == scope && Some(k.top) == top && *k.handle == *handle) else {
                    return Ok(status("unknown", vec![]));
                };
                let evaluation = Evaluation { asked: k.asked.clone(), global: None, web_tag: None, top: k.top, handle: k.handle.clone() };
                let (name_key, key) = (k.name_key, k.key.clone());
                let target = Target { mode: loc.mode_tag(), scope, instance: bytes("instance", &instance)?, owner: None, route, epoch: records.epoch, slot: Some(records.slot()), named: Some(loc) };
                self.records = Some(records);
                self.step = Some(Box::new(Step::Ready(Ready { target, name_key, key, evaluation: Some(evaluation) })));
                Ok(status("ready", vec![]))
            }
            Call::Begin(BeginInput { locator, instance, route, pin, committee, token, grant, random }) => {
                let holder = self.step.take();
                self.records = None;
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
                    self.records = Some(self.pinned(blob, &pin, &scope)?);
                } else if committee.is_none() && !blob.is_empty() {
                    return Err(BAD.into());
                }
                let target = Target {
                    mode, scope, instance: bytes("instance", &instance)?, owner, route, epoch: self.records.as_ref().map_or(0, |r| r.epoch), slot: self.records.as_ref().map(Records::slot),
                    named: (mode != 0).then(|| loc.clone()),
                };
                if loc.requires_toprf() {
                    let params = match committee {
                        Some(c) => ToprfPublicParams::from_pinned_bytes(blob, &bytes("committee", &c)?),
                        None => self.records.as_mut().and_then(|r| r.committee.take()),
                    }
                    .ok_or("A pinned committee is required.")?;
                    let token = match (holder.as_deref(), grant, token) {
                        (Some(Step::Ticket(seed,seats)), Some(g), None) => {
                            params.quorum(seats).map_err(|_|BAD)?;
                            RateToken::claimed(**seed,params.epoch(),seats,&hex::decode(g).map_err(|_|BAD)?).map_err(|_|BAD)?
                        }
                        (None,None,Some(t)) => {
                            let raw = Zeroizing::new(hex::decode(Zeroizing::new(t).as_bytes()).map_err(|_|BAD)?);
                            RateToken::from_bytes(&raw).ok_or(BAD)?
                        }
                        _ => return Err(BAD.into()),
                    };
                    let (domain, input) = loc.toprf_scope_and_input().map_err(|_| BAD)?;
                    let random = Zeroizing::new(bytes("randomness", &Zeroizing::new(random))?);
                    let (request, blind) =
                        ToprfClient::blind_deterministic(&params, &domain, &input, token, &random).map_err(|_| BAD)?;
                    self.step = Some(Box::new(Step::Blind(target, params, blind, Zeroizing::new(String::from_utf8(input).map_err(|_| BAD)?),request.rate_token.seats(), *random)));
                    Ok(status("blind", request.to_bytes()))
                } else {
                    if committee.is_some() || token.is_some() {
                        return Err(BAD.into());
                    }
                    let (name_key, key) = loc.derive_zero_committee_keys().map_err(|_| BAD)?;
                    if let NameLocator::ScopedSecret { salt256, .. } = &mut loc {
                        salt256.zeroize();
                    }
                    self.step = Some(Box::new(Step::Ready(Ready { target, name_key, key, evaluation: None })));
                    Ok(status("ready", vec![]))
                }
            }
            Call::Certified => {
                let Step::Issuing(mut ready,params) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                let auth = ready.evaluation.as_mut().and_then(|e| e.global.as_mut()).ok_or(BAD)?;
                if let Some(id) = auth.bad_receipt(&params,blob) {
                    return Ok((json!({"step":"retry","seat":id}),vec![]));
                }
                auth.accept_issuance(&params,blob).map_err(|_| BAD)?;
                self.step = Some(Box::new(Step::Ready(ready)));
                Ok(status("ready",vec![]))
            }
            Call::Unblind | Call::Issue { .. } => {
                let Step::Blind(target, params, blind, handle, seats, seed) = *self.step.take().ok_or(ORDER)? else {
                    return Err(ORDER.into());
                };
                let retry = |id: u16| Ok((json!({"step":"retry","seat":id}),vec![]));
                let issuing = matches!(call, Call::Issue { .. });
                let shares = match ToprfSeatShare::read_shares(blob) {
                    Some(s) => s,
                    None if issuing => {
                        // The responses are in the order of the seats: the first that does not read is its seat's to send again.
                        let mut rest = blob;
                        for &id in &seats {
                            match ToprfSeatShare::read_one(rest) {
                                Some((_, tail)) => rest = tail,
                                None => return retry(id),
                            }
                        }
                        return Err(BAD.into());
                    }
                    None => return Err(BAD.into()),
                };
                let mut keys = match ToprfClient::unblind(&params, &blind, &seats, &shares) {
                    Ok(keys) => keys,
                    Err(oblivious_naming::toprf::ToprfError::CorruptSeatShare { seat_id, .. }) if issuing => return retry(seat_id),
                    Err(_) => return Err(BAD.into()),
                };
                keys.rounded.zeroize();
                let issue = if let Call::Issue { random } = call {
                    let entropy = Zeroizing::new(bytes("proof randomness",&Zeroizing::new(random))?);
                    Some(keys.global.as_mut().ok_or(BAD)?.prove_issuance(&params,&blind,handle.as_bytes(),&shares,&entropy)
                        .map_err(|_| BAD)?)
                } else { None };
                let evaluation = Evaluation {
                    asked: receipt::Asked { params: params.to_bytes(), blind: seed, seats, shares: blob.to_vec() },
                    global: keys.global, web_tag: keys.web_tag, top: *params.key_commit(), handle,
                };
                let ready = Ready { target, name_key: keys.name_key, key: keys.k_enc, evaluation: Some(evaluation) };
                self.remember(&ready);
                if let Some(proof) = issue {
                    self.step = Some(Box::new(Step::Issuing(ready,params)));
                    return Ok(status("certify",proof));
                }
                self.step = Some(Box::new(Step::Ready(ready)));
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
                let slot = self.bound_slots.get(&ready.target.scope).copied().unwrap_or(0);
                let handle = ready.evaluation.as_ref().filter(|_| ready.target.mode == 2).map(|e| e.handle.to_string());
                let name_key = ready.name_key;
                let row = query.finish(blob).map_err(|_| BAD)?;
                let (answer, owner) = match row {
                    None => (status("absent", vec![]), None),
                    Some(row) => {
                        let (v, owner) = ready.open(&row, true)?;
                        ((v, vec![]), Some(owner))
                    }
                };
                self.seen = handle.map(|handle| Seen { name_key, handle, owner, slot });
                Ok(answer)
            }
            Call::Walk(input) => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                let records = self.records.take().ok_or(ORDER)?;
                let frame = self.bound.as_ref().and_then(|b| b.frame.as_ref()).ok_or(BAD)?;
                let (said, receipt, holder) = tree::walk(&input, &ready, &records, frame)?;
                let handle = ready.evaluation.as_ref().filter(|_| ready.target.mode == 2).map(|e| e.handle.to_string());
                self.seen = handle.zip(holder).map(|(handle, owner)| Seen { name_key: ready.name_key, handle, owner, slot: records.slot() });
                // The name may be asked about again, of the same snapshot.
                (self.step, self.records) = (Some(Box::new(Step::Ready(ready))), Some(records));
                Ok((said, receipt))
            }
            Call::Check { header } => Ok((tree::check(&bytes("the header", &header)?, blob)?, vec![])),
            Call::Register => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                if ready.evaluation.is_none() { return Err(ORDER.into()); }
                let body = blob.strip_prefix(REGISTER_JOB_TAG).ok_or(BAD)?;
                Ok(status("signed", sign_record(body, Some(ready))?))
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
                let out = seal_living_record(
                    &ready.key,
                    &ready.target.scope,
                    &ready.name_key,
                    ready.target.mode,
                    slot.parse().map_err(|_| BAD)?,
                    expiry,
                    &record,
                    bytes("nonce", &nonce)?,
                )
                .map_err(|_| BAD)?;
                Ok(status("sealed", out))
            }
            Call::Open => {
                let Step::Ready(ready) = *self.step.take().ok_or(ORDER)? else { return Err(ORDER.into()) };
                if self.records.is_some() {
                    return Err(ORDER.into());
                }
                Ok((ready.open(blob, false)?.0, vec![]))
            }
        }
    }
}

impl Ready {
    /// What the record says, whose it is, and its number.
    fn open(self, b: &[u8], pinned: bool) -> Result<(Value, ([u8; 32], u64)), String> {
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
        if h.mode_tag == 2 && t.slot.is_some_and(|slot| h.lease_expiry <= slot) {
            return Err("The lease of this name is over.".into());
        }
        let rec = h.open_living(blob, &self.key, &t.scope).map_err(|_| BAD)?;
        let slots: Vec<_> = rec.slots.iter().map(|s| s.route_key()).collect();
        let endpoint = t.route.as_deref().map(|route| select(&rec, route)).transpose()?;
        let voucher = |scheme: u8| rec.slots.iter().find_map(|s| match s {
            RoutedCapSlot::ExternalChainVoucher { chain_id: 501, scheme_tag, external_addr, .. } if *scheme_tag == scheme => Some(hex::encode(external_addr)),
            _ => None,
        });
        let payment = rec.slots.iter().find_map(|s| match s {
            RoutedCapSlot::ShieldedPay { address, .. } => Some(hex::encode(address.0)),
            _ => None,
        });
        Ok((
            json!({ "step": "opened", "pinned": pinned, "principal": hex::encode(rec.principal_pin),
            "sequence": rec.record_seq.to_string(), "expiry": h.lease_expiry.to_string(),
            "solana": voucher(1), "account": voucher(2),
            "payment": payment,
            // What somebody calls themselves is said only of a record that the directory has.
            "edgeLabel": rec.edge_label.as_ref().filter(|_| pinned),
            "routes": slots, "endpoint": endpoint }),
            (rec.principal_pin, rec.record_seq),
        ))
    }
}

// A chain voucher has a numeric chain and scheme. Never infer one from an
// address, and never select the first of two competing schemes.
fn select(rec: &LivingPrincipalRecord, route: &str) -> Result<Value, String> {
    let key = if let Some(segment) = route.strip_prefix("sub/") { format!("sub:{segment}") } else { route.to_owned() };
    // The canonical decoder rejects duplicate route keys.
    rec.find_slot(&key).map(described).ok_or("This record has no such route.".into())
}

/// A slot's public fields.
pub(super) fn described(slot: &RoutedCapSlot) -> Value {
    use RoutedCapSlot::*;
    match slot {
        ShieldedPay { address, fmd_detect_tag, pool_home } => json!({
            "address": hex::encode(address.0), "detectionTag": hex::encode(fmd_detect_tag), "pool": hex::encode(pool_home) }),
        WalletAuthority { charter_home, charter_digest } => json!({
            "charter": hex::encode(charter_home), "digest": hex::encode(charter_digest) }),
        ExternalChainVoucher { chain_id, scheme_tag, external_addr, vk_digest } => json!({
            "chain": chain_id.to_string(), "scheme": scheme_tag.to_string(), "address": hex::encode(external_addr), "verifier": hex::encode(vk_digest) }),
        AgentSoonPort { agent_home, constraint_book_vk, ops_mask } => json!({
            "agent": hex::encode(agent_home), "verifier": hex::encode(constraint_book_vk), "operations": ops_mask.to_string() }),
        AnonymousGuardianSchedule { commitment_bytes } => json!({ "commitment": hex::encode(commitment_bytes) }),
        SubDirectoryMount { segment, child_owner_root, child_path, attenuated_ops_mask } => json!({
            "segment": segment, "child": hex::encode(child_owner_root), "path": child_path, "operations": attenuated_ops_mask.to_string() }),
    }
}

/// Prefix for a wallet-approved directory v2 registration/update signing job:
/// `DRGNV2J1 || u32_le(meta_json.len()) || meta_json || DRGNJOB1_bytes`.
/// Keeps ML-DSA-44 key generation and signing inside `names-wasm` with zero bytes added to `wallet-wasm`.
pub(super) const REGISTER_JOB_TAG: &[u8; 8] = b"DRGNV2J1";
const OWNER_CONTEXT: &[u8] = b"solana-squared.directory-owner/v3";
const SPUB_REGISTER_CONTEXT: &[u8] = b"DRGNAME/SPUB/REGISTER/v3";
const UPDATE_CONTEXT: &[u8] = b"DRGDIR/UPDATE/v3";

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct RegisterMeta {
    slot: String,
    expiry: String,
    #[serde(default)]
    record_seq: Option<String>,
    #[serde(default)]
    toprf_key_commit: Option<String>,
    #[serde(default)]
    pool_home: Option<String>,
    #[serde(default)]
    mode: Option<String>,
    #[serde(default)]
    salt: Option<String>,
    #[serde(default)]
    name_key: Option<String>,
    #[serde(default)]
    enc_key: Option<String>,
    #[serde(default)]
    nonce: Option<String>,
    /// The record's slots beside those that the job says: its payment address, and its addresses on Solana and on the ledger.
    #[serde(default)]
    slots: Vec<tree::SlotInput>,
}

fn dir_hash(parts: &[&[u8]]) -> [u8; 50] {
    let mut out = [0u8; 50];
    dsig_field::keccak::turboshake256(&parts.concat(), 0x1f, &mut out);
    out
}

pub(super) fn prove_register(body: &[u8]) -> Result<Vec<u8>, String> {
    sign_record(body, None)
}

fn sign_record(body: &[u8], evaluated: Option<Ready>) -> Result<Vec<u8>, String> {
    let (len_bytes, rest) = body.split_first_chunk::<4>().ok_or("Malformed v2 directory job.")?;
    let meta_len = u32::from_le_bytes(*len_bytes) as usize;
    let (meta_bytes, job_bytes) = rest.split_at_checked(meta_len).ok_or("Malformed v2 directory job.")?;
    let meta: RegisterMeta = serde_json::from_slice(meta_bytes).map_err(|e| format!("Not a v2 directory job: {e}"))?;
    let mut job = oblivious_naming::job::Job::from_bytes(job_bytes).ok_or("Not a name to register.")?;

    let result = (|| -> Result<Vec<u8>, String> {
        let slot: u64 = meta.slot.parse().map_err(|_| "Invalid v2 slot.")?;
        let expiry: u64 = meta.expiry.parse().map_err(|_| "Invalid v2 expiry.")?;
        let record_seq: u64 = match meta.record_seq.as_deref() {
            Some(s) => s.parse().map_err(|_| "Invalid v2 record sequence.")?,
            None => job.replaces.map_or(1, |r| r.saturating_add(1)),
        };
        if record_seq == 0 {
            return Err("Directory v2 record sequence must be at least 1.".into());
        }
        let pool_home = match meta.pool_home.as_deref() {
            Some(h) => bytes::<32>("poolHome", h)?,
            None => [0u8; 32],
        };
        let owner_seed: Zeroizing<[u8; 32]> = Zeroizing::new(
            crate::bushel_host::digest50(b"solana-squared.directory-owner-seed/v3", &[&job.scope, &job.secret])[..32]
                .try_into()
                .expect("32 bytes"),
        );
        let (pk, sk) = dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &owner_seed);
        let pin = oblivious_naming::principal_pin(&pk);

        let mode_str = meta.mode.as_deref().unwrap_or("scoped_public");
        if let Some(ready) = &evaluated {
            let evaluation = ready.evaluation.as_ref().ok_or(BAD)?;
            let mode = if ready.target.mode == 2 { "global_handle" } else { "web_attested" };
            if mode_str != mode || evaluation.handle.as_str() != job.name || ready.target.scope != job.scope
                || meta.enc_key.is_some() || meta.name_key.is_some()
                || meta.toprf_key_commit.as_deref() != Some(&hex::encode(evaluation.top)) {
                return Err(BAD.into());
            }
        }
        let mut opening = None;
        let (mode_tag, name_key, enc_key): (u8, [u8; 50], Zeroizing<[u8; 32]>) = match mode_str {
            "scoped_public" => {
                let loc = NameLocator::ScopedPublic { owner_root: pin, path: job.name.clone() };
                loc.validate().map_err(|_| "Invalid scoped name.")?;
                let (nk, ek) = loc.derive_zero_committee_keys().map_err(|_| BAD)?;
                if record_seq == 1 { opening = Some(loc.scope_opening().map_err(|_| BAD)?); }
                (loc.mode_tag(), nk, ek)
            }
            "scoped_secret" => {
                let salt = meta.salt.as_deref().ok_or("Scoped secret registration requires salt.")?;
                let mut loc = NameLocator::ScopedSecret {
                    salt256: bytes("salt", &Zeroizing::new(salt.to_owned()))?,
                    path: job.name.clone(),
                };
                loc.validate().map_err(|_| "Invalid scoped secret name.")?;
                let (nk, ek) = loc.derive_zero_committee_keys().map_err(|_| BAD)?;
                if record_seq == 1 { opening = Some(loc.scope_opening().map_err(|_| BAD)?); }
                if let NameLocator::ScopedSecret { salt256, .. } = &mut loc {
                    salt256.zeroize();
                }
                (loc.mode_tag(), nk, ek)
            }
            "global_handle" | "web_attested" if evaluated.is_some() => {
                let ready = evaluated.as_ref().ok_or(BAD)?;
                (ready.target.mode, ready.name_key, ready.key.clone())
            }
            "global_handle" => {
                oblivious_naming::validate_canonical_name(job.name.as_bytes()).map_err(|_| "Invalid global handle.")?;
                let nk = bytes::<50>("nameKey", meta.name_key.as_deref().ok_or("TOPRF nameKey is required.")?)?;
                let ek = Zeroizing::new(bytes::<32>("encKey", meta.enc_key.as_deref().ok_or("TOPRF encKey is required.")?)?);
                (2u8, nk, ek)
            }
            "web_attested" => {
                oblivious_naming::living::validate_web_handle(&job.name).map_err(|_| "Invalid web handle.")?;
                let nk = bytes::<50>("nameKey", meta.name_key.as_deref().ok_or("TOPRF nameKey is required.")?)?;
                let ek = Zeroizing::new(bytes::<32>("encKey", meta.enc_key.as_deref().ok_or("TOPRF encKey is required.")?)?);
                (3u8, nk, ek)
            }
            _ => return Err("Unsupported directory v2 mode.".into()),
        };

        let nonce: [u8; 24] = match meta.nonce.as_deref() {
            Some(n) => bytes("nonce", n)?,
            None => crate::bushel_host::digest50(
                b"solana-squared.v2-seal-nonce/v1",
                &[&job.random, &slot.to_le_bytes(), &record_seq.to_le_bytes()],
            )[..24]
                .try_into()
                .expect("24 bytes"),
        };

        // The wallet gives no detection key to a mirror, so there is none to name.
        let mut slots = vec![RoutedCapSlot::ShieldedPay { address: Box::new(oblivious_naming::PaymentAddress(job.payment)), fmd_detect_tag: [0; 32], pool_home }];
        if job.solana != [0u8; 32] {
            slots.push(RoutedCapSlot::ExternalChainVoucher {
                chain_id: 501,
                scheme_tag: 1,
                external_addr: job.solana,
                vk_digest: [0u8; 32],
            });
        }
        if job.account != [0u8; 32] {
            slots.push(RoutedCapSlot::ExternalChainVoucher {
                chain_id: 501,
                scheme_tag: 2,
                external_addr: job.account,
                vk_digest: [0u8; 32],
            });
        }
        for slot in &meta.slots {
            slots.push(slot.read()?);
        }
        let living = LivingPrincipalRecord {
            record_seq,
            principal_pin: pin,
            edge_label: None,
            slots,
        };
        living.validate().map_err(|_| "Two entries of this record have one name, or one is not a name.")?;
        let sealed = seal_living_record(&enc_key, &job.scope, &name_key, mode_tag, slot, expiry, &living, nonce)
            .map_err(|_| "Failed to seal living directory record.")?;

        let (hdr_bytes, blob_bytes) = sealed.split_at_checked(COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?;
        let hdr = CompactRecordHeaderRow::from_bytes(hdr_bytes).map_err(|_| BAD)?;
        let ct_digest = hdr.living_ciphertext_digest(blob_bytes).map_err(|_| BAD)?;
        let home = crate::bushel_host::digest50(b"solana-squared.directory-home/v3", &[&job.scope]);
        let reg_msg = crate::bushel_host::digest50(b"solana-squared.living-record/v2", &[&job.scope, &sealed, &[]]);
        let fee_nf: [u8; 32] =
            crate::bushel_host::digest50(b"solana-squared.name-use/v2", &[&reg_msg])[..32]
                .try_into()
                .expect("32 bytes");

        let top = match meta.toprf_key_commit.as_deref() {
            Some(top_hex) => bytes::<50>("toprfKeyCommit", top_hex)?,
            None => [0u8; 50],
        };
        let reg_statement = dir_hash(&[
            b"DRGDIR/REGISTER/v3",
            &home,
            &top,
            &name_key,
            &[mode_tag],
            &pin,
            &ct_digest,
            &hdr.blob_digest,
            &expiry.to_le_bytes(),
            &fee_nf,
        ]);
        let locator_msg = (mode_tag >= 2 && meta.toprf_key_commit.is_some()).then_some(reg_statement);
        let (ctx, msg, statement) = if record_seq == 1 {
            if mode_tag == 1 {
                // NotarylessJudge Mode 1 (ScopedPublic): owner signs Registration::statement under SPUB_REGISTER_CONTEXT.
                (SPUB_REGISTER_CONTEXT, reg_statement, reg_statement)
            } else {
                (OWNER_CONTEXT, reg_msg, reg_statement)
            }
        } else {
            let upd_msg = dir_hash(&[
                UPDATE_CONTEXT,
                &home,
                &name_key,
                &record_seq.to_le_bytes(),
                &pin,
                &ct_digest,
                &hdr.blob_digest,
                &expiry.to_le_bytes(),
            ]);
            (UPDATE_CONTEXT, upd_msg, upd_msg)
        };

        let sig = dsig_mldsa::ml_dsa_sign_deterministic(&sk, &msg, ctx)
            .ok_or("Failed to sign directory v2 record.")?;
        if !dreggference_wire::mldsa44::mldsa44_verify(&pk, &msg, ctx, &sig) {
            return Err("Directory v2 owner signature failed self-check.".into());
        }
        let mut wire_sig = Vec::with_capacity(pk.len() + sig.len());
        wire_sig.extend_from_slice(&pk);
        wire_sig.extend_from_slice(&sig);
        if let Some(scope) = opening {
            // NotarylessJudge Mode 0 (ScopedSecret) verifies scope opening on Registration::statement under SSEC_REGISTER_CONTEXT.
            wire_sig.extend_from_slice(&scope.prove(&reg_statement));
        }

        let evaluation = evaluated.as_ref().and_then(|r| r.evaluation.as_ref());
        let attestation = if let Some(token) = evaluation.and_then(|e| e.global.as_ref()).filter(|_| record_seq == 1) {
            Some(hex::encode(token.authorize(&locator_msg.ok_or(BAD)?).map_err(|_| BAD)?))
        } else {
            None
        };
        serde_json::to_vec(&json!({
            "attestation": attestation,
            "statement": hex::encode(statement),
            "webTag": evaluation.and_then(|e| e.web_tag).map(hex::encode),
            "record": hex::encode(&sealed),
            "signature": hex::encode(&wire_sig),
            "principalPin": hex::encode(pin),
            "nameKey": hex::encode(name_key),
            "locatorMessage": locator_msg.map(hex::encode),
            "webChallenge": locator_msg.filter(|_| mode_tag == 3).map(|m| hex::encode(
                &crate::bushel_host::digest50(b"solana-squared.web-challenge/v1", &[&m])[..32])),
        }))
        .map_err(|e| format!("Failed to encode directory v2 payload: {e}"))
    })();

    job.secret.zeroize();
    job.random.zeroize();
    result
}
