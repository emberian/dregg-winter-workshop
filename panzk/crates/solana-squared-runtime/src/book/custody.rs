// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native SOL wallet legs. The claimant supplies the opening of the last
//! commitment. The receiver derives the recipient exits, fee, next state
//! and transaction digest from the checked turn, including during replay.
use super::*;
use crate::names::v2::bytes;
use panzk_zkvm::solana_squared::{Backend, Delta, LegStatement};
use panzk_zkvm::solana_squared::evidence::{Verifier, tx_digest};
use panzk_zkvm::solana_squared::guarded_wallet::{Formula, Policy};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use oblivious_naming::silent_preonboard::decode_schedule_commitment_56;
use wallet_authority as wa;
use wa::{Asset, Authority, Charter, Envelope, Keys, Party, Payload, SemanticEffect, State, Turn};
use wa::anonymous_recovery::{AnonymousGuardianCharter, Pqtr16Proof};
use wa::floor::{Holding, Outflow, Quote};
use wa::settle::{AuthorityBackend, AuthorityLeg, LedgerProof};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Devices {
    pub keys: Vec<String>,
    pub need: [u8; 3],
}

impl Devices {
    fn read(&self) -> Result<Keys, String> {
        Keys::thresholds(self.keys.iter().map(|d| bytes(d).map(Authority::MlDsa65)).collect::<Result<_, _>>()?, self.need).map_err(why)
    }
}

/// Threshold ML-DSA devices, a single poster and a PQTR16 guardian policy.
/// Neither the guardian schedules nor a private opening are wire fields.
/// A request for new devices reaches the ledger with its guardian proof.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Spec {
    pub name_key: String,
    pub principal: Hash,
    pub number: u64,
    pub devices: Devices,
    pub witnesses: Vec<String>,
    pub need_witnesses: u8,
    pub poster: String,
    pub guardian_root: String,
    pub clocks: Vec<String>,
    pub need_clocks: u8,
    pub tick: u64,
    pub delay: u64,
    pub window: u64,
    pub freeze_for: u64,
    pub vetoes: u8,
    pub pinned: Vec<Hash>,
    pub haven: Hash,
    pub caps: [u64; 3],
    pub drawdown_bps: u16,
}

impl Spec {
    /// Bind the wallet instance and creation parameters before requesting
    /// schedules. The root and derived address do not exist at this point.
    pub fn enrollment_charter(&self, inst: &Root) -> Result<Charter, String> {
        let mut draft = self.clone();
        draft.guardian_root.clear();
        let label = digest50_framed(b"solana-squared.custody/v3", &[&wide(inst), &serde_json::to_vec(&draft).map_err(why)?]);
        Ok(Charter {
            name: label[..32].try_into().unwrap(), solana: Some([0; 32]), evm: None,
            window: self.window, freeze_for: self.freeze_for, vetoes: self.vetoes,
            witnesses: self.witnesses.iter().map(|x| bytes(x).map(Authority::MlDsa65)).collect::<Result<_, _>>()?,
            need_witnesses: self.need_witnesses,
            clocks: self.clocks.iter().map(|x| bytes(x).map(|b| decode_schedule_commitment_56(&b))).collect::<Result<_, _>>()?,
            need_clocks: self.need_clocks, tick: self.tick,
            recovery: Policy { guardians: vec![], posters: vec![bytes(&self.poster)?], recovery: Formula::Threshold(1, vec![]), delay: self.delay },
            anonymous_guardians: None,
            haven: vec![Party::Solana(self.haven)],
        })
    }

    pub fn wallet(&self, inst: &Root) -> Result<(Charter, State), String> {
        let mut charter = self.enrollment_charter(inst)?;
        charter.anonymous_guardians = Some(AnonymousGuardianCharter {
            guardian_policy_root: bytes(&self.guardian_root)?,
        });
        let [tx_cap, hot_cap, cap] = self.caps.map(u128::from);
        let limits = wa::Limits {
            assets: vec![wa::AssetLimit { asset: Asset::Sol, decimals: 9, tx_cap, hot_cap, cap }],
            pinned: self.pinned.iter().copied().map(Party::Solana).collect(),
            token_accounts: vec![], amms: vec![], calls: vec![], permits: vec![], permit2: vec![],
            max_permit: 0, max_slippage_bps: 0, max_drawdown_bps: self.drawdown_bps,
        };
        let state = State::genesis(&charter, self.devices.read()?, limits, 0).map_err(why)?;
        let address = home_of(&short(&charter.ledger_key()), None, &short(&state.commitment()), self.number);
        charter.solana = Some(address_of(&address));
        Ok((charter, state))
    }

    pub fn creation_message(&self, inst: &Root) -> Digest {
        digest50_framed(b"solana-squared.custody-creation/v2", &[&wide(inst), &serde_json::to_vec(self).unwrap()])
    }

    pub fn route(&self, inst: &Root) -> Result<oblivious_naming::living::RoutedCapSlot, String> {
        let (c, _) = self.wallet(inst)?;
        Ok(oblivious_naming::living::RoutedCapSlot::WalletAuthority {
            charter_home: c.solana.unwrap(), charter_digest: c.digest()[..32].try_into().unwrap(),
        })
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub devices: Devices,
    pub key_epoch: u64,
    pub freeze_epoch: u64,
    pub nonce: u64,
    pub cold_nonce: u64,
    pub frozen_until: u64,
    pub clock: u64,
    pub log: Vec<(u64, u128)>,
    pub requests: u64,
    pub claim: Option<(u64, Devices, u64, Option<u64>)>,
    pub vetoed: Vec<u8>,
    pub high_water: String,
    pub turns: u64,
    pub history: String,
}

impl Opening {
    /// Reconstruct the state to sign from this opening and the original
    /// wallet state. Check its commitment against the certified account.
    pub fn apply(&self, state: &mut State) -> Result<(), String> {
        state.keys = self.devices.read()?;
        state.key_epoch = self.key_epoch;
        state.freeze_epoch = self.freeze_epoch;
        state.nonce = self.nonce;
        state.cold_nonce = self.cold_nonce;
        state.frozen_until = self.frozen_until;
        state.clock = self.clock;
        state.log = self.log.iter().map(|&(time,n)| Outflow { time, asset: Asset::Sol, amount: n }).collect();
        state.seats[0].count = self.requests;
        state.seats[0].claim = match &self.claim {
            None => None,
            Some((lane, keys, posted, ready)) => Some(wa::recovery::Claim { lane: *lane, keys: keys.read()?, posted_at: *posted, ready: *ready }),
        };
        state.vetoed = self.vetoed.clone();
        state.high_water = self.high_water.parse().map_err(why)?;
        state.turns = self.turns;
        state.history = bytes(&self.history)?;
        if state.vetoed.len() != state.keys.devices.len() {
            return Err("malformed wallet opening".into());
        }
        Ok(())
    }

    pub fn of(s: &State) -> Self {
        fn devices(keys: &Keys) -> Devices {
            let n = keys.devices.len();
            let need = [&keys.hot, &keys.standard, &keys.cold].map(|g| {
                (1..=n).find(|&i| g.open(((1u32 << i) - 1) as u16)).unwrap() as u8
            });
            Devices { keys: keys.devices.iter().map(|k| match k { Authority::MlDsa65(d) => hex::encode(d), _ => unreachable!() }).collect(), need }
        }
        Self {
            devices: devices(&s.keys), key_epoch: s.key_epoch, freeze_epoch: s.freeze_epoch, nonce: s.nonce, cold_nonce: s.cold_nonce,
            frozen_until: s.frozen_until, clock: s.clock, log: s.log.iter().map(|e| (e.time, e.amount)).collect(),
            requests: s.seats[0].count, claim: s.seats[0].claim.as_ref().map(|c| (c.lane, devices(&c.keys), c.posted_at, c.ready)),
            vetoed: s.vetoed.clone(),
            high_water: s.high_water.to_string(), turns: s.turns, history: hex::encode(s.history),
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Action {
    Create { signature: String },
    Hot { message: String },
    Standard { message: String, balance: u64, price: u64 },
    Cold { message: String },
    Freeze,
    OpenAnonymous { devices: Devices, proof: String },
    Veto,
    Tick { time: u64, releases: Vec<(u32, String)> },
    Finish,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub spec: Spec,
    pub before: Option<Opening>,
    pub action: Action,
    pub public_keys: Vec<String>,
    pub approvals: Vec<(u8, String)>,
    pub witnesses: Vec<(u8, String)>,
}

fn signatures(s: &[(u8, String)]) -> Result<wa::Approval, String> {
    s.iter().map(|(i, sig)| Ok((*i, wa::Proof::Signature(unhex("ML-DSA signature", sig)?)))).collect()
}

impl Request {
    pub fn turn(&self) -> Result<Turn, String> {
        let sol = |s: &str| unhex("Solana message", s).map(Payload::Solana);
        Ok(match &self.action {
            Action::Create { .. } => return Err("creation is not a wallet turn".into()),
            Action::Hot { message } => Turn::Spend { hot: true, payload: sol(message)?, quote: None },
            // SOL is the only asset in this account. Never let callers
            // reprice its high-water mark between two standard turns.
            Action::Standard { price, .. } if *price != 1_000_000_000 => return Err("quote in lamports".into()),
            Action::Standard { message, balance, price } => Turn::Spend { hot: false, payload: sol(message)?,
                quote: Some(Quote(vec![Holding { asset: Asset::Sol, balance: (*balance).into(), price: *price }])) },
            Action::Cold { message } => Turn::Cold(wa::ColdAct::Execute(sol(message)?)),
            Action::Freeze => Turn::Freeze,
            Action::OpenAnonymous { devices, proof } => Turn::OpenAnonymous {
                seat: 0, keys: devices.read()?, proof: Pqtr16Proof { proof: unhex("guardian proof", proof)? },
            },
            Action::Veto => Turn::VetoClaim { seat: 0 },
            Action::Tick { time, releases } => Turn::Tick { time: *time, releases: releases.iter().map(|(i, r)| {
                Ok((*i, pqtr_sched::Release::decode(&unhex("clock release", r)?).map_err(why)?))
            }).collect::<Result<_, String>>()? },
            Action::Finish => Turn::Finish { seat: 0 },
        })
    }

    fn prepare(&self, inst: &Root) -> Result<Prepared, String> {
        let (charter, mut before) = self.spec.wallet(inst)?;
        if let Some(view) = &self.before { view.apply(&mut before)?; }
        if self.public_keys.len() > 32 { return Err("too many device keys".into()); }
        let mut keys = DeviceKeys::default();
        for pk in &self.public_keys { keys.add(&unhex("public key", pk)?).ok_or("bad ML-DSA key")?; }
        let envelope = Envelope { turn: self.turn()?, approval: signatures(&self.approvals)?, witnesses: signatures(&self.witnesses)? };
        let admission = before.admit(&charter, &keys, &envelope).map_err(why)?;
        let (mut exits, mut fee) = (Vec::new(), 0u64);
        for e in admission.effects() {
            match e {
                SemanticEffect::Transfer { asset: Asset::Sol, to: Party::Solana(to), amount } =>
                    exits.push(Crossing::value(key_of(to), u64::try_from(*amount).map_err(why)?)),
                SemanticEffect::Fee { asset: Asset::Sol, amount } =>
                    fee = fee.checked_add(u64::try_from(*amount).map_err(why)?).ok_or("fee overflow")?,
                _ => return Err("a native wallet can only pay SOL".into()),
            }
        }
        let deltas = wa::settle::deltas_of(admission.effects(), &|_| None).map_err(why)?;
        let delta = deltas.first().map_or(0, |d| d.delta);
        let after = admission.settle(&Proven::default()).map_err(why)?;
        let at = key_of(&charter.solana.unwrap());
        let salt = short(&digest50_framed(b"solana-squared.custody-turn/v2", &[&wide(inst), &before.commitment(), &after.commitment()]));
        let tx = Transaction { salt, exits, fee, legs: vec![leg(at, short(&after.commitment()), delta, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() };
        Ok(Prepared { keys, leg: AuthorityLeg { charter, before, envelope }, after, tx, deltas })
    }
}

struct Prepared {
    keys: DeviceKeys,
    leg: AuthorityLeg,
    after: State,
    tx: Transaction,
    deltas: Vec<Delta>,
}

pub(super) fn verify(v: &Verifier<'_>, inst: &Root, vk: &Digest, st: &LegStatement, data: &[u8]) -> Result<(), String> {
    let request: Request = serde_json::from_slice(data).map_err(why)?;
    let p = request.prepare(inst)?;
    let key = p.leg.charter.ledger_key();
    let l = &p.tx.legs[0];
    if st.nonce != p.leg.before.turns || *vk != wide(&short(&key)) || st.tx != wide(&p.tx.digest()) || st.key != wide(&l.key)
        || st.before != wide(&short(&p.leg.before.commitment())) || st.after != wide(&l.commitment)
        || st.deltas != [Delta { asset: NATIVE, delta: l.moves.lamports }] {
        return Err("wallet leg differs from the admitted transaction".into());
    }
    // The step ledger uses truncated commitments and a salt/exits digest.
    // Only after checking every step field, supply the full openings and
    // signed Solana message digest to the native authority backend.
    let tx = match &p.leg.envelope.turn {
        Turn::Spend { payload: Payload::Solana(m), .. } | Turn::Cold(wa::ColdAct::Execute(Payload::Solana(m))) => tx_digest(m),
        _ => st.tx,
    };
    let full = LegStatement { tx, key: st.key, nonce: st.nonce, slot: st.slot, before: p.leg.before.commitment(), after: p.after.commitment(), deltas: p.deltas };
    let backend = AuthorityBackend::<Proof, _>::new(v, &p.keys, &|_| None, Proven::default());
    backend.leg(&key, &full, &LedgerProof::Authority(Box::new(p.leg))).then_some(()).ok_or_else(|| "wallet authority refused the leg".into())
}

pub(super) fn address(inst: &Root, hex: &str) -> Option<Root> {
    let r: Request = serde_json::from_slice(&hex::decode(hex).ok()?).ok()?;
    Some(key_of(&r.spec.wallet(inst).ok()?.0.solana?))
}

pub(super) fn run(w: &mut Work, env: &Env, data: Vec<u8>) -> Result<Value, String> {
    if data.len() > 16 << 20 { return Err("wallet turn too large".into()); }
    let request: Request = serde_json::from_slice(&data).map_err(why)?;
    let (c, s) = request.spec.wallet(&env.inst)?;
    let at = key_of(&c.solana.unwrap());
    let vk = vk_of(&VkDesc::WalletAuthority(c.ledger_key()));
    if let Action::Create { signature } = &request.action {
        names::v2::owner_signed(&request.spec.principal, &request.spec.creation_message(&env.inst), signature)?;
        let principal = w.state.names.v2.machine.entry(&bytes(&request.spec.name_key)?).ok_or("unregistered principal")?;
        // The lease wheel is advanced at seal, after this draft's actions.
        if principal.mode == panzk_zkvm::solana_squared::oblivious_directory_account::Mode::GlobalHandle
            && principal.lease_expiry <= w.slot() { return Err("expired handle".into()); }
        if principal.owner_pin != request.spec.principal || request.before.is_some() { return Err("wrong named principal".into()); }
        w.register(vk);
        w.batch.create(vk, None, short(&s.commitment()), request.spec.number).map_err(why)?;
        return Ok(json!({ "home": hex::encode(address_of(&at)), "charter_digest": hex::encode(&c.digest()[..32]), "state": Opening::of(&s) }));
    }
    let a = vk_account(w.batch.ledger(), &at)?;
    let p = request.prepare(&env.inst)?;
    if a.vk != wide(&vk) || a.commitment != wide(&short(&p.leg.before.commitment())) { return Err("stale wallet opening".into()); }
    // Only the executing ledger has the live port. The standalone
    // signature verifier has the fully signed quote and the leg deltas.
    if let Action::Standard { balance, .. } = request.action
        && net(&a.port, NATIVE) != i128::from(balance) { return Err("wrong quoted SOL balance".into()); }
    w.run(&p.tx, vec![Proof::WalletAuthority(data)])?;
    Ok(json!({ "home": hex::encode(address_of(&at)), "state": Opening::of(&p.after) }))
}
