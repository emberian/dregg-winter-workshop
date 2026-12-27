// SPDX-License-Identifier: AGPL-3.0-or-later
//! Device-side adapter for the fixed native payment port. A device checks
//! the actual Charter turn before using its separate Step signing key.
//! The child proves the native port policy. The private Charter checks are
//! an additional condition imposed by each honest device.
use dregg_belt::jorts_keccak::LeafLog;
use dregg_belt::{BeltLatchRecord, BeltLatchState};
use panzk_zkvm::solana_squared::{
    pq_wallet::{DeviceKeys, Proven},
    step::{self, Root, Signature, home_of, short, wide},
    wallet_authority_account::{self as port, Action, Policy},
};
use panzk_zkvm::verifier_machine::Descriptor;
use crate::{Asset, Authority, Charter, ColdAct, Envelope, Keys, Limits, Party, Refusal, SemanticEffect, State, Turn, belt::Log};

/// Each position in the wallet's keyset has an independent Step key.
/// The port's window and freeze are measured in ledger slots. The
/// charter's own clock still governs the separate device-side checks.
pub struct Native {
    pub devices: [Root; 3],
    pub payee: [u8; 32],
    pub window_slots: u64,
    pub freeze_slots: u64,
    pub drawdown_lamports: u64,
}

fn amount(x: u128) -> Result<u64, Refusal> {
    u64::try_from(x).ok().filter(|&n| n < step::LIMIT).ok_or(Refusal::Overflow)
}

impl Native {
    pub fn policy(&self, c: &Charter, s: &State) -> Result<Policy, Refusal> {
        let [a, b, d] = self.devices;
        if a == b || a == d || b == d || self.devices.contains(&[0; 4]) {
            return Err(Refusal::Keys("three distinct Step device keys required"));
        }
        if s.keys.devices.len() != 3 || s.keys.devices.iter().chain(&c.witnesses).any(|k| matches!(k, Authority::ZkPasskey { .. })) {
            return Err(Refusal::Keys("the native port requires three post-quantum devices and post-quantum witnesses"));
        }
        if s.keys != Keys::thresholds(s.keys.devices.clone(), [1, 2, 3])? {
            return Err(Refusal::Keys("the port requires the 1/2/3 threshold profile"));
        }
        if !s.limits.pinned.contains(&Party::Solana(self.payee)) {
            return Err(Refusal::Leg("the native payee is not pinned"));
        }
        if [self.window_slots, self.freeze_slots, self.drawdown_lamports].iter().any(|&v| v == 0 || v >= step::LIMIT) {
            return Err(Refusal::Limits("invalid slot window, freeze or drawdown budget"));
        }
        let l = s.limits.asset(&Asset::Sol)?;
        Ok(Policy {
            charter: short(&c.ledger_key()), devices: self.devices, payee: dsig_words(&self.payee),
            window: self.window_slots, per_tx: amount(l.tx_cap)?, hot: amount(l.hot_cap)?,
            standard: amount(l.cap)?, freeze_for: self.freeze_slots, drawdown: self.drawdown_lamports,
        })
    }

    /// Derive a new address under the installed bound descriptor. Returning
    /// the policy lets the caller register the same key with Step.
    pub fn genesis(&self, mut c: Charter, keys: Keys, limits: Limits, clock: u64, number: u64, descriptor: &Descriptor)
        -> Result<(Charter, State, Policy, port::State), Refusal>
    {
        c.solana = Some([0; 32]);
        let state = State::genesis(&c, keys, limits, clock)?;
        let policy = self.policy(&c, &state)?;
        let initial = port::State { wallet: short(&state.commitment()), ..Default::default() };
        let vk = policy.key(descriptor).bound_vk();
        let home = home_of(&vk, None, &initial.commitment(), number);
        c.solana = Some(wide(&home)[..32].try_into().unwrap());
        Ok((c, state, policy, initial))
    }

    /// Rebuild the exact payment, including its fee. Unknown effects and
    /// unproved stripped approvals cannot reach the Step signer.
    pub fn check(&self, c: &Charter, state: &State, keys: &DeviceKeys, envelope: &Envelope,
        proven: &Proven, before: &port::State, place: Location) -> Result<Checked, Refusal>
    {
        self.check_after(c, state, keys, &[], envelope, proven, before, place)
    }

    /// Apply authenticated clock ticks and private guardian openings since
    /// the last settlement. Their history is committed by the next state.
    /// The device still needs its own Step key to sign the port transition.
    pub fn check_after(&self, c: &Charter, prior: &State, keys: &DeviceKeys, updates: &[Envelope],
        envelope: &Envelope, proven: &Proven, before: &port::State, place: Location) -> Result<Checked, Refusal>
    {
        if before.wallet != short(&prior.commitment()) {
            return Err(Refusal::Leg("another wallet state"));
        }
        let mut current = prior.clone();
        for update in updates {
            if !matches!(&update.turn, Turn::Tick { .. } | Turn::OpenAnonymous { .. } | Turn::Finish { .. }) {
                return Err(Refusal::Leg("expected a clock or anonymous recovery update"));
            }
            let admitted = current.admit(c, keys, update)?;
            if !admitted.effects().is_empty() {
                return Err(Refusal::Leg("an update cannot move funds"));
            }
            current = admitted.settle(proven)?;
        }
        let state = &current;
        let policy = self.policy(c, state)?;
        let account = dsig_words(&c.solana.ok_or(Refusal::Foreign)?);
        let action = match &envelope.turn {
            Turn::Spend { hot: true, .. } => Action::Hot,
            Turn::Spend { hot: false, .. } => Action::Standard,
            Turn::Cold(ColdAct::Execute(_)) => Action::Cold,
            Turn::Freeze => Action::Freeze,
            Turn::Cold(ColdAct::Unfreeze) => Action::Thaw,
            _ => return Err(Refusal::Leg("not a native port action")),
        };
        let admission = state.admit(c, keys, envelope)?;
        let (mut paid, mut fee) = (None, None);
        for effect in admission.effects() {
            match effect {
                SemanticEffect::Transfer { asset: Asset::Sol, to: Party::Solana(to), amount: n }
                    if paid.is_none() && *to == self.payee => paid = Some(amount(*n)?),
                SemanticEffect::Fee { asset: Asset::Sol, amount: n } if fee.is_none() => fee = Some(amount(*n)?),
                _ => return Err(Refusal::Leg("expected only one native transfer to the pinned recipient")),
            }
        }
        let next = admission.settle(proven)?;
        let fee = fee.unwrap_or_default();
        let turn = port::Turn {
            policy, before: before.clone(), next_wallet: short(&next.commitment()), account, instance: place.instance,
            nonce: place.nonce, slot: place.slot, action, amount: paid.unwrap_or_default() + fee, fee,
            salt: short(&envelope.turn.digest()?),
        };
        turn.after().map_err(|_| Refusal::Leg("native port limits or freeze"))?;
        let approved = envelope.approval.iter().fold(0u16, |set, (i, _)| set | (1 << i));
        Ok(Checked { turn, next, approved })
    }
}

fn dsig_words(a: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(a[8*i..8*i+8].try_into().unwrap()))
}

pub struct Location {
    pub instance: Root,
    pub nonce: u64,
    pub slot: u64,
}

pub struct Checked {
    turn: port::Turn,
    next: State,
    approved: u16,
}

impl Checked {
    pub fn turn(&self) -> &port::Turn { &self.turn }
    pub fn next(&self) -> &State { &self.next }

    /// One log per device secret for its entire lifetime. No signature is
    /// produced until the checkpoint service acknowledges the binding.
    pub fn sign(&self, index: usize, key: &step::Keys, log: &mut Log) -> Result<Signature, Refusal> {
        let t = &self.turn;
        if t.policy.devices.get(index) != Some(&key.vk()) || self.approved & (1 << index) == 0 {
            return Err(Refusal::Approval("device did not approve this turn"));
        }
        let m = t.message().map_err(|_| Refusal::Leg("invalid native payment"))?;
        let record = BeltLatchRecord { epoch: t.nonce, msg_digest: wide(&m)[..32].try_into().unwrap(), retry_salt: [0; 32] };
        let error = |e| Refusal::Latch(format!("Step device: {e:?}"));
        let s = log.load().map_err(error)?;
        if !s.has_in_flight || s.record != record {
            if record.epoch < s.next_epoch { return Err(Refusal::Latch("nonce already consumed".into())); }
            let next = BeltLatchState::latched(record).ok_or(Refusal::Overflow)?;
            if s.has_in_flight {
                log.persist(&BeltLatchState::idle_at(s.next_epoch)).map_err(error)?;
            }
            log.persist(&next).map_err(error)?;
        }
        key.sign(t.nonce, &m).ok_or(Refusal::Approval("no signing leaf for this nonce"))
    }
}
