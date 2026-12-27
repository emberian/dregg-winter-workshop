// SPDX-License-Identifier: AGPL-3.0-or-later
//! A gate account that holds many withdrawals and releases each on the verdict of a committed network ([`Judge`]): Qwen3.5-0.8B,
//! all 24 layers, one withdrawal to a receipt; or a mixture of `MXFP4` experts, a window of withdrawals to a receipt
//! (Lean `PanZk.Zkvm.InferenceGateVault`, over the ERC-8551 machine of `InferenceGateModel`).
//!
//! Its key ([`GateKey`]) is three quorums of ML-DSA-65 devices and three periods. Its commitment is the digest of a [`Gate`].
//! A leg ([`GateLeg`]) shows the state before and one [`Move`]; the receiver checks the state ([`Gate::check`]), makes the move
//! itself ([`Gate::step`]) and compares. Nothing here is a circuit: in a step ledger the leg is a claim that the batch's proof
//! leaves and this module discharges ([`step::claims`](super::step::claims)).
//!
//! **Gear A, a receipt.** [`Move::Settle`] carries a receipt of the published weights over the withdrawal
//! (`dreggference_qwen_verify`, `dreggference_moe_verify`), hash-based and transparent. The receipt is bound to its actions: the
//! ledger's address, the gate's, and each action's number, recipient, amount and free balance when it was queued. A clean verdict
//! pays in the same transaction; a suspicious one holds the withdrawal for [`GateKey::lock`] slots. A window is settled one
//! withdrawal after the other, all or none (Lean `Moves`).
//!
//! **Gear B, a bond.** The operator posts a verdict without a receipt ([`Move::Post`]). It settles the withdrawal once its window
//! has passed ([`Move::Mature`]). Until the bond is gone anybody can show a receipt that says otherwise ([`Move::Challenge`]): nine
//! tenths of the bond are burned, a tenth goes to the finder, and every posted verdict falls. The amounts of all verdicts still in
//! their window stay within `audit_bps · burn(bond)`, and each within its epoch's cap (Lean `cap_deters`).
//!
//! **Gear C, time.** A withdrawal that nobody settled by its deadline goes to review ([`Move::Fallback`]), and one whose review
//! is over is paid ([`Move::Release`]). Neither asks for a verdict or a signature. The council can cancel until then.
//!
//! **The payee.** A leg that pays opens the transaction's digest ([`Opening`]) and accepts it only if what leaves the account goes
//! to the recipient, by an exit. In a step ledger the transaction touches the gate and nothing else, so no other account shares
//! that exit.
//!
//! What the gate may pay is `held`: lamports that came by [`Move::Fund`] or [`Move::Bond`]. A deposit made straight to the
//! account has no leg, so the gate does not count it.

use std::collections::BTreeMap;

use dreggference_moe_verify::screen::MoeScreen;
use dreggference_qwen_verify::claim::{Ruling, Screen, Withdrawal, Word, uint};

use super::evidence::Address;
use super::pq_wallet::{Keyset, SignedApproval};
use super::step::Root;
use super::{Digest, solana_key};
use crate::bushel_host::digest50;

/// The address whose lamports Solana burns.
pub const INCINERATOR: Address =
    [0, 51, 144, 114, 141, 52, 17, 96, 121, 189, 201, 17, 191, 255, 0, 219, 212, 77, 46, 205, 204, 247, 156, 166, 225, 0, 56, 225, 0, 0, 0, 0];

/// A withdrawal's amounts are claimed in units of which a coin has 10^18. A lamport is this many of them.
const UNITS: u128 = 1_000_000_000;
/// Amounts and slots are below this.
const LIMIT: u64 = 1 << 62;

const PENDING: u8 = 1;
const SETTLED: u8 = 2;
const FALLEN: u8 = 3;
const CANCELLED: u8 = 4;

/// Bits of [`Config::classes`], by the numbers of ERC-8551's `AssuranceClass`.
pub const VALIDITY_PROOF: u8 = 1 << 1;
pub const OPTIMISTIC: u8 = 1 << 3;

/// What an account's key fixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateKey {
    /// Who queues withdrawals.
    pub owner: Keyset,
    /// Who cancels them, and proposes configurations.
    pub council: Keyset,
    /// Whose bond stands behind posted verdicts.
    pub operator: Keyset,
    /// Slots a withdrawal called suspicious waits.
    pub lock: u64,
    /// Slots of review that a late fallback leaves.
    pub review: u64,
    /// Slots a proposed configuration waits.
    pub delay: u64,
}

impl GateKey {
    pub fn digest(&self) -> Digest {
        let periods = [self.lock, self.review, self.delay].map(u64::to_le_bytes).concat();
        digest50(b"solana-squared.vk.qwen-gate/v1", &[&self.owner.digest(), &self.council.digest(), &self.operator.digest(), &periods])
    }
}

/// The configuration of an epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// What [`Screens::add`] returns: the network's commitment and its policy's.
    pub model: Word,
    pub policy: Word,
    /// The assurance classes a verdict may have.
    pub classes: u8,
    /// The largest withdrawal a posted verdict may settle.
    pub cap: u64,
    /// How likely a false verdict is refuted, in basis points: what the bond is counted at.
    pub audit_bps: u64,
    /// Slots a posted verdict waits to be refuted.
    pub window: u64,
    /// Slots a withdrawal waits for a verdict.
    pub grace: u64,
    pub activates_at: u64,
}

impl Config {
    fn ok(&self) -> bool {
        self.classes != 0
            && self.classes & !(VALIDITY_PROOF | OPTIMISTIC) == 0
            && self.audit_bps <= 10_000
            && (1..=self.grace).contains(&self.window)
            && self.grace < LIMIT
            && self.activates_at < LIMIT
    }
}

/// A withdrawal (Lean `InferenceGate.Action`), with what its request was made of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub recipient: Address,
    pub amount: u64,
    /// What was held and owed to nobody when it was queued.
    pub free: u64,
    /// The gate had not paid the recipient before.
    pub is_new: bool,
    pub queued_at: u64,
    pub deadline: u64,
    pub unlock_at: u64,
    pub epoch: u64,
    pub status: u8,
    pub released: bool,
}

impl Action {
    fn open(&self) -> bool {
        self.status != CANCELLED && !self.released
    }
}

/// A verdict the operator posted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Posted {
    pub id: u64,
    pub ruling: Ruling,
    pub matures_at: u64,
}

/// The state of a gate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gate {
    /// Lamports for withdrawals.
    pub held: u64,
    /// The operator's.
    pub bond: u64,
    /// Recipients that were paid: the ones it opened with, and its own.
    pub known: Vec<Address>,
    /// Epochs 1, 2, …; the last is in force.
    pub configs: Vec<Config>,
    pub next: Option<Config>,
    /// Actions 1, 2, …
    pub actions: Vec<Action>,
    pub posted: Vec<Posted>,
}

/// One step of a gate.
#[derive(Clone, Debug)]
pub enum Move {
    /// Anyone adds lamports for withdrawals.
    Fund { amount: u64 },
    /// The owner.
    Queue { recipient: Address, amount: u64 },
    /// Anyone, with one receipt for all of `ids`, which are of one epoch.
    Settle { ids: Vec<u64>, evidence: Vec<u8> },
    /// Anyone adds to the operator's bond.
    Bond { amount: u64 },
    /// The operator.
    Post { id: u64, ruling: Ruling },
    /// Anyone, once a posted verdict's window has passed.
    Mature { id: u64 },
    /// Anyone, with a receipt that says otherwise than a posted verdict.
    Challenge { id: u64, finder: Address, evidence: Vec<u8> },
    /// The operator takes its bond, with no verdict in its window.
    Unbond { to: Address },
    /// Anyone, after the deadline.
    Fallback { id: u64 },
    /// Anyone, after the review.
    Release { id: u64 },
    /// The council, before the withdrawal is paid or its review is over.
    Cancel { id: u64 },
    /// The council.
    Propose { config: Config },
    /// Anyone, once the proposed configuration has waited.
    Apply,
}

/// Lamports a move takes in and pays out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Flow {
    pub taken: u64,
    pub paid: Vec<(Address, u64)>,
}

/// Where a gate is: the address that names its ledger, and its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub ledger: Address,
    pub gate: Address,
}

/// A network that rules on withdrawals.
pub enum Judge {
    /// `" safe"` or `" fraud"` after sixteen tokens. A receipt is for one withdrawal.
    Qwen(Screen),
    /// A receipt is for a window.
    Moe(MoeScreen),
}

impl From<Screen> for Judge {
    fn from(s: Screen) -> Self {
        Judge::Qwen(s)
    }
}

impl From<MoeScreen> for Judge {
    fn from(s: MoeScreen) -> Self {
        Judge::Moe(s)
    }
}

impl Judge {
    fn commitments(&self) -> (Word, Word) {
        match self {
            Judge::Qwen(s) => (s.model_commitment(), s.policy_commitment()),
            Judge::Moe(s) => (s.model_commitment(), s.policy_commitment()),
        }
    }

    /// The ruling on each withdrawal that `evidence` is a receipt for.
    fn rule(&self, window: &[Withdrawal], evidence: &[u8]) -> Result<Vec<Ruling>, String> {
        match (self, window) {
            (Judge::Qwen(s), [w]) => Ok(vec![s.rule(w, evidence)?]),
            (Judge::Qwen(_), _) => no("a receipt of this model is for one withdrawal"),
            (Judge::Moe(s), _) => s.rule(window, evidence),
        }
    }

    /// Whether `evidence` is a receipt for `w` whose output is not `posted`. An output that is no ruling is not it either.
    fn refutes(&self, w: &Withdrawal, evidence: &[u8], posted: Ruling) -> Result<bool, String> {
        Ok(match self {
            Judge::Qwen(s) => Ruling::of_token(s.token(w, evidence)?) != Some(posted),
            Judge::Moe(s) => s.rule(std::slice::from_ref(w), evidence)? != [posted],
        })
    }
}

/// The judges a receiver knows, by model and policy.
#[derive(Default)]
pub struct Screens(BTreeMap<(Word, Word), Judge>);

impl Screens {
    /// Know `judge`: its model's and policy's commitments.
    pub fn add(&mut self, judge: impl Into<Judge>) -> (Word, Word) {
        let judge = judge.into();
        let k = judge.commitments();
        self.0.insert(k, judge);
        k
    }

    fn of(&self, c: &Config) -> Result<&Judge, String> {
        self.0.get(&(c.model, c.policy)).ok_or_else(|| "a model or policy this receiver does not know".into())
    }
}

/// What a slashed bond of `s` burns and pays its finder (Lean `burnOf`, `bountyOf`).
pub fn slash(s: u64) -> (u64, u64) {
    (s - s / 10, s / 10)
}

fn no<T>(why: &str) -> Result<T, String> {
    Err(why.into())
}

fn sum(l: impl Iterator<Item = u64>) -> u128 {
    l.map(u128::from).sum()
}

impl Gate {
    /// A gate with nothing in it. `known` are recipients its owner paid before.
    pub fn new(config: Config, known: Vec<Address>) -> Self {
        Gate { held: 0, bond: 0, known, configs: vec![config], next: None, actions: Vec::new(), posted: Vec::new() }
    }

    fn bytes(&self) -> Vec<u8> {
        fn config(b: &mut Vec<u8>, c: &Config) {
            b.extend(c.model);
            b.extend(c.policy);
            b.push(c.classes);
            [c.cap, c.audit_bps, c.window, c.grace, c.activates_at].iter().for_each(|v| b.extend(v.to_le_bytes()));
        }
        let mut b = Vec::new();
        let lengths = [self.known.len(), self.configs.len(), self.next.is_some() as usize, self.actions.len(), self.posted.len()];
        [self.held, self.bond].into_iter().chain(lengths.map(|n| n as u64)).for_each(|v| b.extend(v.to_le_bytes()));
        b.extend(self.known.as_flattened());
        self.configs.iter().chain(&self.next).for_each(|c| config(&mut b, c));
        for a in &self.actions {
            b.extend(a.recipient);
            [a.amount, a.free, a.queued_at, a.deadline, a.unlock_at, a.epoch].iter().for_each(|v| b.extend(v.to_le_bytes()));
            b.extend([a.is_new as u8, a.status, a.released as u8]);
        }
        for p in &self.posted {
            [p.id, p.matures_at].iter().for_each(|v| b.extend(v.to_le_bytes()));
            b.extend(p.ruling.output());
        }
        b
    }

    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.qwen-gate/v1", &[&self.bytes()])
    }

    /// Lamports owed to open withdrawals.
    pub fn reserved(&self) -> u128 {
        sum(self.actions.iter().filter(|a| a.open()).map(|a| a.amount))
    }

    pub fn action(&self, id: u64) -> Result<&Action, String> {
        usize::try_from(id).ok().and_then(|i| self.actions.get(i.checked_sub(1)?)).ok_or_else(|| "no such withdrawal".into())
    }

    fn config(&self, a: &Action) -> Result<&Config, String> {
        usize::try_from(a.epoch).ok().and_then(|e| self.configs.get(e.checked_sub(1)?)).ok_or_else(|| "no such epoch".into())
    }

    /// The amounts of the posted verdicts still in their window (Lean `valueAtRisk`).
    pub fn value_at_risk(&self, slot: u64) -> Result<u128, String> {
        self.posted.iter().filter(|p| slot < p.matures_at).try_fold(0, |s, p| Ok(s + self.action(p.id)?.amount as u128))
    }

    /// The bond covers every verdict in its window, counted at the audit rate of each one's epoch.
    fn covered(&self, slot: u64) -> Result<bool, String> {
        let (at_risk, burn) = (self.value_at_risk(slot)?, slash(self.bond).0 as u128);
        for p in self.posted.iter().filter(|p| slot < p.matures_at) {
            if 10_000 * at_risk > self.config(self.action(p.id)?)?.audit_bps as u128 * burn {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The state is one the machine keeps (Lean `Vault.Good`). A leg is refused from any other, whoever made the account.
    pub fn check(&self, slot: u64) -> Result<(), String> {
        let small = [self.held, self.bond, slot].iter().all(|v| *v < LIMIT);
        if !small || self.configs.is_empty() || !self.configs.iter().chain(&self.next).all(Config::ok) {
            return no("not a gate's state: its amounts or configurations");
        }
        for a in &self.actions {
            self.config(a)?;
            let small = [a.amount, a.free, a.queued_at, a.deadline, a.unlock_at].iter().all(|v| *v < LIMIT);
            let shape = match a.status {
                PENDING => a.unlock_at == 0 && !a.released,
                SETTLED | FALLEN => a.released || a.unlock_at != 0,
                CANCELLED => !a.released,
                _ => false,
            };
            if !small || !shape {
                return no("not a gate's state: a withdrawal");
            }
        }
        if self.reserved() > self.held as u128 {
            return no("not a gate's state: more is owed than held");
        }
        let twice = |i: usize| self.posted[..i].iter().any(|q| q.id == self.posted[i].id);
        if (0..self.posted.len()).any(twice) || !self.covered(slot)? {
            return no("not a gate's state: its posted verdicts");
        }
        Ok(())
    }

    /// The withdrawal as the model is asked about it.
    pub fn withdrawal(&self, at: &Place, id: u64) -> Result<Withdrawal, String> {
        let a = self.action(id)?;
        Ok(Withdrawal {
            chain: at.ledger,
            gate: at.gate,
            id: uint(id as u128),
            recipient: a.recipient,
            amount: a.amount as u128 * UNITS,
            free_balance: a.free as u128 * UNITS,
            new_recipient: a.is_new,
        })
    }

    /// Settle a pending withdrawal by a verdict.
    fn settle(&mut self, key: &GateKey, slot: u64, id: u64, ruling: Ruling, flow: &mut Flow) -> Result<(), String> {
        let a = self.action(id)?;
        if a.status != PENDING {
            return no("the withdrawal is not pending");
        }
        if slot > a.deadline {
            return no("the deadline is past");
        }
        self.actions[id as usize - 1].status = SETTLED;
        match ruling {
            Ruling::Clean => self.pay(id, flow),
            Ruling::Suspicious => {
                self.actions[id as usize - 1].unlock_at = later(slot, key.lock)?;
                Ok(())
            }
        }
    }

    fn pay(&mut self, id: u64, flow: &mut Flow) -> Result<(), String> {
        let a = &mut self.actions[id as usize - 1];
        a.released = true;
        self.held = self.held.checked_sub(a.amount).ok_or("less is held than owed")?;
        flow.paid.push((a.recipient, a.amount));
        if !self.known.contains(&a.recipient) {
            self.known.push(a.recipient);
        }
        Ok(())
    }

    /// **The machine**: the state `m` leaves in slot `slot` and what it moves (Lean `Vault.step`). Whose signature it needs is
    /// [`signer`]'s to say.
    pub fn step(&self, key: &GateKey, at: &Place, slot: u64, screens: &Screens, m: &Move) -> Result<(Gate, Flow), String> {
        if key.lock == 0 || key.delay == 0 {
            return no("a key without periods");
        }
        self.check(slot)?;
        let (mut g, mut flow) = (self.clone(), Flow::default());
        match m {
            Move::Fund { amount } | Move::Bond { amount } => {
                let to = if let Move::Fund { .. } = m { &mut g.held } else { &mut g.bond };
                *to = to.checked_add(*amount).filter(|v| *amount != 0 && *v < LIMIT).ok_or("an amount")?;
                flow.taken = *amount;
            }
            Move::Queue { recipient, amount } => {
                let free = self.held - self.reserved() as u64;
                if *amount == 0 || *amount > free {
                    return no("more than is free");
                }
                let (epoch, config) = (self.configs.len() as u64, self.configs.last().expect("a checked state"));
                g.actions.push(Action {
                    recipient: *recipient,
                    amount: *amount,
                    free,
                    is_new: !self.known.contains(recipient),
                    queued_at: slot,
                    deadline: later(slot, config.grace)?,
                    unlock_at: 0,
                    epoch,
                    status: PENDING,
                    released: false,
                });
            }
            Move::Settle { ids, evidence } => {
                let epoch = self.action(*ids.first().ok_or("no withdrawals")?)?.epoch;
                if ids.iter().any(|id| self.action(*id).map_or(true, |a| a.epoch != epoch)) {
                    return no("not withdrawals of one epoch");
                }
                let config = self.config(self.action(ids[0])?)?;
                if config.classes & VALIDITY_PROOF == 0 {
                    return no("the withdrawal's epoch takes no receipts");
                }
                let window = ids.iter().map(|id| self.withdrawal(at, *id)).collect::<Result<Vec<_>, _>>()?;
                let rulings = screens.of(config)?.rule(&window, evidence)?;
                for (id, ruling) in ids.iter().zip(rulings) {
                    if self.posted.iter().any(|p| p.id == *id && p.ruling != ruling) {
                        return no("the posted verdict is false: it is challenged first");
                    }
                    // A withdrawal named twice is not pending the second time.
                    g.settle(key, slot, *id, ruling, &mut flow)?;
                }
            }
            Move::Post { id, ruling } => {
                let a = self.action(*id)?;
                let config = self.config(a)?;
                let matures_at = later(slot, config.window)?;
                if a.status != PENDING || matures_at > a.deadline {
                    return no("the withdrawal does not wait for a verdict that long");
                }
                if config.classes & OPTIMISTIC == 0 || a.amount > config.cap {
                    return no("the withdrawal's epoch takes no bond for this amount");
                }
                if self.posted.iter().any(|p| p.id == *id) {
                    return no("a verdict is posted");
                }
                g.posted.push(Posted { id: *id, ruling: *ruling, matures_at });
                if !g.covered(slot)? {
                    return no("the bond does not cover the verdicts in their window");
                }
            }
            Move::Mature { id } => {
                let p = self.posted.iter().find(|p| p.id == *id).ok_or("no verdict is posted")?;
                if slot < p.matures_at {
                    return no("the verdict's window is not over");
                }
                g.settle(key, slot, *id, p.ruling, &mut flow)?;
            }
            Move::Challenge { id, finder, evidence } => {
                let p = self.posted.iter().find(|p| p.id == *id).ok_or("no verdict is posted")?;
                if !screens.of(self.config(self.action(*id)?)?)?.refutes(&self.withdrawal(at, *id)?, evidence, p.ruling)? {
                    return no("the posted verdict is true");
                }
                let (burned, bounty) = slash(self.bond);
                flow.paid.extend([(INCINERATOR, burned), (*finder, bounty)].into_iter().filter(|e| e.1 != 0));
                g.bond = 0;
                g.posted.clear();
            }
            Move::Unbond { to } => {
                if self.value_at_risk(slot)? != 0 || self.bond == 0 {
                    return no("a verdict is in its window, or there is no bond");
                }
                flow.paid.push((*to, self.bond));
                g.bond = 0;
                g.posted.clear();
            }
            Move::Fallback { id } => {
                let a = self.action(*id)?;
                if a.status != PENDING || slot <= a.deadline {
                    return no("the withdrawal still waits for its verdict");
                }
                let unlock_at = later(a.queued_at, key.lock)?.max(later(slot, key.review)?);
                let a = &mut g.actions[*id as usize - 1];
                (a.status, a.unlock_at) = (FALLEN, unlock_at);
            }
            Move::Release { id } => {
                let a = self.action(*id)?;
                if !a.open() || a.unlock_at == 0 || slot < a.unlock_at {
                    return no("the withdrawal's review is not over, or it is closed");
                }
                g.pay(*id, &mut flow)?;
            }
            Move::Cancel { id } => {
                let a = self.action(*id)?;
                if !a.open() || (a.unlock_at != 0 && slot >= a.unlock_at) {
                    return no("the withdrawal is closed, or its review is over");
                }
                g.actions[*id as usize - 1].status = CANCELLED;
            }
            Move::Propose { config } => {
                let config = Config { activates_at: later(slot, key.delay)?, ..*config };
                if !config.ok() {
                    return no("a configuration");
                }
                g.next = Some(config);
            }
            Move::Apply => {
                let next = self.next.filter(|c| c.activates_at <= slot).ok_or("no configuration has waited")?;
                g.configs.push(next);
                g.next = None;
            }
        }
        // A verdict out of its window whose withdrawal is closed has nothing left to do.
        g.posted.retain(|p| slot < p.matures_at || g.actions[p.id as usize - 1].status == PENDING);
        Ok((g, flow))
    }
}

/// `n` slots after `slot`.
fn later(slot: u64, n: u64) -> Result<u64, String> {
    slot.checked_add(n).filter(|v| *v < LIMIT).ok_or_else(|| "a slot".into())
}

/// Whose devices sign a move; `None`: anyone may make it.
pub fn signer<'a>(key: &'a GateKey, m: &Move) -> Option<&'a Keyset> {
    match m {
        Move::Queue { .. } => Some(&key.owner),
        Move::Cancel { .. } | Move::Propose { .. } => Some(&key.council),
        Move::Post { .. } | Move::Unbond { .. } => Some(&key.operator),
        _ => None,
    }
}

/// What a leg's transaction is, for a leg that pays.
#[derive(Clone, Debug)]
pub enum Opening {
    /// In a step ledger: its salt. The rest of the digest is the gate's exits and its key.
    Salt(Root),
    /// In a kernel's ledger: its message, whose exits out of the gate are what it pays.
    Message(Vec<u8>),
}

/// A leg of a gate.
#[derive(Clone, Debug)]
pub struct GateLeg {
    pub key: GateKey,
    pub before: Gate,
    pub action: Move,
    /// Of [`signer`]'s devices, over what a wallet's leg signs. Empty when anyone may make the move.
    pub approval: SignedApproval,
    pub opening: Opening,
}

/// The Solana address a ledger's name or an account's key is.
pub fn address_of(k: &Digest) -> Result<Address, String> {
    let a = *k.first_chunk::<32>().expect("50 bytes");
    if solana_key(&a) == *k { Ok(a) } else { no("a gate at no Solana address") }
}
