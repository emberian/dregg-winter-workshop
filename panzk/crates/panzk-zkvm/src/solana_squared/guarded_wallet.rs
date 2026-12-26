// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts of devices and guardians (Lean `PanZk.Bushel.GuardedWallet`, definition by definition).
//!
//! The account's key is a [`Policy`]: the guardians' `pqtr-sched` commitments, who may post a recovery request,
//! the recovery [`Formula`] and its delay. The commitment holds the [`State`]: the devices in force, the freeze, and
//! one request slot a poster. A [`WalletLeg`] shows the state before and one [`Move`], and its receiver makes the move
//! itself ([`WalletLeg::check`], Lean `accepts`).
//!
//! * A quorum of the devices signs a spend, a rotation, a cancellation and an unfreeze; fewer, if the keyset says so, a
//!   freeze. A leg that moves anything is a spend (Lean `funds_need_quorum`). A ledger's leg lists lamports also when none move, and a zero is no spend (`moving`).
//! * A poster signs a request for a new keyset, in its own slot: what others post is in nobody's way
//!   (`post_leaves_others`). The request gets a lane no request had before (`laneOf_inj`).
//! * After the delay anybody finishes the request with guardians' releases of that lane's event, each the 64-byte seed
//!   committed for it (`release_sound`), when they satisfy the formula. That moves nothing (`finish_needs_guardians`).
//!
//! No key of a guardian signs for the account at any time, and no guardian holds a share of one. A guardian commits one
//! schedule a wallet: a release is for the event it names, and a schedule two wallets list would serve both.

use pqtr_core::Slot as EventSlot;
use pqtr_sched::{Commitment, Kind, Release, Tag};

use super::pq_wallet::{DeviceKeys, Keyset, SigClaim, SignedApproval, StrippedApproval, check_signed, claims_of};
use super::{Digest, LegStatement};
use crate::bushel_host::digest50;

/// The devices in force: how many sign, and how many freeze.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Devices {
    pub keys: Vec<Digest>,
    pub need: u8,
    pub freeze: u8,
}

impl Devices {
    pub fn well_formed(&self) -> bool {
        let n = self.keys.len();
        (1..=n).contains(&(self.need as usize)) && (1..=n).contains(&(self.freeze as usize))
    }

    fn quorum(&self, need: u8) -> Keyset {
        Keyset { need, devices: self.keys.clone() }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        u(out, self.need as u64);
        u(out, self.freeze as u64);
        u(out, self.keys.len() as u64);
        out.extend(self.keys.iter().flatten());
    }
}

fn u(out: &mut Vec<u8>, v: u64) {
    out.extend(v.to_le_bytes());
}

/// A monotone formula over guardians' releases and time since the request (Lean `Formula`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Formula {
    /// The guardian at this place released the request's event.
    Guardian(u32),
    /// This many slots since the request.
    After(u64),
    /// At least so many of these.
    Threshold(u32, Vec<Formula>),
}

impl Formula {
    pub fn eval(&self, released: &dyn Fn(u32) -> bool, elapsed: u64) -> bool {
        match self {
            Formula::Guardian(i) => released(*i),
            Formula::After(t) => *t <= elapsed,
            Formula::Threshold(k, l) => l.iter().filter(|f| f.eval(released, elapsed)).count() >= *k as usize,
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Formula::Guardian(i) => {
                out.push(0);
                u(out, *i as u64);
            }
            Formula::After(t) => {
                out.push(1);
                u(out, *t);
            }
            Formula::Threshold(k, l) => {
                out.push(2);
                u(out, *k as u64);
                u(out, l.len() as u64);
                l.iter().for_each(|f| f.encode(out));
            }
        }
    }
}

/// An account's key. It never changes; the devices do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub guardians: Vec<Commitment>,
    /// Who may post a request, by their ML-DSA-65 keys' digests ([`super::pq_wallet::device_digest`]).
    pub posters: Vec<Digest>,
    pub recovery: Formula,
    /// Slots from a request to its finish, at least.
    pub delay: u64,
}

impl Policy {
    pub fn digest(&self) -> Digest {
        let mut b = Vec::new();
        u(&mut b, self.guardians.len() as u64);
        for g in &self.guardians {
            b.extend(g.member.to_le_bytes());
            u(&mut b, g.chain_id);
            u(&mut b, g.epoch);
            b.extend(g.count.to_le_bytes());
            b.extend(g.root);
        }
        u(&mut b, self.posters.len() as u64);
        b.extend(self.posters.iter().flatten());
        self.recovery.encode(&mut b);
        u(&mut b, self.delay);
        digest50(b"solana-squared.vk.guarded-wallet/v1", &[&b])
    }
}

/// The event a guardian releases for a request's lane (Lean `eventOf`).
pub fn event(g: &Commitment, lane: u64) -> Tag {
    Tag::new(Kind::OwnChain, EventSlot { chain_id: g.chain_id, epoch: g.epoch, round: lane, outcome: 0 })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub lane: u64,
    pub devices: Devices,
    pub posted_at: u64,
}

/// A poster's place: how many requests it posted, and the one that stands.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Slot {
    pub count: u64,
    pub request: Option<Request>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub devices: Devices,
    pub keyset_epoch: u64,
    pub freeze_epoch: u64,
    pub frozen: bool,
    pub slots: Vec<Slot>,
}

/// One step of a wallet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    /// The leg moves what it states. The devices.
    Spend,
    /// As few devices as the keyset lets.
    Freeze,
    Unfreeze,
    Rotate(Devices),
    /// The devices end every request.
    Cancel,
    /// The poster at this place asks for other devices.
    Post(u32, Devices),
    /// Anybody, for the request in this slot, with releases by their guardians' places.
    Finish(u32, Vec<(u32, Release)>),
}

impl State {
    pub fn new(policy: &Policy, devices: Devices) -> Self {
        State { devices, keyset_epoch: 0, freeze_epoch: 0, frozen: false, slots: vec![Slot::default(); policy.posters.len()] }
    }

    fn bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        self.devices.encode(&mut b);
        u(&mut b, self.keyset_epoch);
        u(&mut b, self.freeze_epoch);
        b.push(self.frozen as u8);
        u(&mut b, self.slots.len() as u64);
        for s in &self.slots {
            u(&mut b, s.count);
            b.push(s.request.is_some() as u8);
            if let Some(r) = &s.request {
                u(&mut b, r.lane);
                u(&mut b, r.posted_at);
                r.devices.encode(&mut b);
            }
        }
        b
    }

    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.guarded-wallet/v1", &[&self.bytes()])
    }

    /// The lane the next request of poster `i` gets (Lean `laneOf`).
    pub fn next_lane(&self, i: u32) -> Option<u64> {
        let s = self.slots.get(i as usize)?;
        (self.slots.len() as u64).checked_mul(s.count)?.checked_add(i as u64)
    }

    fn replaced(&self, devices: &Devices) -> Result<Self, String> {
        let keyset_epoch = self.keyset_epoch.checked_add(1).ok_or("the last keyset epoch")?;
        Ok(State { devices: devices.clone(), keyset_epoch, ..self.cleared() })
    }

    fn cleared(&self) -> Self {
        let slots = self.slots.iter().map(|s| Slot { count: s.count, request: None }).collect();
        State { slots, ..self.clone() }
    }

    /// The state after a move at `slot` (Lean `next`), whoever signed it.
    pub fn next(&self, policy: &Policy, slot: u64, m: &Move) -> Result<Self, String> {
        let mut s = self.clone();
        match m {
            Move::Spend if self.frozen => return Err("the wallet is frozen".into()),
            Move::Spend => {}
            Move::Freeze => (s.frozen, s.freeze_epoch) = (true, self.freeze_epoch.checked_add(1).ok_or("the last freeze epoch")?),
            Move::Unfreeze if !self.frozen => return Err("the wallet is not frozen".into()),
            Move::Unfreeze => s.frozen = false,
            Move::Rotate(d) | Move::Post(_, d) if !d.well_formed() => return Err("a quorum the devices cannot make".into()),
            Move::Rotate(d) => return self.replaced(d),
            Move::Cancel => return Ok(self.cleared()),
            Move::Post(i, d) => {
                let lane = self.next_lane(*i).ok_or("no such poster, or no lane left")?;
                let count = self.slots[*i as usize].count.checked_add(1).ok_or("no lane left")?;
                s.slots[*i as usize] = Slot { count, request: Some(Request { lane, devices: d.clone(), posted_at: slot }) };
            }
            Move::Finish(i, releases) => {
                let r = self.slots.get(*i as usize).and_then(|s| s.request.as_ref()).ok_or("no request there")?;
                let elapsed = slot.checked_sub(r.posted_at).filter(|e| *e >= policy.delay).ok_or("the delay is not over")?;
                let released = |i: u32| {
                    let g = policy.guardians.get(i as usize);
                    g.is_some_and(|g| releases.iter().any(|(j, x)| *j == i && x.verify(g, event(g, r.lane)).is_ok()))
                };
                if !policy.recovery.eval(&released, elapsed) {
                    return Err("the releases do not satisfy the recovery formula".into());
                }
                return self.replaced(&r.devices);
            }
        }
        Ok(s)
    }
}

/// The signatures of a move, or what stands for them until the batch's aggregate is checked.
#[derive(Clone, Debug)]
pub enum Approval {
    Signed(SignedApproval),
    Stripped(StrippedApproval),
}

/// A leg of such an account.
#[derive(Clone, Debug)]
pub struct WalletLeg {
    pub policy: Policy,
    pub before: State,
    pub action: Move,
    /// Empty for a finish.
    pub approval: Approval,
}

impl WalletLeg {
    /// Who must sign the move: the devices in force, or a poster. `None`: nobody.
    fn signers(&self) -> Result<Option<Keyset>, String> {
        let d = &self.before.devices;
        Ok(match &self.action {
            Move::Spend | Move::Unfreeze | Move::Rotate(_) | Move::Cancel => Some(d.quorum(d.need)),
            Move::Freeze => Some(d.quorum(d.freeze)),
            Move::Post(i, _) => {
                let poster = *self.policy.posters.get(*i as usize).ok_or("no such poster")?;
                Some(Keyset { need: 1, devices: vec![poster] })
            }
            Move::Finish(..) => None,
        })
    }

    /// Lean `makes`: the wallet after the move at `slot`, `signed` being what is signed of it, and `funds` whether anything moves. And the claims that a stripped approval leaves to an aggregate.
    pub fn makes(&self, keys: &DeviceKeys, slot: u64, signed: &Digest, funds: bool) -> Result<(State, Vec<SigClaim>), String> {
        if funds && self.action != Move::Spend {
            return Err("a move that is no spend moves something".into());
        }
        let claims = match (self.signers()?, &self.approval) {
            (None, _) => Vec::new(),
            (Some(k), Approval::Signed(a)) => check_signed(keys, &k, signed, a).map(|()| Vec::new())?,
            (Some(k), Approval::Stripped(a)) => claims_of(keys, &k, signed, a)?,
        };
        Ok((self.before.next(&self.policy, slot, &self.action)?, claims))
    }

    /// Lean `accepts`, of a leg whose account has this policy's key; `signed` is what its signers sign of `st`, and
    /// `name` how the ledger names a digest.
    pub fn check(&self, keys: &DeviceKeys, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<Vec<SigClaim>, String> {
        if name(&self.before.commitment()) != st.before || self.before.slots.len() != self.policy.posters.len() {
            return Err("not the wallet's state".into());
        }
        let (after, claims) = self.makes(keys, st.slot, signed, st.deltas.iter().any(|d| d.delta != 0))?;
        if name(&after.commitment()) != st.after {
            return Err("the wallet's state after".into());
        }
        Ok(claims)
    }
}
