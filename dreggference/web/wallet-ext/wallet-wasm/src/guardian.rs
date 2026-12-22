// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts of devices and guardians, as pages describe them to the wallet. What a move does and whether a recovery may finish is
//! `solana_squared::guarded_wallet`'s to say ([`State::next`]), whose state and policy these are read into.
//!
//! Each guardian committed a `pqtr-sched` tree of events. For a recovery at a lane it releases the 64-byte seed of that lane's leaf. It
//! signs nothing and holds no share of a key.

use pqtr_sched::{Commitment, Release};

use crate::engine::guarded_wallet::{self as engine, State, event};
use crate::json::{Hex, Num};

type H50 = Hex<50>;

record! {
    #[derive(Clone, Debug)]
    pub struct Devices {
        pub keys: Vec<H50>,
        pub need: u8,
        pub freeze: u8,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Guardian {
        member: u32,
        chain_id: Num,
        epoch: Num,
        count: u32,
        root: Hex<32>,
    }
}

choice! {
    /// A monotone formula over guardians' releases and slots since the request.
    #[derive(Clone, Debug)]
    pub enum Formula {
        Guardian(u32),
        After(Num),
        Threshold { need: u32, of: Vec<Formula> },
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Policy {
        guardians: Vec<Guardian>,
        posters: Vec<H50>,
        recovery: Formula,
        delay: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Request {
        lane: Num,
        devices: Devices,
        posted_at: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Slot {
        count: Num,
        request: Option<Request>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Wallet {
        devices: Devices,
        keyset_epoch: Num,
        freeze_epoch: Num,
        frozen: bool,
        slots: Vec<Slot>,
    }
}

choice! {
    /// The moves that somebody signs.
    #[derive(Clone, Debug)]
    pub enum Move {
        Spend,
        Freeze,
        Unfreeze,
        Rotate { devices: Devices },
        Cancel,
        Post { poster: u32, devices: Devices },
    }
}

impl Devices {
    pub fn read_into(&self) -> engine::Devices {
        engine::Devices { keys: self.keys.iter().map(|k| k.0).collect(), need: self.need, freeze: self.freeze }
    }
}

impl Formula {
    fn read_into(&self) -> engine::Formula {
        match self {
            Formula::Guardian(i) => engine::Formula::Guardian(*i),
            Formula::After(t) => engine::Formula::After(t.0),
            Formula::Threshold { need, of } => engine::Formula::Threshold(*need, of.iter().map(Formula::read_into).collect()),
        }
    }

    fn text(&self) -> String {
        match self {
            Formula::Guardian(i) => format!("guardian {}", i + 1),
            Formula::After(t) => format!("{} slots", t.0),
            Formula::Threshold { need, of } => format!("{need} of ({})", of.iter().map(Formula::text).collect::<Vec<_>>().join(", ")),
        }
    }
}

impl Policy {
    pub fn read_into(&self) -> engine::Policy {
        let commitment = |g: &Guardian| Commitment { member: g.member, chain_id: g.chain_id.0, epoch: g.epoch.0, count: g.count, root: g.root.0 };
        engine::Policy {
            guardians: self.guardians.iter().map(commitment).collect(),
            posters: self.posters.iter().map(|p| p.0).collect(),
            recovery: self.recovery.read_into(),
            delay: self.delay.0,
        }
    }

    /// Who can replace the devices without them.
    pub fn text(&self) -> String {
        format!("{} after at least {} slots, when any of {} posters asked", self.recovery.text(), self.delay.0, self.posters.len())
    }
}

impl Wallet {
    pub fn read_into(&self) -> State {
        let request = |r: &Request| engine::Request { lane: r.lane.0, devices: r.devices.read_into(), posted_at: r.posted_at.0 };
        State {
            devices: self.devices.read_into(),
            keyset_epoch: self.keyset_epoch.0,
            freeze_epoch: self.freeze_epoch.0,
            frozen: self.frozen,
            slots: self.slots.iter().map(|s| engine::Slot { count: s.count.0, request: s.request.as_ref().map(request) }).collect(),
        }
    }
}

impl Move {
    pub fn read_into(&self) -> engine::Move {
        match self {
            Move::Spend => engine::Move::Spend,
            Move::Freeze => engine::Move::Freeze,
            Move::Unfreeze => engine::Move::Unfreeze,
            Move::Rotate { devices } => engine::Move::Rotate(devices.read_into()),
            Move::Cancel => engine::Move::Cancel,
            Move::Post { poster, devices } => engine::Move::Post(*poster, devices.read_into()),
        }
    }
}

record! {
    /// A release at the place of its guardian in the policy.
    #[derive(Clone, Debug)]
    pub struct Released {
        guardian: u32,
        seed: Hex<64>,
        key_hash: Hex<32>,
        index: u32,
        siblings: Vec<Hex<32>>,
    }
}

record! {
    /// A request that somebody would finish in `slot`.
    #[derive(Clone, Debug)]
    pub struct Recovery {
        policy: Policy,
        before: Wallet,
        poster: u32,
        slot: Num,
        releases: Vec<Released>,
    }
}

record! {
    #[derive(Debug)]
    pub struct Outcome {
        /// The event the guardians release for.
        pub lane: Num,
        /// By release, why it does not count.
        pub refused: Vec<Option<String>>,
        /// Why the request cannot finish. `null`: anybody can finish it, and the devices are then `devices`.
        pub why: Option<String>,
        pub devices: Devices,
        pub after: Option<H50>,
    }
}

impl Released {
    fn read_into(&self, g: &Commitment, lane: u64) -> Result<Release, String> {
        let depth = u8::try_from(self.siblings.len()).map_err(|_| "too long a path")?;
        let mut b = [&g.member.to_le_bytes()[..], &event(g, lane).encode(), &self.seed.0, &self.key_hash.0, &self.index.to_le_bytes(), &[depth]].concat();
        self.siblings.iter().for_each(|s| b.extend(s.0));
        Release::decode(&b).map_err(|e| e.to_string())
    }
}

impl Recovery {
    pub fn check(&self) -> Result<Outcome, String> {
        let (policy, before) = (self.policy.read_into(), self.before.read_into());
        if before.slots.len() != policy.posters.len() {
            return Err("The state is not of a wallet with this policy.".into());
        }
        let wanted = self.before.slots.get(self.poster as usize).and_then(|s| s.request.as_ref()).ok_or("No request stands there.")?;
        let (mut releases, mut refused) = (Vec::new(), Vec::new());
        for r in &self.releases {
            let g = policy.guardians.get(r.guardian as usize).ok_or("no such guardian".to_string());
            let read = g.and_then(|g| {
                let x = r.read_into(g, wanted.lane.0)?;
                x.verify(g, event(g, wanted.lane.0)).map(|()| x).map_err(|e| e.to_string())
            });
            refused.push(read.map(|x| releases.push((r.guardian, x))).err());
        }
        let after = before.next(&policy, self.slot.0, &engine::Move::Finish(self.poster, releases));
        Ok(Outcome {
            lane: wanted.lane,
            refused,
            devices: wanted.devices.clone(),
            after: after.as_ref().ok().map(|s| Hex(s.commitment())),
            why: after.err(),
        })
    }
}
