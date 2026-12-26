// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's clock, and how it gets new devices when the old ones are lost.
//!
//! Guardians and clock authorities each publish a schedule once ([`pqtr_sched::Commitment`], 56 bytes) and need not
//! know of each other. A guardian answers for a wallet by releasing the seed of one lane. A clock authority releases
//! the seed of each tick as it passes, which serves every wallet at once.

use panzk_zkvm::solana_squared::guarded_wallet::event;
use pqtr_core::Slot;
use pqtr_sched::{Commitment, Kind, Release, Tag};

use crate::floor::State;
use crate::policy::{Charter, Keys};
use crate::wire::Wire;
use crate::{Digest, Refusal};

/// A request for new devices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub lane: u64,
    pub keys: Keys,
    pub posted_at: u64,
    /// When it can be finished. Set when the guardians open it.
    pub ready: Option<u64>,
}

/// A poster's place: how many requests it made, and the one that stands.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seat {
    pub count: u64,
    pub claim: Option<Claim>,
}

impl Seat {
    pub(crate) fn write(&self, w: &mut Wire) {
        w.u64(self.count).option(self.claim.as_ref(), |w, c| {
            c.keys.write(w.u64(c.lane).u64(c.posted_at));
            w.option(c.ready.as_ref(), |w, r| {
                w.u64(*r);
            });
        });
    }
}

/// Releases, by the place of who released.
pub type Releases = Vec<(u32, Release)>;

/// The event a clock authority releases when the tick `lane` has passed.
pub fn clock_event(c: &Commitment, lane: u64) -> Tag {
    Tag::new(Kind::Clock, Slot { chain_id: c.chain_id, epoch: c.epoch, round: lane, outcome: 0 })
}

/// The digest a release list goes into a turn's digest by.
pub(crate) fn write_releases(w: &mut Wire, r: &Releases) -> Result<(), Refusal> {
    w.u64(r.len() as u64);
    for (i, x) in r {
        w.u64(*i as u64).bytes(&x.encode().map_err(|_| Refusal::Recovery("a release that has no encoding"))?);
    }
    Ok(())
}

impl State {
    /// The lane the next request at `seat` gets. No other request has it.
    pub fn next_lane(&self, seat: u32) -> Result<u64, Refusal> {
        let s = self.seats.get(seat as usize).ok_or(Refusal::Recovery("no such seat"))?;
        let lane = (self.seats.len() as u64).checked_mul(s.count).and_then(|n| n.checked_add(seat as u64));
        lane.ok_or(Refusal::Overflow)
    }

    pub fn claim(&self, seat: u32) -> Result<&Claim, Refusal> {
        self.seats.get(seat as usize).and_then(|s| s.claim.as_ref()).ok_or(Refusal::Recovery("no request there"))
    }

    /// A poster's request alone. Where the guardians are anonymous a request comes with its opening
    /// ([`State::open_anonymous`]): a schedule has sixteen events, and a request by itself takes none.
    pub(crate) fn post(&mut self, charter: &Charter, seat: u32, keys: &Keys) -> Result<(), Refusal> {
        if charter.anonymous_guardians.is_some() {
            return Err(Refusal::Recovery("this charter takes a request with its anonymous opening"));
        }
        self.place(seat, keys)
    }

    /// The request for `keys` at `seat`, in the seat's next lane, in place of the one that stood there.
    pub(crate) fn place(&mut self, seat: u32, keys: &Keys) -> Result<(), Refusal> {
        keys.validate()?;
        let (lane, posted_at) = (self.next_lane(seat)?, self.clock);
        let s = &mut self.seats[seat as usize];
        let count = s.count.checked_add(1).ok_or(Refusal::Overflow)?;
        *s = Seat { count, claim: Some(Claim { lane, keys: keys.clone(), posted_at, ready: None }) };
        Ok(())
    }

    /// The guardians' releases start the timelock. A request alone costs the devices no veto.
    pub(crate) fn open(&mut self, charter: &Charter, seat: u32, releases: &Releases) -> Result<(), Refusal> {
        if charter.anonymous_guardians.is_some() {
            return Err(Refusal::Recovery("this charter requires an anonymous opening"));
        }
        let ready = self.clock.checked_add(charter.timelock()).ok_or(Refusal::Overflow)?;
        let c = self.claim(seat)?;
        if c.ready.is_some() {
            return Err(Refusal::Recovery("it is open already"));
        }
        let released = |i: u32| {
            let g = charter.recovery.guardians.get(i as usize);
            g.is_some_and(|g| releases.iter().any(|(j, r)| *j == i && r.verify(g, event(g, c.lane)).is_ok()))
        };
        if !charter.recovery.recovery.eval(&released, self.clock.saturating_sub(c.posted_at)) {
            return Err(Refusal::Recovery("the releases do not satisfy the formula"));
        }
        let claim = Claim { ready: Some(ready), ..c.clone() };
        self.seats[seat as usize].claim = Some(claim);
        Ok(())
    }

    /// One veto of the device at `device`, against something that becomes ready at `ready`.
    fn use_veto(&mut self, charter: &Charter, device: u8, ready: u64) -> Result<(), Refusal> {
        if ready <= self.clock {
            return Err(Refusal::Recovery("its time has come: too late for a veto"));
        }
        let used = self.vetoed.get_mut(device as usize).ok_or(Refusal::Approval("no such signer"))?;
        if *used >= charter.vetoes {
            return Err(Refusal::Recovery("the device has no veto left in this epoch"));
        }
        *used += 1;
        Ok(())
    }

    pub(crate) fn veto_claim(&mut self, charter: &Charter, seat: u32, device: u8) -> Result<(), Refusal> {
        let ready = self.claim(seat)?.ready.ok_or(Refusal::Recovery("no guardian opened it"))?;
        self.use_veto(charter, device, ready)?;
        self.seats[seat as usize].claim = None;
        Ok(())
    }

    pub(crate) fn veto_exit(&mut self, charter: &Charter, device: u8) -> Result<(), Refusal> {
        let ready = self.exit.ok_or(Refusal::Recovery("no exit is queued"))?.ready;
        self.use_veto(charter, device, ready)?;
        self.exit = None;
        Ok(())
    }

    /// The keyset of the open request at `seat`, whose time has come.
    pub(crate) fn mature(&self, seat: u32) -> Result<&Keys, Refusal> {
        let c = self.claim(seat)?;
        if c.ready.is_none_or(|r| self.clock < r) {
            return Err(Refusal::Recovery("its time has not come"));
        }
        Ok(&c.keys)
    }

    /// New devices. Nothing that the old ones started stands, a freeze of theirs included.
    pub(crate) fn rotate(&mut self, keys: Keys) -> Result<(), Refusal> {
        keys.validate()?;
        self.key_epoch = self.key_epoch.checked_add(1).ok_or(Refusal::Overflow)?;
        self.vetoed = vec![0; keys.devices.len()];
        self.keys = keys;
        self.seats.iter_mut().for_each(|s| s.claim = None);
        (self.exit, self.frozen_until) = (None, 0);
        Ok(())
    }

    /// Move the clock to `time`, a whole number of ticks that enough authorities released.
    pub(crate) fn tick(&mut self, charter: &Charter, time: u64, releases: &Releases) -> Result<(), Refusal> {
        if time < self.clock || !time.is_multiple_of(charter.tick) {
            return Err(Refusal::Clock("not a later tick"));
        }
        let lane = time / charter.tick;
        let said = |i: usize, c: &Commitment| releases.iter().any(|(j, r)| *j as usize == i && r.verify(c, clock_event(c, lane)).is_ok());
        if charter.clocks.iter().enumerate().filter(|(i, c)| said(*i, c)).count() < charter.need_clocks as usize {
            return Err(Refusal::Clock("too few authorities released this tick"));
        }
        self.clock = time;
        self.prune(charter.window);
        Ok(())
    }
}

/// The digest of payloads that an exit is queued for.
pub fn exit_digest(payloads: &[crate::Payload]) -> Digest {
    Wire::default().list(payloads, |w, p| p.write(w)).digest(b"wallet-authority.exit/v1")
}
