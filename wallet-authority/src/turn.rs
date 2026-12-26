// SPDX-License-Identifier: AGPL-3.0-or-later
//! One turn of a wallet: what its signers sign, whose signatures it needs, and the state after it
//! (Lean `PanZk.Bushel.WalletAuthority.step`).

use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, DeviceKeys, Proven, SigClaim};

use crate::effect::{Asset, Party, Payload, SemanticEffect};
use crate::floor::{QueuedExit, Quote, State, Tier};
use crate::policy::{Charter, Keys, Limits};
use crate::quorum::{Approval, Authority, Gate, signers};
use crate::recovery::{Releases, exit_digest, write_releases};
use crate::wire::Wire;
use crate::{Digest, Refusal};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColdAct {
    /// Past every cap. An authority over an account changes here or nowhere.
    Execute(Payload),
    SetLimits(Limits),
    Unfreeze,
    /// Everything named goes to the haven, now.
    Exit(Vec<Payload>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Turn {
    /// The hot gate, or the standard one with a quote of everything the wallet holds.
    Spend { hot: bool, payload: Payload, quote: Option<Quote> },
    /// The cold gate and the witnesses.
    Cold(ColdAct),
    /// The cold gate and the witnesses replace the devices.
    Rotate(Keys),
    /// Any one device.
    Freeze,
    /// The cold gate alone: an exit to the haven, after the timelock.
    QueueExit(Digest),
    /// Any one device, from its vetoes.
    VetoExit,
    /// Anybody.
    RunExit(Vec<Payload>),
    /// The poster of the seat.
    Post { seat: u32, keys: Keys },
    /// Anybody, with the guardians' releases for the request's lane.
    Open { seat: u32, releases: Releases },
    /// An anonymous guardian opening. Keep the witnesses private to the verifier.
    OpenAnonymous { seat: u32, opening: Box<crate::anonymous_recovery::AnonymousRecoveryOpening> },
    /// Network form of OpenAnonymous. Only the hiding proof and nullifiers travel.
    OpenAnonymousProof { seat: u32, proof: Box<crate::anonymous_recovery::Pqtr16Proof> },
    /// Any one device, from its vetoes.
    VetoClaim { seat: u32 },
    /// The witnesses.
    Finish { seat: u32 },
    /// Anybody, with the clock authorities' releases.
    Tick { time: u64, releases: Releases },
    /// The standard gate saw a spender use its allowance.
    Pulled { asset: Asset, spender: Party, amount: u128 },
    /// The hot gate lets a transaction of others pay in. It has a use on a ledger, where an account changes by its own turns.
    Receive(Digest),
}

impl Turn {
    fn write(&self, w: &mut Wire) -> Result<(), Refusal> {
        match self {
            Turn::Spend { hot, payload, quote } => {
                payload.write(w.u8(0).u8(*hot as u8));
                w.option(quote.as_ref(), |w, q| q.write(w));
            }
            Turn::Cold(ColdAct::Execute(p)) => p.write(w.u8(1)),
            Turn::Cold(ColdAct::SetLimits(l)) => {
                w.u8(2).raw(&l.digest());
            }
            Turn::Cold(ColdAct::Unfreeze) => {
                w.u8(3);
            }
            Turn::Cold(ColdAct::Exit(p)) => {
                w.u8(4).raw(&exit_digest(p));
            }
            // Both bring new devices, and the witnesses sign one message for either.
            Turn::Rotate(k) => {
                w.u8(5).raw(&k.digest());
            }
            Turn::Finish { seat } => {
                w.u8(6).u64(*seat as u64);
            }
            Turn::Freeze => {
                w.u8(7);
            }
            Turn::QueueExit(d) => {
                w.u8(8).raw(d);
            }
            Turn::VetoExit => {
                w.u8(9);
            }
            Turn::RunExit(p) => {
                w.u8(10).raw(&exit_digest(p));
            }
            Turn::Post { seat, keys } => {
                w.u8(11).u64(*seat as u64).raw(&keys.digest());
            }
            Turn::Open { seat, releases } => write_releases(w.u8(12).u64(*seat as u64), releases)?,
            Turn::OpenAnonymousProof { seat, proof } => {
                w.u8(18).u64(*seat as u64).u8(proof.active_mask);
                for nf in &proof.nullifiers { w.raw(nf); }
                w.bytes(&proof.proof);
            }
            Turn::OpenAnonymous { seat, opening } => opening.write(w.u8(17).u64(*seat as u64))?,
            Turn::VetoClaim { seat } => {
                w.u8(13).u64(*seat as u64);
            }
            Turn::Tick { time, releases } => write_releases(w.u8(14).u64(*time), releases)?,
            Turn::Pulled { asset, spender, amount } => {
                asset.write(w.u8(15));
                spender.write(w);
                w.u128(*amount);
            }
            Turn::Receive(tx) => {
                w.u8(16).raw(tx);
            }
        }
        Ok(())
    }

    pub fn digest(&self) -> Result<Digest, Refusal> {
        let mut w = Wire::default();
        self.write(&mut w)?;
        Ok(w.digest(b"wallet-authority.turn/v1"))
    }
}

/// A turn with its signatures. Fields a turn does not need must be empty.
#[derive(Clone, Debug)]
pub struct Envelope {
    pub turn: Turn,
    /// By the devices; of a post, by its poster, at place 0.
    pub approval: Approval,
    pub witnesses: Approval,
}

/// Whose signatures a turn needs.
enum By {
    Gate(Gate),
    /// One device, whichever.
    Device,
    Poster(Authority),
    Nobody,
}

/// A turn that was checked but for the signatures an aggregate stands for.
#[derive(Clone, Debug)]
#[must_use]
pub struct Admission {
    next: State,
    effects: Vec<SemanticEffect>,
    claims: Vec<SigClaim>,
}

impl Admission {
    /// What an [`Aggregate`] must prove before the turn counts.
    pub fn claims(&self) -> &[SigClaim] {
        &self.claims
    }

    pub fn effects(&self) -> &[SemanticEffect] {
        &self.effects
    }

    /// The state to build the next turn of a batch on. It is the wallet's only once the batch's claims are proved.
    pub fn provisional(&self) -> &State {
        &self.next
    }

    /// The state after the turn, if it left nothing to prove or `proven` holds all of it.
    pub fn settle(self, proven: &Proven) -> Result<State, Refusal> {
        if !self.claims.iter().all(|c| proven.holds(c)) {
            return Err(Refusal::Aggregate("a stripped signature that nothing proves".into()));
        }
        Ok(self.next)
    }
}

/// Check the one aggregate of a batch of turns for all they left out, and only that.
pub fn prove_batch(keys: &DeviceKeys, batch: &[Admission], aggregate: Option<&Aggregate>) -> Result<Proven, Refusal> {
    let claims: Vec<SigClaim> = batch.iter().flat_map(|a| a.claims.iter().cloned()).collect();
    match (claims.is_empty(), aggregate) {
        (true, None) => Ok(Proven::default()),
        (false, Some(a)) => a.proven(keys, &claims).map_err(Refusal::Aggregate),
        (true, Some(_)) => Err(Refusal::Aggregate("an aggregate of nothing".into())),
        (false, None) => Err(Refusal::Aggregate("the stripped signatures have none".into())),
    }
}

impl State {
    fn message(&self, charter: &Charter, op: u8, nonce: u64, freeze_epoch: u64, limits: bool, what: &Digest) -> Digest {
        let mut w = Wire::default();
        w.u8(op).raw(&charter.digest()).u64(nonce).u64(freeze_epoch).u64(self.key_epoch);
        w.option(limits.then(|| self.limits.digest()).as_ref(), |w, d| {
            w.raw(d);
        });
        w.raw(what).digest(b"wallet-authority.approval/v1")
    }

    /// What the witnesses, and for a cold rotation the devices, sign to bring the devices `keys`: one message for a
    /// key epoch and a keyset. A witness signs one such message an epoch.
    pub fn rotation_message(&self, charter: &Charter, keys: &Keys) -> Digest {
        self.message(charter, 1, self.key_epoch, 0, false, &keys.digest())
    }

    /// What the signers of `turn` sign, on every chain it goes to.
    ///
    /// A spend's holds the limits and the freeze epoch, so that a freeze or new limits revoke it. A cold turn's does
    /// not hold the freeze epoch: no single device makes a cold approval stale.
    pub fn signing_digest(&self, charter: &Charter, turn: &Turn) -> Result<Digest, Refusal> {
        let what = turn.digest()?;
        Ok(match turn {
            Turn::Spend { .. } | Turn::Pulled { .. } | Turn::Receive(_) => self.message(charter, 0, self.nonce, self.freeze_epoch, true, &what),
            Turn::Rotate(keys) => self.rotation_message(charter, keys),
            Turn::Finish { seat } => self.rotation_message(charter, &self.claim(*seat)?.keys),
            Turn::Cold(_) | Turn::QueueExit(_) | Turn::VetoExit | Turn::RunExit(_) => self.message(charter, 2, self.cold_nonce, 0, true, &what),
            Turn::Freeze => self.message(charter, 3, self.freeze_epoch, 0, false, &what),
            Turn::VetoClaim { seat } => self.message(charter, 4, self.claim(*seat)?.lane, 0, false, &what),
            Turn::Post { seat, .. } => self.message(charter, 5, self.next_lane(*seat)?, 0, false, &what),
            Turn::Open { .. } | Turn::OpenAnonymous { .. } | Turn::OpenAnonymousProof { .. } | Turn::Tick { .. } => self.message(charter, 6, self.turns, 0, false, &what),
        })
    }

    fn by(&self, charter: &Charter, turn: &Turn) -> Result<By, Refusal> {
        Ok(match turn {
            Turn::Spend { hot: true, .. } | Turn::Receive(_) => By::Gate(self.keys.hot.clone()),
            Turn::Spend { hot: false, .. } | Turn::Pulled { .. } => By::Gate(self.keys.standard.clone()),
            Turn::Cold(_) | Turn::Rotate(_) | Turn::QueueExit(_) => By::Gate(self.keys.cold.clone()),
            Turn::Freeze | Turn::VetoExit | Turn::VetoClaim { .. } => By::Device,
            Turn::Post { seat, .. } => {
                let p = charter.recovery.posters.get(*seat as usize).ok_or(Refusal::Recovery("no such seat"))?;
                By::Poster(Authority::MlDsa65(*p))
            }
            Turn::RunExit(_) | Turn::Open { .. } | Turn::OpenAnonymous { .. } | Turn::OpenAnonymousProof { .. } | Turn::Finish { .. } | Turn::Tick { .. } => By::Nobody,
        })
    }

    /// Check a turn: its signatures of [`Self::signing_digest`], and what it does to this state.
    pub fn admit(&self, charter: &Charter, keys: &DeviceKeys, e: &Envelope) -> Result<Admission, Refusal> {
        let digest = self.signing_digest(charter, &e.turn)?;
        let (mut claims, mut device) = (Vec::new(), None);
        match self.by(charter, &e.turn)? {
            By::Nobody if e.approval.is_empty() => {}
            By::Nobody => return Err(Refusal::Approval("a signature nothing asks for")),
            By::Poster(p) => {
                let (set, more) = signers(keys, &[p], &digest, &e.approval)?;
                if set != 1 {
                    return Err(Refusal::GateClosed);
                }
                claims.extend(more);
            }
            by => {
                let (set, more) = signers(keys, &self.keys.devices, &digest, &e.approval)?;
                let open = match by {
                    By::Gate(g) => g.open(set),
                    _ => set.count_ones() == 1,
                };
                if !open {
                    return Err(Refusal::GateClosed);
                }
                device = e.approval.first().map(|a| a.0);
                claims.extend(more);
            }
        }
        if matches!(e.turn, Turn::Cold(_) | Turn::Rotate(_) | Turn::Finish { .. }) {
            let (set, more) = signers(keys, &charter.witnesses, &digest, &e.witnesses)?;
            if set.count_ones() < charter.need_witnesses as u32 {
                return Err(Refusal::Approval("too few witnesses"));
            }
            claims.extend(more);
        } else if !e.witnesses.is_empty() {
            return Err(Refusal::Approval("a signature nothing asks for"));
        }

        let mut s = self.clone();
        let effects = s.act(charter, &e.turn, device)?;
        s.turns = s.turns.checked_add(1).ok_or(Refusal::Overflow)?;
        s.history = Wire::default().raw(&self.history).raw(&e.turn.digest()?).digest(b"wallet-authority.history/v1");
        Ok(Admission { next: s, effects, claims })
    }

    /// The effects of payloads that may pay the haven and nobody else.
    fn exit_effects(&mut self, charter: &Charter, payloads: &[Payload]) -> Result<Vec<SemanticEffect>, Refusal> {
        let mut all = Vec::new();
        for p in payloads {
            let effects = p.decode(charter, &self.limits, self.clock)?;
            let home = |e: &SemanticEffect| match e {
                SemanticEffect::Transfer { to, .. } => charter.haven.contains(to),
                SemanticEffect::Fee { .. } | SemanticEffect::Revoke { .. } => true,
                _ => false,
            };
            if !effects.iter().all(home) {
                return Err(Refusal::NotHaven);
            }
            self.spend(charter, Tier::Cold, &effects, None)?;
            all.extend(effects);
        }
        Ok(all)
    }

    fn act(&mut self, charter: &Charter, turn: &Turn, device: Option<u8>) -> Result<Vec<SemanticEffect>, Refusal> {
        let bump = |n: &mut u64| n.checked_add(1).map(|m| *n = m).ok_or(Refusal::Overflow);
        let mut effects = Vec::new();
        match turn {
            Turn::Spend { hot, payload, quote } => {
                if self.clock < self.frozen_until {
                    return Err(Refusal::Frozen(self.frozen_until));
                }
                bump(&mut self.nonce)?;
                effects = payload.decode(charter, &self.limits, self.clock)?;
                self.spend(charter, if *hot { Tier::Hot } else { Tier::Standard }, &effects, quote.as_ref())?;
            }
            Turn::Pulled { asset, spender, amount } => {
                bump(&mut self.nonce)?;
                self.pull(*asset, spender, *amount, true)?;
            }
            Turn::Receive(_) => bump(&mut self.nonce)?,
            Turn::Cold(act) => {
                bump(&mut self.cold_nonce)?;
                match act {
                    ColdAct::Execute(p) => {
                        effects = p.decode(charter, &self.limits, self.clock)?;
                        self.spend(charter, Tier::Cold, &effects, None)?;
                    }
                    ColdAct::SetLimits(l) => self.set_limits(charter, l.clone())?,
                    ColdAct::Unfreeze => self.frozen_until = 0,
                    ColdAct::Exit(p) => {
                        self.exit = None;
                        effects = self.exit_effects(charter, p)?;
                    }
                }
            }
            Turn::Rotate(keys) => self.rotate(keys.clone())?,
            Turn::Freeze => {
                // A freeze that could be prolonged would leave the owner no moment in which nothing changes.
                if self.clock < self.frozen_until {
                    return Err(Refusal::Frozen(self.frozen_until));
                }
                self.frozen_until = self.clock.checked_add(charter.freeze_for).ok_or(Refusal::Overflow)?;
                bump(&mut self.freeze_epoch)?;
            }
            Turn::QueueExit(payloads) => {
                bump(&mut self.cold_nonce)?;
                let ready = self.clock.checked_add(charter.timelock()).ok_or(Refusal::Overflow)?;
                self.exit = Some(QueuedExit { payloads: *payloads, ready });
            }
            Turn::VetoExit => self.veto_exit(charter, device.ok_or(Refusal::GateClosed)?)?,
            Turn::RunExit(p) => {
                let q = self.exit.filter(|q| q.payloads == exit_digest(p)).ok_or(Refusal::Recovery("no such exit is queued"))?;
                if self.clock < q.ready {
                    return Err(Refusal::Recovery("its time has not come"));
                }
                bump(&mut self.cold_nonce)?;
                self.exit = None;
                effects = self.exit_effects(charter, p)?;
            }
            Turn::Post { seat, keys } => self.post(*seat, keys)?,
            Turn::Open { seat, releases } => self.open(charter, *seat, releases)?,
            Turn::OpenAnonymousProof { seat, proof } => self.open_pqtr16(charter, *seat, proof)?,
            Turn::OpenAnonymous { seat, opening } => self.open_anonymous(charter, *seat, opening)?,
            Turn::VetoClaim { seat } => self.veto_claim(charter, *seat, device.ok_or(Refusal::GateClosed)?)?,
            Turn::Finish { seat } => {
                let keys = self.mature(*seat)?.clone();
                self.rotate(keys)?;
            }
            Turn::Tick { time, releases } => self.tick(charter, *time, releases)?,
        }
        Ok(effects)
    }
}
