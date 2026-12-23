// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an action pays, and how much a bonded sequencer may promise: Lean `PanZk.Zkvm.SequencerEconomics`.
//!
//! **Fees.** An action pays in lamports for the bytes it publishes and the trace bits it commits ([`quote`]), a margin
//! over the two, and a tip. [`share`] gives the parts to whoever settles on L1, the prover, the bonded seat and the
//! committee, to the last lamport. The parts are System transfers of the payer's own message to the accounts of
//! [`Roles`] ([`fee_message`]), so the kernel's conservation covers them and each role has lamports it can take out.
//!
//! **Capacity.** A [`Desk`] is the sequencer's book: the lamports it promised by pre-confirmations and let go on bonded
//! verdicts, and its `$DREGG` bond. It promises more only within `p · 9/10 · bond`, the bond at a price less a haircut
//! (Lean `Covered`, `book_stays_covered`, `covered_is_deterred`). A full desk stops promising and goes on sequencing:
//! an action without a promise waits for L1 and is not refused.

use super::evidence::{Address, Chain, Instruction, message};
use super::operator::Bond;
use crate::solana_slot::partial_zk::{STEP_BITS, SYSTEM_PROGRAM_ID};

const BPS: u128 = 10_000;
/// Units of `$DREGG` a [`Risk::price`] is for.
const PRICE_UNIT: u128 = 1_000_000_000;

/// Lean `up`.
fn up(a: u128, b: u128) -> u128 {
    a.div_ceil(b)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prices {
    /// Lamports a published byte.
    pub byte: u64,
    /// Millionths of a lamport a committed trace bit.
    pub bit: u64,
    /// Basis points over the two.
    pub margin: u64,
}

/// What an action costs whoever publishes and proves it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    pub bytes: u64,
    pub bits: u64,
}

/// The table that the run of a `TransferChecked` by mainnet's token program commits, and its compute units
/// (`examples/qualify_solana_squared.rs`, `runs` and `proofs`).
const RUN_BITS: u64 = 1 << 23;
const RUN_UNITS: u64 = 105;

/// The trace bits of a transaction of `steps` conservation steps and runs of `units` compute units. For longer runs than the one
/// measured it is an upper estimate: a table is a power of two, and none more than doubles when a run's units do.
pub fn trace_bits(steps: u64, units: u64) -> u64 {
    steps * STEP_BITS + if units == 0 { 0 } else { RUN_BITS * units.div_ceil(RUN_UNITS).next_power_of_two() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quote {
    pub data: u64,
    pub proving: u64,
    pub margin: u64,
    pub tip: u64,
}

impl Quote {
    pub fn total(&self) -> Option<u64> {
        [self.data, self.proving, self.margin, self.tip].into_iter().try_fold(0u64, u64::checked_add)
    }
}

/// `None` where a part leaves 64 bits.
pub fn quote(p: &Prices, u: &Usage, tip: u64) -> Option<Quote> {
    let data = u128::from(u.bytes) * u128::from(p.byte);
    let proving = up(u128::from(u.bits) * u128::from(p.bit), 1_000_000);
    let margin = up((data + proving).checked_mul(p.margin.into())?, BPS);
    let q = Quote { data: data.try_into().ok()?, proving: proving.try_into().ok()?, margin: margin.try_into().ok()?, tip };
    q.total().map(|_| q)
}

/// A fee's parts, by who gets them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Shares {
    pub settler: u64,
    pub prover: u64,
    pub seat: u64,
    pub committee: u64,
}

/// `seat_bps` of margin and tip are the seat's, the rest the committee's.
pub fn share(seat_bps: u16, q: &Quote) -> Shares {
    let y = u128::from(q.margin) + u128::from(q.tip);
    let seat = y * u128::from(seat_bps).min(BPS) / BPS;
    Shares { settler: q.data, prover: q.proving, seat: seat as u64, committee: (y - seat) as u64 }
}

/// The accounts fees are paid to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Roles {
    pub settler: Address,
    pub prover: Address,
    pub seat: Address,
    pub committee: Address,
}

impl Roles {
    pub fn all(&self) -> [Address; 4] {
        [self.settler, self.prover, self.seat, self.committee]
    }
}

/// The message by which `payer` pays `s`. Beside it the payer's one signature costs what the ledger charges any.
pub fn fee_message(chain: &Chain, nonce: u64, payer: &Address, roles: &Roles, s: &Shares) -> Vec<u8> {
    let pay = |to: Address, n: u64| Instruction {
        program: SYSTEM_PROGRAM_ID,
        accounts: vec![(*payer, true, true), (to, false, true)],
        data: [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat(),
    };
    let parts = roles.all().into_iter().zip([s.settler, s.prover, s.seat, s.committee]);
    message(chain, nonce, payer, &parts.filter(|x| x.1 != 0).map(|(to, n)| pay(to, n)).collect::<Vec<_>>())
}

/// What the capacity law is taken at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Risk {
    /// The probability that a broken promise is found and shown to the judge, in basis points.
    pub audit_bps: u16,
    /// Lamports for `10^9` units of `$DREGG`.
    pub price: u64,
    /// By how much the price may fall before the bond is short, in basis points.
    pub haircut_bps: u16,
}

impl Risk {
    /// Lean `worth`: what a slash of `b` burns, in lamports, at the price less the haircut.
    pub fn worth(&self, b: &Bond) -> u128 {
        let (burnt, _) = b.slash();
        u128::from(burnt) * (u128::from(self.price) * (BPS - u128::from(self.haircut_bps).min(BPS))) / (BPS * PRICE_UNIT)
    }

    /// The most that may be at risk.
    pub fn capacity(&self, b: &Bond) -> u128 {
        u128::from(self.audit_bps).min(BPS) * self.worth(b) / BPS
    }
}

/// What the desk says to an action worth `v`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// It is sequenced, and the pre-confirmation is a promise.
    Promised,
    /// It is sequenced with no promise: final when L1 settles it.
    Sequenced,
}

/// A sequencer's book (Lean `Book`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Desk {
    pub risk: Risk,
    pub bond: Bond,
    /// Lamports promised and not settled.
    promised: u128,
    /// Lamports that gates let go on bonded verdicts still open to challenge.
    gated: u128,
}

/// Past this share of its capacity a desk promises an action no more than an eighth of what is left, so one action does
/// not take the rest.
const BUSY_BPS: u128 = 5_000;

impl Desk {
    pub fn new(risk: Risk, bond: Bond) -> Self {
        Desk { risk, bond, promised: 0, gated: 0 }
    }

    pub fn at_risk(&self) -> u128 {
        self.promised + self.gated
    }

    pub fn headroom(&self) -> u128 {
        self.risk.capacity(&self.bond).saturating_sub(self.at_risk())
    }

    /// Lamports currently promised by pre-confirmations and not yet settled on L1.
    pub fn promised(&self) -> u128 {
        self.promised
    }

    /// Lamports currently held open on bonded gate verdicts.
    pub fn gated(&self) -> u128 {
        self.gated
    }

    /// Restore a [`Desk`] from a crash-safe WAL, refusing any state that violates Lean `Covered`.
    pub fn restore(risk: Risk, bond: Bond, promised: u128, gated: u128) -> Option<Self> {
        let d = Desk { risk, bond, promised, gated };
        d.covered().then_some(d)
    }

    /// Lean `Covered`.
    pub fn covered(&self) -> bool {
        self.at_risk() <= self.risk.capacity(&self.bond)
    }

    /// Used capacity in basis points, `10_000` where there is none.
    pub fn load_bps(&self) -> u64 {
        match self.risk.capacity(&self.bond) {
            0 => BPS as u64,
            c => (self.at_risk() * BPS / c).min(BPS) as u64,
        }
    }

    /// Answer an action worth `v` lamports, and hold it at risk when it is promised.
    pub fn promise(&mut self, v: u64) -> Answer {
        let v = u128::from(v);
        let most = if u128::from(self.load_bps()) < BUSY_BPS { self.headroom() } else { self.headroom() / 8 };
        if v > most {
            return Answer::Sequenced;
        }
        self.promised += v;
        Answer::Promised
    }

    /// Let a gate pay `v` on a verdict that may still be challenged. A gate has no other answer than no.
    pub fn gate(&mut self, v: u64) -> bool {
        let ok = u128::from(v) <= self.headroom();
        if ok {
            self.gated += u128::from(v);
        }
        ok
    }

    /// Promises of `v` lamports settled on L1.
    pub fn settled(&mut self, v: u64) {
        self.promised = self.promised.saturating_sub(v.into());
    }

    /// Verdicts on `v` lamports passed their windows.
    pub fn matured(&mut self, v: u64) {
        self.gated = self.gated.saturating_sub(v.into());
    }

    fn move_bond(&mut self, bond: Bond) -> bool {
        let next = Desk { bond, ..*self };
        let ok = next.covered();
        if ok {
            *self = next;
        }
        ok
    }

    /// Some of the bond asks to leave. It is slashable until it does.
    pub fn unbond(&mut self, n: u64) -> bool {
        let n = n.min(self.bond.bonded);
        self.move_bond(Bond { bonded: self.bond.bonded - n, unbonding: self.bond.unbonding + n })
    }

    /// What asked to leave has waited, and leaves unless promises still stand on it.
    pub fn release(&mut self) -> Option<u64> {
        let n = self.bond.unbonding;
        self.move_bond(Bond { unbonding: 0, ..self.bond }).then_some(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAR: Risk = Risk { audit_bps: 10_000, price: 1_000_000_000, haircut_bps: 0 };

    /// Lean's teeth, with their numbers.
    #[test]
    fn as_lean_computes() {
        let bond = Bond { bonded: 1000, unbonding: 0 };
        assert_eq!(PAR.capacity(&bond), 900);
        assert_eq!(Risk { haircut_bps: 2000, ..PAR }.capacity(&bond), 720);
        let p = Prices { byte: 0, bit: 1, margin: 0 };
        let total = |bits| quote(&p, &Usage { bytes: 0, bits }, 0).unwrap().total().unwrap();
        assert_eq!((total(trace_bits(2, 0)), total(trace_bits(0, 105))), (1, 9));
        assert_eq!((trace_bits(2, 0), trace_bits(0, 105), trace_bits(0, 106)), (32_768, 1 << 23, 1 << 24));
    }

    #[test]
    fn a_fee_is_shared_to_the_last_lamport() {
        for k in 0..2_000u64 {
            let r = |m: u64| k.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(m as u32) % m;
            let p = Prices { byte: r(50), bit: r(9_999), margin: r(3_000) };
            let q = quote(&p, &Usage { bytes: r(100_000), bits: r(8_000_001) }, r(77_777)).unwrap();
            let s = share(r(10_001) as u16, &q);
            assert_eq!(s.settler + s.prover + s.seat + s.committee, q.total().unwrap());
            assert!(q.proving as u128 * 1_000_000 >= r(8_000_001) as u128 * p.bit as u128);
        }
        assert_eq!(quote(&Prices { byte: u64::MAX, bit: 0, margin: 0 }, &Usage { bytes: 2, bits: 0 }, 0), None);
    }

    /// Whatever is asked of it, the desk is covered (Lean `book_stays_covered`), and a bond with promises on it stays.
    #[test]
    fn the_desk_stays_covered() {
        let mut d = Desk::new(Risk { audit_bps: 9_000, price: 40_000_000, haircut_bps: 2_500 }, Bond { bonded: 1_000_000_000_000, unbonding: 0 });
        let mut x = 7u64;
        let mut answers = [0; 2];
        for _ in 0..5_000 {
            x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let v = (x >> 33) % 2_000_000_000;
            match x >> 61 {
                0..=4 => answers[(d.promise(v) == Answer::Promised) as usize] += 1,
                5 => d.settled(v * 4),
                6 => drop(d.unbond(v)),
                _ => drop(d.release()),
            }
            assert!(d.covered());
        }
        assert!(answers[0] > 100 && answers[1] > 100, "{answers:?}");
        let mut full = Desk::new(PAR, Bond { bonded: 1000, unbonding: 0 });
        assert_eq!((full.promise(901), full.promise(900), full.promise(1)), (Answer::Sequenced, Answer::Promised, Answer::Sequenced));
        assert!(full.unbond(1000) && full.release().is_none() && !full.gate(1));
        full.settled(900);
        assert_eq!(full.release(), Some(1000));
        assert_eq!((full.promise(1), full.promise(0)), (Answer::Sequenced, Answer::Promised));
    }
}
