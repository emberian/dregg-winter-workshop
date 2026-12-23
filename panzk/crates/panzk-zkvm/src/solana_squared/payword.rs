// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts a payer streams from, a tick a hash (Lean `PanZk.Zkvm.SolanaSquaredPayWord`, definition by definition).
//!
//! The payer picks a seed and commits the end of a hash chain of `ticks` steps from it ([`Channel::root`]); each payment
//! is the string one step nearer the seed ([`Words`]), 32 bytes the payee checks with one hash ([`Meter`]). The payee settles
//! any number of them by one leg with the last string it has ([`Move::Settle`]). The port holds what may be paid, the
//! commitment how far it was settled.
//!
//! * What a settlement moves is the ticks since the last one at the channel's price, by the payee's signature, which
//!   names the transaction and so who is paid (Lean `settle_pays`); over any run of the account no more than was settled
//!   (`paid_is_settled`) and no more than the cap (`never_over_cap`);
//! * who settles tick `n` shows the payer's own string for it, or two strings collide (`settle_needs_word`);
//! * the payer takes back what is left from the slot `expiry` on, and not before (`refund_after_expiry`).
//!
//! The payee serves against [`Channel::backed`]: a port that covers the cap. Settling costs the receiver one hash a tick.
//!
//! A payee may go by a name ([`name_key`], the key of `Dreggference.ObliviousNaming`): the name's account is the one at its key,
//! under its owner's signature key ([`owned_by`]). One ledger root has at most one account there: one the ledger began with, for an account that is made is at the
//! address of its own key ([`super::evidence::home`]).

use dsig_dark_coord::pq_vdf::{TURBOSHAKE_PAD_BYTE, turbo_shake12_step};
use dsig_field::keccak::{TurboShake256, turboshake256};

use super::evidence::{Address, VkDesc};
use super::operator::signed_by;
use super::{Account, Asset, Balances, Digest, Key, Ledger, LegStatement, Refused, net};
use crate::bushel_host::digest50;

/// Ticks a channel may have: hashes a receiver makes for one leg, at most.
pub const MAX_TICKS: u64 = 1 << 24;

pub type Word = [u8; 32];

/// An account's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Channel {
    pub payer: Address,
    pub payee: Address,
    pub asset: Asset,
    /// Of one tick.
    pub price: u64,
    pub ticks: u64,
    /// The slot from which the payer takes back what is left.
    pub expiry: u64,
    /// The chain's end.
    pub root: Word,
}

impl Channel {
    /// What every step of the chain hashes beside the string: two channels, or two accounts, have different chains from
    /// one seed.
    pub fn tag(&self, account: &Key) -> Word {
        let mut h = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
        h.absorb(b"solana-squared.payword/v1");
        h.absorb(account);
        h.absorb(&self.payer);
        h.absorb(&self.payee);
        [self.asset, self.price, self.ticks, self.expiry].iter().for_each(|v| {
            h.absorb(&v.to_le_bytes());
        });
        h.digest32()
    }

    pub fn digest(&self) -> Digest {
        let n = [self.asset, self.price, self.ticks, self.expiry].map(u64::to_le_bytes).concat();
        digest50(b"solana-squared.vk.payword/v1", &[&[&self.payer[..], &self.payee, &n, &self.root].concat()])
    }

    /// The state of a channel nothing was settled of.
    pub fn open(&self) -> State {
        State { settled: 0, anchor: self.root }
    }

    /// Whether `port` pays every tick after `s`: what a payee checks before it serves.
    pub fn backed(&self, s: &State, port: &Balances) -> bool {
        self.ticks <= MAX_TICKS && s.settled <= self.ticks && net(port, self.asset) >= (self.ticks - s.settled) as i128 * self.price as i128
    }
}

/// The payer's strings, made once.
pub struct Words(Vec<Word>);

impl Words {
    /// A channel's strings from `seed`, and the channel with its root. `terms.root` is not read.
    pub fn new(terms: Channel, account: &Key, seed: Word) -> Result<(Channel, Self), String> {
        if terms.ticks > MAX_TICKS {
            return Err("more ticks than a receiver hashes".into());
        }
        let tag = terms.tag(account);
        let mut l = Vec::with_capacity(terms.ticks as usize + 1);
        l.push(seed);
        (0..terms.ticks).for_each(|i| l.push(turbo_shake12_step(&l[i as usize], &tag)));
        Ok((Channel { root: *l.last().expect("the seed"), ..terms }, Words(l)))
    }

    /// The string that pays ticks up to `n`.
    pub fn word(&self, n: u64) -> Option<Word> {
        self.0.get((self.0.len() as u64 - 1).checked_sub(n)? as usize).copied()
    }
}

fn steps(tag: &Word, w: &Word, n: u64) -> Word {
    (0..n).fold(*w, |w, _| turbo_shake12_step(&w, tag))
}

/// The payee's side of the stream: the last string it took.
#[derive(Clone, Copy, Debug)]
pub struct Meter {
    tag: Word,
    ticks: u64,
    pub last: State,
}

impl Meter {
    pub fn new(c: &Channel, account: &Key, at: State) -> Self {
        Meter { tag: c.tag(account), ticks: c.ticks, last: at }
    }

    /// Take the string for tick `n`, later than the last by any number.
    pub fn take(&mut self, n: u64, word: Word) -> bool {
        let ok = n > self.last.settled && n <= self.ticks && n <= MAX_TICKS && steps(&self.tag, &word, n - self.last.settled) == self.last.anchor;
        if ok {
            self.last = State { settled: n, anchor: word };
        }
        ok
    }
}

/// What a commitment is of: the ticks settled, and the string that settled them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub settled: u64,
    pub anchor: Word,
}

impl State {
    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.payword/v1", &[&[&self.settled.to_le_bytes()[..], &self.anchor].concat()])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Move {
    /// The payer adds to what may be paid. A deposit from above needs no leg.
    Fund,
    /// The payee, for every tick up to this one.
    Settle { tick: u64, word: Word },
    /// The payer, from the expiry on.
    Refund,
}

/// A leg of such an account.
#[derive(Clone, Copy, Debug)]
pub struct PayLeg {
    pub channel: Channel,
    pub before: State,
    pub action: Move,
    pub signature: [u8; 64],
}

impl PayLeg {
    /// Lean `accepts`, of a leg whose account has this channel's key; `signed` is what its signer signs of `st`, and `name`
    /// how the ledger names a digest.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        let c = &self.channel;
        if name(&self.before.commitment()) != st.before {
            return Err("not the channel's state".into());
        }
        let [d] = st.deltas[..] else { return Err("a leg of a channel moves its asset, once".into()) };
        if d.asset != c.asset {
            return Err("another asset".into());
        }
        let (signer, after) = match self.action {
            Move::Fund if d.delta < 0 => return Err("a funding that takes".into()),
            Move::Fund => (&c.payer, self.before),
            Move::Refund if st.slot < c.expiry => return Err("the channel has not expired".into()),
            Move::Refund if d.delta > 0 => return Err("a refund that pays in".into()),
            Move::Refund => (&c.payer, self.before),
            Move::Settle { tick, word } => {
                if tick <= self.before.settled || tick > c.ticks || tick > MAX_TICKS {
                    return Err("no tick to settle".into());
                }
                let n = tick - self.before.settled;
                if d.delta as i128 != -(n as i128 * c.price as i128) {
                    return Err("the leg does not pay the ticks".into());
                }
                (&c.payee, State { settled: tick, anchor: word })
            }
        };
        if name(&after.commitment()) != st.after {
            return Err("the channel's state after".into());
        }
        if !signed_by(signer, signed, &self.signature) {
            return Err("the signature".into());
        }
        // Last: the hashes are the only work that grows with the ticks, and the payee has signed for it.
        match self.action {
            Move::Settle { tick, word } if steps(&c.tag(&st.key), &word, tick - self.before.settled) != self.before.anchor => {
                Err("not the payer's string for the tick".into())
            }
            _ => Ok(()),
        }
    }
}

/// The key of the account a name is (`Dreggference.ObliviousNaming.deriveNameKeyWords`): 3 to 63 of `a-z`, `0-9` and `-`,
/// with no `-` at either end.
pub fn name_key(name: &str) -> Option<Key> {
    let b = name.as_bytes();
    let ok = (3..=63).contains(&b.len())
        && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'-')
        && b[0] != b'-'
        && b[b.len() - 1] != b'-';
    if !ok {
        return None;
    }
    let mut padded = [0; 64];
    padded[..b.len()].copy_from_slice(b);
    let mut k = [0; 50];
    turboshake256(&[b"DRGNAME/KEY/v1", &(b.len() as u64).to_le_bytes()[..], &padded].concat(), TURBOSHAKE_PAD_BYTE, &mut k);
    Some(k)
}

/// Whether the account named `name` is under the signature key `owner`, in a ledger or the part of one that answers for it.
/// `Ok(false)`: it is another's, or there is none.
pub fn owned_by(l: &Ledger, name: &str, owner: &Address) -> Result<bool, Refused> {
    let Some(k) = name_key(name) else { return Ok(false) };
    Ok(l.get(&k)?.and_then(Account::as_vk).is_some_and(|v| v.vk == VkDesc::Signer(*owner).digest()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{Delta, solana_key};
    use ed25519_dalek::{Signer as _, SigningKey};

    const TICKS: u64 = 1_000;

    struct Fixture {
        payer: SigningKey,
        payee: SigningKey,
        account: Key,
        channel: Channel,
        words: Words,
    }

    fn fixture() -> Fixture {
        let [payer, payee] = [1, 2].map(|n| SigningKey::from_bytes(&[n; 32]));
        let account = solana_key(&[9; 32]);
        let [a, b] = [&payer, &payee].map(|k| k.verifying_key().to_bytes());
        let terms = Channel { payer: a, payee: b, asset: 0, price: 3, ticks: TICKS, expiry: 50, root: [0; 32] };
        let (channel, words) = Words::new(terms, &account, [7; 32]).unwrap();
        Fixture { payer, payee, account, channel, words }
    }

    /// A leg as its signer makes it, checked.
    fn leg(f: &Fixture, before: State, action: Move, delta: i64, slot: u64, by: &SigningKey) -> Result<(), String> {
        let after = match action {
            Move::Settle { tick, word } => State { settled: tick, anchor: word },
            _ => before,
        };
        let st = LegStatement {
            tx: [1; 50],
            key: f.account,
            nonce: 0,
            slot,
            before: before.commitment(),
            after: after.commitment(),
            deltas: vec![Delta { asset: 0, delta }],
        };
        let signature = by.sign(&st.digest()).to_bytes();
        PayLeg { channel: f.channel, before, action, signature }.check(&|d| *d, &st, &st.digest())
    }

    #[test]
    fn a_settlement_pays_the_ticks_it_shows() {
        let f = fixture();
        let open = f.channel.open();
        let settle = |tick, of| Move::Settle { tick, word: f.words.word(of).unwrap() };
        leg(&f, open, settle(400, 400), -1_200, 0, &f.payee).unwrap();
        let at = State { settled: 400, anchor: f.words.word(400).unwrap() };
        leg(&f, at, settle(1_000, 1_000), -1_800, 99, &f.payee).unwrap();
        // A tick more than its string pays, or fewer lamports, or more; the payer in the payee's place.
        assert!(leg(&f, open, settle(401, 400), -1_203, 0, &f.payee).is_err());
        assert!(leg(&f, open, settle(400, 400), -1_199, 0, &f.payee).is_err());
        assert!(leg(&f, open, settle(400, 400), -1_203, 0, &f.payee).is_err());
        assert!(leg(&f, open, settle(400, 400), -1_200, 0, &f.payer).is_err());
        // A tick settled before, no tick, and one past the cap.
        assert!(leg(&f, at, settle(300, 300), 300, 0, &f.payee).is_err());
        assert!(leg(&f, at, settle(400, 400), 0, 0, &f.payee).is_err());
        assert!(leg(&f, at, Move::Settle { tick: 1_001, word: [7; 32] }, -1_803, 0, &f.payee).is_err());
    }

    #[test]
    fn a_refund_waits_for_the_expiry() {
        let f = fixture();
        let open = f.channel.open();
        assert!(leg(&f, open, Move::Refund, -10, 49, &f.payer).is_err());
        leg(&f, open, Move::Refund, -10, 50, &f.payer).unwrap();
        assert!(leg(&f, open, Move::Refund, -10, 50, &f.payee).is_err());
        leg(&f, open, Move::Fund, 10, 0, &f.payer).unwrap();
        assert!(leg(&f, open, Move::Fund, -10, 0, &f.payer).is_err());
    }

    #[test]
    fn a_meter_takes_later_strings_of_its_own_channel() {
        let f = fixture();
        let mut m = Meter::new(&f.channel, &f.account, f.channel.open());
        assert!(m.take(1, f.words.word(1).unwrap()) && m.take(7, f.words.word(7).unwrap()));
        assert!(!m.take(7, f.words.word(7).unwrap()) && !m.take(9, f.words.word(8).unwrap()));
        assert_eq!(m.last.settled, 7);
        // The same seed and terms at another account are another chain.
        let (_, other) = Words::new(f.channel, &solana_key(&[8; 32]), [7; 32]).unwrap();
        assert!(!m.take(8, other.word(8).unwrap()));
        assert!(f.channel.backed(&f.channel.open(), &vec![(0, 3_000)]) && !f.channel.backed(&f.channel.open(), &vec![(0, 2_999)]));
    }

    #[test]
    fn a_name_is_its_owners_account() {
        use crate::solana_squared::VkAccount;
        let mut l = Ledger::default();
        let k = name_key("ember-01").unwrap();
        let vk = VkDesc::Signer([5; 32]).digest();
        l.put(k, Account::Vk(VkAccount { vk, floor: None, commitment: [0; 50], port: vec![], nonce: 0 })).unwrap();
        // From the part of the ledger that answers for the name, and for one nobody has.
        let free = name_key("nobody").unwrap();
        let w = l.witness([&k, &free]);
        assert_eq!((owned_by(&w, "ember-01", &[5; 32]), owned_by(&w, "ember-01", &[6; 32])), (Ok(true), Ok(false)));
        assert_eq!(owned_by(&w, "nobody", &[5; 32]), Ok(false));
        assert_eq!(owned_by(&l.witness([&free]), "ember-01", &[5; 32]), Err(Refused::NotWitnessed));
        assert!(["ab", "-abc", "abc-", "Abc", "a_c"].iter().all(|n| name_key(n).is_none()));
    }

    /// Lean checks the same strings (`SolanaSquaredPayWord.lean`).
    #[test]
    fn bytes_are_leans() {
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let terms = Channel { payer: [1; 32], payee: [2; 32], asset: 0, price: 3, ticks: 4, expiry: 50, root: [0; 32] };
        let account = solana_key(&[9; 32]);
        let (c, w) = Words::new(terms, &account, [7; 32]).unwrap();
        assert_eq!(hex(&c.tag(&account)), "2e61ac9207dfd37dd56946bfca1a74d14f91d289e2ce159c3cfcc0d74201e83e");
        assert_eq!(hex(&c.root), "cdcf94efc091c51680ca42fb28a77e225cca48b0c548ffb8b2f6d6a6b864b764");
        assert_eq!(hex(&w.word(1).unwrap()), "639c121bdf1b5897d5681402ea248c70ed0add1e97a0542b6288faf58d546084");
        assert_eq!(hex(&c.digest()), "f937c15be391ad9d86a97f06ef6ca63f40cb00211464e738d032fa68c78a47c9bb8900015aa533dee8bf6b8afaccb887f1b3");
        assert_eq!(hex(&c.open().commitment()), "601ef100c46a7a0c99b2c9689c2ab28666fb9fed37b3d4b2bdd66ee13c47113f27a4e7f2fb7b00bc4a4453123399db6ea691");
        assert_eq!(hex(&name_key("ember-01").unwrap()), "38b44c8e1c1f3a3306b72bc6ca52422657b861253b1175bf93feef5cf08840c4ffbef584d71de5331117b27c108e0cb652bd");
    }

    /// `cargo test --profile measure -- --ignored --nocapture`: 100,000 ticks streamed, and settled by one leg.
    #[test]
    #[ignore = "a measurement"]
    fn measure_a_stream() {
        use std::time::Instant;
        let n = 100_000u64;
        let mut f = fixture();
        let t = Instant::now();
        (f.channel, f.words) = Words::new(Channel { ticks: n, ..f.channel }, &f.account, [7; 32]).unwrap();
        let made = t.elapsed();
        let mut m = Meter::new(&f.channel, &f.account, f.channel.open());
        let t = Instant::now();
        assert!((1..=n).all(|i| m.take(i, f.words.word(i).unwrap())));
        let taken = t.elapsed();
        let t = Instant::now();
        leg(&f, f.channel.open(), Move::Settle { tick: n, word: m.last.anchor }, -3 * n as i64, 0, &f.payee).unwrap();
        println!("{n} ticks: chain {made:?}, meter {taken:?} ({:.2} M ticks/s), one settlement {:?}", n as f64 / taken.as_secs_f64() / 1e6, t.elapsed());
    }
}
