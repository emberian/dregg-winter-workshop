// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lamports of the ledger for a payment on an EVM chain, held by nobody in between (Lean `PanZk.Zkvm.SolanaSquaredBook.ReverseOrder`).
//!
//! A user locks lamports in an account that no key moves. Its address names all the terms ([`Terms`]): the payment asked for on the other chain, the last time for
//! it, and the shielded note that has the lamports back. It leaves in one of two ways, each on evidence under a block that the receiver follows as final ([`Seen::evm`]):
//!
//! * **paid**: the delivery contract has a receipt of exactly this payment. The receipt has the address on Solana that whoever paid asked for, and the lamports go
//!   there. Anybody may pay, and whoever is first has the receipt;
//! * **unpaid**: a final block later than the last time has no such receipt. The lamports go into the refund note.
//!
//! **Never both.** The contract refuses a payment after the last time (`OrderDelivery.deliver`), and writes a receipt once. So a block later than that either has the
//! receipt or no block ever will.
//!
//! **What the owner of the lamports trusts**: the chain's finality as the network follows it, and the code at `delivery`, whose address the terms name. Whoever pays
//! trusts the same, and that the account is funded in a final batch of this ledger: it looks before it pays. If the network stops following the chain, neither way is open.

use dreggference_wire::solana_fill::evidence::state::{header, storage_word};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::ledger_run::Crossing;

use super::fission::Book;
use super::market_evidence::{BlockAnchor, Seen};
use super::shielded_note::{Hash, bytes};
use super::step::claims::key_of;
use super::step::{Root, home_of, short, tx_of, wide};
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;

/// One program key for every order. What an order is, its first commitment says, and so its address.
pub fn reverse_order_digest() -> Digest {
    digest50(b"solana-squared.vk.reverse-order/v1", &[])
}

pub fn reverse_order_vk() -> Root {
    short(&reverse_order_digest())
}

/// What the user asks for, and what it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The EVM chain, and the `OrderDelivery` contract on it.
    pub chain_id: u64,
    pub delivery: [u8; 20],
    pub recipient: [u8; 20],
    /// Zero for the chain's own coin.
    pub asset: [u8; 20],
    /// Base units of the asset. The receipt is of exactly these.
    pub amount: u128,
    /// The last time of the payment, in Unix seconds of that chain's blocks.
    pub expiry: u64,
    /// What is locked, and what of it the ledger has for the transaction that settles, either way.
    pub lamports: u64,
    pub fee: u64,
    /// The account of notes, the note there that has `lamports - fee` back, and the digest of the record by which its owner finds it (zero for none).
    pub notes: Root,
    pub refund: Hash,
    pub memo: Hash,
    pub nonce: [u8; 32],
}

/// Where an order is. Its lamports are in the account at `Funded` alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Open = 0,
    Funded = 1,
    Closed = 2,
}

/// Past any time in seconds. One in milliseconds would lock the lamports for good.
const LATEST: u64 = 1 << 40;

fn word(b: &[u8]) -> [u8; 32] {
    let mut w = [0; 32];
    w[32 - b.len()..].copy_from_slice(b);
    w
}

impl Terms {
    pub const LEN: usize = 8 + 3 * 20 + 16 + 3 * 8 + 4 * 32;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        [
            &self.chain_id.to_le_bytes()[..], &self.delivery, &self.recipient, &self.asset, &self.amount.to_le_bytes(), &self.expiry.to_le_bytes(),
            &self.lamports.to_le_bytes(), &self.fee.to_le_bytes(), &bytes(&self.notes), &self.refund, &self.memo, &self.nonce,
        ].concat().try_into().expect("fixed widths")
    }

    pub fn from_bytes(b: &[u8; Self::LEN]) -> Self {
        let mut r = &b[..];
        fn take<const N: usize>(r: &mut &[u8]) -> [u8; N] {
            let (x, rest) = r.split_first_chunk().expect("fixed widths");
            *r = rest;
            *x
        }
        Terms {
            chain_id: u64::from_le_bytes(take(&mut r)), delivery: take(&mut r), recipient: take(&mut r), asset: take(&mut r), amount: u128::from_le_bytes(take(&mut r)),
            expiry: u64::from_le_bytes(take(&mut r)), lamports: u64::from_le_bytes(take(&mut r)), fee: u64::from_le_bytes(take(&mut r)),
            notes: std::array::from_fn(|_| u64::from_le_bytes(take(&mut r))), refund: take(&mut r), memo: take(&mut r), nonce: take(&mut r),
        }
    }

    /// Whether an account may be made for them.
    pub fn fits(&self) -> Result<(), String> {
        let good = self.delivery != [0; 20] && self.recipient != [0; 20] && self.recipient != self.delivery && self.amount != 0 && self.expiry != 0 && self.expiry < LATEST
            && self.lamports > self.fee && i64::try_from(self.lamports).is_ok();
        if good { Ok(()) } else { Err("not the terms of a payment".into()) }
    }

    /// What the order has to leave to whoever is paid.
    pub fn pays(&self) -> Option<u64> {
        self.lamports.checked_sub(self.fee).filter(|n| *n != 0)
    }

    pub fn commitment(&self, at: Stage) -> Root {
        short(&digest50(b"solana-squared.reverse-order/state/v1", &[&self.to_bytes(), &[at as u8]]))
    }

    /// The account in the ledger.
    pub fn address(&self) -> Root {
        home_of(&reverse_order_vk(), None, &self.commitment(Stage::Open), 0)
    }

    /// What the payment on the other chain names it by. It has the ledger `inst` in it: the same terms in two ledgers are two payments.
    pub fn order(&self, inst: &Root) -> [u8; 32] {
        HostKeccak256.keccak256_slices(&[b"DRGXC/REVERSE/v1", &bytes(inst), &self.to_bytes()])
    }

    /// The slot of `OrderDelivery` where the receipt is: `keccak256(abi.encode(order, token, recipient, amount, deadline))`.
    pub fn slot(&self, inst: &Root) -> [u8; 32] {
        HostKeccak256.keccak256(self.words(inst).as_flattened())
    }

    fn words(&self, inst: &Root) -> [[u8; 32]; 5] {
        [self.order(inst), word(&self.asset), word(&self.recipient), word(&self.amount.to_be_bytes()), word(&self.expiry.to_be_bytes())]
    }

    /// The call that pays it, by which `claimant` has the lamports on Solana. For the chain's own coin the call carries the amount.
    pub fn deliver_call(&self, inst: &Root, claimant: &[u8; 32]) -> Vec<u8> {
        let selector = HostKeccak256.keccak256(b"deliver(bytes32,address,address,uint256,uint64,bytes32)");
        [&selector[..4], self.words(inst).as_flattened(), claimant].concat()
    }
}

/// What an order does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    /// The lamports come in, all at once and one time.
    Fund,
    /// The receipt is in the state after `block`; the nodes are of `eth_getProof`, from the root down. `salt` opens the transaction.
    Paid { block: u64, claimant: [u8; 32], account: Vec<Vec<u8>>, storage: Vec<Vec<u8>>, salt: Root },
    /// There is no receipt in the state after the block of `header`, which is later than the last time.
    Unpaid { header: Vec<u8>, account: Vec<Vec<u8>>, storage: Vec<Vec<u8>> },
}

/// The leg of an order's account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReverseLeg {
    pub terms: Terms,
    pub action: Move,
}

/// The nodes of one proof, and the bytes of one.
const MOST_NODES: usize = 65;
const MOST_NODE: usize = 1 << 12;

impl ReverseLeg {
    /// The commitments before and after, and the lamports that the account gains.
    pub fn moves(&self) -> Result<([Root; 2], i64), String> {
        self.terms.fits()?;
        let n = i64::try_from(self.terms.lamports).map_err(|_| "an amount")?;
        let (from, to, gain) = match self.action {
            Move::Fund => (Stage::Open, Stage::Funded, n),
            Move::Paid { .. } | Move::Unpaid { .. } => (Stage::Funded, Stage::Closed, -n),
        };
        Ok(([self.terms.commitment(from), self.terms.commitment(to)], gain))
    }

    /// Whether the evidence shows what the move says, by the blocks that the receiver follows. A funding shows nothing.
    pub fn shows(&self, inst: &Root, seen: &Seen) -> Result<(), String> {
        let t = &self.terms;
        let blocks = || seen.evm.get(&t.chain_id).ok_or("a chain that this receiver does not follow");
        let receipt = |b: &BlockAnchor, account: &[Vec<u8>], storage: &[Vec<u8>]| storage_word(&b.state_root, &t.delivery, &t.slot(inst), account, storage);
        match &self.action {
            Move::Fund => Ok(()),
            Move::Paid { block, claimant, account, storage, .. } => {
                let at = blocks()?.block(*block).ok_or("a block that this receiver does not have")?;
                if *claimant != [0; 32] && receipt(at, account, storage)? == *claimant { Ok(()) } else { Err("no receipt of this payment for this claimant".into()) }
            }
            Move::Unpaid { header: raw, account, storage } => {
                let hash = HostKeccak256.keccak256(raw);
                let h = header(raw, &hash)?;
                let at = blocks()?.block(h.number).filter(|b| b.hash == hash).ok_or("a block that this receiver does not have")?;
                if h.timestamp <= t.expiry {
                    return Err("a block in which the payment was still in time".into());
                }
                if receipt(at, account, storage)? == [0; 32] { Ok(()) } else { Err("the payment was made".into()) }
            }
        }
    }

    /// Check the leg `st`. That the refund note is made `book` settles, as it does for a [`NoteBox`](super::note_box::NoteBox).
    pub(super) fn verify(&self, inst: &Root, st: &LegStatement, seen: &Seen, book: &Book) -> Result<(), String> {
        let ([before, after], gain) = self.moves()?;
        if st.key != wide(&self.terms.address()) || st.before != wide(&before) || st.after != wide(&after) {
            return Err("the order is another, or not at this stage".into());
        }
        let sum = |native: bool| st.deltas.iter().filter(move |d| (d.asset == NATIVE) == native).map(|d| i128::from(d.delta));
        if sum(true).sum::<i128>() != i128::from(gain) || sum(false).any(|n| n != 0) {
            return Err("an order moves its lamports, and nothing else".into());
        }
        self.shows(inst, seen)?;
        match &self.action {
            Move::Fund => {}
            Move::Paid { claimant, salt, .. } => {
                let exit = Crossing::value(key_of(claimant), self.terms.pays().ok_or("an amount")?);
                if wide(&tx_of(salt, &[exit], std::iter::once(short(&st.key)))) != st.tx {
                    return Err("the transaction pays somebody else".into());
                }
            }
            Move::Unpaid { .. } => book.asks_note(st.tx, wide(&self.terms.notes), self.terms.refund),
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        fn part(b: &mut Vec<u8>, x: &[u8]) {
            b.extend((x.len() as u32).to_le_bytes());
            b.extend(x);
        }
        fn nodes(b: &mut Vec<u8>, l: &[Vec<u8>]) {
            b.extend((l.len() as u32).to_le_bytes());
            l.iter().for_each(|n| part(b, n));
        }
        let mut b = self.terms.to_bytes().to_vec();
        match &self.action {
            Move::Fund => b.push(0),
            Move::Paid { block, claimant, account, storage, salt } => {
                b.push(1);
                b.extend(block.to_le_bytes());
                b.extend(claimant);
                b.extend(bytes(salt));
                nodes(&mut b, account);
                nodes(&mut b, storage);
            }
            Move::Unpaid { header, account, storage } => {
                b.push(2);
                part(&mut b, header);
                nodes(&mut b, account);
                nodes(&mut b, storage);
            }
        }
        b
    }

    /// Read [`Self::to_bytes`], and nothing after it.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        fn take<'a>(r: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (x, rest) = r.split_at_checked(n)?;
            *r = rest;
            Some(x)
        }
        fn count(r: &mut &[u8], most: usize) -> Option<usize> {
            Some(u32::from_le_bytes(take(r, 4)?.try_into().ok()?) as usize).filter(|n| *n <= most)
        }
        fn part(r: &mut &[u8]) -> Option<Vec<u8>> {
            let n = count(r, MOST_NODE)?;
            take(r, n).map(<[u8]>::to_vec)
        }
        fn nodes(r: &mut &[u8]) -> Option<Vec<Vec<u8>>> {
            (0..count(r, MOST_NODES)?).map(|_| part(r)).collect()
        }
        let r = &mut &b[..];
        let terms = Terms::from_bytes(take(r, Terms::LEN)?.try_into().ok()?);
        let action = match take(r, 1)?[0] {
            0 => Move::Fund,
            1 => {
                let block = u64::from_le_bytes(take(r, 8)?.try_into().ok()?);
                let claimant = take(r, 32)?.try_into().ok()?;
                let salt = words(take(r, 32)?);
                Move::Paid { block, claimant, salt, account: nodes(r)?, storage: nodes(r)? }
            }
            2 => Move::Unpaid { header: part(r)?, account: nodes(r)?, storage: nodes(r)? },
            _ => return None,
        };
        r.is_empty().then_some(ReverseLeg { terms, action })
    }
}

fn words(b: &[u8]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("32 bytes")))
}

#[cfg(test)]
mod tests {
    use super::super::Delta;
    use super::super::canonical_markets::fixtures::{Ethereum, followed};
    use super::*;

    const INST: Root = [5; 4];
    const CLAIMANT: [u8; 32] = [0x77; 32];
    /// Block `n` of the made-up chain is at `12 n` seconds.
    const LAST: u64 = 84;

    fn terms() -> Terms {
        Terms {
            chain_id: 8_453, delivery: [0xd1; 20], recipient: [0x22; 20], asset: [0; 20], amount: 1 << 70, expiry: 12 * LAST, lamports: 500, fee: 7, notes: [8, 1, 1, 1],
            refund: [0x33; 32], memo: [0; 32], nonce: [9; 32],
        }
    }

    /// Blocks up to `LAST + 1`, where the last two have the receipt of `claimant`, if there is one, beside a receipt of another payment.
    struct Chain {
        seen: Seen,
        e: Ethereum,
    }

    fn chain(claimant: Option<[u8; 32]>) -> Chain {
        let t = terms();
        let mut words = vec![(t.delivery, Terms { nonce: [8; 32], ..t }.slot(&INST), [0x66; 32])];
        let mut e = Ethereum::default();
        e.block(LAST - 1, &words);
        words.extend(claimant.map(|c| (t.delivery, t.slot(&INST), c)));
        (LAST..LAST + 2).for_each(|n| e.block(n, &words));
        Chain { seen: Seen { evm: [(t.chain_id, followed(&e))].into(), ..Seen::default() }, e }
    }

    impl Chain {
        fn nodes(&self, block: u64) -> [Vec<Vec<u8>>; 2] {
            self.e.tries.opening(&self.e.states[&block], &terms().delivery, &terms().slot(&INST)).unwrap()
        }

        fn paid(&self, block: u64, claimant: [u8; 32]) -> ReverseLeg {
            let [account, storage] = self.nodes(block);
            ReverseLeg { terms: terms(), action: Move::Paid { block, claimant, account, storage, salt: [3; 4] } }
        }

        fn unpaid(&self, block: u64) -> ReverseLeg {
            let [account, storage] = self.nodes(block);
            let header = self.e.headers[(LAST + 1 - block) as usize].clone();
            ReverseLeg { terms: terms(), action: Move::Unpaid { header, account, storage } }
        }
    }

    fn st(leg: &ReverseLeg, tx: Digest) -> LegStatement {
        let ([before, after], delta) = leg.moves().unwrap();
        LegStatement { tx, key: wide(&leg.terms.address()), nonce: 0, slot: 1, before: wide(&before), after: wide(&after), deltas: vec![Delta { asset: NATIVE, delta }] }
    }

    fn pays(to: &[u8; 32], n: u64) -> Digest {
        wide(&tx_of(&[3; 4], &[Crossing::value(key_of(to), n)], std::iter::once(terms().address())))
    }

    #[test]
    fn a_reverse_order_reads_back() {
        let c = chain(Some(CLAIMANT));
        assert_eq!(Terms::from_bytes(&terms().to_bytes()), terms());
        for leg in [ReverseLeg { terms: terms(), action: Move::Fund }, c.paid(LAST, CLAIMANT), c.unpaid(LAST)] {
            let b = leg.to_bytes();
            assert_eq!(ReverseLeg::from_bytes(&b), Some(leg));
            assert_eq!(ReverseLeg::from_bytes(&b[..b.len() - 1]), None);
            assert_eq!(ReverseLeg::from_bytes(&[&b[..], &[0]].concat()), None);
        }
    }

    /// Every term is in the address, in what the payment is named by, and in the slot of its receipt; and the ledger is in the last two.
    #[test]
    fn a_reverse_order_is_its_terms() {
        let (t, b) = (terms(), terms().to_bytes());
        for at in 0..Terms::LEN {
            let mut x = b;
            x[at] ^= 1;
            let other = Terms::from_bytes(&x);
            assert!(other.address() != t.address() && other.order(&INST) != t.order(&INST) && other.slot(&INST) != t.slot(&INST), "byte {at}");
        }
        assert!(t.order(&[6; 4]) != t.order(&INST) && t.slot(&[6; 4]) != t.slot(&INST));
        let call = t.deliver_call(&INST, &CLAIMANT);
        assert_eq!(call.len(), 4 + 6 * 32);
        assert_eq!(HostKeccak256.keccak256(&call[4..4 + 5 * 32]), t.slot(&INST));
        for bad in [Terms { lamports: 7, ..t }, Terms { amount: 0, ..t }, Terms { recipient: [0; 20], ..t }, Terms { delivery: [0; 20], ..t }, Terms { lamports: 1 << 63, ..t }, Terms { expiry: 1_800_000_000_000, ..t }] {
            assert!(bad.fits().is_err());
        }
    }

    /// The receipt pays its claimant, all but the fee, and nobody else.
    #[test]
    fn a_receipt_pays_whoever_it_names() {
        let c = chain(Some(CLAIMANT));
        let leg = c.paid(LAST, CLAIMANT);
        let check = |leg: &ReverseLeg, st: &LegStatement, inst: &Root, seen: &Seen| leg.verify(inst, st, seen, &Book::default());
        let good = st(&leg, pays(&CLAIMANT, 493));
        check(&leg, &good, &INST, &c.seen).unwrap();
        for tx in [pays(&[0x78; 32], 493), pays(&CLAIMANT, 492), pays(&CLAIMANT, 500)] {
            assert!(check(&leg, &st(&leg, tx), &INST, &c.seen).unwrap_err().contains("somebody else"));
        }
        let thief = c.paid(LAST, [0x78; 32]);
        assert!(check(&thief, &st(&thief, pays(&[0x78; 32], 493)), &INST, &c.seen).unwrap_err().contains("no receipt"));
        // A receipt of a payment in another ledger, a block before the payment, one that is not followed, and a chain that is not.
        assert!(check(&leg, &good, &[6; 4], &c.seen).is_err());
        assert!(c.paid(LAST - 1, CLAIMANT).shows(&INST, &c.seen).is_err());
        let mut later = leg.clone();
        let Move::Paid { block, .. } = &mut later.action else { unreachable!() };
        *block = LAST + 2;
        assert!(check(&later, &good, &INST, &c.seen).is_err());
        assert!(check(&leg, &good, &INST, &Seen::default()).is_err());
        // More or less than the order has, another asset beside, and an order that is closed or not funded.
        for deltas in [vec![(NATIVE, -499)], vec![(NATIVE, 500)], vec![(NATIVE, -500), (7, 1)]] {
            let deltas = deltas.into_iter().map(|(asset, delta)| Delta { asset, delta }).collect();
            assert!(check(&leg, &LegStatement { deltas, ..good.clone() }, &INST, &c.seen).is_err());
        }
        for at in [Stage::Open, Stage::Closed] {
            assert!(check(&leg, &LegStatement { before: wide(&terms().commitment(at)), ..good.clone() }, &INST, &c.seen).is_err());
        }
        // The same receipt never gives a refund.
        let back = c.unpaid(LAST + 1);
        assert!(check(&back, &st(&back, [1; 50]), &INST, &c.seen).unwrap_err().contains("was made"));
    }

    /// No receipt after the last time gives the lamports back, into the one note.
    #[test]
    fn a_payment_that_was_not_made_gives_the_lamports_back() {
        let c = chain(None);
        let leg = c.unpaid(LAST + 1);
        let settles = |makes: Option<Hash>| {
            let book = Book::default();
            leg.verify(&INST, &st(&leg, [1; 50]), &c.seen, &book).unwrap();
            if let Some(note) = makes {
                book.makes_note([1; 50], wide(&terms().notes), note);
            }
            book.settle()
        };
        settles(Some(terms().refund)).unwrap();
        assert!(settles(None).is_err() && settles(Some([0x34; 32])).is_err());
        // In the last second a payment is still in time.
        assert!(c.unpaid(LAST).shows(&INST, &c.seen).unwrap_err().contains("still in time"));
        // A header that nobody follows, though its state is right and its time is late.
        let mut other = Ethereum::default();
        other.block(LAST + 1, &[]);
        let mut forged = leg.clone();
        let Move::Unpaid { header, .. } = &mut forged.action else { unreachable!() };
        *header = other.headers[0].clone();
        assert!(forged.shows(&INST, &c.seen).unwrap_err().contains("does not have"));
        // The nodes of a state where somebody was paid say so under no other state.
        let paid = chain(Some(CLAIMANT));
        assert!(paid.unpaid(LAST + 1).shows(&INST, &c.seen).is_err() && c.unpaid(LAST + 1).shows(&INST, &paid.seen).is_err());
        assert!(c.paid(LAST + 1, CLAIMANT).shows(&INST, &c.seen).is_err() && c.paid(LAST + 1, [0; 32]).shows(&INST, &c.seen).is_err());
    }
}
