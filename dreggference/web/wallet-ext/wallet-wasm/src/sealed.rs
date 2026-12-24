// SPDX-License-Identifier: AGPL-3.0-or-later
//! An order of the hall that nobody reads until no other order can come into its batch.
//!
//! The wallet signs the order for its accounts, fills it up to the length that every such order has, seals it to those whose digest it pinned
//! ([`Sealers::digest`]), and signs the two fees, one of which the ledger takes: what it pays, and what it would pay if the order did not open.
//! It is good in the last slot of its batch's window alone. In an earlier one the ledger would open it and not run it.

use dsig_field::keccak::digest50_framed as digest50;
use panzk_unimodular_clearing::ticket;

use crate::engine::price::{Prices, sealed_fees};
use crate::engine::sealed_order::{Lane, Payload, SealedOrder, slot_ticket};
use crate::engine::slot_encrypt::dirfree::SilentColumn;
use crate::engine::slot_encrypt::seal::{Place, Sealers, seal};
use crate::engine::slot_encrypt::{EPOCH_SLOTS, Setup};
use crate::engine::step;
use crate::engine::{Digest, NATIVE};
use crate::intent::{Effect, Level, Pins, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Json, Num, Value};
use crate::keys::Account;
use crate::market::{Basket, holding, leg};
use crate::solana::sol;

type H32 = Hex<32>;

record! {
    /// Whom a node says orders are sealed to.
    #[derive(Clone, Debug)]
    pub struct Seats {
        pub seed: H32,
        pub roots: Vec<H32>,
        pub threshold: u32,
    }
}

record! {
    /// A seat's key for the batch, and its path to the seat's root.
    #[derive(Clone, Debug)]
    pub struct Column {
        pub member: usize,
        pub key: Bytes,
        pub path: Bytes,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub struct Rates {
        pub byte: Num,
        pub bit: Num,
        pub margin: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct SealedBasket {
        /// Its fee is zero: the sealed order pays. Where the order itself is paid from the first account, that has one update more by then.
        pub basket: Basket,
        pub sealers: Seats,
        pub lane: Hex<49>,
        pub anchor: Hex<50>,
        pub pair: u32,
        pub columns: Vec<Column>,
        pub prices: Rates,
        /// The trace bits that every such order asks for.
        pub bits: Num,
        /// The updates so far of the first account, which pays the fee.
        pub nonce: Num,
    }
}

record! {
    #[derive(Debug)]
    pub struct Sealed {
        pub lane: Hex<49>,
        pub order: Bytes,
        /// The name that the deposit will have in the hall.
        pub deposit: H32,
    }
}

fn number(n: u64) -> Value {
    Value::Number(n)
}

impl SealedBasket {
    fn seats(&self, pins: &Pins) -> Result<Sealers, String> {
        let s = Sealers { seed: self.sealers.seed.0, roots: self.sealers.roots.iter().map(|r| r.0).collect(), threshold: self.sealers.threshold };
        if s.digest() != pinned(pins.sealers, "committee to seal orders to")?.0 {
            return Err("the node names others than those whom this network's orders are sealed to: they could read the order now".into());
        }
        Ok(s)
    }

    fn round(&self, pins: &Pins) -> Result<Lane, String> {
        let b = &self.lane.0;
        let word = |i: usize| u64::from_le_bytes(b[i..i + 8].try_into().expect("8 bytes"));
        let lane = Lane { instance: b[..32].try_into().expect("32 bytes"), epoch: word(32), seq: word(40), round: b[48] };
        if lane.instance != pinned(pins.vault, "vault")?.0 {
            return Err("a round of another ledger".into());
        }
        Ok(lane)
    }

    /// Both fees of the order: what it pays, and what it would pay if it did not open.
    fn fees(&self, setup: &Setup, mode_bytes: usize, goods: usize) -> Result<[u64; 2], String> {
        let p = Prices { byte: self.prices.byte.0, bit: self.prices.bit.0, margin: self.prices.margin.0 };
        // What it is bound to, the count of its signatures, and itself.
        let len = mode_bytes + 32 + 1 + ticket::sealed_len(goods);
        let fees = sealed_fees(&p, setup.key_set_len(self.sealers.threshold as usize) as u64, len, self.bits.0, 0);
        fees.filter(|f| f[1] < 1 << 62).ok_or("an amount".into())
    }

    fn setup(&self, s: &Sealers) -> Result<Setup, String> {
        Setup::new(s.seed, s.roots.len()).map_err(|_| "a committee of a size that nobody seals to".into())
    }

    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(String, Vec<Effect>, Digest), String> {
        let (seats, lane) = (self.seats(pins)?, self.round(pins)?);
        let (m, _, d, _) = self.basket.open(&me.public_key.0)?;
        let (closes, _) = m.window(d.batch).ok_or("a batch")?;
        if self.basket.slot.0.checked_add(1) != Some(closes) {
            return Err("a sealed order is for the last slot of its batch of the hall: before that others could answer it".into());
        }
        if self.basket.fee.0 != 0 || (d.asset == NATIVE && self.basket.nonces.first().map(|n| n.0) != self.nonce.0.checked_add(1)) {
            return Err("an order whose fee is not paid before it".into());
        }
        let (title, mut effects, _, digests) = self.basket.paid_by(None, pins, me)?;
        let setup = self.setup(&seats)?;
        let [fee, void] = self.fees(&setup, setup.ciphertext_overhead(Sealers::mode(seats.threshold)), m.goods.len())?;
        effects.extend([
            effect(Level::Pay, "Fee, filled or not", sol(fee)),
            info("Sealed to", format!("{} seats, of which {} together open it. They give out their keys when the batch is locked, and then no other order can come into it", seats.roots.len(), seats.threshold)),
            warn("Everybody sees", "that this account sends a sealed order, and what for once the batch is locked"),
            info("If it did not open", format!("it would cost {}, and nothing would be ordered", sol(void))),
            info("Good for", format!("round {} of batch {} in slot {} alone, and once", lane.round, lane.seq, self.basket.slot.0)),
        ]);
        let shown = digest50(b"solana2-wallet.sealed-basket/v1", &[
            digests.as_flattened(), &self.lane.0, &self.anchor.0, &self.pair.to_le_bytes(), &seats.digest(), &[fee, void, self.bits.0, self.nonce.0].map(u64::to_le_bytes).concat(),
        ]);
        Ok((format!("{title}, sealed"), effects, shown))
    }

    /// The order as the ledger's node reads it when it is open.
    fn action(&self, me: &Account, signatures: Vec<Value>) -> String {
        let b = &self.basket;
        let text = |h: &[u8]| Bytes(h.to_vec()).write();
        let act = [
            ("act", Value::Text("basket".into())),
            ("note", Value::Null),
            ("signer_pubkey_hex", text(&me.public_key.0)),
            ("batch", number(b.batch.0)),
            ("limit", number(b.limit.0)),
            ("lots", number(b.lots.0)),
            ("sell", Value::Bool(b.sell)),
            ("basket", Value::List(vec![number(b.first.into()), number(b.last.into())])),
            ("salt_hex", text(&b.salt.0)),
            ("fee", number(0)),
            ("signatures", Value::List(signatures)),
        ];
        let of = |l: Vec<(&str, Value)>| Value::Record(l.into_iter().map(|(k, v)| (k.into(), v)).collect());
        of(vec![("kind", Value::Text("market".into())), ("act", of(act.into()))]).to_string()
    }

    /// Sign, seal and sign again. `tape`: 32 bytes that nobody else knows and nothing else is sealed with.
    pub fn seal(&self, pins: &Pins, me: &Account, sign: &dyn Fn(&[u8]) -> [u8; 64], tape: &[u8; 32]) -> Result<Sealed, String> {
        let (seats, lane, payer) = (self.seats(pins)?, self.round(pins)?, &me.public_key.0);
        let (m, _, d, _) = self.basket.open(payer)?;
        let digests = self.basket.paid_by(None, pins, me)?.3;
        let mut message = self.action(me, digests.iter().map(|d| Bytes(sign(d).to_vec()).write()).collect()).into_bytes();
        let len = ticket::sealed_len(m.goods.len());
        if message.len() > len {
            return Err("an order longer than all are".into());
        }
        message.resize(len, b' ');
        let plaintext = Payload { message, signatures: vec![] }.to_bytes();

        let setup = self.setup(&seats)?;
        let columns: Vec<SilentColumn> =
            self.columns.iter().map(|c| SilentColumn { member: c.member, u_bytes: c.key.0.clone(), path: c.path.0.as_chunks::<32>().0.to_vec() }).collect();
        let ticket = slot_ticket(&lane, &self.anchor.0, payer);
        let at = Place { lane: &self.lane.0, seq: lane.seq, anchor: &self.anchor.0, pair: self.pair, ticket, payer };
        let ciphertext = seal(&setup, &seats, EPOCH_SLOTS, &at, &columns, &plaintext, tape)
            .map_err(|_| "The node's keys for this batch are not those of the network's committee. Nothing was sent.")?;

        let fees = self.fees(&setup, setup.ciphertext_overhead(Sealers::mode(seats.threshold)), m.goods.len())?;
        let from = holding(payer, 0);
        let tx = step::tx_of(&SealedOrder::fee_salt(&ciphertext), &[], &[from]);
        let paid = |n: u64| leg(pins, payer, tx, from, (self.nonce.0, self.basket.slot.0), -i64::try_from(n).map_err(|_| "an amount")?, (NATIVE, 0)).map(|d| (d.to_vec(), sign(&d)));
        let ((fee, fee_signature), void) = (paid(fees[0])?, paid(fees[1])?);
        let mut o = SealedOrder { ticket, payer: *payer, ciphertext, bits: self.bits.0, tip: 0, fee, fee_signature, void: Some(void), signature: [0; 64] };
        o.signature = sign(&o.digest(&lane));
        Ok(Sealed { lane: self.lane, order: Bytes(o.to_bytes()), deposit: Hex(d.commitment(&m)) })
    }
}
