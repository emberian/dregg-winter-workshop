// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lamports of a shielded note for a payment on an EVM chain (`panzk_zkvm::solana_squared::reverse_order`).
//!
//! A page asks for a payment there and says what it gives for it. The wallet makes the terms: their refund note is a note of this wallet, at an address that it
//! draws, so the account that the lamports go to pays whoever made that payment, or this wallet. It is no key's, and no solver is named in it.

use dsig_solana_wire::ledger_run::wide;

use crate::engine::reverse_terms::{Stage, Terms, memo_digest};
use crate::engine::shielded_note::{bytes, pay_to};
use crate::engine::step::{Root, short, tx_of};
use crate::intent::{Level, Pins, danger, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Num, hex};
use crate::keys::Account;
use crate::notes::{NoteKeys, Record};
use crate::solana::sol;
use crate::spend::{Plan, Shielded};

record! {
    #[derive(Clone, Debug)]
    pub struct Reverse {
        of: Shielded,
        chain_id: Num,
        /// The `OrderDelivery` contract there, whose receipt of the payment the lamports are paid by.
        delivery: Hex<20>,
        recipient: Hex<20>,
        /// The token's contract, or zero for the chain's own coin.
        asset: Hex<20>,
        amount: Num,
        /// The last time of the payment, in seconds.
        expiry: Num,
        lamports: Num,
        /// What the ledger has of the lamports when the order settles, either way.
        fee: Num,
        /// What it has for locking them, beside them.
        lock_fee: Num,
        /// Tells two like orders apart.
        random: Hex<32>,
    }
}

record! {
    /// What a refund needs beside the chain's evidence. Whoever has it can have the lamports sent back to the wallet, and to nobody else.
    #[derive(Clone, Debug)]
    pub struct Locked {
        terms: Bytes,
        salt: Hex<32>,
        /// The account that holds the lamports, and the commitment that it has while it does.
        account: Hex<32>,
        funded: Hex<50>,
        /// What the payment is named by on the other chain, and the slot of its receipt in the contract there.
        order: Hex<32>,
        slot: Hex<32>,
        /// The call by which anybody pays it, but for its last word: the Solana address that whoever pays wants the lamports at.
        call: Bytes,
        owner: Hex<32>,
        note_salt: Hex<24>,
        back: Num,
        record: Record,
    }
}

impl Reverse {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let inst = short(&pinned(pins.instance, "instance name")?.0);
        let mut terms = Terms {
            chain_id: self.chain_id.0, delivery: self.delivery.0, recipient: self.recipient.0, asset: self.asset.0, amount: self.amount.0.into(), expiry: self.expiry.0,
            lamports: self.lamports.0, fee: self.fee.0, notes: self.of.place(), refund: [0; 32], memo: [0; 32], nonce: self.random.0,
        };
        terms.fits()?;
        let back = terms.pays().ok_or("less than the fee")?;
        let out = terms.lamports.checked_add(self.lock_fee.0).filter(|n| *n < 1 << 62).ok_or("more than a ledger holds")?;
        // Drawn from all that is asked for, so that no two orders have one refund note.
        let asked = terms.to_bytes();
        let secret = |what: &[u8]| keys.secret(what, &[&bytes(&inst), &asked]);
        let to = keys.at(u64::from_le_bytes(secret(b"reverse/address")[..8].try_into().expect("8 bytes")));
        let (note, record) = pay_to(&to, 0, back, &secret(b"reverse/refund"))?;
        (terms.refund, terms.memo) = (note.commitment(), memo_digest(&record.kem[..], &record.body));
        let salt: Root = short(&secret(b"reverse/salt"));
        let tx = tx_of(&salt, &[], &[terms.notes, terms.address()]);
        let coin = terms.asset == [0; 20];
        let effects = vec![
            effect(Level::Pay, "Locks", format!("{} until the payment below is made or is too late", sol(terms.lamports))),
            effect(Level::Pay, "Fee", format!("{} to lock it, and {} of it when it settles", sol(self.lock_fee.0), sol(terms.fee))),
            warn("Asks for", format!("{} base units of {} on chain {}, for 0x{}", terms.amount, if coin { "its own coin".into() } else { format!("the token 0x{}", hex(&terms.asset)) }, terms.chain_id, hex(&terms.recipient))),
            info("Who has the lamports then", "whoever made that payment. Nobody else can take them, and no solver holds them"),
            info("If nobody pays", format!("{} comes back as a new note of this wallet, once the network follows a block of that chain after Unix time {}. Anybody can show that block, you too", sol(back), terms.expiry)),
            danger("Can take the lamports", format!("the contract 0x{} there: what it records as paid is paid for. This wallet did not read its code. Approve only an address that you know", hex(&terms.delivery))),
            warn("Everybody sees", "the amounts, the recipient and the time, and not which note paid"),
        ];
        let mut plan = self.of.pay(out, &tx, "Lock lamports for a payment on another chain", effects, pins, me, keys)?;
        let mut call = terms.deliver_call(&inst, &[0; 32]);
        call.truncate(call.len() - 32);
        plan.public.locked = Some(Locked {
            terms: Bytes(terms.to_bytes().to_vec()), salt: Hex(bytes(&salt)), account: Hex(bytes(&terms.address())), funded: Hex(wide(&terms.commitment(Stage::Funded))),
            order: Hex(terms.order(&inst)), slot: Hex(terms.slot(&inst)), call: Bytes(call), owner: Hex(note.owner_root), note_salt: Hex(note.salt), back: Num(back), record: record.into(),
        });
        Ok(plan)
    }
}
