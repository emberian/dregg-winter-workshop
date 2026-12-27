// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet of three devices: an account of a ledger that settles by proofs, under the key of the port's program
//! (`panzk_zkvm::solana_squared::wallet_authority_account`, Lean `PanZk.Zkvm.WalletAuthorityBook`). This wallet is one of the devices.
//!
//! **What a device signs.** [`Turn::read`] makes the turn's message from the fields it shows, as `Turn::message` there does: the terms, the
//! ledger, the account, the state before and after, the count, the slot, what leaves and to whom. The state after is the program's own
//! rule ([`Turn::after`]), so a turn that the terms forbid has no message here and no signature.
//!
//! **Which program.** An account's key names the verifier of the program's proofs ([`SHAPE`]). It is pinned here, and the account's address
//! is made of it ([`Terms::key`], [`Turn::account`]): what a node says of it is not asked. `panzk-zkvm`'s test `solana_squared_wallet_ext`
//! holds the pin against the emitted descriptor.
//!
//! **One-time keys.** A device has one tree of them for a wallet ([`crate::keys::Keys::port`]), and the terms name the tree, so the account
//! never has another: [`step::LEG_KEYS`] signatures, one for each count. What a tree signed is told ([`Turn::signed`], kept by `wallet.ts`),
//! and a count that it signed something else for is refused.

use dsig_solana_wire::ledger_run::{LIMIT, bytes, compress};

use crate::engine::step::{self, Root, Signature, chain, short, sig_ok};
use crate::intent::{Effect, Level, Pins, danger, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::solana::{base58, sol};
use crate::update::Use;

type H32 = Hex<32>;

/// The name of the verifier of the port's proofs (`MachineDescriptor::digest` of `sem_vm/verifier/wallet-authority/verifier.desc`).
pub const SHAPE: Root = [0xa7aa73df61c3efb0, 0x936085c7186f5330, 0x248468157e8081a4, 0x77c77debb3386a50];

record! {
    /// What a wallet's key is made of, for good: its devices' trees, the one address on Solana that it pays, and its caps. A slot is the ledger's, one a batch.
    #[derive(Clone, Debug)]
    pub struct Terms {
        charter: H32,
        devices: [H32; 3],
        payee: H32,
        window: Num,
        per_tx: Num,
        hot: Num,
        standard: Num,
        freeze_for: Num,
        drawdown: Num,
    }
}

record! {
    /// What the account's commitment is of.
    #[derive(Clone, Debug)]
    pub struct Opening {
        wallet: H32,
        slot: Num,
        frozen_until: Num,
        spent: Num,
        times: [Num; 4],
        amounts: [Num; 4],
    }
}

choice! {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Tier {
        Hot,
        Standard,
        Cold,
        Freeze,
        Thaw,
    }
}

record! {
    /// One turn of a wallet, for this device to sign.
    #[derive(Clone, Debug)]
    pub struct Turn {
        terms: Terms,
        /// The state that the account was made with, and its number: its address is of them, of the terms and of [`SHAPE`].
        first: Opening,
        number: Num,
        before: Opening,
        nonce: Num,
        slot: Num,
        tier: Tier,
        /// What leaves the account, the fee with it.
        debit: Num,
        fee: Num,
        salt: H32,
        /// This wallet's key among the three, and which of its trees that is.
        device: H32,
        tree: Num,
        /// The counts that the tree signed for, each with its message.
        signed: Vec<(Num, H32)>,
        /// What the devices have signed of this turn, by their places in the terms.
        signatures: [Option<Bytes>; 3],
    }
}

record! {
    /// A wallet's key and address, the commitment of its first state, and the digest of its terms.
    #[derive(Debug)]
    pub struct Account {
        pub key: H32,
        pub address: H32,
        pub commitment: H32,
        pub terms: H32,
    }
}

record! {
    #[derive(Debug)]
    pub struct Signed {
        pub signatures: [Option<Bytes>; 3],
        pub uses: Vec<Use>,
        pub account: H32,
        /// Of the state after the turn.
        pub commitment: H32,
    }
}

fn hex(r: &Root) -> H32 {
    Hex(bytes(r))
}

impl Terms {
    pub fn digest(&self) -> Root {
        let [a, b, c] = self.devices.map(|d| short(&d.0));
        let caps = [self.window.0, self.per_tx.0, self.hot.0, self.standard.0];
        chain(&[short(&self.charter.0), a, b, c, short(&self.payee.0), caps, [self.freeze_for.0, self.drawdown.0, 0, 0]])
    }

    /// `ProvenKey { shapes: [SHAPE], terms, asset: 0 }.bound_vk()`.
    pub fn key(&self) -> Root {
        [chain(&[SHAPE]), self.digest()].into_iter().chain([[19, 0, 0, 0]; step::KEY_DEPTH]).fold([23, 0, 0, 0], |x, y| compress(&x, &y))
    }
}

impl Opening {
    pub fn commitment(&self) -> Root {
        chain(&[short(&self.wallet.0), [self.slot.0, self.frozen_until.0, self.spent.0, 0], self.times.map(|n| n.0), self.amounts.map(|n| n.0)])
    }
}

/// The account of a wallet with these terms that begins in `first`.
pub fn account(terms: &Terms, first: &Opening, number: u64) -> Account {
    let (key, commitment) = (terms.key(), first.commitment());
    Account { key: hex(&key), address: hex(&step::home_of(&key, None, &commitment, number)), commitment: hex(&commitment), terms: hex(&terms.digest()) }
}

/// What a turn is, read: its account, the commitment of the state after it, and the message.
struct Read {
    account: Root,
    after: Root,
    message: Root,
    /// This device's place in the terms.
    place: usize,
}

impl Turn {
    /// `Turn::after`: the port's whole rule. `None` where the terms refuse the turn.
    fn after(&self) -> Option<Opening> {
        let (p, mut s, slot, amount, fee) = (&self.terms, self.before.clone(), self.slot.0, self.debit.0, self.fee.0);
        let [a, b, c] = p.devices;
        let limited = matches!(self.tier, Tier::Hot | Tier::Standard);
        if a == b || b == c || a == c || p.window.0 == 0 || p.freeze_for.0 == 0
            || [slot, amount, p.window.0, p.freeze_for.0, p.per_tx.0, p.hot.0, p.standard.0, p.drawdown.0, s.spent.0].iter().any(|&n| n >= LIMIT)
            || s.slot.0 > slot || ((limited || self.tier == Tier::Freeze) && slot < s.frozen_until.0)
            || s.times.iter().any(|t| t.0 > slot) || s.amounts.iter().any(|v| v.0 >= LIMIT)
            || s.spent.0 > p.drawdown.0 || (limited && s.spent.0 + amount > p.drawdown.0)
        {
            return None;
        }
        match self.tier {
            Tier::Freeze | Tier::Thaw => {
                if amount != 0 || fee != 0 {
                    return None;
                }
                s.frozen_until = Num(if self.tier == Tier::Freeze { slot + p.freeze_for.0 } else { 0 });
            }
            Tier::Cold => {
                if amount <= fee {
                    return None;
                }
            }
            Tier::Standard | Tier::Hot => {
                let recent = |i: usize| if slot < s.times[i].0 + p.window.0 { s.amounts[i].0 } else { 0 };
                let hot = self.tier == Tier::Hot;
                let cap = if hot { p.hot.0 } else { p.standard.0 };
                if amount <= fee || recent(0) != 0 || (hot && amount > p.per_tx.0) || recent(1) + recent(2) + recent(3) + amount > cap {
                    return None;
                }
                s.times.rotate_left(1);
                s.amounts.rotate_left(1);
                (s.times[3], s.amounts[3]) = (self.slot, self.debit);
                s.spent.0 += amount;
            }
        }
        s.slot = self.slot;
        Some(s)
    }

    fn read_in(&self, pins: &Pins) -> Result<Read, String> {
        let inst = short(&pinned(pins.instance, "instance name")?.0);
        if self.nonce.0 >= step::LEG_KEYS {
            return Err("the devices have no one-time key for this count: a wallet has 1022 turns".into());
        }
        let after = self.after().ok_or("the wallet's terms refuse this turn: it is past a cap, or the wallet is frozen, or it moves nothing to pay with")?.commitment();
        let account = step::home_of(&self.terms.key(), None, &self.first.commitment(), self.number.0);
        let pays: Vec<_> = (self.debit.0 != 0).then(|| (short(&self.terms.payee.0), self.debit.0 - self.fee.0)).into_iter().collect();
        let tx = step::tx_of(&short(&self.salt.0), &pays, &[account]);
        let operation = [self.nonce.0, self.slot.0, self.tier as u64, self.debit.0];
        let message = chain(&[[0x5741_504f_5254_3031, 0, 0, 0], self.terms.digest(), inst, account, self.before.commitment(), after, operation, tx]);
        let place = self.terms.devices.iter().position(|d| *d == self.device).ok_or("this wallet is none of the three devices")?;
        for ((sig, key), at) in self.signatures.iter().zip(&self.terms.devices).zip(0..) {
            let ok = sig.as_ref().is_none_or(|s| at != place && Signature::from_bytes(&s.0).is_some_and(|s| sig_ok(&short(&key.0), self.nonce.0, &message, &s)));
            if !ok {
                return Err(if at == place { "this device has signed the turn" } else { "another device's signature is not of this turn" }.into());
            }
        }
        // A one-time key signs one message: a later count than all that the tree signed for, or the same message again.
        if self.signed.iter().any(|(n, m)| n.0 > self.nonce.0 || (n.0 == self.nonce.0 && m.0 != bytes(&message))) {
            return Err("this device has signed something else for this count, or for a later one".into());
        }
        Ok(Read { account, after, message, place })
    }

    /// What the turn does, and the message that the device signs.
    pub fn read(&self, pins: &Pins) -> Result<(&'static str, Vec<Effect>, Root), String> {
        let (r, p, slot) = (self.read_in(pins)?, &self.terms, self.slot.0);
        let mut effects = vec![info("Wallet", base58(&bytes(&r.account)))];
        if self.debit.0 != 0 {
            effects.push(effect(Level::Pay, "Pays", sol(self.debit.0 - self.fee.0)));
            effects.push(info("On Solana, to the wallet's one address", base58(&p.payee.0)));
            effects.push(effect(Level::Pay, "Fee", sol(self.fee.0)));
        }
        let (title, need) = match self.tier {
            Tier::Hot => {
                effects.push(info("One device pays", format!("at most {} at once, {} in {} batches", sol(p.per_tx.0), sol(p.hot.0), p.window.0)));
                ("Pay from a wallet of three devices", 1)
            }
            Tier::Standard => {
                effects.push(info("Two devices pay", format!("at most {} in {} batches", sol(p.standard.0), p.window.0)));
                ("Pay from a wallet of three devices", 2)
            }
            Tier::Cold => {
                effects.push(danger("All three devices pay", "past every cap, also while the wallet is frozen"));
                ("Pay from a wallet of three devices", 3)
            }
            Tier::Freeze => {
                effects.push(warn("Freezes the wallet", format!("for {} batches, up to slot {}: one or two devices pay nothing, and all three pay or end it", p.freeze_for.0, slot + p.freeze_for.0)));
                ("Freeze a wallet of three devices", 1)
            }
            Tier::Thaw => {
                effects.push(warn("Ends the freeze", "one or two devices pay again"));
                ("End the freeze of a wallet of three devices", 3)
            }
        };
        if need < 3 && self.debit.0 != 0 {
            effects.push(info("One or two devices have paid", format!("{} of {} that they ever pay", sol(self.before.spent.0), sol(p.drawdown.0))));
        }
        let have = self.signatures.iter().flatten().count() + 1;
        effects.push(info("Signed by", format!("device {} of 3, as {have} of {need}, with one-time key {} of {}", r.place + 1, self.nonce.0 + 1, step::LEG_KEYS)));
        effects.push(info("Good for", format!("the wallet's count {}, in the batch of slot {slot} alone", self.nonce.0)));
        Ok((title, effects, r.message))
    }

    pub fn sign(&self, pins: &Pins, wallet: &crate::keys::Keys) -> Result<Signed, String> {
        let r = self.read_in(pins)?;
        let keys = wallet.port(&pinned(pins.vault, "vault")?.0, self.tree.0);
        if bytes(&keys.vk()) != self.device.0 {
            return Err("The device's key is not of this wallet.".into());
        }
        let s = keys.sign(self.nonce.0, &r.message).ok_or("The device has no one-time key for this count.")?;
        if !sig_ok(&keys.vk(), self.nonce.0, &r.message, &s) {
            return Err("The signature does not verify. Nothing was signed.".into());
        }
        let mut signatures = self.signatures.clone();
        signatures[r.place] = Some(Bytes(s.to_bytes()));
        let uses = vec![Use { account: self.device, nonce: self.nonce, digest: hex(&r.message) }];
        Ok(Signed { signatures, uses, account: hex(&r.account), commitment: hex(&r.after) })
    }
}
