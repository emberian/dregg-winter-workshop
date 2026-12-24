// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the wallet does with its account in a ledger whose proof checks the signatures: pay out to Solana, and pay by a link.
//!
//! **One-time keys.** Such a ledger's program reads one kind of key, a tree of one-time keys ([`Keys`]), of which each update of the account uses the
//! next. A key that signs two messages has shown more than it should, and one that signs a few can be forged. So an answer says which key it used on
//! what ([`Use`]), and the wallet's `wallet.ts` keeps count before it gives the answer to anybody.
//!
//! **A contract with a bounty** has a part in the transaction that nobody signs: the ledger's members check it against the contract's own rules. The wallet
//! signs its own part, which names the contract and the lamports.
//!
//! **A link.** Whoever is paid signs too, for their account's record changes. A payee who is not there cannot. So the wallet pays an account that a
//! fresh seed opens, whoever has the seed moves it on to their own, and both signatures of either transaction are made here, in one place.

use dsig_field::keccak::digest50_framed as digest50;

use crate::engine::step::{self, KEY_DEPTH, Keys, Root, chain, short, wide};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::keys::Account;
use crate::solana::{account, sol};

type H32 = Hex<32>;

record! {
    /// An account that a seed opens, as it is now.
    #[derive(Clone, Copy, Debug)]
    pub struct Link {
        seed: H32,
        nonce: Num,
        commitment: Hex<50>,
    }
}

choice! {
    #[derive(Clone, Copy, Debug)]
    pub enum What {
        /// Lamports to an address on L1.
        Leave { to: H32 },
        /// Lamports into a link.
        Give { link: Link },
        /// Lamports out of one.
        Take { link: Link },
        /// Lamports into a contract with a bounty. The node has the contract's part of the transaction, which nobody signs.
        Fund { contract: H32 },
        /// Lamports out of one, for a circuit that it takes.
        Earn { contract: H32 },
    }
}

record! {
    /// One update of the wallet's account, of which the ledger keeps the state `commitment` and `nonce` updates so far.
    #[derive(Clone, Copy, Debug)]
    pub struct Update {
        nonce: Num,
        commitment: Hex<50>,
        lamports: Num,
        /// Of whoever pays.
        fee: Num,
        what: What,
        /// The slot of the batch it goes into, which may move on while the user reads: it is no part of what is shown.
        slot: Num,
        salt: H32,
    }
}

record! {
    /// A one-time key that has signed: of `account`, the key `nonce`, on `digest`.
    #[derive(Debug)]
    pub struct Use {
        pub account: H32,
        pub nonce: Num,
        pub digest: H32,
    }
}

record! {
    #[derive(Debug)]
    pub struct Signed {
        /// Of the account that pays, and of the one that is paid if it is here.
        pub auth: Vec<Bytes>,
        pub uses: Vec<Use>,
        pub from: H32,
        pub to: Option<H32>,
        /// The slot it is for, and for no other.
        pub slot: Num,
    }
}

record! {
    #[derive(Debug)]
    pub struct Opens {
        pub address: H32,
        /// What the account is under.
        pub key: H32,
    }
}

fn bytes(r: &Root) -> [u8; 32] {
    wide(r)[..32].try_into().expect("32 bytes")
}

/// What an account under these keys is under.
pub fn key(k: &Keys) -> [u8; 32] {
    bytes(&k.vk())
}

fn address(seed: &[u8; 32]) -> [u8; 32] {
    step::account_at(&Keys::new(*seed).vk())
}

pub fn link(seed: &[u8; 32]) -> Opens {
    let keys = Keys::new(*seed);
    Opens { address: Hex(step::account_at(&keys.vk())), key: Hex(key(&keys)) }
}

/// One account's part in the transaction.
struct Leg<'a> {
    address: [u8; 32],
    nonce: u64,
    state: Root,
    moves: i64,
    keys: &'a Keys,
}

impl Update {
    /// What an approval is of: everything but the slot and the salt.
    pub fn shown(&self) -> Digest {
        let (kind, other) = match &self.what {
            What::Leave { to } => (0u8, to.0),
            What::Give { link } => (1, link.seed.0),
            What::Take { link } => (2, link.seed.0),
            What::Fund { contract } => (3, contract.0),
            What::Earn { contract } => (4, contract.0),
        };
        let n = [self.nonce.0, self.lamports.0, self.fee.0].map(u64::to_le_bytes);
        digest50(b"solana2-wallet.update/v1", &[n.as_flattened(), &self.commitment.0, &[kind], &other])
    }

    fn whole(&self) -> Result<i64, String> {
        self.lamports.0.checked_add(self.fee.0).and_then(|n| i64::try_from(n).ok()).filter(|_| self.lamports.0 != 0).ok_or("not an amount".into())
    }

    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(&'static str, Vec<Effect>), String> {
        pinned(pins.instance, "instance name")?;
        self.whole()?;
        if self.nonce.0 >> KEY_DEPTH != 0 {
            return Err("the account has used all its one-time keys".into());
        }
        let (n, fee) = (sol(self.lamports.0), effect(Level::Pay, "Fee", sol(self.fee.0)));
        let (title, mut effects) = match &self.what {
            What::Leave { to } => {
                let to = account(&solana_key(&to.0), &me.public_key.0);
                ("Pay to a Solana address", vec![effect(Level::Pay, "Pays", n), info("On Solana, to", to), fee])
            }
            What::Give { link } => (
                "Pay by a link",
                vec![
                    effect(Level::Pay, "Pays", n),
                    warn("To whoever opens the link", "until somebody has taken it, you can take it back"),
                    fee,
                    info("The link's account", account(&solana_key(&address(&link.seed.0)), &me.public_key.0)),
                ],
            ),
            What::Take { link } => (
                "Take a payment",
                vec![effect(Level::Receive, "Receives", n), info("From the link's account", account(&solana_key(&address(&link.seed.0)), &me.public_key.0))],
            ),
            What::Fund { contract } => (
                "Pay into a contract",
                vec![effect(Level::Pay, "Pays", n), info("The contract", account(&solana_key(&contract.0), &me.public_key.0)), fee],
            ),
            What::Earn { contract } => (
                "Be paid by a contract",
                vec![effect(Level::Receive, "Receives", n), info("From the contract", account(&solana_key(&contract.0), &me.public_key.0))],
            ),
        };
        effects.push(info("Signed with", format!("one-time key {} of {}", self.nonce.0 + 1, 1u64 << KEY_DEPTH)));
        Ok((title, effects))
    }

    pub fn sign(&self, pins: &Pins, mine: &Keys) -> Result<Signed, String> {
        let (all, n, inst) = (self.whole()?, self.lamports.0 as i64, short(&pinned(pins.instance, "instance name")?.0));
        let own = |moves| Leg { address: step::account_at(&mine.vk()), nonce: self.nonce.0, state: short(&self.commitment.0), moves, keys: mine };
        let other: Option<(Keys, &Link)> = match &self.what {
            What::Leave { .. } | What::Fund { .. } | What::Earn { .. } => None,
            What::Give { link } | What::Take { link } => Some((Keys::new(link.seed.0), link)),
        };
        let of_link = |moves| other.as_ref().map(|(keys, l)| Leg { address: step::account_at(&keys.vk()), nonce: l.nonce.0, state: short(&l.commitment.0), moves, keys });
        let (legs, exits) = match &self.what {
            What::Leave { to } => (vec![own(-all)], vec![(short(&to.0), self.lamports.0)]),
            What::Give { .. } => ([Some(own(-all)), of_link(n)].into_iter().flatten().collect(), vec![]),
            What::Take { .. } => ([of_link(-all), Some(own(n))].into_iter().flatten().collect(), vec![]),
            What::Fund { .. } => (vec![own(-all)], vec![]),
            What::Earn { .. } => (vec![own(n)], vec![]),
        };
        // The accounts of the transaction, the one that pays first.
        let mut keys: Vec<Root> = legs.iter().map(|g: &Leg<'_>| short(&g.address)).collect();
        match &self.what {
            What::Fund { contract } => keys.push(short(&contract.0)),
            What::Earn { contract } => keys.insert(0, short(&contract.0)),
            _ => {}
        }
        let tx = step::tx_of(&short(&self.salt.0), &exits, &keys);
        let (mut auth, mut uses) = (Vec::new(), Vec::new());
        for g in &legs {
            let digest = chain(&[tx, short(&g.address), g.state, [g.moves as u64, 0, 0, 0], g.state, g.keys.vk(), inst, [1, g.nonce, self.slot.0, 0]]);
            let s = g.keys.sign(g.nonce, &digest).ok_or("an account that has used all its one-time keys")?;
            if !step::sig_ok(&g.keys.vk(), g.nonce, &digest, &s) {
                return Err("The signature does not verify. Nothing was signed.".into());
            }
            auth.push(Bytes(s.to_bytes()));
            uses.push(Use { account: Hex(g.address), nonce: Num(g.nonce), digest: Hex(bytes(&digest)) });
        }
        Ok(Signed { auth, uses, from: Hex(legs[0].address), to: legs.get(1).map(|g| Hex(g.address)), slot: self.slot })
    }
}
