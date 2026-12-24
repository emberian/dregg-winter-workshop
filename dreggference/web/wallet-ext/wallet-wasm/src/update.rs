// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the wallet does with its account in a ledger whose proof checks the signatures: pay out to Solana, and pay by a link.
//!
//! **One-time keys.** Such a ledger's program reads one kind of key, a tree of one-time keys ([`Keys`]), of which each update of the account uses the
//! next. A key that signs two messages has shown more than it should, and one that signs a few can be forged. So an answer says which key it used on
//! what ([`Use`]), and the wallet's `wallet.ts` keeps count before it gives the answer to anybody.
//!
//! **A contract with a bounty** has a part in the transaction that nobody signs: the ledger's members check it against the contract's own rules. The wallet
//! signs its own part, which names the contract and the lamports.
//! **An agent** that nobody has the key of signs nothing: its part of a transaction is a move that every member makes for itself. The wallet's part is of the whole move,
//! so whoever signs a letter signs its words ([`Deed`], `panzk_zkvm::solana_squared::agent::Move::asks`).
//!
//! **A link.** Whoever is paid signs too, for their account's record changes. A payee who is not there cannot. So the wallet pays an account that a
//! fresh seed opens, whoever has the seed moves it on to their own, and both signatures of either transaction are made here, in one place.

use dsig_field::keccak::digest50_framed as digest50;

use crate::engine::step::{self, KEY_DEPTH, Keys, Root, chain, short, wide};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, effect, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::engine::shielded_note::{pay_to, shield_salt};
use crate::keys::Account;
use crate::notes::{NoteKeys, Record};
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
    /// What the wallet does with an agent.
    #[derive(Clone, Debug)]
    pub enum Deed {
        /// A letter: the lamports are its fee.
        Mail { words: Vec<Num> },
        /// Lamports into the agent's treasury.
        Fund,
        /// Its episode, for the letters' fees.
        Crank,
        /// The payment at this place, which the agent made to the wallet's account and which can be collected up to a slot.
        Collect { place: Num, last: Num },
    }
}

choice! {
    #[derive(Clone, Debug)]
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
        /// A move of the agent at this address, which the first eight bytes of the salt number.
        Agent { agent: H32, deed: Deed },
        /// Lamports into a private note of this wallet, in the network's account of such notes at `account`.
        Shield { account: H32 },
    }
}

record! {
    /// One update of the wallet's account, of which the ledger keeps the state `commitment` and `nonce` updates so far.
    #[derive(Clone, Debug)]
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
    /// A private note that was paid for, in the clear, and the record by which its owner finds it.
    #[derive(Debug)]
    pub struct Paid {
        pub amount: Num,
        pub owner: H32,
        pub salt: Hex<24>,
        pub record: Record,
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
        pub paid: Option<Paid>,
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

impl Deed {
    /// The move, with the wallet's account at `me`, as the agent's ledger has it.
    fn bytes(&self, me: &Digest, lamports: u64) -> Vec<u8> {
        let word = u64::to_le_bytes;
        match self {
            Deed::Mail { words } => {
                let text = words.iter().flat_map(|w| word(w.0));
                [&word(0)[..], me, &word(words.len() as u64)].concat().into_iter().chain(text).chain(word(lamports)).collect()
            }
            Deed::Fund => [&word(1)[..], me, &word(lamports)].concat(),
            Deed::Crank => [&word(3)[..], me, &word(0)].concat(),
            Deed::Collect { place, last } => [&word(4)[..], &word(place.0), me, &word(lamports), &word(0), &word(last.0)].concat(),
        }
    }

    fn pays(&self) -> bool {
        matches!(self, Deed::Mail { .. } | Deed::Fund)
    }
}

/// The text of a letter that asks for lamports, as the network that reads letters has it.
fn text(words: &[Num]) -> Option<(u64, String)> {
    let [Num(1), asks, text @ ..] = words else { return None };
    let bytes: Vec<u8> = text.iter().flat_map(|w| w.0.to_le_bytes()).collect();
    let end = bytes.iter().rposition(|b| *b != 0).map_or(0, |i| i + 1);
    let text = String::from_utf8(bytes[..end].to_vec()).ok().filter(|t| !t.chars().any(char::is_control))?;
    Some((asks.0, text))
}

impl Update {
    /// The salt of its transaction. An agent's move has one that is of the move.
    fn salt(&self, me: &Root) -> Root {
        match &self.what {
            What::Agent { agent, deed } => {
                let (agent, bytes) = (wide(&short(&agent.0)), deed.bytes(&wide(me), self.lamports.0));
                short(&digest50(b"solana-squared.agent-asks/v1", &[&agent, &bytes, &self.salt.0[..8]]))
            }
            _ => short(&self.salt.0),
        }
    }

    /// What an approval is of: everything but the slot and the salt.
    pub fn shown(&self) -> Digest {
        let (kind, other) = match &self.what {
            What::Leave { to } => (0u8, to.0.to_vec()),
            What::Give { link } => (1, link.seed.0.to_vec()),
            What::Take { link } => (2, link.seed.0.to_vec()),
            What::Agent { agent, deed } => (5, [&agent.0[..], &deed.bytes(&[0; 50], self.lamports.0)].concat()),
            What::Fund { contract } => (3, contract.0.to_vec()),
            What::Earn { contract } => (4, contract.0.to_vec()),
            What::Shield { account } => (6, account.0.to_vec()),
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
                "Be paid",
                vec![effect(Level::Receive, "Receives", n), info("From", account(&solana_key(&contract.0), &me.public_key.0))],
            ),
            What::Shield { account: at } => (
                "Pay into your private balance",
                vec![
                    effect(Level::Pay, "Pays", n),
                    effect(Level::Receive, "Receives", "the same amount, as a private note of this wallet"),
                    fee,
                    warn("Everybody sees", "that your account paid this much in. What is done with the note after that shows neither you nor the amount"),
                    info("Private notes are held by", account(&solana_key(&at.0), &me.public_key.0)),
                ],
            ),
            What::Agent { agent, deed } => {
                if self.fee.0 != 0 {
                    return Err("an agent's move has no fee of its own".into());
                }
                let who = info("The agent", account(&solana_key(&agent.0), &me.public_key.0));
                match deed {
                    Deed::Mail { words } => {
                        let says = match text(words) {
                            Some((asks, text)) => vec![info("Asks it for", sol(asks)), info("And says", text)],
                            None => vec![info("Its words", words.iter().map(|w| w.0.to_string()).collect::<Vec<_>>().join(" "))],
                        };
                        ("Write to an agent", [vec![effect(Level::Pay, "Pays whoever has it read", n), who], says].concat())
                    }
                    Deed::Fund => ("Pay into an agent", vec![effect(Level::Pay, "Pays", n), who, warn("Nobody can give it back", "what the agent does with it is up to its mind and its terms")]),
                    Deed::Crank => ("Run an agent's episode", vec![effect(Level::Receive, "Receives the letters' fees", n), who]),
                    Deed::Collect { .. } => ("Collect from an agent", vec![effect(Level::Receive, "Receives", n), who]),
                }
            }
        };
        effects.push(info("Signed with", format!("one-time key {} of {}", self.nonce.0 + 1, 1u64 << KEY_DEPTH)));
        Ok((title, effects))
    }

    pub fn sign(&self, pins: &Pins, mine: &Keys, notes: &NoteKeys) -> Result<Signed, String> {
        let (all, n, inst) = (self.whole()?, self.lamports.0 as i64, short(&pinned(pins.instance, "instance name")?.0));
        let own = |moves| Leg { address: step::account_at(&mine.vk()), nonce: self.nonce.0, state: short(&self.commitment.0), moves, keys: mine };
        let other: Option<(Keys, &Link)> = match &self.what {
            What::Leave { .. } | What::Shield { .. } | What::Fund { .. } | What::Earn { .. } | What::Agent { .. } => None,
            What::Give { link } | What::Take { link } => Some((Keys::new(link.seed.0), link)),
        };
        let of_link = |moves| other.as_ref().map(|(keys, l)| Leg { address: step::account_at(&keys.vk()), nonce: l.nonce.0, state: short(&l.commitment.0), moves, keys });
        let (legs, exits) = match &self.what {
            What::Leave { to } => (vec![own(-all)], vec![(short(&to.0), self.lamports.0)]),
            What::Give { .. } => ([Some(own(-all)), of_link(n)].into_iter().flatten().collect(), vec![]),
            What::Take { .. } => ([of_link(-all), Some(own(n))].into_iter().flatten().collect(), vec![]),
            What::Fund { .. } => (vec![own(-all)], vec![]),
            What::Earn { .. } => (vec![own(n)], vec![]),
            What::Shield { .. } => (vec![own(-all)], vec![]),
            What::Agent { deed, .. } => (vec![own(if deed.pays() { -all } else { n })], vec![]),
        };
        // The accounts of the transaction, the one that pays first.
        let mut keys: Vec<Root> = legs.iter().map(|g: &Leg<'_>| short(&g.address)).collect();
        let (mut salt, mut paid) = (self.salt(&short(&step::account_at(&mine.vk()))), None);
        match &self.what {
            What::Fund { contract } => keys.push(short(&contract.0)),
            What::Earn { contract } => keys.insert(0, short(&contract.0)),
            What::Agent { agent, deed } => keys.insert(usize::from(deed.pays()), short(&agent.0)),
            // The note is a function of the request, so the same payment tried again is of the same note.
            What::Shield { account } => {
                let of = |what: &[u8]| notes.secret(what, &[&self.salt.0, &self.nonce.0.to_le_bytes()]);
                let to = notes.at(u64::from_le_bytes(of(b"shield/address")[..8].try_into().expect("8 bytes")));
                let (note, record) = pay_to(&to, 0, self.lamports.0, &of(b"shield"))?;
                salt = shield_salt(&[note], self.nonce.0);
                keys.push(short(&account.0));
                paid = Some(Paid { amount: self.lamports, owner: Hex(note.owner_root), salt: Hex(note.salt), record: record.into() });
            }
            _ => {}
        }
        let tx = step::tx_of(&salt, &exits, &keys);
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
        Ok(Signed { auth, uses, from: Hex(legs[0].address), to: legs.get(1).map(|g| Hex(g.address)), slot: self.slot, paid })
    }
}
