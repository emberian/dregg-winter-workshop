// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the wallet does with its account in a ledger whose proof checks the signatures: pay out to Solana, and pay by a link.
//!
//! **One-time keys.** Such a ledger's program reads one kind of key, a tree of one-time keys ([`Keys`]), of which each update of the account uses the
//! next or, of those that signed nothing, a later one. **Each signs one message, in one network** ([`step::plan`]): what the wallet is told it signed ([`Update::signed`]) says where the next is, so what is
//! signed anew has a key that signed nothing. **A signature names the last slot that it is good in** ([`Signature::to_bytes_until`]), and every batch up to that takes it: a payment that missed one is sent
//! again as it is, with no other key. An answer says which key it used on what ([`Use`]), and the wallet's `wallet.ts` keeps that before it gives the answer to
//! anybody. When the account has gone on by something that was not signed here, the same wallet is open somewhere else, and the account changes its key first.
//!
//! **They do not run out.** When three quarters of a key's have signed, the wallet signs the account over to its next key in the same answer ([`Change`]), and the update with that: the ledger does
//! both in one batch or neither. The address stays, and the same seed makes every key. The last one-time key of each is kept for the way out of a ledger that has ended.
//!
//! **A contract with a bounty** has a part in the transaction that nobody signs: the ledger's members check it against the contract's own rules. The wallet
//! signs its own part, which names the contract and the lamports.
//! **An agent** that nobody has the key of signs nothing: its part of a transaction is a move that every member makes for itself. The wallet's part is of the whole move,
//! so whoever signs a letter signs its words ([`Deed`], `panzk_zkvm::solana_squared::agent::Move::asks`).
//!
//! **A link.** Whoever is paid signs too, for their account's record changes. A payee who is not there cannot. So the wallet pays an account that a
//! fresh seed opens, whoever has the seed moves it on to their own, and both signatures of either transaction are made here, in one place.

use dsig_field::keccak::digest50_framed as digest50;

use crate::engine::step::{self, GENERATION, Keys, Root, chain, change_of, place_of, plan, plan_shared, short, wide};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, danger, effect, info, of_asset, pinned, warn};
use crate::json::{Bytes, Hex, Int, Num};
use crate::engine::shielded_note::{NoteRecord, pay_to, shield_salt};
use dreggference_wire::pool5::DrgPool5Note;
use crate::keys::{Account, NO_VAULT, in_vault};
use crate::notes::{NoteKeys, Record};
use crate::solana::{account, sol};
use dsig_solana_wire::ledger_run::{Crossing, compress, owed, token_kind};

mod margin;

type H32 = Hex<32>;

record! {
    /// An account that a seed opens, as it is now.
    #[derive(Clone, Debug)]
    pub struct Link {
        seed: H32,
        nonce: Num,
        commitment: Hex<50>,
        /// The nonces of its account that were signed for here.
        signed: Option<Vec<Num>>,
        /// Token asset and amount transferred alongside the lamports.
        tokens: Option<[Num; 2]>,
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
        TokensOut { to: H32, mint: H32, decimals: Num, amount: Num },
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
        /// Lamports into a private note of this wallet, in the network's account of such notes at `account`. With `order`, the nullifier of an order from another chain, it
        /// is the note that the order names ([`order_note`]).
        Shield { account: H32, order: Option<H32> },
        /// A funded account pays the pool's token and any native change.
        /// Both amounts are public and taken from the same port. An L1
        /// deposit that was returned to its recovery key cannot fund this.
        ShieldReturn { account: H32, asset: Num, tokens: Num },
        /// An order to a proof-settled pool or order book (`step::orders::Order`), filled whole or not at all.
        Order { market: H32, asset: Num, sell: bool, amount: Num, least: Num, limit: Option<[Num; 2]> },
        /// Two receipt blocks for a personal book. The one-time leg binds the exact net moves.
        Listing { market: H32, asset: Num, slip: [Num; 8] },
        /// Slot zero in the projection, stable order ID in the second block.
        SharedListing { market: H32, asset: Num, slip: [Num; 8] },
        /// Deposit cash for a binary public partition order. Each prior row has owner, order and credit.
        HallBid { hall: H32, mask: Num, lots: Num, limit: Num, rows: Vec<[Num; 12]> },
        /// The fee for a Solana program that is deployed on this ledger for good, under its name and a number (`dsig_solana_wire::deployed`). `file` is the SHA-256 of the program's file, which the
        /// page has and hashed itself.
        Deploy { name: H32, number: Num, file: H32, bytes: Num },
        /// A sweep of a proof-settled price ladder (`DarkLadderSweep`), moving quote SOL and base tokens with `ladder`.
        Dealer { issuer: H32, number: Num, kind: Num, buy: bool, units: Num },
        Sweep { ladder: H32, asset: Num, buy: bool, tokens: Num },
        /// Direct Solana² L2 lease payment for a directory v2 registration or renewal (`leasePaidTx`).
        DirectoryLease { directory: H32, treasury: H32, statement: Hex<50> },
        Margin(margin::Margin),
        /// A proof-settled venue order (`MarketAct::VenueOrder`): AutopoieticVenue pair moves (`rights` empty) or bound bearer rights (`RightsTx`).
        Venue { venue: H32, number: Num, cash: Int, asset: Num, tokens: Int, rights: Vec<(Num, Int)> },
    }
}

record! {
    /// One update of the wallet's account, of which the ledger keeps the state `commitment` and `nonce` updates so far.
    #[derive(Clone, Debug)]
    pub struct Update {
        nonce: Num,
        commitment: Hex<50>,
        /// The key that the ledger has the account under. Without it, the first.
        key: Option<H32>,
        /// The nonces of the account that the wallet signed for, in this network, whatever became of it; none where it does not know of all, since it did not make the account. As `until` is, it is no
        /// part of what is shown.
        signed: Option<Vec<Num>>,
        /// Which of the account's next keys it goes over to when that is due: another where the ledger has no place for the first. As `until` is, it is no part of what is shown.
        choice: Option<Num>,
        lamports: Num,
        /// Of whoever pays.
        fee: Num,
        /// Explicit user budget. Without one the exact approved fee is the cap.
        max_fee: Option<Num>,
        what: What,
        /// The last slot that its signatures are good in. Bound at approval as well when max_fee is present.
        until: Num,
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
    /// The wallet's account goes over to its next key, before the update.
    #[derive(Debug)]
    pub struct Change {
        pub account: H32,
        pub next: H32,
        pub auth: Bytes,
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
        /// The transaction's digest, as the batch that has it publishes it. Tried again for a later batch it is the same.
        pub tx: H32,
        pub change: Option<Change>,
        pub from: H32,
        pub to: Option<H32>,
        /// The last slot that it is good in: every batch up to that takes it, once.
        pub until: Num,
        pub paid: Option<Paid>,
        /// Token credit first, then native change when present, in the order signed.
        pub returned: Option<Vec<(Num, Paid)>>,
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

/// The keys that the seed of a link opens in `vault`.
fn link_keys(vault: &[u8; 32], seed: &[u8; 32]) -> Keys {
    Keys::new(*in_vault("link", vault, seed))
}

/// The note of `lamports` for an order from another chain, and its record: a function of this wallet's secret and the order's nullifier, which its terms publish. So the
/// commitment can be named in the order before anything is paid, and the wallet makes the note again wherever it is opened.
pub fn order_note(notes: &NoteKeys, order: &H32, lamports: u64) -> Result<(DrgPool5Note, NoteRecord), String> {
    note_of(notes, lamports, |what| notes.secret(what, &[b"order", &order.0, &lamports.to_le_bytes()]))
}

fn note_of(notes: &NoteKeys, lamports: u64, of: impl Fn(&[u8]) -> [u8; 32]) -> Result<(DrgPool5Note, NoteRecord), String> {
    let to = notes.at(u64::from_le_bytes(of(b"shield/address")[..8].try_into().expect("8 bytes")));
    pay_to(&to, 0, lamports, &of(b"shield"))
}

fn nonces(l: &Option<Vec<Num>>) -> Vec<u64> {
    l.iter().flatten().map(|n| n.0).collect()
}

pub fn link(vault: &[u8; 32], seed: &[u8; 32]) -> Opens {
    let keys = link_keys(vault, seed);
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
            Deed::Crank => [&word(3)[..], me, &word(0), &word(0)].concat(),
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

fn listing(slip: &[Num; 8], shared: bool) -> Result<[i64; 2], String> {
    let [tag, a, b, c, d, x, y, z] = slip.map(|n| n.0);
    let bad = "Invalid order book receipt";
    let lim = 1u64 << 62;
    if a >= lim || b >= lim || z != 0 { return Err(bad.into()); }
    let g = match tag {
        6 | 7 if shared && c == 0 && d > 0 && d < lim => {
            let cash = x as i64;
            let base = y as i64;
            if b == 0 {
                if cash < 0 || base < 0 { return Err(bad.into()); }
            } else {
                let cost = (u128::from(a) * u128::from(b)).div_ceil(1_000_000);
                if a == 0 || (tag == 7 && (cash != 0 || base != -(b as i64)))
                    || (tag == 6 && (cost >= lim as u128 || base != 0 || cash != -(cost as i64))) { return Err(bad.into()); }
            }
            [cash, base]
        }
        6 | 7 if !shared && c < 8 && d == 1 && (a != 0 || b == 0) => [x as i64, y as i64],
        2 | 3 if !shared && a != 0 && c != 0 && c < lim && c >= b && x == 0 && y == 0 => {
            if tag == 3 { [c as i64, -(a as i64)] } else { [-(a as i64), c as i64] }
        }
        _ => return Err(bad.into()),
    };
    if g.iter().any(|v| v.unsigned_abs() >= lim) { return Err(bad.into()); }
    Ok(g)
}

impl Update {
    /// The salt of its transaction. An agent's move has one that is of the move.
    fn salt(&self, me: &Root) -> Root {
        match &self.what {
            What::Agent { agent, deed: Deed::Mail { words } } => {
                let number = u64::from_le_bytes(self.salt.0[..8].try_into().expect("8 bytes"));
                let tag = [u64::from_le_bytes(*b"SSQ/AGT/"), 8, number, 0];
                let ws: Vec<Root> = words.iter().map(|w| [w.0, 0, 0, 0]).collect();
                let letter = chain(&[*me, [0, 0, 0, self.lamports.0], chain(&ws)]);
                chain(&[tag, short(&agent.0), letter])
            }
            What::Agent { agent, deed } => {
                let (agent, bytes) = (wide(&short(&agent.0)), deed.bytes(&wide(me), self.lamports.0));
                short(&digest50(b"solana-squared.agent-asks/v1", &[&agent, &bytes, &self.salt.0[..8]]))
            }
            What::DirectoryLease { statement, .. } => {
                let w = dsig_field::keccak::digest50_to_words(&statement.0);
                let c = dsig_solana_wire::ledger_run::compress(&[w[0], w[1], w[2], w[3]], &[w[4], w[5], w[6], 0]);
                dsig_solana_wire::ledger_run::compress(&c, &short(&self.salt.0))
            }
            What::Deploy { name, number, file, .. } => dsig_solana_wire::deployed::salt(&dsig_solana_wire::deployed::home(&short(&name.0), number.0), &short(&name.0), &file.0),
            _ => short(&self.salt.0),
        }
    }

    /// What an approval is of: the capped quote includes its last slot. Uncapped requests keep the original approval format.
    pub fn shown(&self) -> Digest {
        let (kind, other) = match &self.what {
            What::Leave { to } => (0u8, to.0.to_vec()),
            What::TokensOut { to, mint, decimals, amount } => (
                16, [&to.0[..], &mint.0, &decimals.0.to_le_bytes(), &amount.0.to_le_bytes()].concat(),
            ),
            What::Give { link } | What::Take { link } => {
                let mut data = link.seed.0.to_vec();
                if let Some(pair) = link.tokens {
                    for n in pair { data.extend(n.0.to_le_bytes()); }
                }
                (if matches!(self.what, What::Give { .. }) { 1 } else { 2 }, data)
            }
            What::Agent { agent, deed } => (5, [&agent.0[..], &deed.bytes(&[0; 50], self.lamports.0)].concat()),
            What::Fund { contract } => (3, contract.0.to_vec()),
            What::Earn { contract } => (4, contract.0.to_vec()),
            What::Deploy { name, number, file, bytes } => (12, [&name.0[..], &number.0.to_le_bytes(), &file.0, &bytes.0.to_le_bytes()].concat()),
            What::ShieldReturn { account, asset, tokens } =>
                (8, [&account.0[..], &asset.0.to_le_bytes(), &tokens.0.to_le_bytes()].concat()),
            What::Shield { account, order: None } => (6, account.0.to_vec()),
            What::Shield { account, order: Some(order) } => (7, [account.0, order.0].concat()),
            What::Listing { market, asset, slip } | What::SharedListing { market, asset, slip } => {
                let mut data = market.0.to_vec();
                data.extend(asset.0.to_le_bytes());
                for n in slip { data.extend(n.0.to_le_bytes()); }
                (10, data)
            }
            What::Order { market, asset, sell, amount, least, limit } => {
                let mut data = [&market.0[..], &asset.0.to_le_bytes(), &[u8::from(*sell)], &amount.0.to_le_bytes(), &least.0.to_le_bytes()].concat();
                if let Some([lo, hi]) = limit {
                    data.extend(lo.0.to_le_bytes());
                    data.extend(hi.0.to_le_bytes());
                }
                (9, data)
            }
            What::HallBid { hall, mask, lots, limit, rows } => {
                let mut data = hall.0.to_vec();
                for n in [mask, lots, limit].into_iter().chain(rows.iter().flatten()) {
                    data.extend(n.0.to_le_bytes());
                }
                (15, data)
            }
            What::Dealer { issuer, number, kind, buy, units } => (
                13, [&issuer.0[..], &number.0.to_le_bytes(), &kind.0.to_le_bytes(), &[u8::from(*buy)], &units.0.to_le_bytes()].concat(),
            ),
            What::Sweep { ladder, asset, buy, tokens } => (
                11,
                [&ladder.0[..], &asset.0.to_le_bytes(), &[u8::from(*buy)], &tokens.0.to_le_bytes()].concat(),
            ),
            What::DirectoryLease { directory, treasury, statement } => (
                12,
                [&directory.0[..], &treasury.0[..], &statement.0[..]].concat(),
            ),
            What::Margin(m) => {
                // A rotation authorizes no payment, even if the caller later
                // supplies a different history of used one-time keys.
                let mut data = m.shown(self.salt);
                data.push(u8::from(self.places(0, 0, None).is_ok_and(|(change, _, _)| change.is_some())));
                (17, data)
            }
            What::Venue { venue, number, cash, asset, tokens, rights } => {
                let mut data = [&venue.0[..], &number.0.to_le_bytes(), &cash.0.to_le_bytes(), &asset.0.to_le_bytes(), &tokens.0.to_le_bytes()].concat();
                for (k, d) in rights {
                    data.extend(k.0.to_le_bytes());
                    data.extend(d.0.to_le_bytes());
                }
                (14, data)
            }
        };
        let n = [self.nonce.0, self.lamports.0, self.fee.0].map(u64::to_le_bytes);
        if let Some(cap) = self.max_fee {
            return digest50(b"solana2-wallet.capped-update/v1", &[
                n.as_flattened(), &self.commitment.0, &[kind], &other, &cap.0.to_le_bytes(), &self.until.0.to_le_bytes(),
            ]);
        }
        digest50(b"solana2-wallet.update/v1", &[n.as_flattened(), &self.commitment.0, &[kind], &other])
    }

    fn whole(&self) -> Result<i64, String> {
        if self.max_fee.is_some_and(|cap| self.fee.0 > cap.0) {
            return Err("fee exceeds the approved maximum".into());
        }
        match &self.what {
            What::TokensOut { mint, decimals, amount, .. } => {
                if mint.0 == [0; 32] || decimals.0 > 255 || amount.0 == 0 || amount.0 >= 1 << 62 || self.lamports.0 != 0 || self.fee.0 >= 1 << 62 {
                    return Err("Invalid SPL withdrawal".into());
                }
            }
            What::Give { link } | What::Take { link } if link.tokens.is_some_and(|[a, n]| a.0 == 0 || n.0 == 0 || n.0 >= 1 << 62) =>
                return Err("Invalid token payment".into()),
            What::ShieldReturn { asset, tokens, .. } if asset.0 == 0 || tokens.0 == 0 || tokens.0 >= 1 << 62 || self.lamports.0 >= 1 << 62 =>
                return Err("A token payment needs a non-native asset and a positive amount below the ledger limit.".into()),
            What::ShieldReturn { .. } => {}
            What::Order { asset, amount, least, .. } if asset.0 == 0 || amount.0 == 0 || amount.0 >= 1 << 62 || least.0 >= 1 << 62 || self.fee.0 >= 1 << 62 || self.lamports.0 != 0 =>
                return Err("An order needs a non-native asset, a positive amount, and amounts below the ledger limit.".into()),
            What::Order { .. } => {}
            What::Listing { asset, slip, .. } | What::SharedListing { asset, slip, .. } if asset.0 != 0 && self.lamports.0 == 0 && self.fee.0 < 1 << 62 => {
                if (listing(slip, matches!(&self.what, What::SharedListing { .. }))?[0] - self.fee.0 as i64).unsigned_abs() >= 1 << 62 {
                    return Err("Invalid order book receipt".into());
                }
            }
            What::Listing { .. } | What::SharedListing { .. } => return Err("Invalid order book receipt".into()),
            What::HallBid { mask, lots, limit, rows, .. } => {
                if !(1..=3).contains(&mask.0) || rows.len() >= 8 || self.lamports.0 == 0
                    || lots.0.checked_mul(limit.0) != Some(self.lamports.0)
                    || self.lamports.0.checked_add(self.fee.0).is_none_or(|n| n >= 1 << 62) {
                    return Err("Invalid partition bid".into());
                }
            }
            What::Dealer { units, kind, .. } => {
                if kind.0 >= 32 || units.0 == 0 || units.0 >= 1 << 62 || self.lamports.0 == 0 || self.lamports.0 >= 1 << 62
                    || self.fee.0 >= 1 << 62 || self.lamports.0 + self.fee.0 >= 1 << 62 {
                    return Err("Invalid dealer payment".into());
                }
            }
            What::Sweep { asset, buy, tokens, .. } => {
                if asset.0 == 0 || tokens.0 == 0 || tokens.0 >= 1 << 62 || self.lamports.0 == 0 || self.lamports.0 >= 1 << 62 || self.fee.0 >= 1 << 62 {
                    return Err("A ladder sweep needs a non-native asset, positive amounts, and amounts below the ledger limit.".into());
                }
                if *buy && self.lamports.0 + self.fee.0 >= 1 << 62 {
                    return Err("not an amount".into());
                }
            }
            What::DirectoryLease { directory, treasury, .. } => {
                if self.lamports.0 == 0 || self.lamports.0 >= 1 << 62 || self.fee.0 != 0 {
                    return Err("not an amount".into());
                }
                if directory.0 == [0; 32] || treasury.0 == [0; 32] {
                    return Err("invalid directory lease account".into());
                }
            }
            What::Margin(m) => m.check(self)?,
            What::Venue { cash, tokens, rights, .. } => {
                const LIM: u64 = 1 << 62;
                if self.lamports.0 != 0 || self.fee.0 >= LIM || cash.0.unsigned_abs() >= LIM || tokens.0.unsigned_abs() >= LIM
                    || rights.len() > 16 || rights.iter().any(|(_, d)| d.0 == 0 || d.0.unsigned_abs() >= LIM)
                    || rights.windows(2).any(|w| w[0].0.0 >= w[1].0.0) {
                    return Err("Invalid venue order".into());
                }
            }
            What::Deploy { bytes, .. } if self.lamports.0 != 0 || bytes.0 >= 1 << 32 || self.fee.0 != dsig_solana_wire::deployed::price(bytes.0 as usize) =>
                return Err("not what a program of this size costs".into()),
            What::Deploy { .. } => {}
            _ if self.lamports.0 == 0 => return Err("not an amount".into()),
            _ => {}
        }
        self.lamports.0.checked_add(self.fee.0).and_then(|n| i64::try_from(n).ok()).ok_or("not an amount".into())
    }

    /// What it signs for: the nonce of a change of key that goes first, the nonce of the order or the leg (none where the change goes alone), and the choice of the next key.
    ///
    /// The secret may be on two devices that know nothing of each other. So the wallet goes on under a key only where its record says that no other device does: under the account's first key, if it made
    /// the account, and under a key that a change of its own made, if it had signed under the one before or made that too: two devices that change the key in one moment draw the same next one once in
    /// [`step::CHOICES`] times, and so twice running before either goes on. `key` is the choice of the account's present key; a review has no secret, and takes a recorded change for the one that was done.
    /// Everywhere else it changes the key first and draws which comes next, and where a leg begins under it. The ledger takes an order at the account's own nonce and beside no change of key, so
    /// an order's place cannot be drawn: it is signed when the change is done.
    fn places(&self, choice: u32, draw: u64, key: Option<u32>) -> Result<(Option<u64>, Option<u64>, u32), String> {
        let order = matches!(self.what, What::Order { .. } | What::Listing { .. } | What::Dealer { .. } | What::HallBid { .. } | What::SharedListing { .. } | What::Venue { .. } | What::Margin(_));
        let (change, leg, choice) = places(self.nonce.0, &self.signed, order, choice, draw, key)?;
        // A payment to a margin plan has no place beside a change of key.
        let alone = change.is_some() && matches!(self.what, What::Margin(_));
        Ok((change, leg.filter(|_| !alone), choice))
    }
}

/// The same of any account under one-time keys, whose wallet kept the counts `signed`; without them it does not know what it signed, and its key changes first.
pub(crate) fn places(now: u64, signed: &Option<Vec<Num>>, order: bool, choice: u32, draw: u64, key: Option<u32>) -> Result<(Option<u64>, Option<u64>, u32), String> {
        let list = nonces(signed);
        let of = now / GENERATION;
        // The choice that a nonce changes the key to, if it is for that.
        let chose = |n: u64| step::LEG_KEYS.checked_sub(place_of(n)).filter(|c| *c < u64::from(step::CHOICES)).map(|c| c as u32);
        let last = |g: u64| list.iter().copied().filter(|n| n / GENERATION == g && chose(*n).is_none()).max();
        let made = list.iter().any(|n| n / GENERATION + 1 == of && chose(*n).is_some_and(|c| key.is_none_or(|k| k == c)))
            && list.iter().any(|n| if chose(*n).is_some() { n / GENERATION + 2 == of } else { n / GENERATION + 1 == of });
        let drawn = draw / u64::from(step::CHOICES) % step::JUMP;
        if made && now % GENERATION == 0 && last(of).is_none() {
            return Ok((None, Some(if order { now } else { now + drawn }), choice));
        }
        let changing = list.iter().filter(|n| **n >= now && **n / GENERATION == of).filter_map(|n| chose(*n)).min();
        let known = signed.is_some() && (of == 0 || made) && changing.is_none() && now <= list.iter().max().map_or(0, |n| n + 1);
        let end = "The account has one one-time key left, which takes its lamports out of a ledger that has ended.";
        if known {
            let p = plan(now, Some(&list), choice, draw).ok_or(end)?;
            if p.change.is_none() && (!order || p.leg == now) {
                return Ok((None, Some(p.leg), choice));
            }
        }
        let from = if known { 0 } else { changing.unwrap_or((draw % u64::from(step::CHOICES)) as u32) };
        let choice = (from + choice) % step::CHOICES;
        let change = plan(now, None, choice, 0).ok_or(end)?.change;
        let (first, before) = ((of + 1) * GENERATION, last(of + 1));
        // A margin quote names the current key and nonce. A rotation
        // goes alone, then a fresh quote must name the new key.
        let leg = if order { (known && before.is_none()).then_some(first) } else { Some(before.map_or(first + drawn, |n| n + 1)) };
        if leg.is_some_and(|n| n / GENERATION != of + 1 || chose(n).is_some()) {
            return Err(end.into());
        }
        Ok((change, leg, choice))
}

impl Update {

    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(&'static str, Vec<Effect>), String> {
        pinned(pins.instance, "instance name")?;
        self.whole()?;
        let at_link = |l: &Link| Ok::<_, String>(account(&solana_key(&step::account_at(&link_keys(&pins.vault.as_ref().ok_or(NO_VAULT)?.0, &l.seed.0).vk())), &me.public_key.0));
        // The number of the wallet's part where the next key begins is drawn when it signs, and is in nothing that is said here.
        let (change_at, leg_at, _) = self.places(0, 0, None)?;
        if matches!(&self.what, What::Margin(_)) && change_at.is_some() {
            return Ok(("Rotate this account’s signing key", vec![
                info("Public account", "The address stays the same."),
                warn("Key change only", "No funds move. Check the portfolio again to approve a payment under the new key."),
            ]));
        }
        let (n, fee) = (sol(self.lamports.0), effect(Level::Pay, "Fee", sol(self.fee.0)));
        let link_amount = |l: &Link| match l.tokens {
            Some([a, t]) => format!("{} and {}", n, of_asset(a.0, t.0)),
            None => n.clone(),
        };
        let (title, mut effects) = match &self.what {
            What::Leave { to } => {
                let to = account(&solana_key(&to.0), &me.public_key.0);
                ("Pay to a Solana address", vec![effect(Level::Pay, "Pays", n), info("On Solana, to", to), fee])
            }
            What::TokensOut { to, mint, decimals, amount } => (
                "Withdraw SPL tokens",
                vec![info("Mint", account(&solana_key(&mint.0), &me.public_key.0)),
                     effect(Level::Pay, "Pays", format!("{} base units ({} decimals)", amount.0, decimals.0)),
                     info("On Solana, to", account(&solana_key(&to.0), &me.public_key.0)), fee],
            ),
            What::Give { link } => (
                "Pay by a link",
                vec![
                    effect(Level::Pay, "Pays", link_amount(link)),
                    warn("To whoever opens the link", "until somebody has taken it, you can take it back"),
                    fee,
                    info("The link's account", at_link(link)?),
                ],
            ),
            What::Take { link } => (
                "Take a payment",
                vec![effect(Level::Receive, "Receives", link_amount(link)), info("From the link's account", at_link(link)?)],
            ),
            What::Fund { contract } => (
                "Pay into a contract",
                vec![effect(Level::Pay, "Pays", n), info("The contract", account(&solana_key(&contract.0), &me.public_key.0)), fee],
            ),
            What::Deploy { name, number, file, bytes } => (
                "Deploy a program",
                vec![
                    effect(Level::Pay, "Pays the ledger", sol(self.fee.0)),
                    warn("For good", "nobody can change the program, take it back or have the payment again"),
                    info("At", account(&wide(&dsig_solana_wire::deployed::home(&short(&name.0), number.0)), &me.public_key.0)),
                    info("The file", format!("{} bytes, SHA-256 {}", bytes.0, crate::json::hex(&file.0))),
                ],
            ),
            What::Earn { contract } => (
                "Be paid",
                vec![effect(Level::Receive, "Receives", n), info("From", account(&solana_key(&contract.0), &me.public_key.0))],
            ),
            What::ShieldReturn { account: at, asset, tokens } => (
                "Pay tokens and any native change into private notes",
                vec![
                    effect(Level::Pay, "Pays from your ledger balance", format!("{} units of asset {} and {}", tokens.0, asset.0, n)),
                    fee,
                    info("Private notes are held by", account(&solana_key(&at.0), &me.public_key.0)),
                    warn("Public amounts", "The ledger shows both payments. A refund on Solana does not credit this account."),
                ],
            ),
            What::Shield { account: at, order } => (
                if order.is_some() { "Pay an order's lamports into your private balance" } else { "Pay into your private balance" },
                vec![
                    effect(Level::Pay, "Pays", n),
                    effect(Level::Receive, "Receives", "the same amount, as a private note of this wallet"),
                    fee,
                    warn("Everybody sees", "that your account paid this much in. What is done with the note after that shows neither you nor the amount"),
                    info("Private notes are held by", account(&solana_key(&at.0), &me.public_key.0)),
                ],
            ),
            What::Listing { market, asset, slip } | What::SharedListing { market, asset, slip } => {
                let [tag, a, b, c, limit, ..] = slip.map(|n| n.0);
                let mut e = vec![info("Venue", account(&solana_key(&market.0), &me.public_key.0))];
                let title = if tag >= 6 {
                    if matches!(&self.what, What::SharedListing { .. }) {
                        e.push(info("Shared order", limit.to_string()));
                    } else {
                        e.push(info("Slot", c.to_string()));
                    }
                    e.push(info("Price per million units", a.to_string()));
                    e.push(info("Quantity", of_asset(asset.0, b)));
                    if b == 0 { "Cancel and collect" } else if tag == 7 { "Rest an ask" } else { "Rest a bid" }
                } else {
                    e.push(info("Limit per million units", limit.to_string()));
                    "Fill an offer"
                };
                for (id, v) in [0, asset.0].into_iter().zip(listing(slip, matches!(&self.what, What::SharedListing { .. }))?) {
                    if v != 0 {
                        let (level, label) = if v < 0 { (Level::Pay, "Pays") } else { (Level::Receive, "Receives") };
                        e.push(effect(level, label, of_asset(id, v.unsigned_abs())));
                    }
                }
                e.push(fee);
                (title, e)
            }
            What::Order { market, asset, sell, amount, least, limit } => {
                let (give, want) = if *sell { (asset.0, 0) } else { (0, asset.0) };
                let mut e = vec![
                    info("Venue", account(&solana_key(&market.0), &me.public_key.0)),
                    effect(Level::Pay, "Gives", of_asset(give, amount.0)),
                    effect(Level::Receive, "For at least", of_asset(want, least.0)),
                    effect(Level::Pay, "Fee, filled or not", sol(self.fee.0)),
                ];
                if let Some([lo, hi]) = limit {
                    let price = u128::from(lo.0) | (u128::from(hi.0) << 64);
                    e.push(info(if *sell { "Minimum venue price" } else { "Maximum venue price" }, price.to_string()));
                } else if least.0 == 0 {
                    e.push(danger("No limit", "the order takes any price"));
                }
                ("Swap on a proof-settled venue", e)
            }
            What::HallBid { hall, mask, lots, limit, .. } => (
                "Deposit a public bid",
                vec![info("Partition hall", account(&solana_key(&hall.0), &me.public_key.0)),
                    info("Claims", match mask.0 { 1 => "First", 2 => "Second", _ => "Both" }.to_string()),
                    info("Lots", lots.0.to_string()), info("Limit per lot", sol(limit.0)),
                    effect(Level::Pay, "Deposit", n), fee],
            ),
            What::Dealer { issuer, kind, buy, units, .. } => (
                if *buy { "Buy a bearer claim" } else { "Sell a bearer claim" },
                vec![info("Issuer", account(&solana_key(&issuer.0), &me.public_key.0)),
                    effect(if *buy { Level::Receive } else { Level::Pay }, "Bearer claim", format!("{} units of leg {}", units.0, kind.0 + 1)),
                    effect(if *buy { Level::Pay } else { Level::Receive }, "SOL", n), fee],
            ),
            What::Sweep { ladder, asset, buy, tokens } => {
                let (title, pay, get) = if *buy {
                    ("Buy from the price ladder", n, of_asset(asset.0, tokens.0))
                } else {
                    ("Sell to the price ladder", of_asset(asset.0, tokens.0), n)
                };
                (
                    title,
                    vec![
                        info("Venue", account(&solana_key(&ladder.0), &me.public_key.0)),
                        effect(Level::Pay, "Pays", pay),
                        effect(Level::Receive, "Receives", get),
                        fee,
                    ],
                )
            }
            What::DirectoryLease { directory, treasury, .. } => (
                "Pay a directory lease",
                vec![
                    effect(Level::Pay, "Pays", n),
                    info("Treasury", account(&solana_key(&treasury.0), &me.public_key.0)),
                    info("Directory", account(&solana_key(&directory.0), &me.public_key.0)),
                    warn("Public account link", "Paying from your public Solana² account permanently links this account to the handle in the batch."),
                ],
            ),
            What::Margin(m) => m.effects(me, n, fee),
            What::Venue { venue, cash, asset, tokens, rights, .. } => {
                let mut e = vec![info("Venue", account(&solana_key(&venue.0), &me.public_key.0))];
                if cash.0 != 0 {
                    let (lvl, lbl) = if cash.0 < 0 { (Level::Pay, "Pays SOL (incl. fee)") } else { (Level::Receive, "Receives SOL (after fee)") };
                    e.push(effect(lvl, lbl, sol(cash.0.unsigned_abs())));
                }
                if tokens.0 != 0 {
                    let (lvl, lbl) = if tokens.0 < 0 { (Level::Pay, "Pays token") } else { (Level::Receive, "Receives token") };
                    e.push(effect(lvl, lbl, of_asset(asset.0, tokens.0.unsigned_abs())));
                }
                for (k, d) in rights {
                    let (lvl, lbl) = if d.0 > 0 { (Level::Receive, "Receives bearer right") } else { (Level::Pay, "Returns bearer right") };
                    let label = if k.0 >= 1 << 62 {
                        format!("{} LP shares (epoch {})", d.0.unsigned_abs(), k.0 - (1 << 62))
                    } else {
                        format!("{} units of leg {}", d.0.unsigned_abs(), k.0 + 1)
                    };
                    e.push(effect(lvl, lbl, label));
                }
                e.push(fee);
                if rights.iter().any(|(k, d)| k.0 >= 1 << 62 && d.0 > 0) {
                    e.push(warn("Frozen exit", "On a frozen vault, LP bearer exit prices only SOL reserves and SOL fees; base or non-SOL reward tokens are excluded from frozen exit."));
                }
                ("Venue order", e)
            }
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
        effects.push(info("Signed with", match change_at {
            Some(at) => format!("the account's next key, to which one-time key {} of {GENERATION} signs it over. Its address stays", place_of(at) + 1),
            None => format!("one-time key {} of {GENERATION}", place_of(leg_at.unwrap_or(self.nonce.0)) + 1),
        }));
        if let Some(cap) = self.max_fee {
            effects.push(info("Maximum fee", sol(cap.0)));
            effects.push(info("Last valid slot", self.until.0.to_string()));
        }
        Ok((title, effects))
    }

    pub fn sign(&self, pins: &Pins, wallet: &crate::keys::Keys, random: &[u8; 32], notes: &NoteKeys) -> Result<Signed, String> {
        let vault = pins.vault.as_ref().ok_or(NO_VAULT)?.0;
        let draw = |i: usize| u64::from_le_bytes(random[i..i + 8].try_into().expect("8 bytes"));
        let (all, n, inst) = (self.whole()?, self.lamports.0 as i64, short(&pinned(pins.instance, "instance name")?.0));
        let first = wallet.one_time(Some(&vault))?;
        let (here, later) = (step::account_at(&first.vk()), self.key.filter(|k| short(&k.0) != first.vk()));
        let later = later.map(|k| wallet.one_time_now(&vault, &short(&k.0), self.nonce.0).ok_or("The account is under a key that is not this wallet's.")).transpose()?;
        let (mut auth, mut uses, mut change) = (Vec::new(), Vec::new(), None);
        let now = later.as_deref().unwrap_or(&*first);
        let choice = u32::try_from(self.choice.map_or(0, |c| c.0)).map_err(|_| "not a choice")?;
        let (plan_change, plan_leg, change_choice) = self.places(choice, draw(0), Some(now.choice()))?;
        if matches!(&self.what, What::Margin(_)) && plan_change.is_some() != self.places(0, 0, None)?.0.is_some() {
            return Err("The portfolio key changed. Review the account again.".into());
        }
        let next = if let Some(n) = plan_change {
            let at = short(&here);
            let next = now.next(self.nonce.0, change_choice).ok_or("an account that has counted to its end")?;
            let digest = change_of(&now.vk(), &at, &next.vk(), n, &inst)[1];
            let s = now.sign_change(n, &digest).ok_or("The account is under another key than the wallet was told.")?;
            if !step::sig_ok(&now.vk(), n, &digest, &s) {
                return Err("The signature does not verify. Nothing was signed.".into());
            }
            change = Some(Change { account: Hex(here), next: Hex(bytes(&next.vk())), auth: Bytes(s.to_bytes()) });
            uses.push(Use { account: Hex(here), nonce: Num(n), digest: Hex(bytes(&digest)) });
            Some(next)
        } else {
            None
        };
        if matches!(&self.what, What::Listing { .. } | What::Dealer { .. } | What::HallBid { .. } | What::SharedListing { .. } | What::Order { .. } | What::Venue { .. } | What::Margin(_)) {
            let mine = next.as_ref().unwrap_or(now);
            let (market, tx) = match &self.what {
                What::Margin(m) => (m.escrow(), if let Some(nonce) = plan_leg {
                    let (keys, cash) = m.leg(here, all)?;
                    let tx = step::tx_of(&short(&self.salt.0), &[], &keys);
                    let state = short(&self.commitment.0);
                    let digest = chain(&[tx, short(&here), state, [cash as u64, 0, 0, 0], state, mine.vk(), inst, [1, nonce, self.until.0, 0]]);
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    tx
                } else { [0; 4] }),
                What::Venue { venue, number, cash, asset, tokens, rights } => (*venue, if let Some(nonce) = plan_leg {
                    let (home, at) = (short(&venue.0), short(&here));
                    let tx = if rights.is_empty() {
                        step::tx_of(&[0x4155544f504159, number.0, 0, 0], &[], &[at, home])
                    } else {
                        use dsig_solana_wire::{ledger_run::home_of, wind_out::rights::cell_vk};
                        let mut issuer_chg = Vec::with_capacity(rights.len() * 2);
                        let mut holder_chg = Vec::with_capacity(rights.len() * 2);
                        let mut names = Vec::with_capacity(3 + rights.len() * 2);
                        names.push(home);
                        names.push(at);
                        for (k, d) in rights {
                            issuer_chg.push(home);
                            issuer_chg.push([k.0, d.0.wrapping_neg() as u64, 0, 0]);
                            holder_chg.push(home);
                            holder_chg.push([k.0, d.0 as u64, 0, 0]);
                            let vk = cell_vk(&home, k.0);
                            names.push(home_of(&vk, None, &[0, at[1], at[2], at[3]], at[0]));
                            names.push(home_of(&vk, None, &[0, home[1], home[2], home[3]], home[0]));
                        }
                        names.push(home_of(&[28, 0, 0, 0], None, &[0; 4], 0));
                        let salt = chain(&[[26, number.0, 0, 0], home, chain(&issuer_chg), at, chain(&holder_chg)]);
                        step::tx_of(&salt, &[], &names)
                    };
                    let state = short(&self.commitment.0);
                    let digest = chain(&[tx, at, state, [cash.0 as u64, asset.0, tokens.0 as u64, 0], state, mine.vk(), inst, [1, nonce, self.until.0, 0]]);
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    tx
                } else { [0; 4] }),
                What::HallBid { hall, mask, lots, limit, rows } => (*hall, if let Some(nonce) = plan_leg {
                    // general::hall::plan: the cash bid names the ordered book *after* this deposit.
                    // The payer signs the second leg, unlike an LP tick. No digest comes from the quote.
                    let (home, at) = (short(&hall.0), short(&here));
                    let order = [0, mask.0, lots.0, limit.0];
                    let action = [0, rows.len() as u64, 0, 0];
                    let mut root = [0; 4];
                    let mut totals = [0u64; 4];
                    for row in rows {
                        for field in row.chunks_exact(4) {
                            root = compress(&root, &[field[0].0, field[1].0, field[2].0, field[3].0]);
                        }
                        for i in 1..=2 {
                            totals[i - 1] = totals[i - 1].checked_add(row[8 + i].0).ok_or("hall total overflow")?;
                        }
                    }
                    for field in [at, order, [self.lamports.0, 0, 0, 0], totals] {
                        root = compress(&root, &field);
                    }
                    let salt = chain(&[[0x48414c4c504159, 0, action[1], 0], home, at, order, action, root]);
                    let tx = step::tx_of(&salt, &[], &[home, at]);
                    let state = short(&self.commitment.0);
                    let digest = chain(&[tx, at, state, [(-all) as u64, 0, 0, 0], state, mine.vk(), inst, [1, nonce, self.until.0, 0]]);
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    tx
                } else { [0; 4] }),
                What::Dealer { issuer, number, kind, buy, units } => (*issuer, if let Some(nonce) = plan_leg {
                    // RightsTx::salt and ::names. Cell order is issue(holder, issuer).
                    use dsig_solana_wire::{ledger_run::home_of, wind_out::rights::cell_vk};
                    let (home, at) = (short(&issuer.0), short(&here));
                    let d = if *buy { units.0 } else { units.0.wrapping_neg() };
                    let changes = |delta| chain(&[home, [kind.0, delta, 0, 0]]);
                    let salt = chain(&[[26, number.0, 0, 0], home, changes(d.wrapping_neg()), at, changes(d)]);
                    let cell = |k: Root| home_of(&cell_vk(&home, kind.0), None, &[0, k[1], k[2], k[3]], k[0]);
                    let rights = home_of(&[28, 0, 0, 0], None, &[0; 4], 0);
                    let tx = step::tx_of(&salt, &[], &[home, at, cell(at), cell(home), rights]);
                    let delta = if *buy { -all } else { n - self.fee.0 as i64 };
                    let state = short(&self.commitment.0);
                    let digest = chain(&[tx, at, state, [delta as u64, 0, 0, 0], state, mine.vk(), inst, [1, nonce, self.until.0, 0]]);
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    tx
                } else { [0; 4] }),
                What::Listing { market, asset, slip } | What::SharedListing { market, asset, slip } => (*market, if let Some(nonce) = plan_leg {
                    let [a, b, c, d, e, f, g, h] = slip.map(|v| v.0);
                    let salt = chain(&[[a, b, c, d], [e, f, g, h], [nonce, 0, 0, 0]]);
                    let at = short(&here);
                    let tx = step::tx_of(&salt, &[], &[short(&market.0), at]);
                    let [cash, tokens] = listing(slip, matches!(&self.what, What::SharedListing { .. }))?;
                    let state = short(&self.commitment.0);
                    let delta = [(cash - self.fee.0 as i64) as u64, asset.0, tokens as u64, 0];
                    let digest = chain(&[tx, at, state, delta, state, mine.vk(), inst, [1, nonce, self.until.0, 0]]);
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    tx
                } else { [0; 4] }),
                What::Order { market, asset, sell, amount, least, limit } => (*market, if let Some(nonce) = plan_leg {
                    // `panzk_zkvm::solana_squared::step::orders::Order::said` (Lean `Filled.blocks`).
                    let how = u64::from(*sell) | (u64::from(limit.is_some()) << 1);
                    let mut digest = chain(&[
                        inst,
                        short(&here),
                        short(&market.0),
                        [asset.0, how, amount.0, least.0],
                        [self.fee.0, self.until.0, nonce, 20],
                    ]);
                    if let Some([lo, hi]) = limit {
                        digest = dsig_solana_wire::ledger_run::compress(&digest, &[lo.0, hi.0, 0, 0]);
                    }
                    push_sig(mine, here, nonce, &digest, None, &mut auth, &mut uses)?;
                    digest
                } else { [0; 4] }),
                _ => unreachable!(),
            };
            return Ok(Signed { auth, uses, tx: Hex(bytes(&tx)), change, from: Hex(here), to: Some(market), until: self.until, paid: None, returned: None });
        }
        let (mine, nonce) = (next.as_ref().unwrap_or(now), plan_leg.expect("a leg nonce"));
        let own = |moves| Leg { address: here, nonce, state: short(&self.commitment.0), moves, keys: mine };
        let other: Option<(Keys, &Link)> = match &self.what {
            What::Deploy { .. } | What::TokensOut { .. } | What::Dealer { .. } | What::HallBid { .. } | What::Leave { .. } | What::ShieldReturn { .. } | What::Shield { .. } | What::Fund { .. } | What::Earn { .. } | What::Agent { .. } | What::Order { .. } | What::Listing { .. } | What::SharedListing { .. } | What::Sweep { .. } | What::DirectoryLease { .. } | What::Venue { .. } | What::Margin(_) => None,
            What::Give { link } | What::Take { link } => Some((link_keys(&vault, &link.seed.0), link)),
        };
        // The account that a payment makes has no nonce but the first that is not signed for; whoever takes from it is not the only one who can.
        let of_link = |moves| other.as_ref().map(|(keys, l)| Leg { address: step::account_at(&keys.vk()), nonce: match &self.what {
            What::Give { .. } => nonces(&l.signed).into_iter().max().map_or(l.nonce.0, |n| l.nonce.0.max(n + 1)),
            _ => plan_shared(l.nonce.0, &nonces(&l.signed), draw(8)),
        }, state: short(&l.commitment.0), moves, keys });
        let (legs, exits) = match &self.what {
            What::TokensOut { .. } => (vec![own(-all)], vec![]),
            What::Leave { to } => (vec![own(-all)], vec![(short(&to.0), self.lamports.0)]),
            What::Give { .. } => ([Some(own(-all)), of_link(n)].into_iter().flatten().collect(), vec![]),
            What::Take { .. } => ([of_link(-all), Some(own(n))].into_iter().flatten().collect(), vec![]),
            What::Fund { .. } | What::Deploy { .. } => (vec![own(-all)], vec![]),
            What::Earn { .. } => (vec![own(n)], vec![]),
            What::ShieldReturn { .. } | What::Shield { .. } => (vec![own(-all)], vec![]),
            What::Agent { deed, .. } => (vec![own(if deed.pays() { -all } else { n })], vec![]),
            What::Sweep { buy, .. } => (vec![own(if *buy { -all } else { n - self.fee.0 as i64 })], vec![]),
            What::DirectoryLease { treasury, .. } => (vec![own(-all)], vec![(short(&treasury.0), self.lamports.0)]),
            What::Dealer { .. } | What::HallBid { .. } | What::Order { .. } | What::Listing { .. } | What::SharedListing { .. } | What::Venue { .. } | What::Margin(_) => unreachable!(),
        };
        // The accounts of the transaction, the one that pays first.
        let mut keys: Vec<Root> = legs.iter().map(|g: &Leg<'_>| short(&g.address)).collect();
        let (mut salt, mut paid) = (self.salt(&short(&here)), None);
        let (mut returned, mut token_moves) = (None, (0, 0));
        match &self.what {
            What::Fund { contract } => keys.push(short(&contract.0)),
            What::Earn { contract } => keys.insert(0, short(&contract.0)),
            What::Agent { agent, deed } => keys.insert(usize::from(deed.pays()), short(&agent.0)),
            What::Sweep { ladder, asset, buy, tokens } => {
                keys.push(short(&ladder.0));
                token_moves = (asset.0, if *buy { tokens.0 } else { (-(tokens.0 as i64)) as u64 });
            }
            What::DirectoryLease { directory, .. } => {
                if directory.0 == here {
                    return Err("payer and directory accounts must differ".into());
                }
                keys.push(short(&directory.0));
            }
            // The note is a function of the request, so the same payment tried again is of the same note.
            What::ShieldReturn { account, asset, tokens } => {
                let count = if plan_change.is_some() { step::next_first(self.nonce.0).ok_or("an account that has counted to its end")? } else { self.nonce.0 };
                let mut made = Vec::new();
                let mut payments = Vec::new();
                for (id, amount) in [(asset.0, tokens.0), (0, self.lamports.0)] {
                    if amount == 0 { continue; }
                    let seed = notes.secret(b"return/payment", &[&vault, &self.salt.0, &self.shown(), &id.to_le_bytes()]);
                    let index = notes.secret(b"return/address", &[&seed]);
                    let to = notes.at(u64::from_le_bytes(index[..8].try_into().expect("8 bytes")));
                    let (note, r) = pay_to(&to, id, amount, &seed)?;
                    payments.push((Num(id), Paid { amount: Num(amount), owner: Hex(note.owner_root), salt: Hex(note.salt), record: r.into() }));
                    made.push(note);
                }
                salt = shield_salt(&made, count);
                keys.push(short(&account.0));
                token_moves = (asset.0, (-(tokens.0 as i64)) as u64);
                returned = Some(payments);
            }
            What::Shield { account, order } => {
                let (note, record) = match order {
                    Some(order) => order_note(notes, order, self.lamports.0)?,
                    None => note_of(notes, self.lamports.0, |what| notes.secret(what, &[&self.salt.0, &self.nonce.0.to_le_bytes()]))?,
                };
                // The ledger has the account's nonce in the transaction's salt, as it is when the leg comes: after a change of key.
                let count = if plan_change.is_some() { step::next_first(self.nonce.0).ok_or("an account that has counted to its end")? } else { self.nonce.0 };
                salt = shield_salt(&[note], count);
                keys.push(short(&account.0));
                paid = Some(Paid { amount: self.lamports, owner: Hex(note.owner_root), salt: Hex(note.salt), record: record.into() });
            }
            _ => {}
        }
        let tx = if let What::TokensOut { to, mint, decimals, amount } = &self.what {
            // step::encoding::l1_asset and tx_of, with a token crossing, never a native exit.
            let mint = short(&mint.0);
            let d = decimals.0 as u8;
            let asset = (chain(&[mint, [19, token_kind(d), 0, 0]])[0] & 0xffff_ffff_ffff) | (0x351d << 48);
            token_moves = (asset, amount.0.wrapping_neg());
            let exit = Crossing::token_back(short(&to.0), amount.0, d, mint);
            chain(&[compress(&salt, &owed(&[exit])), keys[0]])
        } else {
            step::tx_of(&salt, &exits, &keys)
        };
        for (i, g) in legs.iter().enumerate() {
            if let Some([a, t]) = other.as_ref().and_then(|(_, link)| link.tokens) {
                token_moves = (a.0, if i == 0 { t.0.wrapping_neg() } else { t.0 });
            }
            let digest = chain(&[tx, short(&g.address), g.state, [g.moves as u64, token_moves.0, token_moves.1, 0], g.state, g.keys.vk(), inst, [1, g.nonce, self.until.0, 0]]);
            push_sig(g.keys, g.address, g.nonce, &digest, Some(self.until.0), &mut auth, &mut uses)?;
        }
        Ok(Signed { auth, uses, tx: Hex(bytes(&tx)), change, from: Hex(legs[0].address), to: match &self.what {
            What::Deploy { name, number, .. } => Some(Hex(bytes(&dsig_solana_wire::deployed::home(&short(&name.0), number.0)))),
            _ => legs.get(1).map(|g| Hex(g.address)),
        }, until: self.until, paid, returned })
    }
}

#[inline(never)]
pub(crate) fn push_sig(
    keys: &Keys,
    account: [u8; 32],
    nonce: u64,
    digest: &Root,
    until: Option<u64>,
    auth: &mut Vec<Bytes>,
    uses: &mut Vec<Use>,
) -> Result<(), String> {
    let s = keys.sign(nonce, digest).ok_or("The account is under another key than the wallet was told.")?;
    if !step::sig_ok(&keys.vk(), nonce, digest, &s) {
        return Err("The signature does not verify. Nothing was signed.".into());
    }
    auth.push(Bytes(match until { Some(u) => s.to_bytes_until(u), None => s.to_bytes() }));
    uses.push(Use { account: Hex(account), nonce: Num(nonce), digest: Hex(bytes(digest)) });
    Ok(())
}
