// SPDX-License-Identifier: AGPL-3.0-or-later
//! The venues of a network beside its constant-product pool: a pool with concentrated liquidity, order books, and a hall where orders on baskets
//! of goods meet at one price a good. All of them are accounts of the ledger that the engine's proofs move
//! ([`fission_clmm`], [`fission_lob`], [`basket_market`]); this has what a node keeps of them, the actions on them, and what it tells of them.
//!
//! **A pool or a book** moves once a batch, by one proof of everybody's orders ([`Trades::run`]). An order is filled whole at its owner's least or
//! better, or not at all. Whoever wants a limit order to rest has a book of its own, for a book
//! takes quotes of its ring alone. The first offer opens it ([`own_book`]), and it is gone from here when its last offer is.
//!
//! **The hall** is an open market: its orders are public when they are paid for, and a batch of it is resolved with all of them, by itself, in the
//! first batch of the ledger after its window ([`Work::resolve`]). Each good is in a store of its own.
//!
//! **A sealed order of the hall** is read by nobody until no other order can come into its batch: it is sealed to the last slot of the window, whose public
//! orders the committee locks together with the ciphertexts, before any key is given out. One that opens in another slot has no part in the hall
//! ([`sealed_bits`]), since others could still answer it. [`MarketAct::Call`] has the ledger go on to that slot when nobody waits. The house cannot read such
//! an order either, and has its offers in the batch whenever one waits. What everybody sees before is who pays for a sealed order.
//!
//! **The house** is a key of whoever began the network. It has quotes in the first book, and answers each batch of the hall that has an order of
//! somebody else with orders of its own ([`house_next`]): they are signed and settled as everybody's are. It also gives test money, once an account, from a purse that
//! nothing else is paid from ([`MarketsEnv::gives`]).

#[path = "cohort_genesis.rs"]
pub(crate) mod cohort;
pub mod gauge;
pub mod ranges;
#[cfg(test)]
mod gauge_tests;

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_unimodular_clearing::account::shared_back;
use panzk_unimodular_clearing::order::OrderShape;
use panzk_unimodular_clearing::solver::solve_unimodular_equilibrium;
use panzk_unimodular_clearing::ticket::{self, Ticket, account_number};
use panzk_unimodular_clearing::unimodular::TightArc;
use panzk_zkvm::solana_squared::basket_market::{self as basket, Deposit, Listed, Market, MarketKey, MarketLeg, Move, Paid, Resolution, State, Store, Terms as Opened};
use panzk_zkvm::solana_squared::blind_combinatorial::{BasisChannel, RootOrderSettlementOpening, RootSystemFlowBook};
use panzk_zkvm::solana_squared::dark_ladder::{
    DarkLadderKey, DarkLadderLeg, DarkLadderMove, DarkLadderVault, LadderFlowClearResult, LadderLot,
    PrefixOptimalCert, owner_id_of, read_ladder_vault, vault_commitment, write_ladder_vault,
};
use panzk_zkvm::solana_squared::evidence::{Proof, VkDesc};
use panzk_zkvm::solana_squared::fission::{Ask, Filled, Limited, Order, Pool, Rate, Terms};
use panzk_zkvm::solana_squared::fission_clmm::ranges::Ranged;
use panzk_zkvm::solana_squared::fission_clmm::{ClmmKey, ClmmLeg, ClmmOrder, ClmmPool, Tick};
use panzk_zkvm::solana_squared::fission_lob::{self, Answer, LobKey, LobLeg, LobOp, MakerFilled, MakerOrder, Orderbook, Quote, SCALE, SLOTS, Slot};
use panzk_zkvm::solana_squared::flow_curve::{FLOW_MAX_AGGREGATE_LOTS, FlowKeyDeal};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::scoring_dealer::ScoringDealerLeg;
use panzk_zkvm::solana_squared::shielded_amm::{Hash, Opening};
use panzk_zkvm::solana_squared::shielded_note::note_asset;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, FlowFill};
use panzk_zkvm::solana_squared::step::{Auth, LIMIT, Ledger, Moves, Root, StepLeg, Transaction, home_of, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
use panzk_zkvm::sem_vm::SemVmZkProof;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::chains::{ChainsConfig, Followed, Pins};
use crate::claims::{self, ClaimsConfig};
use crate::outcomes::Watched;
use crate::book::{Env, PLAIN, Work, address_of, dec, leg, signed, transfer_bits, vk_account, why};
use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter, ShieldedRecordWire, read_op_cert, write_op_cert};

/// Orders and quotes of one venue in a batch.
const MOST_ORDERS: usize = 64;
/// Books that have an offer, at once.
const MOST_BOOKS: usize = 64;
/// Batches of the hall that are told of.
const TOLD: usize = 8;
/// What the house gives an account, once: 3 SOL, and 500 of the token.
pub(crate) const GIVES: [u64; 2] = [3_000_000_000, 500_000_000];
/// The number of the house's account that gives it.
pub(crate) const GIFTS: u64 = 1;
const VENUE_SALT: u64 = u64::from_le_bytes(*b"ssq-venu");
const HALL_SALT: u64 = u64::from_le_bytes(*b"ssq-hall");
/// A certificate, a state of the hall, and a proof, in bytes.
const MOST: usize = 32 << 20;

// --- What a network begins with ---

/// A good of the hall: a test token.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Good {
    pub asset: u64,
    pub name: String,
}

fn default_dark_ladder_address() -> String {
    hex::encode([0xd7u8; 32])
}

fn default_dark_ladder_lot_size() -> u64 {
    1_000_000
}

/// Where the venues are, and what they began with.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MarketsConfig {
    /// Only a disposable rich rehearsal locks test tokens for a founding LP.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cohort_mint_hex: Option<String>,
    pub clmm_address_hex: String,
    pub book_address_hex: String,
    pub hall_address_hex: String,
    /// One a good.
    pub store_addresses_hex: Vec<String>,
    pub house_pubkey_hex: String,
    /// The token that the pool and the books trade for SOL.
    pub asset: u64,
    pub fee_parts: u64,
    /// The middle of the first prices: lamports for tokens.
    pub price: [u64; 2],
    pub goods: Vec<Good>,
    /// Lamports of a level of the hall's prices.
    pub level: u64,
    /// Slots of the ledger, one a batch, that a batch of the hall gathers orders, and in which it is resolved.
    pub open: u64,
    pub clear: u64,
    pub house_lamports: u64,
    pub house_tokens: u64,
    /// What it has to give away.
    pub gift_lamports: u64,
    pub gift_tokens: u64,
    pub house_goods: u64,
    /// The markets of claims that the network begins with.
    #[serde(default)]
    pub claims: Vec<ClaimsConfig>,
    /// The chains beside the ledger that the network follows, and what it takes for final of each.
    #[serde(default, skip_serializing_if = "ChainsConfig::is_empty")]
    pub chains: ChainsConfig,
    /// Keyless reversible min-plus tap-out `DarkLadder` vault address and base lot size.
    #[serde(default = "default_dark_ladder_address")]
    pub dark_ladder_address_hex: String,
    #[serde(default = "default_dark_ladder_lot_size")]
    pub dark_ladder_lot_size: u64,
}

impl MarketsConfig {
    /// The venues of a network made here, at the public pool's price.
    pub fn standard(asset: u64, price: [u64; 2], house: [u8; 32]) -> Self {
        let at = |n: u8| hex::encode([n; 32]);
        MarketsConfig {
            cohort_mint_hex: None,
            clmm_address_hex: at(0xd1),
            book_address_hex: at(0xd2),
            hall_address_hex: at(0xd3),
            store_addresses_hex: vec![at(0xd4), at(0xd5), at(0xd6)],
            house_pubkey_hex: hex::encode(house),
            asset,
            fee_parts: 10,
            price,
            goods: [(9_001, "GPU hour"), (9_002, "Memory hour"), (9_003, "Transfer")].map(|(asset, name)| Good { asset, name: name.into() }).to_vec(),
            level: 1_000_000,
            open: 3,
            clear: 1_000,
            house_lamports: 1_000_000_000_000,
            house_tokens: 1 << 49,
            gift_lamports: 4_000_000_000_000,
            gift_tokens: 1 << 49,
            house_goods: 1_000_000_000,
            claims: ClaimsConfig::standard(price),
            chains: ChainsConfig::default(),
            dark_ladder_address_hex: default_dark_ladder_address(),
            dark_ladder_lot_size: default_dark_ladder_lot_size(),
        }
    }

    /// A richly seeded deployable demo cohort: standard ledger venues, live zero-signer canonical markets
    /// across Ethereum `1`, Solana, Base `8453` (WETH/USDC), and Robinhood Chain `4663` (tokenized equity)
    /// wired to verified [`ChainsConfig`] checkpoints, plus generous gift reserves for instant passkey onboarding.
    pub fn demo_cohort(asset: u64, price: [u64; 2], house: [u8; 32]) -> Result<Self, String> {
        let mut cfg = Self::standard(asset, price, house);
        cfg.gift_lamports = 10_000_000_000_000;
        cfg.gift_tokens = 1 << 50;
        let clmm = key_of(&decode_hex_exact("clmm_address_hex", &cfg.clmm_address_hex)?);
        let equity = match (std::env::var_os("SSQ_ROBINHOOD_EQUITY_ORACLE"), std::env::var_os("SSQ_ROBINHOOD_EQUITY_SLOT")) {
            (None, None) => None,
            (Some(addr), Some(slot)) => Some((
                decode_hex_exact("SSQ_ROBINHOOD_EQUITY_ORACLE", addr.to_str().ok_or("invalid oracle address")?.trim_start_matches("0x"))?,
                decode_hex_exact("SSQ_ROBINHOOD_EQUITY_SLOT", slot.to_str().ok_or("invalid oracle slot")?.trim_start_matches("0x"))?,
            )),
            _ => return Err("set both SSQ_ROBINHOOD_EQUITY_ORACLE and SSQ_ROBINHOOD_EQUITY_SLOT to enable the HOOD market".into()),
        };
        let (chains, canonical) = crate::cohort_feeds::demo_cohort_with_equity(clmm, price, equity)?;
        cfg.chains = chains;
        cfg.claims.extend(canonical);
        Ok(cfg)
    }

    /// The lamports that L1 deposits for the ledger's first batch.
    pub fn deposits(&self) -> Result<Vec<([u8; 32], u64)>, String> {
        let house = decode_hex_exact("house_pubkey_hex", &self.house_pubkey_hex)?;
        let clmm = key_of(&decode_hex_exact("clmm_address_hex", &self.clmm_address_hex)?);
        let pins = Pins::of(&self.chains)?;
        let mut out = vec![
            (decode_hex_exact("clmm_address_hex", &self.clmm_address_hex)?, self.clmm()?.holds()[0]),
            (decode_hex_exact("book_address_hex", &self.book_address_hex)?, self.book().reserves.lamports),
            (address_of(&holding(&house, 0)), self.house_lamports),
            (address_of(&holding(&house, GIFTS)), self.gift_lamports),
        ];
        out.extend(claims::deposits(clmm, &pins, &self.claims)?);
        if let Some(g) = self.cohort()? {
            out.extend(g.cash);
        }
        Ok(out)
    }

    /// Four resting base-backed bins of the `DarkLadder` around the initial pool price (cursor = 0).
    fn dark_ladder(&self) -> Result<DarkLadderVault, String> {
        let house = decode_hex_exact("house_pubkey_hex", &self.house_pubkey_hex)?;
        let bin_id = owner_id_of(&house);
        let lot_size = self.dark_ladder_lot_size.max(1);
        let mid = (u128::from(self.price[0]).saturating_mul(u128::from(lot_size)) / u128::from(self.price[1].max(1))).max(100) as u64;
        let book: Vec<LadderLot> = [95u64, 100, 105, 110]
            .into_iter()
            .map(|pct| LadderLot { owner: house, bin_id, price: (u128::from(mid) * u128::from(pct) / 100).max(1) as u64 })
            .collect();
        DarkLadderVault::new(book, 0).map_err(|e| format!("genesis dark ladder: {e:?}"))
    }

    /// The house's ranges about the first price.
    fn clmm(&self) -> Result<Ranged, String> {
        ranges::first(self.price, decode_hex_exact("house_pubkey_hex", &self.house_pubkey_hex)?)
    }

    /// Four quotes of the house on each side.
    fn book(&self) -> Orderbook {
        let middle = u128::from(self.price[0]) * u128::from(SCALE) / u128::from(self.price[1].max(1));
        let mut b = Orderbook::EMPTY;
        for (i, (away, qty)) in [(5, 2_000), (15, 5_000), (35, 10_000), (60, 20_000)].into_iter().enumerate() {
            for ask in [true, false] {
                let price = (middle * (if ask { 1_000 + away } else { 1_000 - away }) / 1_000) as u64;
                let s = Slot { maker: 1, price, qty: qty * SCALE, seq: b.next, owed: 0, ask };
                let [lamports, tokens] = s.holds().map(|n| n as u64);
                (b.reserves.lamports, b.reserves.tokens) = (b.reserves.lamports + lamports, b.reserves.tokens + tokens);
                b.slots[2 * i + usize::from(!ask)] = s;
                b.next += 1;
            }
        }
        b
    }

    /// The accounts of a ledger that has them.
    pub fn accounts(&self) -> Result<Vec<(Root, Account)>, String> {
        let e = MarketsEnv::of(self)?;
        let m = Markets::genesis(&e, self)?;
        let account = |desc: &VkDesc, commitment: Root, asset: u64, n: u64| {
            Account::Vk(VkAccount { vk: wide(&vk_of(desc)), floor: None, commitment: wide(&commitment), port: vec![(NATIVE, 0), (asset, i128::from(n))], nonce: 0 })
        };
        let (book, house) = (&m.books[&e.book], VkDesc::Signer(e.house));
        let hall = short(&basket::commitment(&m.hall));
        let mut all = vec![
            (e.clmm, account(&VkDesc::FissionedClmm(e.clmm_key), m.clmm.commitment(), self.asset, m.clmm.holds()[1])),
            (e.book, account(&VkDesc::FissionedOrderbook(book.key.clone()), book.book.commitment(), self.asset, book.book.reserves.tokens)),
            (
                e.dark_ladder,
                account(
                    &VkDesc::DarkLadder(e.dark_ladder_key),
                    short(&vault_commitment(&m.dark_ladder)),
                    self.asset,
                    m.dark_ladder.base_x.saturating_mul(e.dark_ladder_key.lot_size),
                ),
            ),
            (e.hall, Account::Vk(VkAccount { vk: wide(&vk_of(&VkDesc::BasketMarket(Box::new(e.hall_key.clone())))), floor: None, commitment: wide(&hall), port: vec![(NATIVE, 0)], nonce: 0 })),
            (holding(&e.house, 0), account(&house, PLAIN, self.asset, self.house_tokens)),
            (holding(&e.house, GIFTS), account(&house, PLAIN, self.asset, self.gift_tokens)),
        ];
        for (g, k) in self.goods.iter().zip(&e.stores) {
            all.push((*k, account(&VkDesc::BasketStore(e.store(g.asset)), PLAIN, g.asset, 0)));
            all.push((holding(&e.house, g.asset), account(&house, PLAIN, g.asset, self.house_goods)));
        }
        all.extend(claims::accounts(e.clmm, &e.chains, &self.claims)?);
        Ok(all)
    }
}

/// The account number `number` under the key `owner`: an owner has one for SOL and the token, and one for each good, at the good's number. The house
/// has one more, [`GIFTS`].
pub fn holding(owner: &[u8; 32], number: u64) -> Root {
    home_of(&vk_of(&VkDesc::Signer(*owner)), None, &PLAIN, number)
}

/// What does not change of the venues.
#[derive(Clone, Debug)]
pub struct MarketsEnv {
    pub clmm_key: ClmmKey,
    pub clmm: Root,
    pub book: Root,
    /// Of every book.
    pub terms: Terms,
    pub asset: u64,
    pub hall_key: MarketKey,
    pub hall: Root,
    pub stores: Vec<Root>,
    pub goods: Vec<Good>,
    pub house: [u8; 32],
    /// The lamports that the house began with to give away.
    pub gifts: u64,
    /// The ledger's instance, which the notes of claims are scoped to.
    pub inst: Root,
    /// The checkpoints of other chains that the network's configuration names.
    pub chains: Pins,
    /// Keyless reversible min-plus tap-out `DarkLadder` venue key and account address.
    pub dark_ladder_key: DarkLadderKey,
    pub dark_ladder: Root,
    /// Root-system combinatorial batch venue (`blind_combinatorial`) over the hall's goods,
    /// enforcing cash + source-good `DrgPool5Note` collateral escrows.
    pub root_book: RootSystemFlowBook,
}

fn default_root_book(hall: &Root, goods: &[Good]) -> Result<RootSystemFlowBook, String> {
    let instance = address_of(hall);
    let cash = note_asset(NATIVE);
    let assets: Vec<Hash> = goods.iter().map(|g| note_asset(g.asset)).collect();
    let mut channels = Vec::new();
    for g in 0..assets.len() {
        channels.push(BasisChannel { source: None, target: Some(g), marginal: vec![80, 40, 20, 10] });
        channels.push(BasisChannel { source: Some(g), target: None, marginal: vec![-10, -20, -40, -80] });
    }
    for i in 0..assets.len() {
        for j in 0..assets.len() {
            if i != j && channels.len() < 64 {
                channels.push(BasisChannel { source: Some(i), target: Some(j), marginal: vec![40, 20, 0, -20] });
            }
        }
    }
    RootSystemFlowBook::new(instance, cash, assets, channels, 1).map_err(|e| format!("root book init: {e:?}"))
}

impl MarketsEnv {
    pub fn of(c: &MarketsConfig) -> Result<Self, String> {
        let at = |what: &str, h: &str| decode_hex_exact::<32>(what, h).map(|a| key_of(&a));
        let terms = Terms { fee: Rate { parts: c.fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        let shape = OrderShape::block_256_q8();
        let table = (0..1u64 << shape.price_bits).map(|l| l * c.level).collect();
        let market = Market { money: NATIVE, goods: c.goods.iter().map(|g| g.asset).collect(), lot: 1, table, shape, facility: None, start: 0, open: c.open, clear: c.clear, committee: [0; 32] };
        market.validate().map_err(why)?;
        let stores = c.store_addresses_hex.iter().map(|s| at("a store's address", s)).collect::<Result<Vec<_>, _>>()?;
        if stores.len() != c.goods.len() || c.goods.iter().any(|g| [c.asset, GIFTS].contains(&g.asset)) {
            return Err("a hall with another number of stores than goods, or a good that is the token or has the number of the house's gifts".into());
        }
        let hall = at("hall_address_hex", &c.hall_address_hex)?;
        let root_book = default_root_book(&hall, &c.goods)?;
        Ok(MarketsEnv {
            clmm_key: ClmmKey { terms, asset: c.asset },
            clmm: at("clmm_address_hex", &c.clmm_address_hex)?,
            book: at("book_address_hex", &c.book_address_hex)?,
            terms,
            asset: c.asset,
            hall_key: MarketKey::open(market),
            hall,
            stores,
            goods: c.goods.clone(),
            house: decode_hex_exact("house_pubkey_hex", &c.house_pubkey_hex)?,
            inst: [0; 4],
            gifts: c.gift_lamports,
            chains: Pins::of(&c.chains)?,
            dark_ladder_key: DarkLadderKey { asset: c.asset, lot_size: c.dark_ladder_lot_size.max(1), number: 0 },
            dark_ladder: at("dark_ladder_address_hex", &c.dark_ladder_address_hex)?,
            root_book,
        })
    }

    fn market(&self) -> &Market {
        &self.hall_key.market
    }

    /// What the house gives the next account: lamports and tokens. Anybody makes as many accounts as they like, so once an account is no limit, and the
    /// gift goes with what is left: [`GIVES`], and half as much each time that half of the purse is gone. So the purse
    /// of a new network lasts for some 20,000 accounts, where the whole gift each time would have emptied it at 1,333, and the last ones get next to nothing:
    /// while accounts are free that is delay and no cure. A deposit from L1 to the purse fills it again.
    pub(crate) fn gives(&self, l: &Ledger) -> Option<[u64; 2]> {
        let left = l.get(&holding(&self.house, GIFTS)).map_or(0, |a| net(&a.holds(), NATIVE));
        let (mut of, mut gift) = (self.gifts, GIVES);
        while of > 1 && left < i128::from(of / 2) {
            (of, gift) = (of / 2, gift.map(|n| n / 2));
        }
        (gift[0] != 0 && left >= i128::from(gift[0])).then_some(gift)
    }

    fn store(&self, asset: u64) -> Store {
        Store { market: wide(&self.hall), asset }
    }

    fn store_of(&self, asset: u64) -> Option<Root> {
        self.goods.iter().position(|g| g.asset == asset).map(|i| self.stores[i])
    }

    /// The hall's batch that takes orders in `slot`.
    fn batch(&self, slot: u64) -> u64 {
        slot.saturating_sub(self.market().start) / self.market().open
    }
}

// --- What a state has of them ---

/// An order book and what its account is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listing {
    pub key: LobKey,
    pub book: Orderbook,
}

/// The book that the account `maker` opens with its next offer, and its number: the first that nobody ever quoted in. Whoever makes that account before
/// it changes nothing. One that was emptied does not come back, for its state has the fees of its takers.
pub fn own_book(e: &MarketsEnv, l: &Ledger, maker: &Root) -> (Root, u64, Listing) {
    let key = LobKey { terms: e.terms, asset: e.asset, makers: vec![wide(maker)] };
    let (vk, empty) = (vk_of(&VkDesc::FissionedOrderbook(key.clone())), Orderbook::EMPTY.commitment());
    let fresh = |k: &Root| l.get(k).and_then(Account::as_vk).is_none_or(|v| v.commitment == wide(&empty));
    let (at, number) = (0..).map(|n| (home_of(&vk, None, &empty, n), n)).find(|(k, _)| fresh(k)).expect("a number is left");
    (at, number, Listing { key, book: Orderbook::EMPTY })
}

/// A batch of the hall that was resolved in the ledger's batch `seq`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolved {
    pub seq: u64,
    pub of: Resolution,
}

// Bound the work each receiver repeats when it clears the queued orders.
const MAX_ROOT_ORDERS: usize = 64;
const MAX_ROOT_SEARCH: usize = 4_096;

/// A public order for indicative clearing. Its openings describe hypothetical notes.
/// The calculation checks backing amounts but neither reserves nor spends ledger notes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RootBookOrderRecord {
    pub owner: Hash,
    pub lots: Vec<u64>,
    pub cash_amount: u64,
    pub cash_salt: [u8; 24],
    pub good_amounts: Vec<u64>,
    pub good_salts: Vec<[u8; 24]>,
    pub cash_escrow_cm: Hash,
    pub good_escrow_cms: Vec<Hash>,
}

impl RootBookOrderRecord {
    fn notes(&self, book: &RootSystemFlowBook) -> Result<(DrgPool5Note, Vec<DrgPool5Note>), String> {
        let terms = book.escrow_terms(&self.lots).map_err(|err| format!("root book order: {err:?}"))?;
        if self.cash_amount < terms.cash {
            return Err(format!("insufficient cash escrow: have {}, need {}", self.cash_amount, terms.cash));
        }
        if self.good_amounts.len() != book.goods() || self.good_salts.len() != book.goods() {
            return Err("good_amounts and good_salts_hex must match root book good count".into());
        }
        let note = |asset_id, amount, salt| DrgPool5Note { asset_id, amount, salt, owner_root: self.owner, app_tag: terms.app_tag };
        let mut goods = Vec::with_capacity(book.goods());
        for (i, &amount) in self.good_amounts.iter().enumerate() {
            if amount < terms.goods[i] {
                return Err(format!("insufficient source-good {i} escrow: have {amount}, need {}", terms.goods[i]));
            }
            goods.push(note(book.assets()[i], amount, self.good_salts[i]));
        }
        Ok((note(book.cash(), self.cash_amount, self.cash_salt), goods))
    }

    fn commitments(&self) -> impl Iterator<Item = Hash> + '_ {
        std::iter::once(self.cash_escrow_cm).chain(self.good_escrow_cms.iter().copied())
    }

    /// Derive commitments from the openings both at admission and when reading a saved queue.
    fn checked(mut self, book: &RootSystemFlowBook, used: &mut BTreeSet<Hash>, total: &mut u64) -> Result<Self, String> {
        let (cash, goods) = self.notes(book)?;
        self.cash_escrow_cm = cash.commitment();
        self.good_escrow_cms = goods.iter().map(DrgPool5Note::commitment).collect();
        if !self.commitments().all(|cm| used.insert(cm)) {
            return Err("duplicate root-book escrow note commitment".into());
        }
        *total = self.lots.iter().try_fold(*total, |a, n| a.checked_add(*n))
            .filter(|total| *total <= FLOW_MAX_AGGREGATE_LOTS).ok_or("too many lots to clear in one batch")?;
        Ok(self)
    }
}

/// Most recent verified `RootSystemFlowBook` combinatorial clearing batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RootBookClearingRecord {
    pub seq: u64,
    pub orders: usize,
    pub prices_num: Vec<u64>,
    pub prices_denom: u64,
    pub fills: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Markets {
    pub clmm: Ranged,
    pub books: BTreeMap<Root, Listing>,
    pub hall: State,
    /// The orders of the deposits in the hall that wait. Everybody saw them opened.
    pub opened: BTreeMap<Hash, Opened>,
    /// The last batches of the hall. No commitment has them: what they paid is in the ledger.
    pub resolved: Vec<Resolved>,
    /// The accounts the house gave money to.
    pub funded: BTreeSet<Root>,
    /// The last batch of the hall that somebody asked the ledger to go on for.
    pub called: Option<u64>,
    pub claims: claims::All,
    /// The ledger's roots, for as many slots as those markets ask for.
    pub watched: Watched,
    /// What the network follows of other chains.
    pub chains: Followed,
    /// Keyless reversible min-plus tap-out `DarkLadder` liquidity vault.
    pub dark_ladder: DarkLadderVault,
    /// Most recent verified `DarkLadder` clear (`seq`, `LadderFlowClearResult`).
    pub dark_ladder_last: Option<(u64, LadderFlowClearResult)>,
    /// Verified cross-market `PolytopeMarginCert` covers accepted alongside separable `cover[m]`.
    pub polytope_covers: Vec<claims::PolytopeCoverRecord>,
    /// Public books at the last accepted move of each self-funding venue.
    pub venues: gauge::Openings,
    /// Queued collateralized root-system combinatorial orders awaiting clearing.
    pub root_orders: Vec<RootBookOrderRecord>,
    /// Most recent verified `RootSystemFlowBook` clearing batch.
    pub root_last: Option<RootBookClearingRecord>,
}

impl Markets {
    pub fn genesis(e: &MarketsEnv, c: &MarketsConfig) -> Result<Self, String> {
        let first = Listing { key: LobKey { terms: e.terms, asset: e.asset, makers: vec![wide(&holding(&e.house, 0))] }, book: c.book() };
        Ok(Markets {
            clmm: c.clmm()?,
            books: [(e.book, first)].into(),
            hall: State::default(),
            opened: BTreeMap::new(),
            resolved: vec![],
            funded: BTreeSet::new(),
            claims: claims::genesis(&e.inst, e.clmm, &e.chains, &c.claims)?,
            chains: Followed::default(),
            watched: Watched::default(),
            called: None,
            dark_ladder: c.dark_ladder()?,
            dark_ladder_last: None,
            polytope_covers: vec![],
            venues: c.cohort()?.into_iter().map(|g| (short(&g.venue.key.home()), std::sync::Arc::new(g.venue))).collect(),
            root_orders: if c.cohort_mint_hex.is_some() { cohort::orders(e)? } else { vec![] },
            root_last: None,
        })
    }

    /// The venues are the ledger's.
    pub fn holds(&self, e: &MarketsEnv, l: &Ledger) -> Result<(), String> {
        let is = |k: &Root, desc: &VkDesc, commitment: Root| {
            l.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(desc)) && v.commitment == wide(&commitment))
        };
        let books = self.books.iter().all(|(k, b)| is(k, &VkDesc::FissionedOrderbook(b.key.clone()), b.book.commitment()));
        let hall = is(&e.hall, &VkDesc::BasketMarket(Box::new(e.hall_key.clone())), short(&basket::commitment(&self.hall)));
        let ladder = self.dark_ladder.is_backed()
            && is(&e.dark_ladder, &VkDesc::DarkLadder(e.dark_ladder_key), short(&vault_commitment(&self.dark_ladder)));
        // Each deposit that waits has its order here, and nothing else does.
        let waits = self.hall.entries().filter(|(_, x)| x.stage == basket::Stage::Waiting);
        let opened = waits.clone().count() == self.opened.len()
            && waits.into_iter().all(|(n, x)| self.opened.get(n).is_some_and(|t| e.market().backs(&x.deposit, t).is_ok()));
        if is(&e.clmm, &VkDesc::FissionedClmm(e.clmm_key), self.clmm.commitment()) && books && hall && ladder && opened && claims::holds(&self.claims, l)
            && self.polytope_covers.iter().all(|c| c.backed(l))
            && self.venues.iter().all(|(home, leg)| gauge::backed(l, home, leg))
        {
            Ok(())
        } else {
            Err("the venues are not the ledger's".into())
        }
    }

    pub fn write(&self, w: &mut BinWriter) {
        ranges::write(w, &self.clmm);
        w.u32(self.books.len() as u32);
        for (k, b) in &self.books {
            w.root(k);
            write_lob_key(w, &b.key);
            write_pool(w, &b.book.reserves);
            w.u64(b.book.next);
            for s in &b.book.slots {
                [s.maker, s.price, s.qty, s.seq, s.owed].into_iter().for_each(|n| w.u64(n));
                w.bool(s.ask);
            }
        }
        w.bytes(&self.hall.to_bytes());
        w.u32(self.opened.len() as u32);
        self.opened.values().for_each(|t| write_opened(w, t));
        w.u32(self.resolved.len() as u32);
        for r in &self.resolved {
            w.u64(r.seq);
            write_resolution(w, &r.of);
        }
        w.u32(self.funded.len() as u32);
        self.funded.iter().for_each(|k| w.root(k));
        claims::write(w, &self.claims);
        self.watched.write(w);
        w.opt(self.called.as_ref(), |w, b| w.u64(*b));
        self.chains.write(w);
        let mut lb = Vec::new();
        write_ladder_vault(&mut lb, &self.dark_ladder);
        w.bytes(&lb);
        w.opt(self.dark_ladder_last.as_ref(), |w, (seq, res)| {
            w.u64(*seq);
            w.u64(res.cursor_before as u64);
            w.u64(res.cursor_after as u64);
            w.fixed(&res.net_quote_into_vault.to_le_bytes());
            w.i64(res.net_base_out);
            w.u64(res.cert.cursor as u64);
            w.u64(res.cert.boundary_price);
            w.u64(res.cert.cost);
            w.u64(res.cert.discount);
        });
        // Old snapshots have no openings. Keep their bytes until the first new cover, and until a share is paid by itself.
        let extended = self.polytope_covers.iter().any(|c| c.position.is_some());
        let halves = self.polytope_covers.iter().any(|c| c.half.is_some());
        // Flags 31 and 30 mark cover openings and partial payments. Only
        // set bit 29 when the optional public venue books follow both.
        let flags = (u32::from(extended) << 31) | (u32::from(halves) << 30) | (u32::from(!self.venues.is_empty()) << 29);
        w.u32(self.polytope_covers.len() as u32 | flags);
        self.polytope_covers.iter().for_each(|c| c.write(w, extended));
        if halves {
            self.polytope_covers.iter().for_each(|c| c.write_half(w));
        }
        if !self.venues.is_empty() {
            w.u32(self.venues.len() as u32);
            self.venues.values().for_each(|leg| w.bytes(&leg.to_bytes()));
        }
        // Markets are the final field in DeskState. Preserve the prior encoding until the first order.
        if self.root_orders.is_empty() && self.root_last.is_none() {
            return;
        }
        w.u32(self.root_orders.len() as u32);
        for o in &self.root_orders {
            w.fixed(&o.owner);
            w.u64_slice(&o.lots);
            w.u64(o.cash_amount);
            w.fixed(&o.cash_salt);
            w.u64_slice(&o.good_amounts);
            o.good_salts.iter().for_each(|s| w.fixed(s));
        }
        w.opt(self.root_last.as_ref(), |w, r| {
            w.u64(r.seq);
            w.u64(r.orders as u64);
            w.u64_slice(&r.prices_num);
            w.u64(r.prices_denom);
            w.u64_slice(&r.fills);
        });
    }

    pub fn read(e: &MarketsEnv, r: &mut BinReader<'_>) -> Option<Self> {
        let clmm = ranges::read(r)?;
        let slot = |r: &mut BinReader<'_>| Some(Slot { maker: r.u64()?, price: r.u64()?, qty: r.u64()?, seq: r.u64()?, owed: r.u64()?, ask: r.bool()? });
        let book = |r: &mut BinReader<'_>| {
            let (k, key) = (r.root()?, read_lob_key(r)?);
            let mut book = Orderbook { reserves: read_pool(r)?, next: r.u64()?, ..Orderbook::EMPTY };
            for s in &mut book.slots {
                *s = slot(r)?;
            }
            Some((k, Listing { key, book }))
        };
        let books = (0..r.u32()?).map(|_| book(r)).collect::<Option<_>>()?;
        let hall = State::from_bytes(e.market(), r.slice(MOST)?)?;
        let names: Vec<Hash> = hall.entries().filter(|x| x.1.stage == basket::Stage::Waiting).map(|x| *x.0).collect();
        if r.u32()? as usize != names.len() {
            return None;
        }
        let opened = names.into_iter().map(|n| Some((n, read_opened(r)?))).collect::<Option<_>>()?;
        let resolved = (0..r.u32()?).map(|_| Some(Resolved { seq: r.u64()?, of: read_resolution(r)? })).collect::<Option<_>>()?;
        let funded = (0..r.u32()?).map(|_| r.root()).collect::<Option<_>>()?;
        let (claims, watched) = (claims::read(&e.inst, e.clmm, &e.chains, r)?, Watched::read(r)?);
        let called = r.opt(BinReader::u64)?;
        let chains = Followed::read(r)?;
        let mut lb = r.slice(MOST)?;
        let dark_ladder = read_ladder_vault(&mut lb).filter(|_| lb.is_empty())?;
        let dark_ladder_last = r.opt(|r| {
            let seq = r.u64()?;
            let cursor_before = r.u64()? as usize;
            let cursor_after = r.u64()? as usize;
            let net_quote_into_vault = i128::from_le_bytes(r.fixed::<16>()?);
            let net_base_out = r.i64()?;
            let cert = PrefixOptimalCert { cursor: r.u64()? as usize, boundary_price: r.u64()?, cost: r.u64()?, discount: r.u64()? };
            Some((seq, LadderFlowClearResult { cursor_before, cursor_after, net_quote_into_vault, net_base_out, cert }))
        })?;
        let header = r.u32()?;
        let (count, halves) = (header & 0x1fff_ffff, header >> 30 & 1 != 0);
        if count > claims::MOST_COVERS as u32 {
            return None;
        }
        let mut polytope_covers: Vec<_> = (0..count).map(|_| claims::PolytopeCoverRecord::read(r, header >> 31 != 0)).collect::<Option<_>>()?;
        if halves {
            polytope_covers.iter_mut().try_for_each(|c| c.read_half(r))?;
            // One encoding of each state: the flag is there for a share that was paid by itself.
            if polytope_covers.iter().all(|c| c.half.is_none()) {
                return None;
            }
        }
        let venues = if header & (1 << 29) != 0 { gauge::read(r)? } else { BTreeMap::new() };
        let has_orders = !r.is_empty();
        let count = if has_orders { r.u32()? } else { 0 };
        let (mut used, mut total) = (BTreeSet::new(), 0);
        if count as usize > MAX_ROOT_ORDERS {
            return None;
        }
        let root_orders: Vec<RootBookOrderRecord> = (0..count)
            .map(|_| {
                let owner = r.fixed()?;
                let lots = r.u64_vec(256)?;
                let cash_amount = r.u64()?;
                let cash_salt = r.fixed()?;
                let good_amounts = r.u64_vec(8)?;
                let good_salts = (0..e.root_book.goods()).map(|_| r.fixed()).collect::<Option<Vec<_>>>()?;
                RootBookOrderRecord {
                    owner, lots, cash_amount, cash_salt, good_amounts, good_salts, cash_escrow_cm: [0; 32], good_escrow_cms: vec![],
                }.checked(&e.root_book, &mut used, &mut total).ok()
            })
            .collect::<Option<_>>()?;
        let root_last = if !has_orders { None } else {
            r.opt(|r| {
                let rec = RootBookClearingRecord {
                    seq: r.u64()?, orders: usize::try_from(r.u64()?).ok()?, prices_num: r.u64_vec(8)?,
                    prices_denom: r.u64()?, fills: r.u64_vec(256)?,
                };
                ((1..=MAX_ROOT_ORDERS).contains(&rec.orders) && rec.prices_denom != 0 && rec.prices_num.len() == e.root_book.goods()
                    && rec.fills.len() == e.root_book.channels().len() * e.root_book.tiers()).then_some(rec)
            })?
        };
        if has_orders && root_last.is_none() && root_orders.is_empty() {
            return None;
        }
        Some(Markets {
            clmm,
            books,
            hall,
            opened,
            resolved,
            funded,
            claims,
            watched,
            called,
            chains,
            dark_ladder,
            dark_ladder_last,
            polytope_covers,
            venues,
            root_orders,
            root_last,
        })
    }

    /// The book at `at`, or the one that the account `maker` opens there with an offer.
    fn quoted(&self, e: &MarketsEnv, l: &Ledger, at: &Root, maker: &Root, offers: bool) -> Result<(Option<u64>, Listing), String> {
        if let Some(b) = self.books.get(at) {
            return Ok((None, b.clone()));
        }
        let (own, number, b) = own_book(e, l, maker);
        if own != *at || !offers {
            return Err("no such book".into());
        }
        if self.books.values().any(|o| o.key == b.key) {
            return Err("this account has a book already".into());
        }
        if self.books.len() >= MOST_BOOKS {
            return Err("this network has all the books it takes at once: send the offer again when one is empty".into());
        }
        Ok((Some(number), b))
    }

    /// Whether an order in the hall waits for its batch in `slot`, a market of claims for its end, or somebody for the last slot of a window of the hall: then the ledger goes on by itself until it is resolved.
    pub fn waits(&self, e: &MarketsEnv, slot: u64) -> bool {
        self.opened.values().any(|t| e.market().window(t.batch).is_some_and(|(_, dead)| slot < dead)) || claims::waits(&self.claims, slot)
            || self.called.and_then(|b| e.market().window(b)).is_some_and(|(closes, _)| slot < closes)
    }
}

// --- Bytes ---

fn write_pool(w: &mut BinWriter, p: &Pool) {
    [p.lamports, p.tokens, p.fees, p.withheld].into_iter().for_each(|n| w.u64(n));
}

fn read_pool(r: &mut BinReader<'_>) -> Option<Pool> {
    Some(Pool { lamports: r.u64()?, tokens: r.u64()?, fees: r.u64()?, withheld: r.u64()? })
}

fn write_terms(w: &mut BinWriter, t: &Terms) {
    [t.fee.parts, t.fee.cap, t.transfer.parts, t.transfer.cap].into_iter().for_each(|n| w.u64(n));
}

fn read_terms(r: &mut BinReader<'_>) -> Option<Terms> {
    Some(Terms { fee: Rate { parts: r.u64()?, cap: r.u64()? }, transfer: Rate { parts: r.u64()?, cap: r.u64()? } })
}

pub fn write_clmm_key(w: &mut BinWriter, k: &ClmmKey) {
    write_terms(w, &k.terms);
    w.u64(k.asset);
}

pub fn read_clmm_key(r: &mut BinReader<'_>) -> Option<ClmmKey> {
    Some(ClmmKey { terms: read_terms(r)?, asset: r.u64()? })
}

pub fn write_lob_key(w: &mut BinWriter, k: &LobKey) {
    write_terms(w, &k.terms);
    w.u64(k.asset);
    w.u32(k.makers.len() as u32);
    k.makers.iter().for_each(|m| w.fixed(m));
}

pub fn read_lob_key(r: &mut BinReader<'_>) -> Option<LobKey> {
    let (terms, asset, n) = (read_terms(r)?, r.u64()?, r.u32()?);
    Some(LobKey { terms, asset, makers: (0..n).map(|_| r.fixed()).collect::<Option<_>>()? })
}

pub fn write_market_key(w: &mut BinWriter, k: &MarketKey) {
    let m = &k.market;
    w.u64(m.money);
    w.u64_slice(&m.goods);
    w.u64(m.lot);
    w.u64_slice(&m.table);
    [m.shape.price_bits, m.shape.digit_bits, m.shape.qty_bits as u32, m.shape.field.p].into_iter().for_each(|n| w.u32(n));
    w.opt(m.facility.as_ref(), |w, f| {
        w.i64(f.set_price);
        w.u64(f.max_sets);
    });
    [m.start, m.open, m.clear].into_iter().for_each(|n| w.u64(n));
    w.fixed(&m.committee);
    w.opt(k.roster.as_ref(), |w, h| w.fixed(&h.to_bytes()));
}

pub fn read_market_key(r: &mut BinReader<'_>) -> Option<MarketKey> {
    use dsig_solana_wire::bridge_vault::{HANDOFF_BYTES, Handoff};
    use panzk_unimodular_clearing::order::MersenneField;
    use panzk_unimodular_clearing::unimodular::VenueSetFacility;
    let (money, goods, lot, table) = (r.u64()?, r.u64_vec(panzk_unimodular_clearing::MAX_GOODS)?, r.u64()?, r.u64_vec(1 << 16)?);
    let shape = OrderShape { price_bits: r.u32()?, digit_bits: r.u32()?, qty_bits: r.u32()? as usize, field: MersenneField { p: r.u32()? } };
    let facility = r.opt(|r| Some(VenueSetFacility { set_price: r.i64()?, max_sets: r.u64()? }))?;
    let (start, open, clear, committee) = (r.u64()?, r.u64()?, r.u64()?, r.fixed()?);
    let roster = r.opt(|r| {
        let b = r.fixed::<HANDOFF_BYTES>()?;
        let h = Handoff::from_body(b[8..40].try_into().ok()?, b[40..].try_into().ok()?);
        (h.to_bytes() == b).then_some(h)
    })?;
    Some(MarketKey { market: Market { money, goods, lot, table, shape, facility, start, open, clear, committee }, roster })
}

fn write_opened(w: &mut BinWriter, t: &Opened) {
    [t.batch, u64::from(t.pad), t.limit, t.lots].into_iter().for_each(|n| w.u64(n));
    w.bool(t.sell);
    w.u8(t.basket.0);
    w.u8(t.basket.1);
    [&t.market, &t.holder, &t.owner].into_iter().for_each(|h| w.fixed(h));
    w.fixed(&t.salt_money);
    w.fixed(&t.salt_goods);
}

fn read_opened(r: &mut BinReader<'_>) -> Option<Opened> {
    let (batch, pad, limit, lots) = (r.u64()?, u32::try_from(r.u64()?).ok()?, r.u64()?, r.u64()?);
    let (sell, basket) = (r.bool()?, (r.u8()?, r.u8()?));
    Some(Opened { batch, pad, limit, lots, sell, basket, market: r.fixed()?, holder: r.fixed()?, owner: r.fixed()?, salt_money: r.fixed()?, salt_goods: r.fixed()? })
}

fn write_resolution(w: &mut BinWriter, x: &Resolution) {
    w.u64(x.batch);
    w.u32(x.listed.len() as u32);
    for l in &x.listed {
        w.fixed(&l.deposit);
        write_opened(w, &l.terms);
        w.u64(l.fill);
    }
    w.u32(x.prices.len() as u32);
    x.prices.iter().for_each(|p| w.i64(*p));
    w.i64(x.sets);
    w.u64_slice(&x.left);
    w.u32(x.least.len() as u32);
    for a in &x.least {
        let (kind, at) = arc(a);
        w.u8(kind);
        w.u64(at as u64);
    }
}

fn read_resolution(r: &mut BinReader<'_>) -> Option<Resolution> {
    let batch = r.u64()?;
    let listed = (0..r.u32()?).map(|_| Some(Listed { deposit: r.fixed()?, terms: read_opened(r)?, fill: r.u64()? })).collect::<Option<_>>()?;
    let prices = (0..r.u32()?).map(|_| r.i64()).collect::<Option<_>>()?;
    let (sets, left) = (r.i64()?, r.u64_vec(panzk_unimodular_clearing::MAX_GOODS)?);
    let least = (0..r.u32()?).map(|_| arc_of(r.u8()?, usize::try_from(r.u64()?).ok()?)).collect::<Option<_>>()?;
    Some(Resolution { batch, listed, prices, sets, left, least })
}

fn arc(a: &TightArc) -> (u8, usize) {
    match *a {
        TightArc::ZeroPrice { good } => (0, good),
        TightArc::Disposal { good } => (1, good),
        TightArc::OrderExpand { order_index } => (2, order_index),
        TightArc::OrderRelease { order_index } => (3, order_index),
        TightArc::VenueMerge => (4, 0),
    }
}

fn arc_of(kind: u8, at: usize) -> Option<TightArc> {
    Some(match kind {
        0 => TightArc::ZeroPrice { good: at },
        1 => TightArc::Disposal { good: at },
        2 => TightArc::OrderExpand { order_index: at },
        3 => TightArc::OrderRelease { order_index: at },
        4 if at == 0 => TightArc::VenueMerge,
        _ => return None,
    })
}

fn write_deposit(w: &mut BinWriter, d: &Deposit) {
    w.u64(d.batch);
    w.u64(d.asset);
    w.u8(d.span);
    w.u64(d.amount);
    w.fixed(&d.owner);
    w.fixed(&d.tag);
    w.fixed(&d.salt);
}

fn read_deposit(r: &mut BinReader<'_>) -> Option<Deposit> {
    Some(Deposit { batch: r.u64()?, asset: r.u64()?, span: r.u8()?, amount: r.u64()?, owner: r.fixed()?, tag: r.fixed()?, salt: r.fixed()? })
}

fn write_order(w: &mut BinWriter, f: &Filled) {
    let o = &f.order;
    w.fixed(&f.signer);
    w.fixed(&o.pool);
    w.bool(o.ask.sell);
    [o.asset, o.ask.amount, o.ask.least, o.fee, o.until].into_iter().for_each(|n| w.u64(n));
    w.fixed(&f.signature);
    w.u64(f.paid);
}

fn read_order(r: &mut BinReader<'_>) -> Option<Filled> {
    let (signer, pool, sell, asset) = (r.fixed()?, r.fixed()?, r.bool()?, r.u64()?);
    let order = Order { pool, asset, ask: Ask { sell, amount: r.u64()?, least: r.u64()? }, fee: r.u64()?, until: r.u64()? };
    Some(Filled { signer, order, signature: r.fixed()?, paid: r.u64()? })
}

/// Write the proof of a claim on one of these accounts. `false`: it is of another account.
pub fn write_proof(w: &mut BinWriter, p: &Proof) -> bool {
    let mut b = BinWriter::new();
    let venue = |b: &mut BinWriter, orders: u64, fills: &Root, ret0: u64, fuel_out: u64, proof: &SemVmZkProof| {
        b.u64(orders);
        b.root(fills);
        b.u64(ret0);
        b.u64(fuel_out);
        b.bytes(&proof.to_bytes());
    };
    match p {
        Proof::FissionedClmm(l) => {
            b.u8(0);
            let p = &l.proof;
            write_clmm_key(&mut b, &p.key);
            venue(&mut b, p.orders, &p.fills, p.ret0, p.fuel_out, &p.proof);
            ranges::write_orders(&mut b, l);
        }
        Proof::ClmmRange(l) => {
            b.u8(7);
            ranges::write_leg(&mut b, l);
        }
        Proof::FissionedOrderbook(l) => {
            b.u8(1);
            write_lob_key(&mut b, &l.key);
            venue(&mut b, l.orders, &l.fills, l.ret0, l.fuel_out, &l.proof);
        }
        Proof::Limited(l) => {
            b.u8(2);
            write_order(&mut b, &l.filled);
            b.fixed(&l.limit.to_le_bytes());
        }
        Proof::LobMaker(m) => {
            let (o, q) = (&m.order, &m.order.quote);
            b.u8(3);
            b.fixed(&m.signer);
            b.fixed(&o.book);
            [o.asset, o.maker, q.slot, q.price, q.qty, o.fee, o.until].into_iter().for_each(|n| b.u64(n));
            b.bool(q.ask);
            b.fixed(&m.signature);
            m.gained.into_iter().for_each(|n| b.i64(n));
        }
        Proof::BasketStore(s) => {
            b.u8(4);
            b.fixed(&s.market);
            b.u64(s.asset);
        }
        Proof::BasketMarket(l) => {
            b.u8(5);
            write_market_key(&mut b, &l.key);
            b.bytes(&l.before.to_bytes());
            match &l.action {
                // A transaction with a message is another ledger's.
                Move::PayIn { paid: Paid::Signed { .. }, .. } => return false,
                Move::PayIn { deposits, opened, only, paid: Paid::Named { opening, nonce } } => {
                    b.u8(0);
                    b.u32(deposits.len() as u32);
                    deposits.iter().for_each(|d| write_deposit(&mut b, d));
                    b.u32(opened.len() as u32);
                    opened.iter().for_each(|t| write_opened(&mut b, t));
                    if !opening.exits.is_empty() {
                        return false;
                    }
                    b.u32(opening.keys.len() as u32);
                    opening.keys.iter().for_each(|k| b.root(k));
                    b.opt(only.as_ref(), |w, a| w.u64(*a));
                    b.u64(*nonce);
                }
                Move::Resolve { resolution, certificate } => {
                    b.u8(1);
                    write_resolution(&mut b, resolution);
                    b.opt(certificate.as_ref(), write_op_cert);
                }
                Move::Leave { names, only, signature } => {
                    b.u8(2);
                    b.opt(only.as_ref(), |w, a| w.u64(*a));
                    b.u32(names.len() as u32);
                    names.iter().for_each(|n| b.fixed(n));
                    b.fixed(signature);
                }
            }
        }
        Proof::Partition(l) => {
            b.u8(6);
            b.bytes(&l.to_bytes());
        }
        Proof::ScoringDealer(l) => {
            b.u8(8);
            b.bytes(&l.to_bytes());
        }
        Proof::DarkLadder(l) => {
            b.u8(9);
            b.bytes(&l.to_bytes());
        }
        Proof::PolytopeSettle(release) => {
            use panzk_zkvm::solana_squared::polytope_margin::settlement::Pays;
            // A release of both shares is written as it was before one could be paid by itself.
            match release.pays {
                Pays::Both => b.u8(12),
                Pays::First(side) => {
                    b.u8(14);
                    b.u8(side as u8);
                }
                Pays::Last { first } => {
                    b.u8(14);
                    b.u8(2 + first as u8);
                }
            }
            b.raw(&release.cover.bytes());
            crate::wire::write_position(&mut b, &release.position);
        }
        Proof::PolytopeCover(escrow) => {
            b.u8(11);
            b.root(&escrow.cover);
            b.u64(escrow.posted);
        }
        Proof::OwingPort(cell) => {
            b.u8(13);
            b.root(&cell.home);
            b.u64(cell.kind);
            b.root(&cell.owner);
        }
        Proof::AutopoieticVenue(l) => {
            b.u8(10);
            b.bytes(&l.to_bytes());
        }
        // Written by `write_claim_proof` itself, or in the batch of no network. A new kind of proof does not compile until it is written there, here, or named among these: a batch with one
        // that has no form would be the last.
        Proof::Solana(_) | Proof::Signed { .. } | Proof::Program(_) | Proof::Vault(_) | Proof::Instance(_) | Proof::Step(_) | Proof::Floor { .. } | Proof::PqSigned { .. } | Proof::PqStripped { .. }
        | Proof::WalletAuthority(_) | Proof::GuardedWallet(_) | Proof::WalletBook(_) | Proof::House(_) | Proof::PayWord(_) | Proof::Dispatch(_) | Proof::Agent(_) | Proof::Gate(_) | Proof::QwenGate(_) | Proof::FissionedPool(_) | Proof::Filled(_)
        | Proof::Shielded(_) | Proof::HidingShielded(_) | Proof::NoteBox(_) | Proof::Collection(_) | Proof::PrivateStep(_) | Proof::Child(_) | Proof::Lane(_) | Proof::Panel(_) | Proof::Book(_) | Proof::Bounty(_) | Proof::KernelBounty(_)
        | Proof::EvmAccount(_) | Proof::AgileFirst(_) | Proof::Agile(_) | Proof::Stuck(_) => return false,
    }
    w.bytes(&b.finish());
    true
}

/// Read [`write_proof`].
pub fn read_proof(r: &mut BinReader<'_>) -> Option<Proof> {
    let mut r = BinReader::new(r.slice(MOST)?);
    let p = read_one(&mut r)?;
    r.is_empty().then_some(p)
}

#[deny(unreachable_patterns)]
fn read_one(r: &mut BinReader<'_>) -> Option<Proof> {
    let proof = |r: &mut BinReader<'_>| SemVmZkProof::from_bytes(r.slice(MOST)?);
    Some(match r.u8()? {
        0 => {
            let key = read_clmm_key(r)?;
            let l = ClmmLeg { key, orders: r.u64()?, fills: r.root()?, ret0: r.u64()?, fuel_out: r.u64()?, proof: proof(r)? };
            Proof::FissionedClmm(Box::new(ranges::read_orders(r, l)?))
        }
        1 => {
            let key = read_lob_key(r)?;
            Proof::FissionedOrderbook(Box::new(LobLeg { key, orders: r.u64()?, fills: r.root()?, ret0: r.u64()?, fuel_out: r.u64()?, proof: proof(r)? }))
        }
        2 => Proof::Limited(Box::new(Limited { filled: read_order(r)?, limit: u128::from_le_bytes(r.fixed()?) })),
        3 => {
            let (signer, book, asset, maker, slot) = (r.fixed()?, r.fixed()?, r.u64()?, r.u64()?, r.u64()?);
            let (price, qty, fee, until, ask) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.bool()?);
            let order = MakerOrder { book, asset, maker, quote: Quote { slot, ask, price, qty }, fee, until };
            Proof::LobMaker(Box::new(MakerFilled { signer, order, signature: r.fixed()?, gained: [r.i64()?, r.i64()?] }))
        }
        6 => Proof::Partition(Box::new(panzk_zkvm::solana_squared::partition_market::MarketLeg::from_bytes(r.slice(MOST)?)?)),
        4 => Proof::BasketStore(Store { market: r.fixed()?, asset: r.u64()? }),
        5 => {
            let key = read_market_key(r)?;
            let before = State::from_bytes(&key.market, r.slice(MOST)?)?;
            let action = match r.u8()? {
                0 => {
                    let deposits = (0..r.u32()?).map(|_| read_deposit(r)).collect::<Option<_>>()?;
                    let opened = (0..r.u32()?).map(|_| read_opened(r)).collect::<Option<_>>()?;
                    let keys = (0..r.u32()?).map(|_| r.root()).collect::<Option<_>>()?;
                    let only = r.opt(BinReader::u64)?;
                    Move::PayIn { deposits, opened, only, paid: Paid::Named { opening: Opening { exits: vec![], keys }, nonce: r.u64()? } }
                }
                1 => Move::Resolve { resolution: read_resolution(r)?, certificate: r.opt(read_op_cert)? },
                2 => Move::Leave { only: r.opt(BinReader::u64)?, names: (0..r.u32()?).map(|_| r.fixed()).collect::<Option<_>>()?, signature: r.fixed()? },
                _ => return None,
            };
            Proof::BasketMarket(Box::new(MarketLeg { key, before, action }))
        }
        7 => Proof::ClmmRange(Box::new(ranges::read_leg(r)?)),
        8 => Proof::ScoringDealer(Box::new(ScoringDealerLeg::from_bytes(r.slice(MOST)?)?)),
        9 => Proof::DarkLadder(Box::new(DarkLadderLeg::from_bytes(r.slice(MOST)?)?)),
        // Early partial releases shared tag 13 with OwingPort. A framed
        // cell is exactly two roots and one word. A cover alone is longer.
        13 if r.0.len() == 32 + 8 + 32 => Proof::OwingPort(Box::new(panzk_zkvm::solana_squared::step::OwingPort {
            home: r.root()?, kind: r.u64()?, owner: r.root()?,
        })),
        tag @ (12 | 13 | 14) => {
            use panzk_zkvm::solana_squared::polytope_margin::settlement::{Pays, Release, Side};
            let pays = if tag == 12 { Pays::Both } else {
                let n = r.u8()?;
                let side = if n & 1 == 0 { Side::Claim } else { Side::Refund };
                match n >> 1 {
                    0 => Pays::First(side),
                    1 => Pays::Last { first: side },
                    _ => return None,
                }
            };
            let cover = crate::wire::read_cover(r)?;
            let position = crate::wire::read_position(r, &cover)?;
            Proof::PolytopeSettle(Box::new(Release { cover, position, pays }))
        }
        11 => Proof::PolytopeCover(panzk_zkvm::solana_squared::evidence::PolytopeEscrow { cover: r.root()?, posted: r.u64()? }),
        10 => Proof::AutopoieticVenue(Box::new(panzk_zkvm::solana_squared::autopoietic_venue::AutopoieticLeg::from_bytes(r.slice(MOST)?)?)),
        _ => return None,
    })
}

// --- Actions ---

/// What somebody does with a venue.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "act", rename_all = "snake_case")]
pub enum MarketAct {
    /// Trade with the concentrated pool or a book, whole or not at all. `limit`: a price that it may not take the venue past, in decimal; the pool's is
    /// the square root of its price in Q64.64.
    Order {
        venue: Root,
        owner_key: Root,
        signer_pubkey_hex: String,
        sell: bool,
        amount: u64,
        least: u64,
        #[serde(default)]
        limit: Option<String>,
        fee: u64,
        until: u64,
        signature_hex: String,
    },
    /// Make a slot of a book what its maker wants there; `qty` of zero empties it. What takers paid for the old quote comes back with it. An account that
    /// has no book opens [`own_book`] with it, and a book is closed when its last slot is empty.
    Quote { book: Root, owner_key: Root, signer_pubkey_hex: String, slot: u64, ask: bool, price: u64, qty: u64, fee: u64, until: u64, signature_hex: String },
    /// Pay for an order of the hall: from the owner's first account, or, to sell goods, from those that have them, a transaction and a signature for each in
    /// their order. With `note`, a shielded note pays for a purchase, and there is no signature: the owner is whom the goods are for.
    Basket { #[serde(default)] note: Option<Box<NotePays>>, signer_pubkey_hex: String, batch: u64, limit: u64, lots: u64, sell: bool, basket: [u8; 2], salt_hex: String, fee: u64, signatures: Vec<String> },
    /// Have the ledger go on until the hall's batch that takes orders now has closed: whoever wants to send a sealed order waits for the last slot of it.
    Call {},
    /// Take deposits of the hall out, into the owner's accounts for what they come to: a transaction for each asset, for one moves no two beside lamports. An
    /// account that is not there is made.
    Collect { signer_pubkey_hex: String, deposits: Vec<String>, takes: Vec<Take> },
    /// Test money of the house, once an account. The account signs that it takes it.
    Fund { signer_pubkey_hex: String, signature_hex: String },
    /// Put liquidity between two square-root prices of the concentrated pool, in decimal, for `lamports` and `tokens` of the account `owner_key` at
    /// most: what the range does not need is owed to it.
    MintRange {
        owner_key: Root,
        signer_pubkey_hex: String,
        lower: String,
        upper: String,
        liquidity: u64,
        lamports: u64,
        tokens: u64,
        nonce: u64,
        fee: u64,
        signature_hex: String,
    },
    /// Take liquidity out of a range, which its owner signs: what it comes to and the range's fees are owed to it. None of it takes the fees alone.
    BurnRange { range: u64, liquidity: u64, signature_hex: String },
    /// Take out what a range is owed, into the account `owner_key`. The range's owner signs that it leaves, and the account that it takes it.
    CollectRange { owner_key: Root, signer_pubkey_hex: String, range: u64, leave_hex: String, to_hex: String },
    /// Post `lots` unit LP bins at `price` into the keyless reversible `DarkLadder` vault.
    DarkLadderPost { owner_key: Root, signer_pubkey_hex: String, price: u64, lots: u64, salt: Root, fee: u64, signature_hex: String },
    /// Tap out one LP bin at `price` (or exit all bins of `signer_pubkey_hex` when `price` is `None`).
    DarkLadderTapOut {
        owner_key: Root,
        signer_pubkey_hex: String,
        #[serde(default)]
        price: Option<u64>,
        salt: Root,
        fee: u64,
        lp_signature_hex: String,
        account_signature_hex: String,
    },
    /// Sweep resting `DarkLadder` liquidity reversibly by signed `delta_lots` (`> 0` buy base, `< 0` sell base).
    DarkLadderSweep {
        owner_key: Root,
        signer_pubkey_hex: String,
        delta_lots: i64,
        #[serde(default)]
        max_quote: Option<u64>,
        #[serde(default)]
        min_quote: Option<u64>,
        salt: Root,
        fee: u64,
        signature_hex: String,
    },
    /// Queue an indicative order with public cash and source-good amounts. Use fresh example salts.
    RootBookOrder {
        owner_hex: String,
        lots: Vec<u64>,
        cash_amount: u64,
        cash_salt_hex: String,
        good_amounts: Vec<u64>,
        good_salts_hex: Vec<String>,
    },
    /// Clear all queued `RootSystemFlowBook` combinatorial orders at uniform rational prices,
    /// verifying aggregate clearing and settlement escrow coverage.
    RootBookClear {
        #[serde(default)]
        scale: Option<u64>,
        #[serde(default)]
        search_budget: Option<usize>,
    },
    /// Something with a market of claims.
    Claims { of: claims::Act },
}

/// The owner's signatures by which the part of its deposits that is of one asset leaves the hall, and comes into its account.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Take {
    pub asset: u64,
    pub leave_hex: String,
    pub to_hex: String,
}

/// A shielded note's payment.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NotePays {
    pub spend_wire_hex: String,
    pub change: Option<ShieldedRecordWire>,
    /// With it the change is clean before a gated pool ([`crate::doors`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub admission_hex: Option<String>,
}

/// Every account of its owner that an act moves.
pub fn touches(env: &Env, a: &MarketAct) -> Vec<Root> {
    let signer = |s: &str| decode_hex_exact::<32>("", s).ok();
    match a {
        MarketAct::Order { owner_key, .. }
        | MarketAct::Quote { owner_key, .. }
        | MarketAct::MintRange { owner_key, .. }
        | MarketAct::CollectRange { owner_key, .. }
        | MarketAct::DarkLadderPost { owner_key, .. }
        | MarketAct::DarkLadderTapOut { owner_key, .. }
        | MarketAct::DarkLadderSweep { owner_key, .. } => vec![*owner_key],
        MarketAct::Claims { of } => claims::touches(of),
        MarketAct::BurnRange { .. } | MarketAct::Call {} | MarketAct::Basket { note: Some(_), .. } | MarketAct::RootBookOrder { .. } | MarketAct::RootBookClear { .. } => vec![],
        MarketAct::Basket { signer_pubkey_hex: s, sell, basket, .. } => {
            let goods = env.markets.as_ref().and_then(|m| m.goods.get(usize::from(basket[0])..=usize::from(basket[1]))).unwrap_or_default();
            let from: Vec<u64> = if *sell { goods.iter().map(|g| g.asset).collect() } else { vec![0] };
            signer(s).map(|s| from.iter().map(|n| holding(&s, *n)).collect()).unwrap_or_default()
        }
        MarketAct::Collect { signer_pubkey_hex: s, .. } | MarketAct::Fund { signer_pubkey_hex: s, .. } => {
            let numbers = std::iter::once(0).chain(env.markets.iter().flat_map(|m| m.goods.iter().map(|g| g.asset)));
            signer(s).map(|s| numbers.map(|n| holding(&s, n)).collect()).unwrap_or_default()
        }
    }
}

/// What the holder of the account `key` signs of the leg that moves `m` in `tx`. It has the account's state and nonce as `l` has them; an account that
/// is not there yet is made plain.
pub fn leg_message(inst: &Root, l: &Ledger, tx: Root, key: Root, signer: &[u8; 32], m: Moves) -> Result<[u8; 50], String> {
    let (com, nonce) = match l.get(&key).and_then(Account::as_vk) {
        Some(v) => (narrow(&v.commitment).ok_or("a commitment")?, v.nonce),
        None => (PLAIN, 0),
    };
    let claim = Claim::Leg { tx, key, commitment: com, moves: m, before: com, vk: vk_of(&VkDesc::Signer(*signer)), nonce, slot: l.slot };
    Ok(wide(&claim.digest(inst).ok_or("a leg has a digest")?))
}

fn moves(asset: u64, n: i64) -> Moves {
    if asset == NATIVE { Moves::lamports(n) } else { Moves { lamports: 0, asset, amount: n } }
}

/// A leg that moves `n` of `asset`, and `fee` lamports out beside it.
fn pays(asset: u64, n: i64, fee: u64) -> Result<Moves, String> {
    let m = moves(asset, n);
    Ok(Moves { lamports: m.lamports.checked_sub(signed(fee)?).ok_or("an amount")?, ..m })
}

/// Test money for the account `to`, and what the house's key signs of it.
pub(crate) struct Gift {
    pub(crate) to: Root,
    gives: [u64; 2],
    legs: Vec<StepLeg>,
    pub(crate) digest: [u8; 50],
}

/// What somebody is told whose order a hall does not take.
pub(crate) fn not_in(e: String) -> String {
    match () {
        () if e.contains("OutsideWindow") => "that batch of the hall has closed: send the order for the next".into(),
        () if e.contains("NoRoom") => "as many orders as a batch of the hall takes wait for it, and none has less in it than yours: put more into it, or send it for the next".into(),
        () => e,
    }
}

/// The transaction by which the part of some deposits that is of one asset goes to its owner.
pub struct Leaving {
    pub asset: u64,
    /// The deposits that have some of it. One that has none may be gone when this runs.
    pub names: Vec<Hash>,
    pub amount: u64,
    pub salt: Root,
    /// The hall, the asset's store if it has one, and the owner's account for it.
    pub keys: Vec<Root>,
    pub tx: Root,
}

/// How the deposits `names` leave, by rising assets: money first.
pub fn leaving(e: &MarketsEnv, m: &Markets, slot: u64, signer: &[u8; 32], names: &[Hash]) -> Result<Vec<Leaving>, String> {
    let (owner, takes) = m.hall.clone().leave(e.market(), slot, names).map_err(|x| format!("the hall: {x:?}"))?;
    if owner != *signer {
        return Err("a deposit of somebody else".into());
    }
    let has = |n: &Hash, asset: u64| m.hall.entry(n).is_some_and(|x| match &x.stage {
        basket::Stage::Filled(owed) | basket::Stage::Paying(owed) => owed.iter().any(|o| o.0 == asset),
        _ => x.deposit.held(e.market()).is_some_and(|h| h.iter().any(|o| o.0 == asset)),
    });
    let one = |(asset, amount)| {
        let names: Vec<Hash> = names.iter().filter(|n| has(n, asset)).copied().collect();
        let to = holding(signer, account_number(e.market(), asset));
        let keys: Vec<Root> = std::iter::once(e.hall).chain(e.store_of(asset)).chain([to]).collect();
        let salt = short(&ticket::collect(&wide(&e.hall), &names, asset));
        Leaving { asset, names, amount, salt, tx: tx_of(&salt, &[], keys.iter().copied()), keys }
    };
    Ok(takes.into_iter().map(one).collect())
}

fn fund_salt(to: &Root) -> Root {
    short(&digest50_framed(b"solana-squared.house-gift/v1", &[&wide(to)]))
}

impl Work {
    /// The venues, or that there are none.
    fn venues_ref<'a>(&self, env: &'a Env) -> Result<(&'a MarketsEnv, &Markets), String> {
        env.markets.as_ref().zip(self.state.markets.as_ref()).ok_or("this network has no such markets".into())
    }

    fn venues<'a>(&self, env: &'a Env) -> Result<(&'a MarketsEnv, Markets), String> {
        self.venues_ref(env).map(|(e, m)| (e, m.clone()))
    }

    /// The test money for the account of `me`, once.
    pub(crate) fn gift(&self, env: &Env, me: &[u8; 32]) -> Result<Gift, String> {
        let (e, m) = self.venues_ref(env)?;
        let (from, to) = (holding(&e.house, GIFTS), holding(me, 0));
        if from == to || m.funded.contains(&to) {
            return Err("this account has had its test money".into());
        }
        let com = |k: &Root| narrow(&vk_account(self.batch.ledger(), k)?.commitment).ok_or("a commitment".to_string());
        let gives = e.gives(self.batch.ledger()).ok_or("the house has no test money left")?;
        let [lamports, tokens] = gives.map(|n| n as i64);
        let out = Moves { lamports: -lamports, asset: e.asset, amount: -tokens };
        let digest = leg_message(&env.inst, self.batch.ledger(), tx_of(&fund_salt(&to), &[], [from, to].into_iter()), from, &e.house, out)?;
        let legs = vec![leg(from, com(&from)?, -lamports, (e.asset, -tokens), Auth::Claimed), leg(to, com(&to)?, lamports, (e.asset, tokens), Auth::Claimed)];
        Ok(Gift { to, gives, legs, digest })
    }

    /// Carry out an act that does not wait for the others of its venue.
    pub(crate) fn market(&mut self, env: &Env, a: &MarketAct, paid: Option<[u8; 64]>) -> Result<Value, String> {
        let (e, mut m) = self.venues(env)?;
        let sig = |s: &str| decode_hex_exact::<64>("a signature", s);
        let told = match a {
            MarketAct::Order { .. } | MarketAct::Quote { .. } => return Err("trades run together".into()),
            MarketAct::MintRange { .. } | MarketAct::BurnRange { .. } | MarketAct::CollectRange { .. } => self.range(e, &mut m, a)?,
            MarketAct::Call {} => {
                let batch = e.batch(self.slot());
                m.called = Some(batch);
                json!({ "batch": dec(batch), "closes": dec(e.market().window(batch).ok_or("a batch")?.0) })
            }
            MarketAct::Basket { note, signer_pubkey_hex, batch, limit, lots, sell, basket, salt_hex, fee, signatures } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let t = Ticket { batch: *batch, limit: *limit, lots: *lots, sell: *sell, basket: (basket[0], basket[1]), owner, salt: decode_hex_exact("salt_hex", salt_hex)? };
                let (terms, d) = t.open(e.market()).map_err(|x| format!("an order that the hall does not take: {x:?}"))?;
                let notes = match note {
                    Some(n) if d.asset == NATIVE => Some((env.pool.as_ref().ok_or("no shielded account")?, n)),
                    Some(_) => return Err("a note pays for a purchase".into()),
                    None => None,
                };
                let payments = ticket::payments(e.market(), &d);
                if signatures.len() != if notes.is_none() { payments.len() } else { 0 } {
                    return Err("a signature for each asset that the order holds, and no other".into());
                }
                for (i, (only, asset, amount)) in payments.into_iter().enumerate() {
                    let from = notes.as_ref().map_or_else(|| holding(&owner, account_number(e.market(), asset)), |n| n.0.notes);
                    // The first of them pays the fee.
                    let fee = if i == 0 { *fee } else { 0 };
                    let keys: Vec<Root> = [from, e.hall].into_iter().chain(e.store_of(asset)).collect();
                    let salt = basket::pay_in_salt(&wide(&e.hall), &[d], only, t.nonce());
                    let opening = Opening { exits: vec![], keys };
                    let paid = Paid::Named { opening: opening.clone(), nonce: t.nonce() };
                    let action = Move::PayIn { deposits: vec![d], opened: vec![terms], only, paid };
                    let before = m.hall.clone();
                    (m.hall, _) = basket::moved(&e.hall_key, &before, &action, self.slot()).map_err(not_in)?;
                    let (n, p) = (signed(amount)?, pays(asset, -signed(amount)?, fee)?);
                    let (com, proof) = match &notes {
                        None => {
                            let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                            (com, Proof::Signed { desc: VkDesc::Signer(owner), signature: sig(&signatures[i])? })
                        }
                        Some((_, x)) => {
                            let out = amount.checked_add(fee).filter(|n| *n < LIMIT).ok_or("an amount")?;
                            self.from_note(env, x, out, salt, opening)?
                        }
                    };
                    let hall = moves(NATIVE, if asset == NATIVE { n } else { 0 });
                    let com_hall = short(&basket::commitment(&m.hall));
                    let mut legs = vec![leg(from, com, p.lamports, (p.asset, p.amount), Auth::Claimed), leg(e.hall, com_hall, hall.lamports, (NATIVE, 0), Auth::Claimed)];
                    let mut proofs = vec![proof, Proof::BasketMarket(Box::new(MarketLeg::new(e.hall_key.clone(), &before, &m.hall, action)))];
                    if let Some(k) = e.store_of(asset) {
                        legs.push(leg(k, PLAIN, 0, (asset, n), Auth::Claimed));
                        proofs.push(Proof::BasketStore(e.store(asset)));
                    }
                    self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)?;
                }
                let name = d.commitment(e.market());
                m.opened.insert(name, terms);
                // It may have taken another's place.
                let Markets { opened, hall, .. } = &mut m;
                opened.retain(|n, t| hall.waits(n, t.batch));
                json!({ "deposit": hex::encode(name), "batch": dec(*batch), "closes": dec(e.market().window(*batch).ok_or("a batch")?.0) })
            }
            MarketAct::Collect { signer_pubkey_hex, deposits, takes } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let names = deposits.iter().map(|d| decode_hex_exact("a deposit", d)).collect::<Result<Vec<Hash>, _>>()?;
                let all = leaving(e, &m, self.slot(), &owner, &names)?;
                if !all.iter().map(|l| l.asset).eq(takes.iter().map(|t| t.asset)) {
                    return Err("signatures for each asset that the deposits come to, and no other".into());
                }
                let (vk, desc) = (vk_of(&VkDesc::Signer(owner)), VkDesc::Signer(owner));
                for (l, t) in all.iter().zip(takes) {
                    let to = *l.keys.last().ok_or("no account")?;
                    // Lamports alone may have come to the address before.
                    if self.batch.ledger().get(&to).and_then(Account::as_vk).is_none() {
                        self.register(vk);
                        self.batch.create(vk, None, PLAIN, account_number(e.market(), l.asset)).map_err(why)?;
                    }
                    let com = narrow(&vk_account(self.batch.ledger(), &to)?.commitment).ok_or("a commitment")?;
                    let action = Move::Leave { names: l.names.clone(), only: Some(l.asset), signature: sig(&t.leave_hex)? };
                    let before = m.hall.clone();
                    (m.hall, _) = basket::moved(&e.hall_key, &before, &action, self.slot())?;
                    let n = signed(l.amount)?;
                    let (out, x) = (moves(NATIVE, if l.asset == NATIVE { -n } else { 0 }), moves(l.asset, n));
                    let mut legs = vec![leg(e.hall, short(&basket::commitment(&m.hall)), out.lamports, (NATIVE, 0), Auth::Claimed)];
                    let mut proofs = vec![Proof::BasketMarket(Box::new(MarketLeg::new(e.hall_key.clone(), &before, &m.hall, action)))];
                    if let Some(k) = e.store_of(l.asset) {
                        legs.push(leg(k, PLAIN, 0, (l.asset, -n), Auth::Claimed));
                        proofs.push(Proof::BasketStore(e.store(l.asset)));
                    }
                    legs.push(leg(to, com, x.lamports, (x.asset, x.amount), Auth::Claimed));
                    proofs.push(Proof::Signed { desc: desc.clone(), signature: sig(&t.to_hex)? });
                    self.run(&Transaction { salt: l.salt, legs, ..Transaction::default() }, proofs)?;
                }
                // Those that waited past their deadline.
                for n in &names {
                    m.opened.remove(n);
                }
                json!({ "takes": all.iter().map(|l| json!({ "asset": dec(l.asset), "amount": dec(l.amount) })).collect::<Vec<_>>() })
            }
            MarketAct::Fund { signer_pubkey_hex, signature_hex } => {
                let me = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let g = self.gift(env, &me)?;
                m.funded.insert(g.to);
                let signature = paid.ok_or("test money that the house did not sign for")?;
                let proofs = vec![Proof::Signed { desc: VkDesc::Signer(e.house), signature }, Proof::Signed { desc: VkDesc::Signer(me), signature: sig(signature_hex)? }];
                self.run(&Transaction { salt: fund_salt(&g.to), legs: g.legs, ..Transaction::default() }, proofs)?;
                json!({ "lamports": dec(g.gives[0]), "tokens": dec(g.gives[1]) })
            }
            MarketAct::DarkLadderPost { owner_key, signer_pubkey_hex, price, lots, salt, fee, signature_hex } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let leg_proof = DarkLadderLeg {
                    key: e.dark_ladder_key,
                    before: m.dark_ladder.clone(),
                    action: DarkLadderMove::PostBin { owner, price: *price, lots: *lots },
                    signature: None,
                };
                let (after, lamports_in, tokens_in, _) = leg_proof.step()?;
                let l_in = i64::try_from(lamports_in).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let t_in = i64::try_from(tokens_in).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let owner_lamports = (-l_in).checked_sub(signed(*fee)?).ok_or("an amount")?;
                let com = narrow(&vk_account(self.batch.ledger(), owner_key)?.commitment).ok_or("a commitment")?;
                let legs = vec![
                    leg(*owner_key, com, owner_lamports, (e.asset, -t_in), Auth::Claimed),
                    leg(e.dark_ladder, short(&vault_commitment(&after)), l_in, (e.asset, t_in), Auth::Claimed),
                ];
                let proofs = vec![
                    Proof::Signed { desc: VkDesc::Signer(owner), signature: sig(signature_hex)? },
                    Proof::DarkLadder(Box::new(leg_proof)),
                ];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, proofs)?;
                m.dark_ladder = after;
                json!({
                    "postedLots": dec(*lots),
                    "price": dec(*price),
                    "quoteDeposited": dec(lamports_in as u64),
                    "tokensDeposited": dec(tokens_in as u64),
                    "cursor": m.dark_ladder.cursor,
                    "totalLots": m.dark_ladder.book.len(),
                })
            }
            MarketAct::DarkLadderTapOut { owner_key, signer_pubkey_hex, price, salt, fee, lp_signature_hex, account_signature_hex } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let leg_proof = DarkLadderLeg {
                    key: e.dark_ladder_key,
                    before: m.dark_ladder.clone(),
                    action: DarkLadderMove::TapOut { owner, price: *price },
                    signature: Some(sig(lp_signature_hex)?),
                };
                let (after, lamports_delta, tokens_delta, _) = leg_proof.step()?;
                let l_d = i64::try_from(lamports_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let t_d = i64::try_from(tokens_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let owner_lamports = (-l_d).checked_sub(signed(*fee)?).ok_or("an amount")?;
                let com = narrow(&vk_account(self.batch.ledger(), owner_key)?.commitment).ok_or("a commitment")?;
                let legs = vec![
                    leg(e.dark_ladder, short(&vault_commitment(&after)), l_d, (e.asset, t_d), Auth::Claimed),
                    leg(*owner_key, com, owner_lamports, (e.asset, -t_d), Auth::Claimed),
                ];
                let proofs = vec![
                    Proof::DarkLadder(Box::new(leg_proof)),
                    Proof::Signed { desc: VkDesc::Signer(owner), signature: sig(account_signature_hex)? },
                ];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, proofs)?;
                m.dark_ladder = after;
                json!({
                    "quoteOut": dec((-lamports_delta) as u64),
                    "tokensOut": dec((-tokens_delta) as u64),
                    "cursor": m.dark_ladder.cursor,
                    "totalLots": m.dark_ladder.book.len(),
                })
            }
            MarketAct::DarkLadderSweep { owner_key, signer_pubkey_hex, delta_lots, max_quote, min_quote, salt, fee, signature_hex } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let leg_proof = DarkLadderLeg {
                    key: e.dark_ladder_key,
                    before: m.dark_ladder.clone(),
                    action: DarkLadderMove::Sweep { delta_lots: *delta_lots },
                    signature: None,
                };
                let (after, lamports_delta, tokens_delta, clear_res) = leg_proof.step()?;
                let clear = clear_res.ok_or("dark ladder sweep produced no result")?;
                if lamports_delta > 0 && max_quote.is_some_and(|cap| lamports_delta as u64 > cap) {
                    return Err("dark ladder sweep quote exceeds max_quote".into());
                }
                if lamports_delta < 0 && min_quote.is_some_and(|floor| (-lamports_delta) as u64 > 0 && ((-lamports_delta) as u64) < floor) {
                    return Err("dark ladder sweep payout below min_quote".into());
                }
                let l_d = i64::try_from(lamports_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let t_d = i64::try_from(tokens_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
                let owner_lamports = (-l_d).checked_sub(signed(*fee)?).ok_or("an amount")?;
                let com = narrow(&vk_account(self.batch.ledger(), owner_key)?.commitment).ok_or("a commitment")?;
                let legs = vec![
                    leg(*owner_key, com, owner_lamports, (e.asset, -t_d), Auth::Claimed),
                    leg(e.dark_ladder, short(&vault_commitment(&after)), l_d, (e.asset, t_d), Auth::Claimed),
                ];
                let proofs = vec![
                    Proof::Signed { desc: VkDesc::Signer(owner), signature: sig(signature_hex)? },
                    Proof::DarkLadder(Box::new(leg_proof)),
                ];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, proofs)?;
                m.dark_ladder = after;
                m.dark_ladder_last = Some((self.state.seq, clear));
                json!({
                    "cursorBefore": clear.cursor_before,
                    "cursorAfter": clear.cursor_after,
                    "netBaseOut": clear.net_base_out.to_string(),
                    "netQuoteIntoVault": clear.net_quote_into_vault.to_string(),
                    "boundaryPrice": dec(clear.cert.boundary_price),
                    "cost": dec(clear.cert.cost),
                    "discount": dec(clear.cert.discount),
                    "certValid": clear.cert.verify(&m.dark_ladder.book),
                })
            }
            MarketAct::RootBookOrder { owner_hex, lots, cash_amount, cash_salt_hex, good_amounts, good_salts_hex } => {
                let owner: Hash = decode_hex_exact("owner_hex", owner_hex)?;
                let cash_salt: [u8; 24] = decode_hex_exact("cash_salt_hex", cash_salt_hex)?;
                let terms = e.root_book.escrow_terms(lots).map_err(|err| format!("root book order: {err:?}"))?;
                if m.root_orders.len() >= MAX_ROOT_ORDERS {
                    return Err("the root book is full".into());
                }
                if good_salts_hex.len() != e.root_book.goods() {
                    return Err("one salt per good required".into());
                }
                let good_salts = good_salts_hex.iter().map(|h| decode_hex_exact("good_salts_hex", h)).collect::<Result<_, _>>()?;
                let mut used = m.root_orders.iter().flat_map(RootBookOrderRecord::commitments).collect();
                let mut total = m.root_orders.iter().flat_map(|o| &o.lots).copied().sum();
                let order = RootBookOrderRecord {
                    owner, lots: lots.clone(), cash_amount: *cash_amount, cash_salt,
                    good_amounts: good_amounts.clone(), good_salts, cash_escrow_cm: [0; 32], good_escrow_cms: vec![],
                }.checked(&e.root_book, &mut used, &mut total)?;
                let (cash_escrow_cm, good_escrow_cms) = (order.cash_escrow_cm, order.good_escrow_cms.clone());
                m.root_orders.push(order);
                json!({
                    "indicative": true,
                    "queued": m.root_orders.len(),
                    "appTag": hex::encode(terms.app_tag),
                    "requiredCash": dec(terms.cash),
                    "requiredGoods": terms.goods.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
                    "cashEscrowCm": hex::encode(cash_escrow_cm),
                    "goodEscrowCms": good_escrow_cms.iter().map(hex::encode).collect::<Vec<_>>(),
                })
            }
            MarketAct::RootBookClear { scale, search_budget } => {
                if m.root_orders.is_empty() {
                    return Err("no root-book orders queued to clear".into());
                }
                let clear_scale = scale.unwrap_or(100);
                if clear_scale == 0 {
                    return Err("root book price scale must be positive".into());
                }
                let budget = search_budget.unwrap_or(MAX_ROOT_SEARCH);
                if !(1..=MAX_ROOT_SEARCH).contains(&budget) {
                    return Err("root book search budget must be between 1 and 4096".into());
                }
                let seed = env.seed(b"root-book", &[&self.state.ledger.commitment(), &self.state.seq.to_le_bytes()]);
                let deal = FlowKeyDeal::deal_seeded(seed, 3, 2, self.state.seq, 0).map_err(|err| format!("root book key deal: {err:?}"))?;
                let key = &deal.epoch_key;
                let mut admitted = Vec::with_capacity(m.root_orders.len());
                let mut live_escrows = BTreeSet::new();
                let mut openings = Vec::with_capacity(m.root_orders.len());
                for (idx, o) in m.root_orders.iter().enumerate() {
                    let (cash_note, good_notes) = o.notes(&e.root_book)?;
                    live_escrows.extend(o.commitments());
                    let coins = env.seed(b"root-order", &[&seed, &(idx as u64).to_le_bytes()]);
                    let (ct, witness) = e
                        .root_book
                        .encrypt(key, &o.lots, cash_note, good_notes.clone(), &coins)
                        .map_err(|err| format!("root book encrypt {idx}: {err:?}"))?;
                    let ord = e.root_book.admit(key, ct, &witness).map_err(|err| format!("root book admit {idx}: {err:?}"))?;
                    admitted.push(ord);
                    let mut output_salts = Vec::with_capacity(1 + e.root_book.goods());
                    for k in 0..(1 + e.root_book.goods()) {
                        let s = env.seed(b"root-out", &[&seed, &(idx as u64).to_le_bytes(), &(k as u64).to_le_bytes()]);
                        output_salts.push(s[..24].try_into().expect("24 bytes"));
                    }
                    openings.push(RootOrderSettlementOpening {
                        owner: o.owner,
                        lots: o.lots.clone(),
                        cash_escrow: cash_note,
                        good_escrows: good_notes,
                        output_salts,
                    });
                }
                let batch = e.root_book.batch(key, admitted, &live_escrows).map_err(|err| format!("root book batch: {err:?}"))?;
                let shares: Vec<_> = deal
                    .seat_secrets
                    .iter()
                    .map(|s| s.partial_decrypt(batch.aggregate(), self.state.seq))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|err| format!("root book share: {err:?}"))?;
                let (price, fills) = e.root_book.clear(key, &batch, self.state.seq, &shares, clear_scale, budget)?;
                e.root_book
                    .verify_clearing(key, &batch, self.state.seq, &shares, clear_scale, &price, &fills)
                    .map_err(|err| format!("root book verify clearing: {err:?}"))?;
                let outputs = e
                    .root_book
                    .verify_settlement_escrows(&batch, &price, &fills, &openings)
                    .map_err(|err| format!("root book settlement escrows: {err:?}"))?;
                let order_count = m.root_orders.len();
                m.root_orders.clear();
                let rec = RootBookClearingRecord {
                    seq: self.state.seq,
                    orders: order_count,
                    prices_num: price.num.clone(),
                    prices_denom: price.denom,
                    fills: fills.clone(),
                };
                m.root_last = Some(rec.clone());
                json!({
                    "indicative": true,
                    "seq": dec(rec.seq),
                    "orders": rec.orders,
                    "pricesNum": rec.prices_num.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
                    "pricesDenom": dec(rec.prices_denom),
                    "fills": rec.fills.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
                    "outputNotes": outputs.iter().map(Vec::len).sum::<usize>(),
                })
            }
            MarketAct::Claims { of } => self.claims(env, e, &mut m, of)?,
        };
        self.state.markets = Some(m);
        Ok(told)
    }

    /// Resolve each batch of the hall whose window is over and that somebody waits for, and those of the markets of claims, and end the markets whose number is known. Everybody who makes the batch makes the same.
    pub(crate) fn resolve(&mut self, env: &Env) -> Result<usize, String> {
        let Ok((e, mut m)) = self.venues(env) else { return Ok(0) };
        let slot = self.slot();
        let due: BTreeSet<u64> = m.opened.values().map(|t| t.batch).filter(|b| e.market().window(*b).is_some_and(|(closes, dead)| closes <= slot && slot < dead)).collect();
        for b in &due {
            let opened = m.opened.iter().filter(|(_, t)| t.batch == *b).map(|(n, t)| (*n, *t)).collect();
            let r = m.hall.clear(e.market(), *b, &opened).map_err(|x| format!("the hall's batch {b}: {x:?}"))?;
            let action = Move::Resolve { resolution: r.clone(), certificate: None };
            let before = m.hall.clone();
            let (after, crosses) = basket::moved(&e.hall_key, &before, &action, slot)?;
            if !crosses.is_empty() {
                return Err("a hall without a venue moves nothing when it is resolved".into());
            }
            let legs = vec![leg(e.hall, short(&basket::commitment(&after)), 0, (NATIVE, 0), Auth::Claimed)];
            let proof = Proof::BasketMarket(Box::new(MarketLeg::new(e.hall_key.clone(), &before, &after, action)));
            m.hall = after;
            m.opened.retain(|_, t| t.batch != *b);
            m.resolved.insert(0, Resolved { seq: self.state.seq, of: r });
            m.resolved.truncate(TOLD);
            self.run(&Transaction { salt: [*b, HALL_SALT, 0, 0], legs, ..Transaction::default() }, vec![proof])?;
        }
        // A batch that is over is resolved before its market ends, and what is stranded in a market is burned as soon as it has ended.
        let of_claims = self.clear_claims(&mut m)? + self.settle_claims(env, &mut m)? + self.burn_claims(&mut m)?;
        self.state.markets = Some(m);
        Ok(due.len() + of_claims)
    }
}

// --- Trades with the pool and the books ---

#[derive(Clone, Copy, Debug)]
enum What {
    Take(Order, Option<u128>),
    Quote(MakerOrder),
}

/// An order or a quote that waits for the others of its venue.
#[derive(Clone, Debug)]
pub(crate) struct Trade {
    pub(crate) item: usize,
    venue: Root,
    owner: Root,
    signer: [u8; 32],
    what: What,
    signature: [u8; 64],
}

impl Trade {
    /// The largest amounts that the owner's account has to have: lamports and tokens.
    fn needs(&self) -> Option<[u64; 2]> {
        Some(match &self.what {
            What::Take(o, _) if o.ask.sell => [o.fee, o.ask.amount],
            What::Take(o, _) => [o.ask.amount.checked_add(o.fee)?, 0],
            What::Quote(q) => {
                let s = Slot { price: q.quote.price, qty: q.quote.qty, ask: q.quote.ask, ..Slot::default() };
                let [lamports, tokens] = s.holds().map(|n| u64::try_from(n).ok());
                [lamports?.checked_add(q.fee)?, tokens?]
            }
        })
    }

    pub(crate) fn read(env: &Env, w: &Work, item: usize, mine: usize, a: &MarketAct) -> Result<Self, String> {
        let (e, m) = w.venues_ref(env)?;
        let mut quoted = None;
        let l = w.batch.ledger();
        let known = |venue: &Root| if *venue == e.clmm || m.books.contains_key(venue) { Ok(()) } else { Err("no such venue") };
        let (venue, owner, signer, what, signature, until) = match a {
            MarketAct::Order { venue, owner_key, signer_pubkey_hex, sell, amount, least, limit, fee, until, signature_hex } => {
                known(venue)?;
                let limit = limit.as_deref().map(|p| p.parse::<u128>().map_err(|_| "a price")).transpose()?;
                if *venue != e.clmm && limit.is_some_and(|p| p >= u128::from(LIMIT)) {
                    return Err("a price".into());
                }
                let o = Order { pool: wide(venue), asset: e.asset, ask: Ask { sell: *sell, amount: *amount, least: *least }, fee: *fee, until: *until };
                (venue, owner_key, signer_pubkey_hex, What::Take(o, limit), signature_hex, *until)
            }
            MarketAct::Quote { book, owner_key, signer_pubkey_hex, slot, ask, price, qty, fee, until, signature_hex } => {
                let b = m.quoted(e, l, book, owner_key, *qty != 0)?.1;
                let maker = b.key.maker(&wide(owner_key)).ok_or("the book has another maker")?;
                quoted = Some(b);
                let quote = Quote { slot: *slot, ask: *ask, price: *price, qty: *qty };
                (book, owner_key, signer_pubkey_hex, What::Quote(MakerOrder { book: wide(book), asset: e.asset, maker, quote, fee: *fee, until: *until }), signature_hex, *until)
            }
            _ => return Err("not a trade".into()),
        };
        let t = Trade { item, venue: *venue, owner: *owner, signer: decode_hex_exact("signer_pubkey_hex", signer)?, what, signature: decode_hex_exact("signature_hex", signature)? };
        let v = vk_account(l, owner)?;
        let digest = match &t.what {
            What::Take(o, None) => o.signed_digest(&env.inst, owner, v.nonce),
            What::Take(o, Some(p)) => o.signed_limited_digest(&env.inst, owner, v.nonce, *p),
            What::Quote(q) => q.signed_digest(&env.inst, owner, v.nonce),
        };
        if v.vk != wide(&vk_of(&VkDesc::Signer(t.signer))) || !signed_by(&t.signer, &digest, &t.signature) {
            return Err("the owner's signature of an order".into());
        }
        if l.slot > until {
            return Err("an order past its last slot".into());
        }
        if mine >= MOST_ORDERS {
            return Err("this batch has all the orders it can: send it for the next".into());
        }
        let [lamports, tokens] = t.needs().ok_or("an amount")?;
        if net(&v.port, NATIVE) < i128::from(lamports) || net(&v.port, e.asset) < i128::from(tokens) {
            return Err("more than the account has".into());
        }
        // Whether a lane takes it. What it is paid is known when the others are there.
        let alone = match (&t.what, quoted.as_ref().or_else(|| m.books.get(venue))) {
            (What::Take(o, p), None) => m.clmm.replay(&e.clmm_key, &[ClmmOrder { ask: o.ask, limit: *p }]).is_some(),
            (what, Some(b)) => fission_lob::replay(&b.key, &b.book, &[op(what)?]).is_some(),
            _ => false,
        };
        if alone { Ok(t) } else { Err("an order the venue has no lane for".into()) }
    }

    pub(crate) fn venue(&self) -> Root {
        self.venue
    }
}

fn op(w: &What) -> Result<LobOp, String> {
    Ok(match w {
        What::Take(o, p) => LobOp::Take { ask: o.ask, limit: p.map(|p| u64::try_from(p).map_err(|_| "a price")).transpose()? },
        What::Quote(q) => LobOp::Quote { maker: q.maker, quote: q.quote },
    })
}

/// How long one venue's proof took, and of how much.
fn measured(orders: usize, lanes: usize, since: Instant, proof: &SemVmZkProof) -> Value {
    json!({ "orders": orders, "lanes": lanes, "micros": since.elapsed().as_micros() as u64, "bytes": proof.to_bytes().len() })
}

/// The trades with one venue as one transaction, in which its account moves once: what to tell each of them, by its item.
pub(crate) fn trade(env: &Env, w: &mut Work, venue: Root, trades: &[Trade], prove: bool) -> Result<Vec<(usize, Value)>, String> {
    let (e, mut m) = w.venues(env)?;
    let seed = env.seed(b"venue", &[&w.state.ledger.commitment(), &w.state.seq.to_le_bytes(), &wide(&venue)]);
    let (since, n) = (Instant::now(), trades.len());
    let (commitment, gained, answers, proof, took) = if venue == e.clmm {
        let orders = trades.iter().map(|t| match &t.what {
            What::Take(o, p) => Ok(ClmmOrder { ask: o.ask, limit: *p }),
            What::Quote(_) => Err("a pool has no makers".to_string()),
        });
        let orders = orders.collect::<Result<Vec<_>, _>>()?;
        let (after, o, l) = if prove {
            let (after, o, l) = m.clmm.prove(&e.clmm_key, &orders, env.profile(), seed).map_err(why)?;
            (after, o, Some(l))
        } else {
            let (after, o) = m.clmm.run(&e.clmm_key, &orders).map_err(why)?;
            (after, o, None)
        };
        let took = l.as_ref().map(|l| measured(n, o.steps, since, &l.proof.proof));
        m.clmm = after;
        (m.clmm.commitment(), o.gained, o.paid.into_iter().map(Answer::Paid).collect(), l.map(|l| Proof::FissionedClmm(Box::new(l))), took)
    } else {
        if let (false, Some(t)) = (m.books.contains_key(&venue), trades.first()) {
            let (number, b) = m.quoted(e, w.batch.ledger(), &venue, &t.owner, true)?;
            let vk = vk_of(&VkDesc::FissionedOrderbook(b.key.clone()));
            if w.batch.ledger().get(&venue).and_then(Account::as_vk).is_none() {
                w.register(vk);
                w.batch.create(vk, None, Orderbook::EMPTY.commitment(), number.unwrap_or(0)).map_err(why)?;
            }
            m.books.insert(venue, b);
        }
        let b = m.books.get_mut(&venue).ok_or("no such venue")?;
        let ops = trades.iter().map(|t| op(&t.what)).collect::<Result<Vec<_>, _>>()?;
        let (o, l) = if prove {
            let (o, l) = fission_lob::prove(&b.key, &b.book, &ops, env.profile(), seed).map_err(why)?;
            (o, Some(l))
        } else {
            (fission_lob::run(&b.key, &b.book, &ops).map_err(why)?.0, None)
        };
        let took = l.as_ref().map(|l| measured(n, o.steps, since, &l.proof));
        b.book = o.after;
        (b.book.commitment(), o.gained, o.answers, l.map(|l| Proof::FissionedOrderbook(Box::new(l))), took)
    };
    let mut legs = vec![leg(venue, commitment, gained[0], (e.asset, gained[1]), Auth::Claimed)];
    let (mut proofs, mut fee, mut told): (Vec<Proof>, u64, Vec<_>) = (proof.into_iter().collect(), 0, vec![]);
    for (t, a) in trades.iter().zip(answers) {
        let com = narrow(&vk_account(w.batch.ledger(), &t.owner)?.commitment).ok_or("a commitment")?;
        let (moved, pays, proof, say) = match (&t.what, a) {
            (What::Take(o, p), Answer::Paid(paid)) => {
                let f = Filled { signer: t.signer, order: *o, signature: t.signature, paid };
                let proof = match p {
                    Some(limit) => Proof::Limited(Box::new(Limited { filled: f, limit: *limit })),
                    None => Proof::Filled(Box::new(f)),
                };
                (o.moves(paid), o.fee, proof, json!({ "paid": dec(paid), "filled": paid != 0, "proof": took }))
            }
            (What::Quote(q), Answer::Moved(gained)) => {
                let m = MakerFilled { signer: t.signer, order: *q, signature: t.signature, gained };
                (q.moves(gained), q.fee, Proof::LobMaker(Box::new(m)), json!({ "gained": gained.map(|n| n.to_string()), "filled": gained != [0; 2], "proof": took }))
            }
            _ => return Err("an answer of another kind of operation".into()),
        };
        let moved = moved.ok_or("an amount")?;
        legs.push(leg(t.owner, com, moved[0], (e.asset, moved[1]), Auth::Claimed));
        proofs.push(proof);
        fee = fee.checked_add(pays).ok_or("an amount")?;
        told.push((t.item, say));
    }
    let salt = [w.state.seq, VENUE_SALT, venue[0], venue[1]];
    m.books.retain(|k, b| *k == e.book || b.book.slots != Orderbook::EMPTY.slots);
    w.state.markets = Some(m);
    w.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)?;
    Ok(told)
}

// --- The house ---

/// What the house offers in each batch of the hall: whether it sells, the basket, the limit's level, and the lots. It never trades with itself.
const QUOTES: [(bool, [u8; 2], u64, u64); 7] =
    [(true, [0, 0], 40, 20), (true, [1, 1], 20, 20), (true, [2, 2], 10, 20), (false, [0, 0], 36, 20), (false, [1, 1], 17, 20), (false, [2, 2], 8, 20), (false, [0, 2], 63, 5)];

fn quotes(e: &MarketsEnv, batch: u64) -> Vec<Ticket> {
    let fit = QUOTES.iter().enumerate().filter(|(_, q)| usize::from(q.1[1]) < e.goods.len());
    fit.map(|(i, (sell, b, limit, lots))| {
        let salt = digest50_framed(b"solana-squared.house-quote/v1", &[&batch.to_le_bytes(), &[i as u8]]);
        Ticket { batch, limit: *limit, lots: *lots, sell: *sell, basket: (b[0], b[1]), owner: e.house, salt: salt[..24].try_into().expect("24 bytes") }
    })
    .collect()
}

/// The trace bits of what a sealed order holds, when it may run in `slot`: an order of the hall in the last slot of its batch's window. A note pays for none: the
/// pool's gate looks at spends before they are in a batch, and nobody could show it this one.
pub fn sealed_bits(env: &Env, a: &MarketAct, slot: u64) -> Result<u64, String> {
    let MarketAct::Basket { note: None, batch, sell, basket, .. } = a else { return Err("not an order of the hall that an account pays for".into()) };
    let e = env.markets.as_ref().ok_or("this network has no such markets")?;
    if e.market().window(*batch).is_none_or(|(closes, _)| slot.checked_add(1) != Some(closes)) {
        return Err("a sealed order that opened before its batch of the hall closed, or after".into());
    }
    // One account and the hall, or for each good that is sold one, the hall and the good's store.
    let goods = usize::from(basket[1].checked_sub(basket[0]).ok_or("a basket")?) + 1;
    Ok(if *sell { goods as u64 * transfer_bits(3, 0) } else { transfer_bits(2, 0) })
}

/// What every sealed order of the hall asks for, so that this says nothing of it: the bits of one that sells all goods.
pub fn most_sealed_bits(e: &MarketsEnv) -> u64 {
    e.goods.len() as u64 * transfer_bits(3, 0)
}

/// The transactions that pay for the order `t`, whose deposit is `d`, from accounts of `owner` and without a fee: each with the account and what leaves it.
pub fn payments(e: &MarketsEnv, t: &Ticket, d: &Deposit, owner: &[u8; 32]) -> Vec<(Root, Root, Moves)> {
    let one = |(only, asset, amount): (Option<u64>, u64, u64)| {
        let from = holding(owner, account_number(e.market(), asset));
        let keys = [from, e.hall].into_iter().chain(e.store_of(asset));
        (tx_of(&basket::pay_in_salt(&wide(&e.hall), &[*d], only, t.nonce()), &[], keys), from, moves(asset, -(amount as i64)))
    };
    ticket::payments(e.market(), d).into_iter().map(one).collect()
}

/// What the house does next in the batch that `w` is, if anything: take out what its orders came to, or answer an order of somebody else. `sealed`: an order waits
/// for this batch that nobody can read, which may be one of the hall when the window ends here.
pub(crate) fn house_next(env: &Env, w: &Work, sealed: bool) -> Option<MarketAct> {
    let key: &SigningKey = env.house.as_ref()?;
    let (e, m) = w.venues_ref(env).ok()?;
    let l = w.batch.ledger();
    let batch = e.batch(l.slot);
    let theirs = m.opened.values().any(|t| t.owner != e.house && t.batch == batch);
    let last = e.market().window(batch).is_some_and(|(closes, _)| l.slot + 1 == closes);
    if !theirs && !(sealed && last) {
        return None;
    }
    let sign = |tx: Root, k: Root, m: Moves| leg_message(&env.inst, l, tx, k, &e.house, m).ok().map(|d| hex::encode(key.sign(&d).to_bytes()));
    let signer_pubkey_hex = hex::encode(e.house);
    let over = |x: &basket::Entry| x.stage != basket::Stage::Waiting || e.market().window(x.deposit.batch).is_some_and(|(_, dead)| l.slot >= dead);
    let done: Vec<Hash> = m.hall.entries().filter(|(_, x)| x.deposit.owner == e.house && over(x)).map(|(n, _)| *n).take(64).collect();
    if !done.is_empty() {
        let take = |g: Leaving| {
            let d = ticket::leave(&wide(&env.inst), &wide(&e.hall), &wide(&g.tx), &g.names, Some(g.asset));
            Some(Take { asset: g.asset, leave_hex: hex::encode(key.sign(&d).to_bytes()), to_hex: sign(g.tx, *g.keys.last()?, moves(g.asset, g.amount as i64))? })
        };
        let takes = leaving(e, m, l.slot, &e.house, &done).ok()?.into_iter().map(take).collect::<Option<_>>()?;
        return Some(MarketAct::Collect { signer_pubkey_hex, deposits: done.iter().map(hex::encode).collect(), takes });
    }
    let t = quotes(e, batch).into_iter().find(|t| t.open(e.market()).is_ok_and(|(_, d)| !m.opened.contains_key(&d.commitment(e.market()))))?;
    let (_, d) = t.open(e.market()).ok()?;
    let signatures = payments(e, &t, &d, &e.house).into_iter().map(|(tx, from, m)| sign(tx, from, m)).collect::<Option<_>>()?;
    let (basket, salt_hex) = ([t.basket.0, t.basket.1], hex::encode(t.salt));
    Some(MarketAct::Basket { note: None, signer_pubkey_hex, batch, limit: t.limit, lots: t.lots, sell: t.sell, basket, salt_hex, fee: 0, signatures })
}

// --- What a node tells of them ---

fn resolution_json(e: &MarketsEnv, r: &Resolved) -> Value {
    // Lots of each good of an order's basket that it sold, nobody took, and it has back.
    let back = shared_back(&r.of.sales(), &r.of.left, r.of.sets).unwrap_or_default();
    let order = |(i, l): (usize, &Listed)| {
        json!({ "back": back.get(i).into_iter().flatten().map(|n| dec(*n)).collect::<Vec<_>>(),
             "deposit": hex::encode(l.deposit), "sell": l.terms.sell, "basket": [l.terms.basket.0, l.terms.basket.1], "limit": dec(e.market().table[l.terms.limit as usize]),
            "lots": dec(l.terms.lots), "fill": dec(l.fill), "house": l.terms.owner == e.house, "owner": hex::encode(l.terms.owner) })
    };
    json!({
        "seq": dec(r.seq), "batch": dec(r.of.batch), "prices": r.of.prices.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "orders": r.of.listed.iter().enumerate().map(order).collect::<Vec<_>>(),
        // The arcs that show that no lower prices clear: a wallet checks them itself.
        "least": r.of.least.iter().map(|a| { let (kind, at) = arc(a); json!([kind, at]) }).collect::<Vec<_>>(),
    })
}

/// Route a residual Hint-MLWE `FlowCurve` excess-demand [`Ask`] against resting `DarkLadder`
/// liquidity, returning `(after_vault, venue_paid, surplus_fee, dark_ladder_leg, clear_result)`
/// when resting ladder bins satisfy `ask.least` with exact vault backing and `PrefixOptimalCert`.
pub(crate) fn clear_dark_ladder_for_flow_ask(
    e: &MarketsEnv,
    vault: &DarkLadderVault,
    ask: Ask,
) -> Option<(DarkLadderVault, u64, u64, DarkLadderLeg, LadderFlowClearResult)> {
    let lot_size = e.dark_ladder_key.lot_size;
    if lot_size == 0 || ask.amount == 0 || !vault.is_backed() {
        return None;
    }
    if ask.sell {
        if ask.amount % lot_size != 0 {
            return None;
        }
        let lots = usize::try_from(ask.amount / lot_size).ok()?;
        if lots == 0 || lots > vault.cursor {
            return None;
        }
        let dl_leg = DarkLadderLeg {
            key: e.dark_ladder_key,
            before: vault.clone(),
            action: DarkLadderMove::Sweep { delta_lots: -(lots as i64) },
            signature: None,
        };
        let (after, lamports_delta, tokens_delta, Some(res)) = dl_leg.step().ok()? else {
            return None;
        };
        let paid = u64::try_from(-lamports_delta).ok()?;
        if paid < ask.least || tokens_delta != i128::from(ask.amount) {
            return None;
        }
        Some((after, paid, 0, dl_leg, res))
    } else {
        let mut lots = 0usize;
        let mut spent = 0u64;
        for lot in &vault.book[vault.cursor..] {
            let next = spent.checked_add(lot.price)?;
            if next > ask.amount {
                break;
            }
            spent = next;
            lots += 1;
        }
        if lots == 0 {
            return None;
        }
        let paid_tokens = (lots as u64).checked_mul(lot_size)?;
        if paid_tokens < ask.least {
            return None;
        }
        let dl_leg = DarkLadderLeg {
            key: e.dark_ladder_key,
            before: vault.clone(),
            action: DarkLadderMove::Sweep { delta_lots: lots as i64 },
            signature: None,
        };
        let (after, lamports_delta, tokens_delta, Some(res)) = dl_leg.step().ok()? else {
            return None;
        };
        let cost = u64::try_from(lamports_delta).ok()?;
        let surplus_fee = ask.amount.checked_sub(cost)?;
        if tokens_delta != -i128::from(paid_tokens) {
            return None;
        }
        Some((after, paid_tokens, surplus_fee, dl_leg, res))
    }
}

/// The self-funding venue that pays most for `ask`, the order of `goods` against lamports that a batch of a flow curve's orders leaves, and how it fills it
/// ([`panzk_zkvm::solana_squared::autopoietic_venue::AutopoieticVenue::flow_fill`]: out of its ladder, or out of its dealer's book). Only a venue whose account in `ledger` is
/// as its public book here says is asked, so the leg that shows the fill is one that the ledger takes. Where two pay alike it is the one with the lesser address: whoever makes a
/// batch and whoever checks it find the same. `None`: no venue fills it.
pub(crate) fn venue_for_flow_ask(m: &Markets, ledger: &Ledger, slot: u64, goods: u64, ask: &Ask) -> Option<(Root, FlowFill)> {
    let is_open = |home: &Root, open: &AutopoieticLeg| {
        let (book, terms) = (wide(&short(&open.before.commitment())), wide(&short(&open.key.digest())));
        ledger.get(home).and_then(Account::as_vk).is_some_and(|v| v.commitment == book && v.vk == terms)
    };
    let fills = m.venues.iter().filter(|(home, open)| is_open(home, open)).filter_map(|(home, open)| Some((*home, open.before.flow_fill(&open.key, slot, goods, ask)?)));
    fills.fold(None, |best: Option<(Root, FlowFill)>, next| match best {
        Some(b) if b.1.paid >= next.1.paid => Some(b),
        _ => Some(next),
    })
}

/// Aggregated `DarkLadder` depth view (preserving tap-out-only observation by never exposing owner paths).
pub fn dark_ladder_view(e: &MarketsEnv, v: &DarkLadderVault, last: Option<&(u64, LadderFlowClearResult)>) -> Value {
    let mut bins: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
    for (pos, lot) in v.book.iter().enumerate() {
        let entry = bins.entry(lot.price).or_insert((0, 0));
        if pos < v.cursor {
            entry.0 += 1;
        } else {
            entry.1 += 1;
        }
    }
    let bins_json: Vec<Value> = bins
        .into_iter()
        .map(|(price, (filled, open))| {
            json!({
                "price": dec(price),
                "filledLots": dec(filled),
                "openLots": dec(open),
                "totalLots": dec(filled + open),
            })
        })
        .collect();
    let boundary_price = v.prefix_optimal_cert(None).ok().map(|c| c.boundary_price).unwrap_or(0);
    let last_json = last.map(|(seq, r)| {
        json!({
            "seq": dec(*seq),
            "cursorBefore": r.cursor_before,
            "cursorAfter": r.cursor_after,
            "netBaseOut": r.net_base_out.to_string(),
            "netQuoteIntoVault": r.net_quote_into_vault.to_string(),
            "boundaryPrice": dec(r.cert.boundary_price),
            "cost": dec(r.cert.cost),
            "discount": dec(r.cert.discount),
            "certValid": r.cert.verify(&v.book),
        })
    });
    json!({
        "address": hex::encode(address_of(&e.dark_ladder)),
        "asset": dec(e.dark_ladder_key.asset),
        "lotSize": dec(e.dark_ladder_key.lot_size),
        "cursor": v.cursor,
        "totalLots": v.book.len(),
        "baseLots": dec(v.base_x),
        "quoteLamports": dec(v.quote_y),
        "backed": v.is_backed(),
        "boundaryPrice": dec(boundary_price),
        "bins": bins_json,
        "lastClear": last_json,
    })
}

/// The venues as a page shows them. Null: this network has none.
pub fn view(env: &Env, state: &crate::book::DeskState) -> Value {
    let Some((e, m)) = env.markets.as_ref().zip(state.markets.as_ref()) else { return Value::Null };
    let at = |k: &Root| hex::encode(address_of(k));
    let pool = |p: &Pool| json!({ "lamports": dec(p.lamports), "tokens": dec(p.tokens) });
    let books: Vec<Value> = m
        .books
        .iter()
        .map(|(k, b)| {
            let slots = b.book.slots.iter().map(|s| json!({ "maker": s.maker, "ask": s.ask, "price": dec(s.price), "qty": dec(s.qty), "owed": dec(s.owed), "seq": dec(s.seq) }));
            json!({ "address": at(k), "house": *k == e.book, "makers": b.key.makers.iter().map(|x| hex::encode(&x[..32])).collect::<Vec<_>>(), "slots": slots.collect::<Vec<_>>() })
        })
        .collect();
    let (next, gives) = (state.ledger.slot + 1, e.gives(&state.ledger).unwrap_or_default());
    let (batch, market) = (e.batch(next), e.market());
    let order = |(n, t): (&Hash, &Opened)| {
        json!({ "deposit": hex::encode(n), "batch": dec(t.batch), "sell": t.sell, "basket": [t.basket.0, t.basket.1], "limit": dec(market.table[t.limit as usize]), "lots": dec(t.lots),
            "owner": hex::encode(t.owner), "house": t.owner == e.house })
    };
    let ended = m.hall.entries().filter(|(_, x)| x.stage != basket::Stage::Waiting && x.deposit.owner != e.house).map(|(n, x)| {
        let takes = if let basket::Stage::Filled(owed) = &x.stage { owed.clone() } else { x.deposit.held(market).unwrap_or_default() };
        json!({ "deposit": hex::encode(n), "batch": dec(x.deposit.batch), "owner": hex::encode(x.deposit.owner), "takes": takes.iter().map(|(a, n)| json!({ "asset": dec(*a), "amount": dec(*n) })).collect::<Vec<_>>() })
    });
    json!({
        "slot": dec(state.ledger.slot), "asset": dec(e.asset), "house": hex::encode(e.house), "feeParts": dec(e.terms.fee.parts),
        "gives": { "lamports": dec(gives[0]), "tokens": dec(gives[1]), "to": m.funded.iter().map(|k| at(k)).collect::<Vec<_>>() },
        "clmm": {
            "address": at(&e.clmm), "reserves": pool(&m.clmm.pool.reserves), "sqrtPrice": m.clmm.pool.sqrt_price.to_string(), "liquidity": dec(m.clmm.pool.liquidity), "tick": m.clmm.pool.tick,
            "ticks": m.clmm.pool.ticks.iter().map(|t| json!({ "sqrtPrice": t.sqrt_price.to_string(), "net": t.net.to_string() })).collect::<Vec<_>>(),
            "ranges": ranges::view(e, &m.clmm),
        },
        "books": books,
        "hall": {
            "address": at(&e.hall), "stores": e.stores.iter().map(at).collect::<Vec<_>>(),
            "market": { "goods": e.goods.iter().map(|g| json!({ "asset": dec(g.asset), "name": g.name })).collect::<Vec<_>>(), "level": dec(market.table[1]), "levels": market.table.len(),
                "most": dec(market.shape.max_quantity()), "start": dec(market.start), "open": dec(market.open), "clear": dec(market.clear) },
            "batch": dec(batch), "closes": dec(market.window(batch).map_or(0, |w| w.0)),
            "quotes": quotes(e, batch).iter().map(|t| json!({ "sell": t.sell, "basket": [t.basket.0, t.basket.1], "limit": dec(market.table[t.limit as usize]), "lots": dec(t.lots) })).collect::<Vec<_>>(),
            "waiting": m.opened.iter().map(order).collect::<Vec<_>>(), "ended": ended.collect::<Vec<_>>(),
            "resolved": m.resolved.iter().map(|r| resolution_json(e, r)).collect::<Vec<_>>(),
        },
        "claims": claims::view(env, m, next),
        "autopoieticVenues": m.venues.iter().map(|entry| gauge::summary(env, &state.ledger, entry)).collect::<Vec<_>>(),
        "darkLadder": dark_ladder_view(e, &m.dark_ladder, m.dark_ladder_last.as_ref()),
        // The flow curve of the public pool: its last clearing with what that took, what its venue's reserve holds, and the pool's own fees so far.
        "flowCurve": {
            "cleared": state.cleared.as_ref().and_then(|c| c.flow_curve.as_ref()).map(crate::book::FlowClearedSummary::view),
            "reserve": state.notes.as_ref().map(|n| n.reserve().map(dec)),
            "poolFees": state.pool.map(|p| dec(p.fees)), "poolWithheld": state.pool.map(|p| dec(p.withheld)),
        },
        "polytopeCovers": m.polytope_covers.iter().map(claims::PolytopeCoverRecord::view).collect::<Vec<_>>(),
        "rootBook": {
            "indicative": true,
            "venue": hex::encode(e.root_book.venue()),
            "cash": hex::encode(e.root_book.cash()),
            "assets": e.root_book.assets().iter().map(hex::encode).collect::<Vec<_>>(),
            "channels": e.root_book.channels().len(),
            "tiers": e.root_book.tiers(),
            "queuedOrders": m.root_orders.len(),
            "lastClear": m.root_last.as_ref().map(|r| json!({
                "seq": dec(r.seq),
                "orders": r.orders,
                "pricesNum": r.prices_num.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
                "pricesDenom": dec(r.prices_denom),
                "fills": r.fills.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
            })),
        },
    })
}

/// A question what an order would come to now, if nobody else came.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "venue", rename_all = "snake_case")]
pub enum MarketQuote {
    Clmm { sell: bool, amount: String },
    /// The most liquidity between two square-root prices that these amounts pay for, while the price is no further than `slack` parts of 10,000 from here.
    Range { lower: String, upper: String, lamports: String, tokens: String, slack: u32 },
    Book { address: String, sell: bool, amount: String },
    /// Where the book is that an account's first offer opens.
    OwnBook { maker: String },
    Hall { basket: [u8; 2], sell: bool, limit: u64, lots: u64 },
    /// What each leg of a market of claims is paid at each of these numbers.
    Claims { address: String, at: Vec<u64> },
    /// What an order in the hall of a market of claims would come to.
    ClaimHall { address: String, basket: [u8; 2], sell: bool, limit: u64, lots: u64 },
    /// The notes of a market of claims as everybody sees them.
    ClaimNotes { address: String },
    /// Live quote from a claims market's keyless Q62 hull `ScoringDealer`.
    ScoringDealer { address: String, receive: Vec<u64>, deliver: Vec<u64> },
    /// Full next-slot signing payload for a dealer or LP move.
    BearerTrade { of: Box<claims::Act> },
    /// Read one committed venue and project the next slot's alternative claims.
    AutopoieticVenue {
        address: String,
        position: Option<gauge::Position>,
        tip: Option<gauge::Tip>,
        #[serde(default)]
        opening: bool,
    },
    /// Live reversible quote from the `DarkLadder` vault for a signed `delta_lots` sweep.
    DarkLadder { delta_lots: i64 },
    /// Quote required cash + source-good `DrgPool5Note` escrow terms for a root-system combinatorial order.
    RootBook { lots: Vec<u64> },
    /// Solve cross-market `PolytopeMarginCert` over live claims markets (and optionally prove `bands4.slbc`).
    PortfolioMargin {
        markets: Vec<Root>,
        coef: Vec<Vec<i64>>,
        prompt: bool,
        salt: Root,
        #[serde(default)]
        prove_bands: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        destinations: Option<claims::Destinations>,
    },
    /// Exact credits and transaction to sign once the portfolio has resolved: of both shares, or of `only` one.
    PolytopeSettle {
        escrow_hex: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        legacy: Option<claims::LegacyPosition>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        only: Option<claims::Share>,
    },
}

/// What the order `mine` would come to in a hall with the `others`.
pub(crate) fn would_fill(market: &Market, mine: Ticket, others: impl Iterator<Item = Result<Opened, panzk_unimodular_clearing::ClearingError>>) -> Result<Value, String> {
    let all = std::iter::once(mine.open(market).map(|x| x.0)).chain(others).collect::<Result<Vec<_>, _>>().map_err(|x| format!("an order that the hall does not take: {x:?}"))?;
    let orders = all.iter().map(|t| market.order(t)).collect::<Result<Vec<_>, _>>().map_err(why)?;
    let k = market.goods.len();
    let c = solve_unimodular_equilibrium(k, &orders, &vec![0; k], market.facility).map_err(why)?.certificate;
    // A seller's allocation is what it keeps.
    let filled = if mine.sell { mine.lots - c.lot_allocations[0] } else { c.lot_allocations[0] };
    Ok(json!({ "prices": c.prices.iter().map(ToString::to_string).collect::<Vec<_>>(), "filled": dec(filled), "orders": orders.len() }))
}

pub fn quote(env: &Env, state: &crate::book::DeskState, q: &MarketQuote) -> Result<Value, String> {
    let (e, m) = env.markets.as_ref().zip(state.markets.as_ref()).ok_or("this network has no such markets")?;
    let ask = |sell: bool, n: &str| Ok::<_, String>(Ask { sell, amount: n.parse().map_err(|_| "an amount")?, least: 1 });
    let unserved = "the venue does not serve this amount";
    match q {
        MarketQuote::Clmm { sell, amount } => {
            let (after, paid) = m.clmm.replay(&e.clmm_key, &[ask(*sell, amount)?.into()]).ok_or(unserved)?;
            let paid = *paid.first().filter(|n| **n != 0).ok_or(unserved)?;
            Ok(json!({ "pays": dec(paid), "sqrtPrice": after.pool.sqrt_price.to_string(), "crosses": after.pool.tick.abs_diff(m.clmm.pool.tick) }))
        }
        MarketQuote::Range { lower, upper, lamports, tokens, slack } => ranges::quote(&m.clmm, lower, upper, [lamports, tokens], *slack),
        MarketQuote::OwnBook { maker } => {
            let (at, ..) = own_book(e, &state.ledger, &key_of(&decode_hex_exact("an account", maker)?));
            Ok(json!({ "address": hex::encode(address_of(&at)) }))
        }
        MarketQuote::Book { address, sell, amount } => {
            let b = m.books.get(&key_of(&decode_hex_exact("a book", address)?)).ok_or("no such book")?;
            let (after, paid) = fission_lob::replay_asks(&b.key, &b.book, &[ask(*sell, amount)?]).ok_or(unserved)?;
            let paid = *paid.first().filter(|n| **n != 0).ok_or(unserved)?;
            let met = (0..SLOTS).filter(|i| after.slots[*i] != b.book.slots[*i]).count();
            Ok(json!({ "pays": dec(paid), "crosses": met }))
        }
        MarketQuote::Claims { address, at } => claims::pays(m, address, at),
        MarketQuote::ClaimHall { address, basket, sell, limit, lots } => claims::fills(m, address, state.ledger.slot + 1, (basket, *sell, *limit, *lots)),
        MarketQuote::ClaimNotes { .. } => Err("whoever keeps the batches has a market's notes".into()),
        MarketQuote::BearerTrade { of } => claims::quote_bearer(env, m, &state.ledger, of),
        MarketQuote::ScoringDealer { address, receive, deliver } => claims::quote_dealer(m, address, receive, deliver),
        MarketQuote::AutopoieticVenue { address, position, tip, opening } =>
            gauge::quote(env, m, &state.ledger, address, position.as_ref(), tip.as_ref(), *opening),
        MarketQuote::DarkLadder { delta_lots } => {
            let mut sim = m.dark_ladder.clone();
            let buy = (*delta_lots).max(0) as u64;
            let sell = (*delta_lots).min(0).unsigned_abs();
            let res = sim.clear_against_net_demand(buy, sell).map_err(|e| format!("dark ladder quote: {e:?}"))?;
            Ok(json!({
                "cursorBefore": res.cursor_before,
                "cursorAfter": res.cursor_after,
                "netBaseOut": res.net_base_out.to_string(),
                "netQuoteIntoVault": res.net_quote_into_vault.to_string(),
                "boundaryPrice": dec(res.cert.boundary_price),
                "cost": dec(res.cert.cost),
                "discount": dec(res.cert.discount),
                "certValid": res.cert.verify(&sim.book),
                "current": dark_ladder_view(e, &m.dark_ladder, m.dark_ladder_last.as_ref()),
            }))
        }
        MarketQuote::RootBook { lots } => {
            let terms = e.root_book.escrow_terms(lots).map_err(|err| format!("root book quote: {err:?}"))?;
            Ok(json!({
                "venue": hex::encode(e.root_book.venue()),
                "indicative": true,
                "appTag": hex::encode(terms.app_tag),
                "requiredCash": dec(terms.cash),
                "requiredGoods": terms.goods.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
                "queuedOrders": m.root_orders.len(),
            }))
        }
        MarketQuote::PortfolioMargin { markets, coef, prompt, salt, prove_bands, destinations } => {
            claims::quote_portfolio_margin(env, m, markets, coef, *prompt, *salt, *prove_bands, destinations.as_ref())
        }
        MarketQuote::PolytopeSettle { escrow_hex, legacy, only } => {
            claims::quote_settlement(env, m, &state.ledger, escrow_hex, legacy.as_ref(), *only)
        }
        MarketQuote::Hall { basket, sell, limit, lots } => {
            let (market, batch) = (e.market(), e.batch(state.ledger.slot + 1));
            let mine = Ticket { batch, limit: *limit, lots: *lots, sell: *sell, basket: (basket[0], basket[1]), owner: [0; 32], salt: [0; 24] };
            let house = quotes(e, batch).into_iter().filter(|t| !m.opened.values().any(|o| o.salt_money == t.salt));
            let there = m.opened.values().filter(|t| t.batch == batch).copied();
            would_fill(market, mine, house.map(|t| t.open(market).map(|x| x.0)).chain(there.map(Ok)))
        }
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "markets_tests.rs"]
pub(crate) mod tests;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "venues_e2e_tests.rs"]
mod venues_e2e_tests;
