// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fund a real LP position and a cash-settled cover from the demo house.
//! Derive the debits locally. The gateway supplies openings, never signing messages.

use super::*;
use crate::claims::{Act, ClaimsConfig, Destinations, Payer, Receiver, Shape};
use crate::markets::{MarketAct, MarketsEnv, holding};
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::autopoietic_venue::{
    AutopoieticLeg, AutopoieticMove, Curve, DepthCurve, Route, VenueKey, WatchedFeed, demo_kernel, kernel_digest, lp_kind,
};
use panzk_zkvm::solana_squared::bounty::KernelTerms;
use panzk_zkvm::solana_squared::market_rule::Feed;
use panzk_zkvm::solana_squared::evidence::PolytopeEscrow;
use panzk_zkvm::solana_squared::polytope_margin::{Book, Terms, settlement::{Cover, Destination, Position}};
use panzk_zkvm::solana_squared::step::StepRightsBook;
use panzk_zkvm::solana_squared::VkAccount;

pub(crate) fn venue(e: &MarketsEnv) -> Result<AutopoieticLeg, String> {
    let (slbc, slrn) = demo_kernel();
    let key = VenueKey {
        base: e.asset, quote: NATIVE, reward: e.asset, lot_size: 100_000, prices: vec![100_000, 120_000, 140_000],
        kappa_bps: 120, kappa_prime_bps: 80, dealer: None, compile_bps: 1_500, keeper_bps: 500,
        reserve_floor: 1_000_000, epoch_cap: 500_000, epoch_slots: 2, liquidity: DepthCurve { target: 128, per_slot: 100 },
        feeds: vec![WatchedFeed {
            feed: Feed::Ledger { inst: Feed::HERE, key: e.clmm, block: 4, way: crate::outcomes::spot_path(e.proof_shapes.is_some()) },
            curve: Curve { grace: 1, per_slot: 20, cap: 20_000 }, slots_per_block: 1, from_block: 0,
        }],
        keeper: Curve { grace: 0, per_slot: 1, cap: 10 },
        kernel: KernelTerms { owner: [0; 32], sponsor: [0; 32], reward: 100, given: 2, weights: Default::default(),
            max_steps: 8, max_nodes: 64, number: 0 },
        first_kernel: kernel_digest(&slbc, &slrn), min_shares: 1, start_slot: 0, number: 0,
    };
    let before = key.genesis(slbc, slrn)?;
    Ok(AutopoieticLeg { key, before, action: AutopoieticMove::TickGauge })
}

fn ranges(claims: &[ClaimsConfig]) -> impl Iterator<Item = (usize, &ClaimsConfig)> {
    claims.iter().enumerate().filter(|(_, c)|
        matches!(c.shape, Shape::Ranges { .. }) && c.given.is_none() && c.rule_hex.is_none()).take(2)
}

pub(crate) struct House<'a> {
    pub inst: Root,
    pub signer: &'a SigningKey,
    pub account: &'a VkAccount,
    pub slot: u64,
}

impl House<'_> {
    fn payer(&self, to: Root, salt: Root, moves: Moves, rights: StepRightsBook) -> Result<Payer, String> {
        let pk = self.signer.verifying_key().to_bytes();
        let key = holding(&pk, 0);
        let before = narrow(&self.account.commitment).ok_or("house commitment")?;
        let tx = tx_of(&salt, &[], [key, to].into_iter().chain(rights.keys()));
        let claim = Claim::Leg { tx, key, commitment: before, moves, before,
            vk: vk_of(&VkDesc::Signer(pk)), nonce: self.account.nonce, slot: self.slot };
        let msg = rights.message(&self.inst, &claim).ok_or("house signing message")?;
        Ok(Payer::Account { signer_pubkey_hex: hex::encode(pk), signature_hex: hex::encode(self.signer.sign(&msg).to_bytes()) })
    }

    /// Other people can trade between any two steps. A nonce is not a
    /// progress counter. The reserve floor survives payouts and the fee
    /// accumulator survives withdrawals, including after a lost reply.
    pub fn liquidity(&self, mut leg: AutopoieticLeg) -> Result<Option<MarketAct>, String> {
        let key = &leg.key;
        let home = short(&key.home());
        let mut rights = StepRightsBook::default();
        let v = &leg.before.vault;
        leg.action = match v.depth() {
            0 if leg.before.gauge.last_slot == key.start_slot => {
                let holder = holding(&self.signer.verifying_key().to_bytes(), 0);
                rights.issue(home, lp_kind(self.slot / key.epoch_slots), holder, 64).map_err(crate::book::why)?;
                AutopoieticMove::LockShieldedLp { shares: 64, open_at: Some(1) }
            }
            0 => return Err("the demo LP position has been closed".into()),
            _ if leg.before.gauge.endowment < key.reserve_floor => AutopoieticMove::Endow { amount: 100_000_000 },
            _ if v.cum_fee == 0 => AutopoieticMove::TradeWithFeeSplit { route: Route::Ladder { delta_lots: 2 } },
            _ => return Ok(None),
        };
        let done = leg.before.step(key, self.slot, &leg.action, &self.inst, &Default::default())?;
        let moves = Moves {
            lamports: (-net(&done.moved, NATIVE) - i128::from(ACTION_FEE)).try_into().map_err(|_| "house cash")?,
            asset: key.base, amount: (-net(&done.moved, key.base)).try_into().map_err(|_| "house tokens")?,
        };
        let salt = [0x4c50, 0, self.slot, self.account.nonce];
        let payer = self.payer(home, salt, moves, rights)?;
        Ok(Some(MarketAct::Claims { of: Act::AutopoieticVenue { leg_hex: hex::encode(leg.to_bytes()), salt, payer, fee: ACTION_FEE } }))
    }

    pub fn cover(&self, e: &MarketsEnv, claims: &[ClaimsConfig]) -> Result<(PolytopeEscrow, MarketAct), String> {
        let mut markets = vec![];
        let mut terms = vec![];
        let mut coef = vec![];
        let mut separable = 0u64;
        for (i, c) in ranges(claims) {
            let k = c.key(e.clmm, &e.chains)?;
            terms.push(Terms::of(&k).ok_or("range cover")?);
            markets.push(ClaimsConfig::address(i));
            let mut row = vec![0; c.legs.len()];
            row[0] = -1;
            coef.push(row);
            separable = separable.checked_add(c.q).ok_or("cover overflow")?;
        }
        if markets.len() != 2 {
            return Err("seeding a demo cover requires two range markets".into());
        }
        let book = Book::new(terms, coef.clone(), false).ok_or("cover book")?;
        let (posted, cert) = book.solve().map_err(|e| format!("cover: {e}"))?;
        let cert = cert.to_bytes();
        let salt = [0x434f5645, 0, 0, 1];
        let owner = holding(&e.house, 0);
        let dest = Destination::Account(owner);
        let position = Position { salt, coef: coef.clone(), prompt: false, destinations: Some([dest.clone(), dest]) };
        let escrow = Cover { owner, markets: markets.clone(), posted, separable_collateral: separable,
            cert_digest: *blake3::hash(&cert).as_bytes(), bands_sets: None, position: position.digest() }.escrow();
        let total = posted.checked_add(ACTION_FEE).filter(|&n| n <= 1_000_000_000).ok_or("demo cover over one SOL")?;
        let payer = self.payer(escrow.address(), salt, Moves::lamports(-(total as i64)), StepRightsBook::default())?;
        let refund = Receiver::Account { signer_pubkey_hex: hex::encode(e.house) };
        Ok((escrow, MarketAct::Claims { of: Act::PolytopeCover {
            markets, coef, prompt: false, salt, posted, cert_hex: hex::encode(cert), bands_proof_hex: None, bands_sets: None,
            destinations: Some(Destinations { claimant: refund.clone(), refund }), payer, fee: ACTION_FEE,
        } }))
    }
}

impl Seeder {
    /// Restart from certified account openings, including after a lost reply.
    /// Never replenish a position that somebody has already traded or closed.
    pub(super) fn seed_markets(&self, dir: &Path) -> Result<(), String> {
        let Some(cfg) = &self.m.genesis_markets else { return Ok(()) };
        // These openings are already in genesis. No demo signature can fund a gauge or cover.
        if self.takers_only() {
            return Ok(());
        }
        let e = MarketsEnv::of(cfg)?;
        let signer = crate::config::load_ed25519_signing_key(dir.join("keys/house.key"))?;
        if signer.verifying_key().to_bytes() != e.house {
            return Err("the demo key is not this market's house".into());
        }
        let inst = self.m.step_chain()?.instance();
        let start = venue(&e)?;
        let at = short(&start.key.home());
        let address = hex::encode(address_of(&at));
        if !self.ask("/markets", None)?["autopoieticVenues"].is_array() {
            return Err("this gateway predates venue gauges. Start the network with the current node before seeding markets".into());
        }
        if ranges(&cfg.claims).count() < 2 {
            return Err("seeding a demo cover requires two range markets".into());
        }
        self.until("demo venue and cover", || {
            let (_, slot) = self.certified()?;
            let (a, _) = self.account_raw(&holding(&e.house, 0))?.ok_or("no market house")?;
            let house = House { inst, signer: &signer, account: a.as_vk().ok_or("house account")?, slot };
            let leg = if let Some((account, _)) = self.account_raw(&at)? {
                let v = account.as_vk().ok_or("expected the venue account")?;
                let query = json!({ "venue": "autopoietic_venue", "address": address, "opening": true });
                let q = self.ask("/markets/quote", Some(&query))?;
                AutopoieticLeg::from_bytes(&unhex("venue", q["opening"].as_str().ok_or("missing opening")?)?)
                    .filter(|l| l.key == start.key && wide(&short(&l.before.commitment())) == v.commitment)
                    .ok_or("venue opening changed")?
            } else {
                start.clone()
            };
            let act = if let Some(act) = house.liquidity(leg)? {
                act
            } else {
                let (escrow, act) = house.cover(&e, &cfg.claims)?;
                if let Some((account, cash)) = self.account_raw(&escrow.address())? {
                    let v = account.as_vk().ok_or("expected the demo escrow account")?;
                    // A first share or a close already consumed the funding.
                    // Neither allows a second deposit at the original address.
                    if v.vk != wide(&escrow.vk()) || !(matches!(v.nonce, 2 | 3) ||
                        (v.nonce == 1 && v.commitment == wide(&escrow.commitment()) && cash >= escrow.posted)) {
                        return Err("the demo cover is not backed".into());
                    }
                    return Ok(Some(()));
                }
                act
            };
            self.ask("/market", Some(&serde_json::to_value(act).map_err(|e| e.to_string())?))?;
            Ok(None)
        })
    }
}
