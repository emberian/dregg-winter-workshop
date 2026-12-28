// SPDX-License-Identifier: AGPL-3.0-or-later
//! A taker signs the same order for each of the three ProofFission books.
//! The account key pins the book, the rates and the traded asset. Only the
//! pool itself is in the concentrated-pool statement. There are no writable
//! range positions or maker slots under these keys. Personal books use a
//! separate bound key and the maker account is part of every opening.

use super::*;
use panzk_zkvm::solana_squared::{
    fission::{self, PoolKey},
    fission_child::{self, ProvedPool},
    fission_clmm,
};

// A descriptor digest may have a limb above TOML's signed integer limit.
// Use the same byte order as the proved pool's shape_hex.
pub(super) mod shapes {
    use super::*;
    use serde::{Deserialize, Serialize};

    pub fn serialize<S: serde::Serializer>(pins: &Option<[Root; 2]>, s: S) -> Result<S::Ok, S::Error> {
        pins.map(|pair| pair.map(|root| hex::encode(address_of(&root)))).serialize(s)
    }

    pub fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<[Root; 2]>, D::Error> {
        let root = |s: &str| decode_hex_exact::<32>("proof shape", s).map(|bytes| key_of(&bytes)).map_err(<D::Error as serde::de::Error>::custom);
        Option::<[String; 2]>::deserialize(d)?.map(|[a, b]| Ok([root(&a)?, root(&b)?])).transpose()
    }
}

impl MarketsEnv {
    pub(crate) fn proved_market(&self, at: &Root) -> Option<Root> {
        let [clmm, book] = self.proof_shapes?;
        if *at == self.clmm { Some(clmm) } else if *at == self.book { Some(book) } else { None }
    }

    fn proved_vk(&self, at: &Root) -> Option<Root> {
        if *at == self.dark_ladder { return self.ladder_vk(); }
        let shape = self.proved_market(at)?;
        Some(fission_child::key_of(&PoolKey { terms: self.terms, asset: self.asset }, shape).vk())
    }

    pub(crate) fn ladder_vk(&self) -> Option<Root> {
        let shape = self.ladder_shape?;
        Some(panzk_zkvm::solana_squared::step::closing::ProvenKey {
            shapes: vec![shape],
            terms: panzk_zkvm::solana_squared::venue_circuit::general::ladder_terms(&self.dark_ladder_key),
            asset: self.dark_ladder_key.asset,
        }.bound_vk())
    }

    pub(crate) fn has_proved_ladder(&self, ledger: &Ledger) -> bool {
        self.ladder_vk().is_some_and(|vk| {
            ledger.get(&self.dark_ladder).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk))
        })
    }

    pub(super) fn ladder_root(&self, vault: &DarkLadderVault) -> Result<Root, String> {
        if self.ladder_shape.is_some() {
            panzk_zkvm::solana_squared::venue_circuit::general::ladder_commitment(&self.dark_ladder_key, vault)
        } else {
            Ok(short(&vault_commitment(vault)))
        }
    }

    pub(crate) fn has_proved_key(&self, ledger: &Ledger, at: &Root) -> bool {
        self.proved_vk(at).is_some_and(|vk| {
            ledger.get(at).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk))
        })
    }

    pub(super) fn venue_vk(&self, at: &Root, native: &VkDesc) -> Root {
        self.proved_vk(at).unwrap_or_else(|| vk_of(native))
    }

    pub(super) fn clmm_root(&self, clmm: &Ranged) -> Root {
        if self.proof_shapes.is_some() { clmm.pool.commitment() } else { clmm.commitment() }
    }
}

impl Markets {
    // Nothing outside the proved root can be introduced by a restored opening.
    pub(super) fn fixed_openings(&self, e: &MarketsEnv) -> bool {
        self.clmm.ranges.is_empty() && self.clmm.over == Default::default() && self.clmm.next == 0
            && self.clmm.grown.len() == self.clmm.pool.ticks.len() && self.clmm.grown.iter().all(|n| *n == 0)
            && self.books.len() <= MOST_BOOKS && self.books.get(&e.book).is_some_and(|b| {
                b.key.terms == e.terms && b.key.asset == e.asset && b.key.makers == [wide(&holding(&e.house, 0))]
            })
    }
}

pub(crate) struct Fill {
    pub commitment: Root,
    pub moves: Moves,
    pub paid: Vec<u64>,
    pub proof: Option<ProvedPool>,
}

fn unlimited(orders: &[ClmmOrder]) -> Result<Vec<Ask>, String> {
    orders.iter().map(|o| o.limit.is_none().then_some(o.ask).ok_or_else(|| "this pool has no price limit".into())).collect()
}

fn takes(orders: &[ClmmOrder]) -> Result<Vec<LobOp>, String> {
    orders.iter().map(|o| {
        let limit = o.limit.map(u64::try_from).transpose().map_err(|_| "a book price must fit one word")?;
        Ok(LobOp::Take { ask: o.ask, limit })
    }).collect()
}

impl Work {
    /// Preview only those orders that will share this transaction.
    pub(crate) fn can_fill(&self, env: &Env, at: Root, orders: &[ClmmOrder]) -> Result<(), String> {
        let p = env.pool.as_ref().and_then(|p| p.proved).ok_or("no proved pool")?;
        if at == p.at {
            return fission::replay(&p.key, &self.state.proved_pool.ok_or("no pool opening")?, &unlimited(orders)?)
                .map(drop).ok_or_else(|| "an order the pool has no lane for".into());
        }
        // A single order may cross several ticks or consume several slots.
        // Check the entire walk, including earlier orders in this transaction,
        // before taking the owner's nonce or committing any opening.
        let (e, m) = self.venues_ref(env)?;
        m.walk_steps(e, at, orders).map(drop)
    }

    /// Called under Work::try_append so a failed owner leg or a full batch
    /// rolls back the opening together with its ledger account.
    pub(crate) fn fill_proved(&mut self, env: &Env, at: Root, orders: &[ClmmOrder], prove: bool) -> Result<Fill, String> {
        let p = env.pool.as_ref().and_then(|p| p.proved).ok_or("no proved pool")?;
        let seed = env.seed(b"proved pool", &[&self.state.ledger.commitment(), &self.state.seq.to_le_bytes(), &address_of(&at)]);
        let moves = |[lamports, amount]: [i64; 2], asset| Moves { lamports, asset, amount };
        if at == p.at {
            let asks = unlimited(orders)?;
            let pool = self.state.proved_pool.ok_or("no pool opening")?;
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove(&p.key, p.shape, &pool, &asks, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission::run(&p.key, &pool, &asks).map_err(why)?.0, None)
            };
            self.state.proved_pool = Some(o.after);
            return Ok(Fill { commitment: o.after.commitment(), moves: moves(o.gained, p.key.asset), paid: o.paid, proof });
        }
        let e = env.markets.as_ref().ok_or("no markets")?;
        let shape = e.proved_market(&at).ok_or("no proved venue here")?;
        let m = self.state.markets.as_mut().ok_or("no venue opening")?;
        if at == e.clmm {
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove_clmm(&e.clmm_key, shape, &m.clmm.pool, orders, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission_clmm::run(&e.clmm_key, &m.clmm.pool, orders).map_err(why)?.0, None)
            };
            m.clmm.pool = o.after;
            Ok(Fill { commitment: m.clmm.pool.commitment(), moves: moves(o.gained, e.asset), paid: o.paid, proof })
        } else {
            let b = m.books.get_mut(&at).ok_or("no book opening")?;
            let ops = takes(orders)?;
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove_orderbook(&b.key, shape, &b.book, &ops, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission_lob::run(&b.key, &b.book, &ops).map_err(why)?.0, None)
            };
            let paid = o.answers.into_iter().map(|a| match a {
                Answer::Paid(n) => Ok(n),
                _ => Err("a maker operation in a taker proof"),
            }).collect::<Result<_, _>>()?;
            b.book = o.after;
            Ok(Fill { commitment: b.book.commitment(), moves: moves(o.gained, e.asset), paid, proof })
        }
    }
}

pub(super) use fission_child::{CLMM_STEPS, ORDERBOOK_STEPS};

impl Markets {
    /// The quote and admission use the same verifier dimensions. A walk can
    /// exceed them even with one order, after the pool price reaches one end.
    pub(super) fn proof_steps(&self, e: &MarketsEnv, at: Root, asks: &[Ask]) -> Result<usize, String> {
        self.walk_steps(e, at, &asks.iter().copied().map(ClmmOrder::from).collect::<Vec<_>>())
    }

    fn walk_steps(&self, e: &MarketsEnv, at: Root, asks: &[ClmmOrder]) -> Result<usize, String> {
        e.proved_market(&at).ok_or("no proved venue here")?;
        let walk = |prefix: &[ClmmOrder]| -> Result<Option<usize>, String> {
            let (steps, exec, room) = if at == e.clmm {
                let (o, exec) = fission_clmm::run(&e.clmm_key, &self.clmm.pool, prefix).map_err(why)?;
                (o.steps, exec, fission_child::clmm_room())
            } else {
                let b = self.books.get(&at).ok_or("no book opening")?;
                let ops = takes(prefix)?;
                let (o, exec) = fission_lob::run(&b.key, &b.book, &ops).map_err(why)?;
                (o.steps, exec, fission_child::orderbook_room())
            };
            Ok(panzk_zkvm::sem_vm::SemTileCounts::of(&exec).fits(&room).then_some(steps))
        };
        if let Some(steps) = walk(asks)? {
            return Ok(steps);
        }
        if asks.len() > 1 && walk(&asks[asks.len() - 1..])?.is_some() {
            return Err(crate::book::NO_ROOM.into());
        }
        Err("this order exceeds one venue proof at the current price. Send a smaller order".into())
    }
}

// One market account per maker. The house uses the batched orders path.
// A personal book pins its owner even after cancellation. It never accepts
// an unproved leg or a native maker witness.
use fission_lob::personal;
use panzk_zkvm::solana_squared::step::{closing, sig_ok, Signature};

impl MarketsEnv {
    pub(crate) fn personal(&self, act: &MarketAct) -> bool {
        self.personal_shape.is_some() && !self.shared_act(act) && match act {
            MarketAct::Order { venue, .. } => *venue != self.book && *venue != self.clmm,
            MarketAct::Quote { book, .. } => *book != self.book && *book != self.clmm,
            _ => false,
        }
    }

    pub(super) fn listing_key(&self) -> PoolKey { PoolKey { terms: self.terms, asset: self.asset } }

    pub(super) fn listing_home(&self, owner: Root) -> Option<(Root, Root)> {
        let vk = fission_child::key_of(&self.listing_key(), self.personal_shape?).bound_vk();
        let empty = personal::Listing { owner, book: Orderbook::EMPTY }.commitment();
        Some((vk, empty))
    }

    pub(crate) fn known_listing(&self, k: &Root, b: &Listing, ledger: &Ledger) -> bool {
        let Some(owner) = b.key.makers.first().and_then(narrow) else { return false };
        let Some((vk, _)) = self.listing_home(owner) else { return false };
        let com = personal::Listing { owner, book: b.book }.commitment();
        b.key.makers.len() == 1 && b.key.asset == self.asset && b.key.terms == self.terms
            && b.book.ok() && b.book.backed() && b.book.slots != Orderbook::EMPTY.slots
            && ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk) && v.commitment == wide(&com))
    }
}

impl Work {
    pub(crate) fn personal_fill(&mut self, env: &Env, act: &MarketAct) -> Result<Value, String> {
        let (e, mut m) = self.venues(env)?;
        if !e.personal(act) { return Err("no proved personal listing here".into()); }
        let (market, actor, op, fee, until, once, signature) = match act {
            MarketAct::Quote { book, owner_key, slot, ask, price, qty, fee, until, once, signature_hex, signer_pubkey_hex }
                if signer_pubkey_hex.is_empty() => {
                let quote = Quote { slot: *slot, ask: *ask, price: *price, qty: *qty };
                (*book, *owner_key, LobOp::Quote { maker: 1, quote }, *fee, *until, *once, signature_hex)
            }
            MarketAct::Order { venue, owner_key, sell, amount, least, limit: Some(limit), fee, until, once, signature_hex, signer_pubkey_hex }
                if signer_pubkey_hex.is_empty() => {
                let ask = Ask { sell: *sell, amount: *amount, least: *least };
                let limit = Some(limit.parse::<u64>().map_err(|_| "a book price must fit one word")?);
                (*venue, *owner_key, LobOp::Take { ask, limit }, *fee, *until, *once, signature_hex)
            }
            _ => return Err("a personal listing needs a one-time signature and an explicit price".into()),
        };
        let posting = matches!(op, LobOp::Quote { quote: Quote { qty: 1.., .. }, .. });
        let (number, mut b) = m.quoted(e, self.batch.ledger(), &market, &actor, posting)?;
        let owner = b.key.makers.first().and_then(narrow).ok_or("no maker")?;
        let opening = personal::Listing { owner, book: b.book };
        if number.is_none() && !e.known_listing(&market, &b, self.batch.ledger()) {
            return Err("no registered personal listing here".into());
        }
        let batch = &self.batch;
        let v = vk_account(batch.ledger(), &actor)?;
        let commitment = narrow(&v.commitment).ok_or("an account commitment")?;
        let slot = batch.ledger().slot;
        let key = e.listing_key();
        let action = personal::Action { market, actor, op, once: once.unwrap_or(v.nonce) };
        let f = personal::preview(opening, &key, action).map_err(why)?;
        let other = f.other(fee).ok_or("an amount")?;
        let sig = Signature::from_bytes(&crate::book::unhex("signature_hex", signature)?).ok_or("a one-time signature")?;
        let word = batch.leg_digest_until(&f.tx, &actor, &commitment, &other, v.nonce, until).ok_or("a leg")?;
        if slot > until || sig.nonce != v.nonce || !narrow(&v.vk).is_some_and(|vk| sig_ok(&vk, v.nonce, &word, &sig)) {
            return Err("a signature for this listing, fill, nonce and last slot".into());
        }
        let shape = crate::core::listing_descriptor()?;
        let registration = fission_child::key_of(&key, shape.digest());
        let vk = registration.bound_vk();
        if let Some(n) = number {
            if self.batch.ledger().get(&market).and_then(Account::as_vk).is_none() {
                self.register(vk);
                if self.batch.create(vk, None, opening.commitment(), n).map_err(why)? != market {
                    return Err("another listing address".into());
                }
            }
        }
        let place = vk_account(self.batch.ledger(), &market)?;
        if place.vk != wide(&vk) || place.commitment != wide(&opening.commitment()) {
            return Err("the listing key or opening has changed".into());
        }
        let seed = env.seed(b"personal listing", &[&address_of(&f.tx), &address_of(&opening.commitment()), &place.nonce.to_le_bytes(), &slot.to_le_bytes()]);
        let (_, proof) = personal::prove(opening, &key, action, env.inst, place.nonce, slot, seed).map_err(why)?;
        let leg = closing::ProvenLeg { key: registration, shape: (*shape).clone(), proof };
        let call = closing::ProgramCall::from_node_bytes(&leg.node_bytes().map_err(why)?)?;
        let legs = vec![
            StepLeg { key: market, commitment: f.after.commitment(), moves: f.moves, auth: Auth::Claimed },
            StepLeg { key: actor, commitment, moves: other, auth: Auth::SignedUntil(sig, until) },
        ];
        self.run_shown(&Transaction { salt: f.salt, legs, fee, ..Transaction::default() }, vec![Some(Proof::Proven(Box::new(call)))])?;
        b.book = f.after.book;
        if b.book.slots == Orderbook::EMPTY.slots { m.books.remove(&market); } else { m.books.insert(market, b); }
        self.state.markets = Some(m);
        Ok(match f.answer {
            Answer::Moved(g) => json!({ "gained": g.map(|n| n.to_string()), "filled": g != [0; 2], "proof": true, "proofMode": ProofMode::L1Proof }),
            Answer::Paid(n) => json!({ "paid": dec(n), "filled": n != 0, "proof": true, "proofMode": ProofMode::L1Proof }),
        })
    }
}

pub(crate) struct LadderSweep {
    pub(crate) item: Option<usize>,
    pub(crate) owner_key: Root,
    pub(crate) delta_lots: i64,
    pub(crate) max_quote: Option<u64>,
    pub(crate) min_quote: Option<u64>,
    pub(crate) salt: Root,
    pub(crate) fee: u64,
    pub(crate) auth: Auth,
}

impl LadderSweep {
    pub(crate) fn read(env: &Env, w: &mut Work, prior: &[Self], item: Option<usize>, act: &MarketAct) -> Result<Self, String> {
        let MarketAct::DarkLadderSweep { owner_key, signer_pubkey_hex, delta_lots, max_quote, min_quote, salt, fee, signature_hex } = act else {
            return Err("not a dark ladder sweep".into());
        };
        if !signer_pubkey_hex.is_empty() {
            return Err(crate::book::UNSIGNED.into());
        }
        let (auth, proof) = crate::book::authority(signature_hex, None)?;
        if proof.is_some() {
            return Err(crate::book::UNSIGNED.into());
        }
        let sweep = Self {
            item,
            owner_key: *owner_key,
            delta_lots: *delta_lots,
            max_quote: *max_quote,
            min_quote: *min_quote,
            salt: *salt,
            fee: *fee,
            auth,
        };
        w.isolated(|alone| {
            for prev in prior {
                alone.sweep_proved(env, prev, false)?;
            }
            alone.sweep_proved(env, &sweep, false)?;
            alone.run_check()
        })?;
        Ok(sweep)
    }
}

impl Work {
    /// Execute a one-time-authorized `DarkLadderSweep` against the bound-proof ladder account.
    /// Both proposer and followers check the step leg and execute `general_ladder`; the proposer
    /// attaches the `Proof::Proven(ProgramCall)` closed on ClosingBook lane 18.
    pub(crate) fn sweep_proved(&mut self, env: &Env, s: &LadderSweep, prove: bool) -> Result<Value, String> {
        use panzk_zkvm::solana_squared::step::closing::{Place, ProgramCall};
        use panzk_zkvm::solana_squared::venue_circuit::general as venue;

        let (e, mut m) = self.venues(env)?;
        let shape = e.ladder_shape.ok_or("no proved dark ladder here")?;
        if !e.has_proved_ladder(self.batch.ledger()) {
            return Err("dark ladder account is not bound to the ladder proof key".into());
        }
        if m.dark_ladder.book.len() > venue::LADDER_LOTS {
            return Err(format!("dark ladder exceeds {} resting lots for one proof", venue::LADDER_LOTS));
        }
        let before = m.dark_ladder.clone();
        let (after, lamports_delta, tokens_delta, clear_res) = DarkLadderLeg {
            key: e.dark_ladder_key,
            before: before.clone(),
            action: DarkLadderMove::Sweep { delta_lots: s.delta_lots },
            signature: None,
        }.step()?;
        let clear = clear_res.ok_or("dark ladder sweep produced no result")?;
        if lamports_delta > 0 && s.max_quote.is_some_and(|cap| lamports_delta as u64 > cap) {
            return Err("dark ladder sweep quote exceeds max_quote".into());
        }
        if s.delta_lots < 0 && s.min_quote.is_some_and(|floor| -lamports_delta < i128::from(floor)) {
            return Err("dark ladder sweep payout below min_quote".into());
        }
        let l_d = i64::try_from(lamports_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let t_d = i64::try_from(tokens_delta).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let owner_lamports = (-l_d).checked_sub(signed(s.fee)?).ok_or("an amount")?;
        let owner_acc = vk_account(self.batch.ledger(), &s.owner_key)?;
        crate::book::has_room_for(owner_acc, e.asset)?;
        let com = narrow(&owner_acc.commitment).ok_or("a commitment")?;
        let after_root = e.ladder_root(&after)?;
        let legs = vec![
            leg(s.owner_key, com, owner_lamports, (e.asset, -t_d), s.auth.clone()),
            leg(e.dark_ladder, after_root, l_d, (e.asset, t_d), Auth::Claimed),
        ];
        let tx = Transaction { salt: s.salt, legs, fee: s.fee, ..Transaction::default() };
        self.run_shown(&tx, vec![None])?;
        self.mark_recursive();
        let idx = self.batch.claims().len() - 1;
        let claim = self.batch.claims()[idx].clone();
        let place = Place::of(&env.inst, &claim).ok_or("missing dark ladder claim place")?.outs();
        let run = venue::sweep(&e.dark_ladder_key, &before, &after, place)?;
        run.check_leg(&env.inst, &claim, shape)?;
        run.execute()?;
        if prove {
            let desc = crate::core::ladder_descriptor()?;
            if desc.digest() != shape {
                return Err("unrecognized dark ladder proof key".into());
            }
            let entropy = address_of(&claim.digest(&env.inst).ok_or("missing dark ladder claim digest")?);
            let proven = run.bound(&env.inst, &claim, &desc, venue::ladder_room(), entropy)?;
            let call = ProgramCall::from_node_bytes(&proven.node_bytes().map_err(why)?)?;
            call.check_node(&env.inst, &claim)?;
            self.set_proof(idx, Proof::Proven(Box::new(call)));
        }
        m.dark_ladder = after;
        m.dark_ladder_last = Some((self.state.seq, clear));
        let cert_valid = clear.cert.verify(&m.dark_ladder.book);
        self.state.markets = Some(m);
        Ok(json!({
            "cursorBefore": clear.cursor_before,
            "cursorAfter": clear.cursor_after,
            "netBaseOut": clear.net_base_out.to_string(),
            "netQuoteIntoVault": clear.net_quote_into_vault.to_string(),
            "boundaryPrice": dec(clear.cert.boundary_price),
            "cost": dec(clear.cert.cost),
            "discount": dec(clear.cert.discount),
            "certValid": cert_valid,
            "proofMode": "l1_proof",
        }))
    }
}

/// These accounts have different state commitments from both the native
/// shielded partition and the basket hall. Keep their openings separate.
pub mod bearer {
    use super::*;
    use panzk_zkvm::solana_squared::{
        autopoietic_venue::{AutopoieticMove as Move, Route},
        market_evidence::{Shown, show_ledger},
        market_rule::Rule,
        partition_key::{Basis, MarketKey as PartitionKey},
        venue_circuit::general::partition_feed::{self, Anchor},
        step::{Signature, account, closing::{Place, ProgramCall},
            rights_proof::{self, Issue, RightsTx, Signed, Changes}},
        venue_circuit::general::{self as general, autopoietic as lp, hall, partition, margin_plan},
    };
    use serde::{Deserialize, Serialize};
    use std::sync::Arc;

    pub const NAMES: [&str; 4] = [lp::SHAPE, margin_plan::PARTITION_SHAPE, hall::SHAPE, general::partition_feed::SHAPE];
    const ZERO: Root = [0; 4];

    pub fn pins() -> Result<[String; 4], String> {
        let mut out = std::array::from_fn(|_| String::new());
        for (i, name) in NAMES.iter().enumerate() {
            out[i] = hex::encode(address_of(&crate::core::bearer_descriptor(name)?.digest()));
        }
        Ok(out)
    }

    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "do", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Action {
        Lock { shares: u64, open_at: Option<u32> },
        Burn { epoch: u64, shares: u64 },
        Tick,
        Endow { amount: u64 },
        Trade { delta_lots: i64 },
        Residual { sell: bool, amount: u64 },
        Mint { units: u64 },
        Merge { units: u64 },
        Redeem { kind: usize, units: u64 },
        Bid { mask: u64, lots: u64, limit: u64 },
        Offer { mask: u64, lots: u64, limit: u64 },
        Clear { prices: [u64; 2], allocations: Vec<u64> },
        Take { index: usize },
    }

    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Order {
        pub address: String,
        pub owner_key: Root,
        pub number: u64,
        pub fee: u64,
        pub until: u64,
        pub action: Action,
    }

    impl Order {
        pub fn home(&self) -> Result<Root, String> {
            Ok(key_of(&decode_hex_exact("venue address", &self.address)?))
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq, Default)]
    pub struct Opening {
        /// Absent for the original manifest issuers.
        pub terms: Option<creation::Terms>,
        pub value: Option<u64>,
        pub observation: Vec<u8>,
        pub issuer: partition::State,
        pub hall: hall::State,
    }

    pub type Openings = BTreeMap<Root, Opening>;

    /// Reporters are existing ledger addresses, configured as hex so the
    /// manifest is independent of TOML's signed integer range.
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct FeedSpec {
        pub source: usize,
        /// The bearer book can stay open longer than its template. The
        /// actual closing slot is committed by both venue registrations.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub closes: Option<u64>,
        pub time: u64,
        pub reporters: [String; 3],
    }

    pub struct Listing {
        pub source: Root,
        pub key: PartitionKey,
        pub anchor: Anchor,
        pub issuer: Root,
        pub hall: Option<(Root, hall::BatchKey)>,
        pub vk: Root,
    }

    // Source names an existing set of terms, never its shielded state.
    // Each bearer partition gets its own issuer, collateral and account.
    pub fn listings(e: &MarketsEnv, all: &claims::All) -> Result<Vec<Listing>, String> {
        let Some([_, part, batch, feed]) = e.bearer_shapes else {
            return if e.bearer_feeds.is_empty() { Ok(vec![]) } else { Err("bearer feeds need descriptor pins".into()) };
        };
        let mut out = vec![];
        let mut used = BTreeSet::new();
        for spec in &e.bearer_feeds {
            if spec.source >= all.len() || spec.source > 30 { return Err("unknown feed market".into()); }
            let source = ClaimsConfig::address(spec.source);
            let held = all.get(&source).ok_or("no feed market terms")?;
            let mut reporters = [ZERO; 3];
            for (dst, hex) in reporters.iter_mut().zip(&spec.reporters) {
                *dst = key_of(&decode_hex_exact("reporter", hex)?);
            }
            let anchor = Anchor { time: spec.time, reporters };
            anchor.registration(feed)?;
            let key = PartitionKey {
                opens: spec.closes.unwrap_or(held.market.key.opens),
                rule: anchor.rule(), hall: None, ..held.market.key.clone()
            };
            if !matches!(&key.basis, Basis::Ranges { cuts } if cuts.len() == 1)
                || key.opens == 0 || spec.time < key.opens || spec.time.saturating_add(4) >= key.deadline
                || !used.insert(anchor.address()) {
                return Err("expected a distinct single-observation binary feed in the resolution window".into());
            }
            out.push(creation::listing(source, key, anchor, part, batch)?);
        }
        Ok(out)
    }

    pub fn lp_home(e: &MarketsEnv, leg: &AutopoieticLeg) -> Root {
        if let Some(pool) = e.residual_pool.filter(|_| e.bearer_shapes.is_some() && leg.key.base == e.asset) {
            return dsig_solana_wire::claim_run::shielded::residual_home(pool, e.asset);
        }
        short(&leg.key.home())
    }

    pub fn initial(e: &MarketsEnv, m: &mut Markets) -> Result<(), String> {
        if e.bearer_shapes.is_some() {
            let v = crate::demo_seed::market_seed::venue(e)?;
            let home = lp_home(e, &v);
            if m.venues.insert(home, Arc::new(v)).is_some() { return Err("duplicate LP venue".into()); }
            for l in listings(e, &m.claims)? {
                if m.bearer.insert(l.issuer, Opening::default()).is_some() { return Err("duplicate issuer".into()); }
            }
        }
        Ok(())
    }

    pub fn accounts(e: &MarketsEnv, m: &Markets) -> Result<Vec<(Root, Account)>, String> {
        let Some([shape, _, batch, feed]) = e.bearer_shapes else { return Ok(vec![]) };
        let mut out = vec![];
        for (&home, v) in &m.venues {
            if v.key.base != e.asset { continue; }
            let vk = lp::registration(&v.key, shape)?.bound_vk();
            out.push((home, account(&vk, &lp::commitment(&v.key, &v.before)?)));
        }
        for l in listings(e, &m.claims)? {
            out.push((l.issuer, account(&l.vk, &partition::State::default().commitment(&l.key)?)));
            out.push((l.anchor.address(), account(&l.anchor.registration(feed)?.bound_vk(), &ZERO)));
            if let Some((at, key)) = l.hall {
                out.push((at, account(&key.registration(batch)?.bound_vk(), &hall::State::default().commitment(&key)?)));
            }
        }
        Ok(out)
    }

    fn matches(l: &Ledger, at: &Root, vk: Root, root: Root) -> bool {
        l.get(at).and_then(Account::as_vk).is_some_and(|a| a.floor.is_none() && a.vk == wide(&vk) && a.commitment == wide(&root))
    }

    pub fn lp_keyed(e: &MarketsEnv, l: &Ledger, at: &Root, v: &AutopoieticLeg) -> bool {
        e.bearer_shapes.is_some_and(|pins| {
            *at == lp_home(e, v) && v.key.base == e.asset &&
            lp::registration(&v.key, pins[0]).is_ok_and(|k| lp::commitment(&v.key, &v.before)
                .is_ok_and(|root| matches(l, at, k.bound_vk(), root)))
        })
    }

    pub fn keyed(e: &MarketsEnv, l: &Ledger, m: &Markets, x: &Listing) -> bool {
        let Some(s) = m.bearer.get(&x.issuer) else { return false };
        let feed_root = s.value.map_or(ZERO, |v| dsig_solana_wire::ledger_run::compress(&x.anchor.terms(), &[v, x.anchor.time, 1, 0]));
        e.bearer_shapes.is_some_and(|p| x.anchor.registration(p[3]).is_ok_and(|k|
            matches(l, &x.anchor.address(), k.bound_vk(), feed_root))) &&
        s.issuer.commitment(&x.key).is_ok_and(|root| matches(l, &x.issuer, x.vk, root))
            && x.hall.as_ref().map_or_else(|| s.hall == hall::State::default(), |(at, k)| {
                e.bearer_shapes.is_some_and(|p| k.registration(p[2]).is_ok_and(|reg|
                    s.hall.commitment(k).is_ok_and(|root| matches(l, at, reg.bound_vk(), root))))
            })
    }

    pub fn backed(e: &MarketsEnv, l: &Ledger, m: &Markets) -> bool {
        creation::all(e, m).is_ok_and(|xs| xs.len() == m.bearer.len() &&
            xs.iter().all(|x| keyed(e, l, m, x))) &&
            (e.bearer_shapes.is_none() || crate::demo_seed::market_seed::venue(e).is_ok_and(|genesis| {
                let at = lp_home(e, &genesis);
                m.venues.get(&at).is_some_and(|v| v.key == genesis.key && lp_keyed(e, l, &at, v))
            }))
    }

    pub fn write(w: &mut BinWriter, all: &Openings) {
        // Unextended manifest-only snapshots keep their original bytes.
        let extended = all.values().any(|x| x.terms.is_some());
        w.u32(all.len() as u32 | (u32::from(extended) << 31));
        for (at, x) in all {
            w.root(at);
            if extended { w.opt(x.terms.as_ref(), |w, t| t.write(w)); }
            w.opt(x.value.as_ref(), |w, v| w.u64(*v));
            w.bytes(&x.observation);
            w.u64(x.issuer.sets);
            w.u8(x.issuer.prices.as_ref().map_or(0, |p| p.len() as u8));
            if let Some(p) = &x.issuer.prices { for &n in p { w.u64(n); } }
            w.u8(u8::from(x.hall.cleared()));
            w.u8(x.hall.rows().count() as u8);
            for (o, sell, credit) in x.hall.rows() {
                w.root(&o.owner);
                w.u64(o.mask);
                w.u64(o.lots);
                w.u64(o.limit);
                w.u8(u8::from(sell));
                w.root(&credit);
            }
        }
    }

    pub fn read(r: &mut BinReader<'_>, max: usize) -> Option<Openings> {
        let header = r.u32()?;
        let extended = header >> 31 != 0;
        let n = (header & 0x7fff_ffff) as usize;
        if n == 0 || n > max { return None; }
        let mut all = Openings::new();
        let bit = |r: &mut BinReader<'_>| match r.u8()? { 0 => Some(false), 1 => Some(true), _ => None };
        for _ in 0..n {
            let at = r.root()?;
            if all.last_key_value().is_some_and(|(prev, _)| *prev >= at) { return None; }
            let terms = if extended { r.opt(creation::Terms::read)? } else { None };
            let value = r.opt(|r| r.u64())?;
            let observation = r.slice(1 << 16)?.to_vec();
            if value.is_none() && !observation.is_empty() { return None; }
            let sets = r.u64()?;
            let prices = match r.u8()? {
                0 => None,
                n @ 2..=16 => Some((0..n).map(|_| r.u64()).collect::<Option<Vec<_>>>()?),
                _ => return None,
            };
            let cleared = bit(r)?;
            let count = usize::from(r.u8()?);
            if count > hall::ORDERS { return None; }
            let mut rows = vec![];
            for _ in 0..count {
                let order = hall::Order { owner: r.root()?, mask: r.u64()?, lots: r.u64()?, limit: r.u64()? };
                rows.push((order, bit(r)?, r.root()?));
            }
            let hall = hall::State::restore(cleared, rows)?;
            all.insert(at, Opening { terms, issuer: partition::State { sets, prices }, hall, value, observation });
        }
        if extended && all.values().all(|x| x.terms.is_none()) { return None; }
        Some(all)
    }

    pub fn view(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger) -> Vec<Value> {
        let at = |k: &Root| hex::encode(address_of(k));
        visible(e, m).into_iter().filter_map(|x| {
            let record = m.bearer.get(&x.issuer)?;
            let source = &m.claims[&x.source];
            let mode = ProofMode::partition(env, ledger, m, &x);
            let hall = x.hall.map(|(home, k)| {
                let rows = record.hall.rows().map(|(o, sell, c)| json!({
                    "owner":at(&o.owner),"sell":sell,"mask":o.mask,"lots":dec(o.lots),"limit":dec(o.limit),
                    "cash":dec(c[0]),"units":[dec(c[1]),dec(c[2])]
                })).collect::<Vec<_>>();
                json!({"address":at(&home),"closes":dec(k.closes),"lot":dec(k.lot),
                    "singleBatch":true,"maxOrders":hall::ORDERS,"cleared":record.hall.cleared(),"orders":rows,"proofMode":mode})
            });
            let Basis::Ranges { cuts } = &x.key.basis else { return None };
            let participant = record.terms.is_some();
            let (name, legs) = if participant {
                (format!("Reported value at slot {} ≥ {}", x.anchor.time, cuts[0]),
                    vec!["Below".to_string(), "At or above".to_string()])
            } else { (source.of.name.clone(), source.of.legs.clone()) };
            Some(json!({"address":at(&x.issuer),"basisOf":at(&x.source),"name":name,
                "participantOpened":participant,"opens":dec(x.key.opens),
                "failurePrices":panzk_zkvm::solana_squared::partition_key::even(2,x.key.q).into_iter().map(dec).collect::<Vec<_>>(),
                "cut":dec(cuts[0]),
                "resolution": if record.issuer.prices.is_some() { "resolved" } else if ledger.slot >= x.key.deadline
                    || (record.value.is_none() && ledger.slot >= x.anchor.time) { "equal_split_at_deadline" }
                    else if record.value.is_some() { "awaiting_resolution" } else { "awaiting_publication" },
                "publicationSlot":dec(x.anchor.time),
                "trust":"Two of these three reporters sign in the publication slot. If publication or resolution misses its window, the set splits equally at the deadline, rounded to whole lamports.",
                "feed":{"address":at(&x.anchor.address()),"time":dec(x.anchor.time),"reporters":x.anchor.reporters.iter().map(at).collect::<Vec<_>>(),
                    "value":record.value.map(dec),"rule":"two_of_three"} ,
                "legs":legs,"q":dec(x.key.q),"sets":dec(record.issuer.sets),
                "deadline":dec(x.key.deadline),"prices":record.issuer.prices.as_ref().map(|p|p.iter().copied().map(dec).collect::<Vec<_>>()),
                "hall":hall,"proofMode":mode,"l1Proved":env.proved}))
        }).collect()
    }

    enum Payment {
        Pair(Transaction),
        Rights(RightsTx),
    }

    struct Plan {
        run: general::Run,
        shape: usize,
        payment: Payment,
        holder: StepLeg,
        tx: Root,
    }

    impl Plan {
        fn room(&self) -> &'static panzk_zkvm::sem_vm::SemTileCounts {
            match self.shape { 0 => lp::room(), 1 => margin_plan::partition_room(), _ => hall::room() }
        }
    }

    // Both the quote and admission start with the committed opening. Only
    // install the new opening on the caller's private copy until acceptance.
    fn plan(env: &Env, m: &mut Markets, ledger: &Ledger, slot: u64, order: &Order) -> Result<Plan, String> {
        let e = env.markets.as_ref().ok_or("no markets")?;
        let pins = e.bearer_shapes.ok_or("no bearer proof keys")?;
        let home = order.home()?;
        let owner = order.owner_key;
        if !env.proved || !env.venues || order.until < slot || home == owner || order.fee >= LIMIT {
            return Err("expected an unexpired venue order on a proof network".into());
        }
        let venue = vk_account(ledger, &home)?;
        let payer = vk_account(ledger, &owner)?;
        let com = narrow(&payer.commitment).ok_or("holder commitment")?;
        let place = Place { tx: ZERO, nonce: venue.nonce, slot, key: home, inst: env.inst };
        let party = general::Parties { holder: owner, number: order.number };
        let action = &order.action;
        let (shape, run, place, moves, rights, salt, number) = if let Some(v) = m.venues.get(&home) {
            if !lp_keyed(e, ledger, &home, v) { return Err("wrong LP account".into()); }
            let salt = [0x4155544f504159, order.number, 0, 0];
            let pair = lp::Payment::Pair { payer: owner, salt };
            let run = |a, pay| lp::plan(&v.key, &v.before, &a, place, pay);
            let p = match *action {
                Action::Lock { shares, open_at } => run(Move::LockShieldedLp { shares, open_at }, lp::Payment::Shares(party))?,
                Action::Burn { epoch, shares } => run(Move::BurnShieldedLp { epoch, shares }, lp::Payment::Shares(party))?,
                Action::Tick => run(Move::TickGauge, pair)?,
                Action::Endow { amount } => run(Move::Endow { amount }, pair)?,
                Action::Trade { delta_lots } => run(Move::TradeWithFeeSplit { route: Route::Ladder { delta_lots } }, pair)?,
                Action::Residual { sell, amount } => lp::pay_flow(&v.key, &v.before, place, owner, salt, &Ask { sell, amount, least: 1 })?.1,
                _ => return Err("expected an LP venue move".into()),
            };
            let next = AutopoieticLeg { key: v.key.clone(), before: p.after, action: Move::TickGauge };
            m.venues.insert(home, Arc::new(next));
            (0, p.run, p.place, p.moves, p.rights, salt, order.number)
        } else {
            let x = creation::all(e, m)?.into_iter().find(|x| x.issuer == home || x.hall.as_ref().is_some_and(|h| h.0 == home))
                .ok_or("unknown bearer account")?;
            if !keyed(e, ledger, m, &x) { return Err("stale bearer opening".into()); }
            let state = m.bearer.get_mut(&x.issuer).ok_or("missing bearer opening")?;
            if home == x.issuer {
                let (what, units) = match *action {
                    Action::Mint { units } => (partition::Action::Mint, units),
                    Action::Merge { units } => (partition::Action::Merge, units),
                    Action::Redeem { kind, units } => (partition::Action::Redeem(kind), units),
                    _ => return Err("expected a partition move".into()),
                };
                let p = partition::plan(&x.key, &state.issuer, what, units, party, place)?;
                state.issuer = p.after;
                (1, p.run, p.place, p.moves, p.rights, ZERO, order.number)
            } else {
                let (_, k) = x.hall.ok_or("no partition hall")?;
                let row = |mask, lots, limit| hall::Order { owner, mask, lots, limit };
                let a = match *action {
                    Action::Bid { mask, lots, limit } => hall::Action::Bid(row(mask, lots, limit)),
                    Action::Offer { mask, lots, limit } => hall::Action::Offer(row(mask, lots, limit)),
                    Action::Clear { prices, ref allocations } => hall::Action::Clear { keeper: owner, prices, allocations: allocations.clone() },
                    Action::Take { index } => hall::Action::Take(index),
                    _ => return Err("expected a hall move".into()),
                };
                let p = hall::plan(&k, &state.hall, &a, place)?;
                if p.participant != owner { return Err("another deposit owner".into()); }
                state.hall = p.after;
                (2, p.run, p.place, p.moves, p.rights, p.salt, p.number)
            }
        };
        let reg = run.key(pins[shape]);
        if !matches(ledger, &home, reg.bound_vk(), run.before_root()) { return Err("venue registration changed".into()); }
        let issuer = StepLeg { key: home, commitment: run.after_root(), moves, auth: Auth::Claimed };
        let cash = -i128::from(moves.lamports) - i128::from(order.fee);
        let cash = i64::try_from(cash).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("holder amount")?;
        let holder = leg(owner, com, cash, (moves.asset, moves.amount.checked_neg().ok_or("token amount")?), Auth::Claimed);
        let payment = if rights.0.is_empty() {
            let legs = if shape == 0 { vec![holder.clone(), issuer] } else { vec![issuer, holder.clone()] };
            let tx = Transaction { salt, legs, fee: order.fee, ..Transaction::default() };
            if tx.digest() != place.tx { return Err("venue payment mismatch".into()); }
            Payment::Pair(tx)
        } else {
            let tx = RightsTx::new(number, vec![issuer], vec![holder.clone()], rights, order.fee).map_err(why)?;
            if tx.digest() != place.tx { return Err("venue rights mismatch".into()); }
            Payment::Rights(tx)
        };
        Ok(Plan { run, shape, payment, holder, tx: place.tx })
    }

    pub fn quote(env: &Env, markets: &Markets, ledger: &Ledger, order: &Order) -> Result<Value, String> {
        let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
        let p = plan(env, &mut markets.clone(), ledger, slot, order)?;
        let execution = p.run.execute()?;
        if !panzk_zkvm::sem_vm::SemTileCounts::of(&execution).fits(p.room()) { return Err("venue proof room exceeded".into()); }
        let a = vk_account(ledger, &order.owner_key)?;
        let moves = p.holder.moves;
        let claim = Claim::Leg { tx: p.tx, key: order.owner_key, commitment: p.holder.commitment, moves,
            before: p.holder.commitment, vk: narrow(&a.vk).ok_or("holder key")?, nonce: a.nonce, slot: order.until };
        let message = claim.digest(&env.inst).ok_or("holder signature digest")?;
        let mut rights = vec![];
        let keys = match &p.payment {
            Payment::Pair(t) => t.legs.iter().map(|l| l.key).collect(),
            Payment::Rights(t) => {
                for (c, n) in &t.rights().0 {
                    let before = c.balance(ledger).map_err(why)?;
                    let after = before.checked_add(*n).ok_or("cell overflow")?;
                    if after.unsigned_abs() >= LIMIT || (c.owner == c.home && after > 0) || (c.owner != c.home && after < 0) {
                        return Err("insufficient bearer position".into());
                    }
                    if c.owner == order.owner_key {
                        rights.push(json!({"kind":dec(c.kind),"asset":dec(c.asset()),"balance":before.to_string(),"change":n.to_string()}));
                    }
                }
                t.names()
            }
        };
        let at = |x| hex::encode(address_of(x));
        Ok(json!({"tx":at(&p.tx),"holder":at(&order.owner_key),"home":order.address,
            "message_hex":at(&message),"nonce":dec(a.nonce),"slot":dec(slot),"until":dec(order.until),
            "keys":keys.iter().map(at).collect::<Vec<_>>(),"lamports":moves.lamports.to_string(),
            "asset":dec(moves.asset),"amount":moves.amount.to_string(),"rights":rights,"proofMode":ProofMode::L1Proof}))
    }

    impl Work {
        pub(crate) fn venue_order(&mut self, env: &Env, order: &Order, signature_hex: &str, prove: bool) -> Result<Value, String> {
            let mut m = self.state.markets.clone().ok_or("no markets")?;
            let mut p = plan(env, &mut m, self.batch.ledger(), self.slot(), order)?;
            let sig = Signature::from_bytes(&hex::decode(signature_hex).map_err(why)?).ok_or("one-time signature")?;
            if sig.nonce != vk_account(self.batch.ledger(), &order.owner_key)?.nonce { return Err("wrong holder nonce".into()); }
            let first = self.batch.claims().len();
            let desc = crate::core::bearer_descriptor(NAMES[p.shape])?;
            let mut signed = None;
            match &mut p.payment {
                Payment::Pair(t) => {
                    t.legs[usize::from(p.shape != 0)].auth = Auth::SignedUntil(sig, order.until);
                    self.run_shown(t, vec![None])?;
                    self.mark_recursive();
                }
                Payment::Rights(tx) => {
                    self.issue(tx)?;
                    let by = Signed { by: sig, until: order.until };
                    let key = p.run.key(desc.digest());
                    let exec = rights_proof::run(&env.inst, &ZERO, tx, &self.batch.claims()[first..], &[&key], std::slice::from_ref(&by)).map_err(why)?;
                    if !panzk_zkvm::sem_vm::SemTileCounts::of(&exec).fits(rights_proof::room()) {
                        return Err("issue exceeds the signed rights room".into());
                    }
                    signed = Some(by);
                }
            }
            let claims = &self.batch.claims()[first..];
            p.run.check_leg(&env.inst, &claims[0], desc.digest())?;
            let exec = p.run.execute()?;
            if !panzk_zkvm::sem_vm::SemTileCounts::of(&exec).fits(p.room()) { return Err("venue proof room exceeded".into()); }
            if prove {
                let seed = env.seed(b"bound venue", &[&address_of(&p.tx), &self.slot().to_le_bytes()]);
                let leg = p.run.bound(&env.inst, &claims[0], &desc, p.room(), seed)?;
                let program = ProgramCall::from_node_bytes(&leg.node_bytes().map_err(why)?)?;
                let proof = if let (Payment::Rights(tx), Some(signed)) = (&p.payment, signed) {
                    let changes = if p.shape == 0 {
                        let (cell, units) = tx.rights().0[0];
                        Changes::Single { kind: cell.kind, units }
                    } else { Changes::Cells(tx.rights().clone()) };
                    let issue = Issue { program, number: tx.number(), changes, signed };
                    issue.checked(&env.inst, claims)?;
                    Proof::Issued(Box::new(issue))
                } else {
                    program.check_node(&env.inst, &claims[0])?;
                    Proof::Proven(Box::new(program))
                };
                self.set_proof(first, proof);
            }
            self.state.markets = Some(m);
            Ok(json!({"address":order.address,"tx":hex::encode(address_of(&p.tx)), "proofMode":ProofMode::L1Proof}))
        }
    }

    pub fn pending(e: &MarketsEnv, m: &Markets, slot: u64) -> Vec<Root> {
        visible(e, m).into_iter().filter_map(|x| {
            let record = m.bearer.get(&x.issuer)?;
            (record.value.is_some() && record.issuer.prices.is_none() &&
                (x.anchor.time..x.key.deadline).contains(&slot)).then_some(x.issuer)
        }).collect()
    }

    pub fn visible(e: &MarketsEnv, m: &Markets) -> Vec<Listing> {
        creation::all(e, m).unwrap_or_else(|err| {
            eprintln!("invalid bearer market configuration: {err}");
            vec![]
        })
    }

    /// Capture the final ledger of the publication slot, not an intermediate
    /// opening from the transaction that posted the value.
    pub fn follow(env: &Env, m: &mut Markets, ledger: &Ledger) -> Result<Option<u64>, String> {
        let Some(e) = &env.markets else { return Ok(None) };
        let mut first = None;
        for x in creation::all(e, m)? {
            let s = m.bearer.get_mut(&x.issuer).ok_or("missing partition")?;
            let Some(value) = s.value else { continue };
            let time = x.anchor.time;
            if s.issuer.prices.is_some() || ledger.slot >= x.key.deadline { continue; }
            first = Some(first.map_or(time, |n: u64| n.min(time)));
            if ledger.slot == time {
                let Rule::Path(path) = &x.key.rule else { return Err("expected feed path".into()) };
                let shown = show_ledger(&path.feed, time, ledger, &|_| Some([x.anchor.terms(), [value, time, 1, 0]]))
                    .ok_or("missing feed opening")?;
                s.observation.clear();
                shown.write(&mut s.observation);
            }
        }
        Ok(first)
    }

    fn place(inst: Root, ledger: &Ledger, slot: u64, key: Root) -> Result<Place, String> {
        Ok(Place { inst, key, nonce: vk_account(ledger, &key)?.nonce, slot, tx: ZERO })
    }

    fn listed(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger, issuer: Root) -> Result<Listing, String> {
        let x = creation::all(e, m)?.into_iter().find(|x| x.issuer == issuer).ok_or("no bearer issuer")?;
        if !env.proved || !env.venues || !keyed(e, ledger, m, &x) { return Err("unregistered feed".into()); }
        Ok(x)
    }

    pub fn publication_quote(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger, issuer: Root,
        pair: usize, value: u64) -> Result<Value, String> {
        let x = listed(env, e, m, ledger, issuer)?;
        let at = place(env.inst, ledger, x.anchor.time, x.anchor.address())?;
        let p = x.anchor.publish(at, value, pair)?;
        if ledger.slot >= x.anchor.time || m.bearer[&issuer].value.is_some() { return Err("publication window closed".into()); }
        let mut signers = vec![];
        for key in p.signers {
            let v = vk_account(ledger, &key)?;
            let com = narrow(&v.commitment).ok_or("reporter commitment")?;
            let c = Claim::Leg { tx: p.place.tx, key, commitment: com, moves: Moves::default(),
                before: com, vk: narrow(&v.vk).ok_or("reporter key")?, nonce: v.nonce, slot: at.slot };
            signers.push(json!({"address":hex::encode(address_of(&key)), "nonce":dec(v.nonce),
                "message_hex":hex::encode(address_of(&c.digest(&env.inst).ok_or("reporter message")?))}));
        }
        Ok(json!({"tx": hex::encode(address_of(&p.place.tx)), "signers":signers, "slot":dec(at.slot), "value":dec(value)}))
    }

    impl Work {
        pub(crate) fn feed_action(&mut self, env: &Env, act: &MarketAct, prove: bool) -> Result<Value, String> {
            let e = env.markets.as_ref().ok_or("no markets")?;
            let mut m = self.state.markets.clone().ok_or("no markets")?;
            let issuer = match act {
                MarketAct::PublishFeed { issuer, .. } | MarketAct::ResolveFeed { issuer, .. } => *issuer,
                _ => return Err("expected a feed action".into()),
            };
            let ledger = self.batch.ledger();
            let x = listed(env, e, &m, ledger, issuer)?;
            let state = m.bearer.get_mut(&issuer).ok_or("no partition")?;
            if state.issuer.prices.is_some() { return Err("already resolved".into()); }
            let anchor = place(env.inst, ledger, self.slot(), x.anchor.address())?;
            let zero = |key, commitment| leg(key, commitment, 0, (NATIVE, 0), Auth::Claimed);
            let (salt, legs, runs, result) = match act {
                MarketAct::PublishFeed { pair, value, signatures, .. } => {
                    if state.value.is_some() { return Err("feed already published".into()); }
                    let p = x.anchor.publish(anchor, *value, *pair)?;
                    let mut legs = vec![zero(anchor.key, p.post)];
                    for (key, encoded) in p.signers.into_iter().zip(signatures) {
                        let a = vk_account(ledger, &key)?;
                        let sig = Signature::from_bytes(&hex::decode(encoded).map_err(why)?).ok_or("reporter signature")?;
                        if sig.nonce != a.nonce { return Err("stale reporter signature".into()); }
                        legs.push(leg(key, narrow(&a.commitment).ok_or("reporter opening")?, 0, (NATIVE, 0), Auth::Signed(sig)));
                    }
                    // The transaction updates a single anchor. Every issuer
                    // referencing it must see that identical publication.
                    for sibling in creation::all(e, &m)? {
                        if sibling.anchor.address() == anchor.key {
                            let opening = m.bearer.get_mut(&sibling.issuer).ok_or("missing partition")?;
                            if opening.value.replace(*value).is_some() { return Err("feed already published".into()); }
                        }
                    }
                    (p.salt, legs, vec![(3, p.run)], json!({"published":dec(*value)}))
                }
                MarketAct::ResolveFeed { number, .. } => {
                    let mut bytes = state.observation.as_slice();
                    let shown = Shown::read(&mut bytes).filter(|_| bytes.is_empty()).ok_or("no finalized feed observation")?;
                    let at = place(env.inst, ledger, self.slot(), issuer)?;
                    let p = x.anchor.resolve(&x.key, state.issuer.sets, at, anchor, *number, &shown, &env.world.seen)?;
                    if state.value != Some(p.value) { return Err("different observed value".into()); }
                    let legs = vec![zero(issuer, p.post), zero(anchor.key, p.observe.after_root())];
                    let result = json!({"value":dec(p.value),"prices":p.prices.iter().copied().map(dec).collect::<Vec<_>>()});
                    state.issuer.prices = Some(p.prices);
                    (p.salt, legs, vec![(1, p.resolve), (3, p.observe)], result)
                }
                _ => unreachable!(),
            };
            let first = self.batch.claims().len();
            self.run_shown(&Transaction { salt, legs, ..Transaction::default() }, vec![None; runs.len()])?;
            self.mark_recursive();
            for (i, (shape, run)) in runs.into_iter().enumerate() {
                let desc = crate::core::bearer_descriptor(NAMES[shape])?;
                let claim = &self.batch.claims()[first+i];
                let room = if shape == 3 { partition_feed::room() } else { margin_plan::partition_room() };
                run.check_leg(&env.inst, claim, desc.digest())?;
                if !panzk_zkvm::sem_vm::SemTileCounts::of(&run.execute()?).fits(room) { return Err("feed proof room exceeded".into()); }
                if prove {
                    let seed = env.seed(b"partition feed", &[&address_of(&claim.digest(&env.inst).ok_or("feed claim")?)]);
                    let proof = run.bound(&env.inst, claim, &desc, room, seed)?;
                    let call = ProgramCall::from_node_bytes(&proof.node_bytes().map_err(why)?)?;
                    call.check_node(&env.inst, claim)?;
                    self.set_proof(first+i, Proof::Proven(Box::new(call)));
                }
            }
            self.state.markets = Some(m);
            Ok(result)
        }
    }
}
