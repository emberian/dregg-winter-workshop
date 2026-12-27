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
