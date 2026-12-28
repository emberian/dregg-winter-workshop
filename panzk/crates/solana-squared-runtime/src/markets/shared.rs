// SPDX-License-Identifier: AGPL-3.0-or-later
//! One canonical account per pair and terms, created by the first poster.
//! The personal listings and the seeded house keep their original keys.
use super::*;
use fission_lob::shared as lob;
use panzk_zkvm::solana_squared::{
    fission::PoolKey,
    fission_child,
    step::{Signature, closing, sig_ok},
};
use panzk_zkvm::verifier_machine::Descriptor;
use std::sync::{Arc, Mutex};

fn descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(crate::core::installed(lob::NAME)?)).clone())
}

fn empty([min_quote, min_base]: [u64; 2]) -> lob::Book {
    lob::Book { min_quote, min_base, ..Default::default() }
}

pub(super) fn home(terms: Terms, asset: u64, minima: [u64; 2]) -> Result<(Root, Root), String> {
    let vk = fission_child::key_of(&PoolKey { terms, asset }, descriptor()?.digest()).bound_vk();
    let initial = empty(minima);
    if !initial.ok() {
        return Err("invalid shared book minima".into());
    }
    Ok((home_of(&vk, None, &initial.commitment(), 0), vk))
}

impl MarketsEnv {
    pub(crate) fn shared_act(&self, act: &MarketAct) -> bool {
        let Some((k, _)) = self.shared else { return false };
        match act {
            MarketAct::Order { venue, .. } => *venue == k,
            MarketAct::Quote { book, .. } => *book == k,
            _ => false,
        }
    }

    pub(crate) fn known_shared(&self, k: &Root, m: &Markets, l: &Ledger) -> bool {
        self.shared.is_some_and(|(at, vk)| {
            at == *k
                && m.shared.as_ref().is_some_and(|b| {
                    b.ok()
                        && [b.min_quote, b.min_base] == self.shared_minimum
                        && l.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk) && v.commitment == wide(&b.commitment()))
                })
        })
    }

    pub(crate) fn cross(&self, m: &Markets, actor: Root, ask: Ask, once: u64) -> Option<(lob::Action, lob::Fill)> {
        let (market, _) = self.shared?;
        let a = lob::Action { market, actor, once, op: LobOp::Take { ask, limit: Some(if ask.sell { 0 } else { u64::MAX }) } };
        let f = lob::preview(m.shared.as_ref()?, &self.listing_key(), a).ok()?;
        Some((a, f))
    }
}

pub(super) fn write(w: &mut BinWriter, b: &lob::Book) {
    write_pool(w, &b.reserves);
    w.u64(b.next);
    w.u64(b.min_quote);
    w.u64(b.min_base);
    for r in b.leaves.iter() {
        let s = r.slot;
        w.bool(s.maker != 0);
        if s.maker == 0 {
            continue;
        }
        w.root(&r.owner);
        for n in [r.once, s.price, s.qty, s.seq, s.owed] {
            w.u64(n);
        }
        w.bool(s.ask);
    }
}

pub(super) fn read(r: &mut BinReader<'_>) -> Option<lob::Book> {
    let mut b = lob::Book { reserves: read_pool(r)?, next: r.u64()?, min_quote: r.u64()?, min_base: r.u64()?, ..Default::default() };
    for leaf in b.leaves.iter_mut() {
        if !r.bool()? {
            continue;
        }
        let (owner, once, price, qty, seq, owed, ask) = (r.root()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.bool()?);
        *leaf = lob::Receipt { owner, once, slot: Slot { maker: seq.checked_add(1)?, price, qty, seq, owed, ask } };
    }
    b.ok().then_some(b)
}

pub(super) fn view(k: Root, b: &lob::Book) -> Value {
    let mut makers = Vec::new();
    let slots: Vec<_> = b
        .leaves
        .iter()
        .map(|r| {
            let s = r.slot;
            let maker = if s.maker == 0 {
                0
            } else {
                let owner = hex::encode(address_of(&r.owner));
                if let Some(i) = makers.iter().position(|k| *k == owner) {
                    i + 1
                } else {
                    makers.push(owner);
                    makers.len()
                }
            };
            let mut shown = json!({"maker":maker, "orderId":dec(s.maker), "ask":s.ask, "price":dec(s.price),
                "qty":dec(s.qty), "owed":dec(s.owed), "seq":dec(s.seq)});
            if s.maker != 0 {
                // Already public on the signed posting leg. It remains part of
                // the fills root even when the maker has since used other nonces.
                shown["postingNonce"] = json!(dec(r.once));
            }
            shown
        })
        .collect();
    let root = b.root();
    json!({"address":hex::encode(address_of(&k)), "house":false, "shared":true, "proofMode":ProofMode::L1Proof,
        "l1Proved":true, "takersOnly":false, "batchStepLimit":lob::K, "capacity":lob::CAPACITY,
        "minQuote":dec(b.min_quote), "minBase":dec(b.min_base), "nextOrderId":dec(b.next+1), "ordersRoot":hex::encode(address_of(&root.orders)),
        "reserves":{"lamports":dec(b.reserves.lamports),"tokens":dec(b.reserves.tokens),
            "fees":dec(b.reserves.fees),"withheld":dec(b.reserves.withheld)},
        "fillsRoot":hex::encode(address_of(&root.fills)), "makers":makers, "slots":slots})
}

impl MarketsEnv {
    /// Recover the shared book without replaying its trades. The caller
    /// supplies an account already opened at `address` under its settled
    /// ledger root, and the corresponding shared row of GET /markets.
    pub fn open_shared_book(&self, address: Root, account: &Account, row: &Value) -> Option<lob::Book> {
        let (market, vk) = self.shared?;
        if market != address {
            return None;
        }
        open_view(address, vk, self.asset, self.shared_minimum, account, row)
    }
}

fn open_view(k: Root, vk: Root, asset: u64, minima: [u64; 2], account: &Account, row: &Value) -> Option<lob::Book> {
    use panzk_zkvm::solana_squared::shielded_note::words;
    let v = account.as_vk()?;
    if v.vk != wide(&vk) {
        return None;
    }
    let slots = row["slots"].as_array()?;
    let makers = row["makers"].as_array()?;
    if slots.len() != lob::CAPACITY || makers.len() > lob::CAPACITY {
        return None;
    }
    let number = |n: &Value| n.as_str()?.parse::<u64>().ok();
    let mut book = empty(minima);
    book.next = number(&row["nextOrderId"])?.checked_sub(1)?;
    let p = &row["reserves"];
    book.reserves = Pool {
        lamports: number(&p["lamports"])?, tokens: number(&p["tokens"])?,
        fees: number(&p["fees"])?, withheld: number(&p["withheld"])?,
    };
    for (s, r) in slots.iter().zip(book.leaves.iter_mut()) {
        let index = usize::try_from(s["maker"].as_u64()?).ok()?;
        if index == 0 {
            continue;
        }
        let owner = makers.get(index - 1)?.as_str()?;
        r.owner = words(&decode_hex_exact::<32>("maker", owner).ok()?);
        r.once = number(&s["postingNonce"])?;
        r.slot = Slot {
            maker: number(&s["orderId"])?, ask: s["ask"].as_bool()?, price: number(&s["price"])?,
            qty: number(&s["qty"])?, owed: number(&s["owed"])?, seq: number(&s["seq"])?,
        };
    }
    if !book.ok() || wide(&book.commitment()) != v.commitment {
        return None;
    }
    let holds = account.holds();
    let [cash, base] = book.reserves.holds();
    // The canonical rendering checks the redundant roots, minima, compact
    // maker indices and empty slots too. A newer shape requires a new reader.
    if net(&holds, NATIVE) != i128::from(cash) || net(&holds, asset) != i128::from(base) || &view(k, &book) != row {
        return None;
    }
    Some(book)
}

#[test]
fn public_snapshot_opens_without_maker_history() {
    let k = [21; 4];
    let vk = [22; 4];
    let asset = 9;
    let minima = [100, 25];
    let mut b = empty(minima);
    b.next = 202;
    b.reserves = Pool { lamports: 43, tokens: 37, fees: 17, withheld: 3 };
    b.leaves[7] = lob::Receipt {
        owner: [44; 4], once: (1 << 54) + 5,
        slot: Slot { maker: 170, ask: true, price: 4_000_000, qty: 37, seq: 169, owed: 43 },
    };
    let account = |cash| Account::Vk(VkAccount {
        vk: wide(&vk), floor: None, commitment: wide(&b.commitment()),
        port: vec![(NATIVE, cash), (asset, 40)], nonce: 250,
    });
    let row = view(k, &b);
    let read = |data: &Value| open_view(k, vk, asset, minima, &account(60), data);
    assert_eq!(read(&row).as_ref(), Some(&b));
    assert_eq!(row["slots"][7]["postingNonce"], "18014398509481989");
    for (path, value) in [
        ("/slots/7/postingNonce", json!("1")), ("/slots/7/owed", json!("42")),
        ("/slots/7/maker", json!(2)), ("/slots/0/orderId", json!("1")),
        ("/nextOrderId", json!("0")), ("/makers/0", json!("11".repeat(32))),
        ("/reserves/fees", json!("16")), ("/reserves/withheld", json!("0")),
        ("/ordersRoot", Value::Null), ("/fillsRoot", Value::Null),
    ] {
        let mut bad = row.clone();
        *bad.pointer_mut(path).unwrap() = value;
        assert!(read(&bad).is_none(), "{path}");
    }
    assert!(open_view(k, vk, asset, minima, &account(59), &row).is_none());
    assert!(open_view(k, [23; 4], asset, minima, &account(60), &row).is_none());
    assert!(open_view(k, vk, asset, [100, 26], &account(60), &row).is_none());
}

impl Work {
    /// The claim comes first, including when its counterparty is the notes account.
    pub(crate) fn shared_leg(
        &self,
        env: &Env,
        e: &MarketsEnv,
        at: &lob::Book,
        a: lob::Action,
        f: &lob::Fill,
        prove: bool,
    ) -> Result<(StepLeg, Option<Proof>), String> {
        let shape = descriptor()?;
        let key = e.listing_key();
        let registration = fission_child::key_of(&key, shape.digest());
        let v = vk_account(self.batch.ledger(), &a.market)?;
        let pre = at.commitment();
        if v.vk != wide(&registration.bound_vk()) || v.commitment != wide(&pre) {
            return Err("shared book key or opening changed".into());
        }
        let slot = self.batch.ledger().slot;
        let proof = if prove {
            let seed = env.seed(b"shared listing", &[&address_of(&f.tx), &address_of(&pre), &v.nonce.to_le_bytes(), &slot.to_le_bytes()]);
            let (_, proof) = lob::prove(at, &key, a, env.inst, v.nonce, slot, seed).map_err(why)?;
            let leg = closing::ProvenLeg { key: registration, shape: (*shape).clone(), proof };
            let call = closing::ProgramCall::from_node_bytes(&leg.node_bytes().map_err(why)?)?;
            Some(Proof::Proven(Box::new(call)))
        } else {
            lob::run(at, &key, a, env.inst, v.nonce, slot).map_err(why)?;
            None
        };
        Ok((StepLeg { key: a.market, commitment: f.after.commitment(), moves: f.moves, auth: Auth::Claimed }, proof))
    }

    pub(crate) fn shared_fill(&mut self, env: &Env, act: &MarketAct, prove: bool) -> Result<Value, String> {
        let (e, mut m) = self.venues(env)?;
        let (market, vk) = e.shared.filter(|_| e.shared_act(act)).ok_or("no shared book")?;
        let (actor, op, fee, until, once, signature) = match act {
            MarketAct::Quote { owner_key, slot, ask, price, qty, fee, until, once, signature_hex, signer_pubkey_hex, .. }
                if signer_pubkey_hex.is_empty() =>
            {
                let quote = Quote { slot: 0, ask: *ask, price: *price, qty: *qty };
                (*owner_key, LobOp::Quote { maker: *slot, quote }, *fee, *until, *once, signature_hex)
            }
            MarketAct::Order { owner_key, sell, amount, least, limit: Some(price), fee, until, once, signature_hex, signer_pubkey_hex, .. }
                if signer_pubkey_hex.is_empty() =>
            {
                let ask = Ask { sell: *sell, amount: *amount, least: *least };
                let limit = Some(price.parse().map_err(|_| "a one-word limit")?);
                (*owner_key, LobOp::Take { ask, limit }, *fee, *until, *once, signature_hex)
            }
            _ => return Err("a shared book needs a one-time signature and an explicit limit".into()),
        };
        let v = vk_account(self.batch.ledger(), &actor)?;
        let commitment = narrow(&v.commitment).ok_or("an account commitment")?;
        let nonce = v.nonce;
        if once != Some(nonce) {
            return Err("sign the current account nonce".into());
        }
        let a = lob::Action { market, actor, op, once: nonce };
        let at = m.shared.get_or_insert_with(|| empty(e.shared_minimum));
        let f = lob::preview(at, &e.listing_key(), a).map_err(why)?;
        let other = f.other(fee).ok_or("an amount")?;
        let sig = Signature::from_bytes(&crate::book::unhex("signature_hex", signature)?).ok_or("a one-time signature")?;
        let word = self.batch.leg_digest_until(&f.tx, &actor, &commitment, &other, nonce, until).ok_or("a leg")?;
        if self.batch.ledger().slot > until || sig.nonce != nonce || !narrow(&v.vk).is_some_and(|vk| sig_ok(&vk, nonce, &word, &sig)) {
            return Err("the book changed. Quote and sign this fill again".into());
        }
        if self.batch.ledger().get(&market).is_none() {
            self.register(vk);
            if self.batch.create(vk, None, at.commitment(), 0).map_err(why)? != market {
                return Err("another book address".into());
            }
        }
        let (first, proof) = self.shared_leg(env, e, at, a, &f, prove)?;
        let legs = vec![first, StepLeg { key: actor, commitment, moves: other, auth: Auth::SignedUntil(sig, until) }];
        self.run_shown(&Transaction { salt: f.salt, legs, fee, ..Transaction::default() }, vec![proof])?;
        self.mark_recursive();
        *at = f.after;
        self.state.markets = Some(m);
        Ok(match f.answer {
            Answer::Moved(g) => json!({"gained":g.map(|n|n.to_string()),"filled":true,"proof":true,"proofMode":ProofMode::L1Proof}),
            Answer::Paid(n) => json!({"paid":dec(n),"filled":true,"proofSteps":f.steps,"proof":true,"proofMode":ProofMode::L1Proof}),
        })
    }
}
