// SPDX-License-Identifier: AGPL-3.0-or-later
//! A public, proof-settled localnet, three separate wallets and three L1 payers.
//! No wallet process is running when a posted bid is filled.
use super::*;
use panzk_zkvm::solana_squared::{fission_child, fission_lob::Slot, step::{Signature, closing}};
use solana_squared_node::{cli::fresh_secret, l1::L1Rpc as _};
use std::{fs, process::Command};

const L1_FEE: u64 = 5_000; // one local Solana signature for each deposit
const EXTRA: u64 = 100_000_000; // covers the deposit record rent until settlement

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

// Run the extension's native signing module once in a new process. The only
// state it inherits is its own local test files. Never hand a node the seed.
#[test]
#[ignore = "child of the shared book localnet test"]
fn wallet_session() {
    let dir = PathBuf::from(std::env::var_os("SSQ_BOOK_WALLET").unwrap());
    let pins = read(dir.join("pins"));
    let mut seed: [u8; 32] = fs::read(dir.join("seed")).unwrap().try_into().unwrap();
    solana2_wallet::open(&mut seed);
    let call = |v: Value| -> Value {
        let out = solana2_wallet::call(v.to_string().as_bytes(), &[]).unwrap();
        serde_json::from_str(&out.to_string()).unwrap()
    };
    let vk = call(json!({"oneTimeKeyIn":{"vault":pins["vault"]}}));
    let mut req = read(dir.join("request"));
    let response = if req.is_null() {
        let address = call(json!({"accountAt":{"key":vk}}));
        json!({"vk":vk, "address":address})
    } else {
        let path = dir.join("used");
        let mut history = read(&path);
        let update = &mut req["update"];
        assert_eq!(update["key"], vk);
        let nonce = num(&update["nonce"]);
        assert_eq!(history.as_array().unwrap().len() as u64, nonce);
        update["signed"] = history.clone();
        let review = call(json!({"review":{"pins":pins,"request":req}}));
        assert!(review["refused"].is_null(), "{review}");
        let signed = call(json!({"authorize":{"pins":pins,"request":req,
            "shown":review["shown"],"random":hex::encode(fresh_secret().unwrap())}}));
        assert!(signed["change"].is_null());
        assert_eq!(signed["uses"].as_array().unwrap().len(), 1);
        assert_eq!(num(&signed["uses"][0]["nonce"]), nonce);
        history.as_array_mut().unwrap().push(signed["uses"][0]["nonce"].clone());
        fs::write(path, history.to_string()).unwrap();
        signed
    };
    solana2_wallet::lock();
    fs::write(dir.join("response"), response.to_string()).unwrap();
}

fn session(dir: &Path, request: Value) -> Value {
    fs::write(dir.join("request"), request.to_string()).unwrap();
    let result = Command::new(std::env::current_exe().unwrap())
        .args(["--ignored", "--exact", "shared_book::localnet::wallet_session", "--nocapture"])
        .env("SSQ_BOOK_WALLET", dir).status().unwrap();
    assert!(result.success());
    // A mistyped test filter cannot pass by reusing a previous reply.
    let response = read(dir.join("response"));
    fs::remove_file(dir.join("response")).unwrap();
    response
}

// The opening is authenticated directly against the local Solana vault.
// Its last five words are fees, inbox, vault, slot and bond pool.
fn opened(n: &Net, key: Root) -> (Shown, u64) {
    let v = n.get(&format!("/light/account/{}", hex_of(&key)));
    let bytes = unhex(&v["account_hex"]);
    let mut rest = bytes.as_slice();
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).unwrap();
    let wire = unhex(&v["opening_hex"]);
    let opening = AccountOpening::from_bytes(&wire).unwrap();
    let vault = n.see();
    assert_eq!(num(&v["seq"]) + 1, vault.seq);
    assert_eq!(wide(&opening.root(&key, &account).unwrap()).as_slice(), vault.state);
    let fees = u64::from_le_bytes(wire[wire.len() - 40..][..8].try_into().unwrap());
    let nonce = account.as_vk().unwrap().nonce;
    let lamports = u64::try_from(net(&account.holds(), NATIVE)).unwrap();
    (Shown { account, nonce, lamports }, fees)
}

struct Trader {
    dir: tempfile::TempDir,
    at: Root,
    vk: Root,
    payer: [u8; 32],
}

impl Trader {
    fn new(pins: Value) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path();
        fs::write(path.join("pins"), pins.to_string()).unwrap();
        fs::write(path.join("seed"), fresh_secret().unwrap()).unwrap();
        fs::write(path.join("used"), "[]").unwrap();
        let address = session(path, Value::Null);
        let (vk, at) = (root(&address["vk"]), root(&address["address"]));
        assert_eq!(at, home_of(&vk, None, &COMMITMENT, 0));
        let sk = SigningKey::from_bytes(&fresh_secret().unwrap());
        fs::write(path.join("test-payer"), hex::encode(sk.to_bytes())).unwrap();
        Self { dir, at, vk, payer: addr(&sk) }
    }

    fn funded(n: &Net, amount: u64) -> Self {
        let m = n.m().cipherclerk_network_json().unwrap();
        let who = Self::new(json!({"bridge":m["bridge"],"vault":m["vault"],"chain":m["chain"],"instance":m["instance"]}));
        let (vk, at, payer) = (who.vk, who.at, who.payer);
        n.act(|_| MempoolAction::CreateAccount { vk, commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
        let file = who.dir.path().join("test-payer");
        let client = SolanaRpcL1Client::from_manifest(n.m(), Some(&file), None).unwrap();
        client.airdrop_rpc(&payer, amount + EXTRA).unwrap();
        let before = client.balance(&payer).unwrap();
        client.deposit(amount, &solana_key(&address_of(&at)), None).unwrap();
        n.still();
        let debit = before - client.balance(&payer).unwrap();
        // Deposit records are closed asynchronously, returning rent to their payer.
        let rent = client.rpc.rent_exempt_minimum(dsig_solana_wire::bridge_vault::DEPOSIT_LEN).unwrap();
        let held = debit - amount - L1_FEE;
        assert!(held == 0 || held == rent, "unexplained deposit debit {debit}");
        let a = who.account(n);
        assert_eq!((a.nonce, a.lamports), (0, amount));
        println!("funded {} from {} deposit={amount} L1 debit={debit} L1 fee={L1_FEE} rent outstanding={held}", hex_of(&at), hex::encode(payer));
        who
    }

    fn account(&self, n: &Net) -> Shown {
        let a = opened(n, self.at).0;
        let v = a.account.as_vk().unwrap();
        assert_eq!((v.vk, v.commitment), (wide(&self.vk), wide(&COMMITMENT)));
        a
    }

    fn sign(&self, nonce: u64, what: Value, cash: u64, until: u64, salt: Root) -> Value {
        let signed = session(self.dir.path(), json!({"update":{
            "key":hex_of(&self.vk), "nonce":nonce.to_string(), "commitment":hex::encode(wide(&COMMITMENT)),
            "what":what, "lamports":cash.to_string(), "fee":FEE.to_string(), "maxFee":FEE.to_string(),
            "until":until.to_string(), "salt":hex_of(&salt)
        }}));
        assert_eq!(root(&signed["from"]), self.at);
        assert_eq!(num(&signed["until"]), until);
        signed
    }
}

struct Venue {
    key: PoolKey,
    market: Root,
    vk: Root,
    book: Book,
}

impl Venue {
    fn new(n: &Net) -> Self {
        let cfg = n.m().genesis_markets.as_ref().unwrap();
        assert_eq!((cfg.house_lamports, cfg.house_tokens), (0, 0));
        let e = solana_squared_node::markets::MarketsEnv::of(cfg).unwrap();
        assert_eq!(e.terms, terms());
        let key = PoolKey { terms: e.terms, asset: e.asset };
        let shape = closing::descriptor(&artifacts().join("sem_vm/verifier"), shared::NAME).unwrap();
        let vk = fission_child::key_of(&key, shape.digest()).bound_vk();
        let book = Book::default();
        let market = home_of(&vk, None, &book.commitment(), 0);
        let launch = &n.get("/markets")["openSharedBook"];
        assert_eq!(launch["proofMode"], "l1_proof");
        assert_eq!(root(&launch["address"]), market);
        assert_ne!(market, e.book);
        Self { key, market, vk, book }
    }

    fn quote(&self, n: &Net, amount: u64) -> Result<Value, String> {
        n.post("/markets/quote", &json!({"venue":"book", "address":hex_of(&self.market),
            "sell":true, "amount":amount.to_string()}))
    }

    // A settled account binds reserves, both trees and the next order ID.
    // Check what a restarting wallet sees, including the owner indirection
    // which can change when another maker collects.
    fn reload(&self, n: &Net, retained: u64) -> Book {
        let (a, fees) = opened(n, self.market);
        let v = a.account.as_vk().unwrap();
        assert_eq!(v.vk, wide(&self.vk));
        assert_eq!(fees, (1 + a.nonce) * FEE); // inventory purchase, then each shared action
        assert_eq!(num(&n.get("/state")["ledgerFees"]), fees);
        let m = n.get("/markets");
        let view = m["books"].as_array().unwrap().iter().find(|b| b["address"] == hex_of(&self.market)).unwrap();
        assert_eq!(view["proofMode"], "l1_proof");
        assert_eq!(view["shared"], true);
        assert_eq!(view["house"], false);
        let mut b = Book {
            next: num(&view["nextOrderId"]) - 1,
            min_quote: num(&view["minQuote"]), min_base: num(&view["minBase"]),
            reserves: Pool {
                lamports: a.lamports.checked_sub(retained).unwrap(),
                tokens: a.holds(self.key.asset).try_into().unwrap(), fees: retained, withheld: 0,
            },
            ..Book::default()
        };
        let slots = view["slots"].as_array().unwrap();
        assert_eq!(slots.len(), shared::CAPACITY);
        for (shown, r) in slots.iter().zip(b.leaves.iter_mut()) {
            let id = num(&shown["orderId"]);
            if id == 0 {
                assert_eq!(num(&shown["maker"]), 0);
                continue;
            }
            let i = num(&shown["maker"]) as usize;
            let [price, qty, owed, seq] = ["price", "qty", "owed", "seq"].map(|k| num(&shown[k]));
            // /markets omits the posting nonce. In this experiment each
            // owner's first two actions post consecutive bids, at 0 and 1.
            r.once = (id - 1) % 2;
            r.owner = root(&view["makers"][i - 1]);
            r.slot = Slot { maker: id, price, qty, owed, seq, ask: shown["ask"].as_bool().unwrap() };
        }
        assert!(b.ok());
        assert_eq!(wide(&b.commitment()), v.commitment);
        let tree = b.root();
        assert_eq!((root(&view["ordersRoot"]), root(&view["fillsRoot"])), (tree.orders, tree.fills));
        println!("settled seq={} book_nonce={} network_fees={fees} {:?} root={}",
            n.see().seq, a.nonce, b.reserves, hex::encode(n.see().state));
        b
    }

    fn sign(&self, n: &Net, who: &Trader, op: LobOp) -> (MarketAct, shared::Fill) {
        let a = who.account(n);
        let (actor, once, market) = (who.at, a.nonce, self.market);
        let f = shared::preview(&self.book, &self.key, Action { market, actor, op, once }).unwrap();
        let until = n.still().1 + 5;
        let slip = |s: [u64; 8]| json!({"market":hex_of(&market), "asset":self.key.asset.to_string(),
            "slip":s.map(|v| v.to_string())});
        let sign = |what| {
            let signed = who.sign(a.nonce, what, 0, until, n.salt());
            assert_eq!(root(&signed["tx"]), f.tx);
            let sig = Signature::from_bytes(&unhex(&signed["auth"][0])).unwrap();
            let digest = n.leg(&f.tx, &actor, &a, &who.vk, &COMMITMENT, f.other(FEE).unwrap(), once, until);
            assert!(sig_ok(&who.vk, once, &digest, &sig));
            text(&signed["auth"][0]).to_owned()
        };
        let act = match (op, f.answer) {
            (LobOp::Quote { maker, quote: q }, Answer::Moved([cash, base])) => {
                let tag = if q.ask { 7 } else { 6 };
                let s = slip([tag, q.price, q.qty, 0, maker, cash as u64, base as u64, 0]);
                let signature_hex = sign(json!({"sharedListing":s}));
                MarketAct::Quote { book: market, owner_key: actor, signer_pubkey_hex: String::new(), slot: maker,
                    ask: q.ask, price: q.price, qty: q.qty, fee: FEE, until, once: Some(once), signature_hex }
            }
            (LobOp::Take { ask, limit: Some(limit) }, Answer::Paid(paid)) => {
                let q = self.quote(n, ask.amount).unwrap();
                assert_eq!([num(&q["pays"]), num(&q["proofSteps"]), num(&q["batchStepLimit"])], [paid, f.steps as u64, 3]);
                let s = slip([3, ask.amount, ask.least, paid, limit, 0, 0, 0]);
                let signature_hex = sign(json!({"listing":s}));
                MarketAct::Order { venue: market, owner_key: actor, signer_pubkey_hex: String::new(), sell: true,
                    limit: Some(limit.to_string()), amount: ask.amount, least: ask.least, fee: FEE, until,
                    once: Some(once), signature_hex }
            }
            _ => unreachable!(),
        };
        (act, f)
    }

    fn trade(&mut self, n: &Net, who: &Trader, op: LobOp, expected: Answer) -> MarketAct {
        let before = who.account(n);
        let (act, f) = self.sign(n, who, op);
        assert_eq!(f.answer, expected);
        if let MarketAct::Order { amount, .. } = &act {
            assert_eq!(*amount, SOLD);
            // Same owner, valid nonce and limit. Admission must stop at
            // the depth check, before attempting to consume a signature.
            let mut deeper = act.clone();
            if let MarketAct::Order { amount, .. } = &mut deeper {
                *amount = 3 * LOT + 1;
            }
            refuse(n, &deeper, "order not filled within limit and three makers");
        }
        let reply = n.market(act.clone());
        assert_eq!(reply["proofMode"], "l1_proof");
        match expected {
            Answer::Moved(g) => assert_eq!(reply["gained"], json!(g.map(|v| v.to_string()))),
            Answer::Paid(p) => assert_eq!((num(&reply["paid"]), num(&reply["proofSteps"])), (p, 3)),
        }
        let after = who.account(n);
        let delta = f.other(FEE).unwrap();
        let asset = self.key.asset;
        assert_eq!(after.nonce, before.nonce + 1);
        assert_eq!(after.holds(NATIVE) - before.holds(NATIVE), i128::from(delta.lamports));
        assert_eq!(after.holds(asset) - before.holds(asset), i128::from(delta.amount));
        println!("{op:?} by {} -> {expected:?}, wallet=[{},{}]", hex_of(&who.at), after.lamports, after.holds(asset));
        self.book = self.reload(n, f.after.reserves.fees);
        assert_eq!(self.book, f.after);
        act
    }
}

fn inventory(n: &Net, seller: &Trader, asset: u64) -> u64 {
    // Buy from the public proved pool. No house book, gifts or seed-demo.
    let pool = PoolEnv::of(n.m()).unwrap().unwrap().proved.unwrap();
    let start = pool.begins;
    assert_eq!(pool.key.asset, asset);
    let before = opened(n, pool.at).0;
    assert_eq!(before.account.as_vk().unwrap().commitment, wide(&start.commitment()));
    let amount = 400_000_000u64;
    let fee = (amount * pool.key.terms.fee.parts).div_ceil(10_000);
    let net_in = amount - fee;
    let got = (u128::from(start.tokens) * u128::from(net_in) / u128::from(start.lamports + net_in)) as u64;
    assert!(got > 3 * LOT);
    let until = n.still().1 + 5;
    let a = seller.account(n);
    let what = json!({"order":{"market":hex_of(&pool.at), "asset":asset.to_string(), "sell":false,
        "amount":amount.to_string(), "least":got.to_string(), "limit":null}});
    let signed = seller.sign(a.nonce, what, 0, until, n.salt());
    n.act(|_| MempoolAction::FissionOrder {
        owner_key: seller.at, signer_pubkey_hex: String::new(), sell: false, amount, least: got, fee: FEE,
        until, signature_hex: text(&signed["auth"][0]).to_owned(),
    });
    let updated = Pool { lamports: start.lamports + net_in, tokens: start.tokens - got, fees: fee, withheld: 0 };
    let (p, fees) = opened(n, pool.at);
    assert_eq!(p.account.as_vk().unwrap().commitment, wide(&updated.commitment()));
    assert_eq!([p.holds(NATIVE), p.holds(asset)], updated.holds().map(i128::from));
    assert_eq!(fees, FEE);
    let after = seller.account(n);
    assert_eq!((after.nonce, after.lamports, after.holds(asset)), (1, a.lamports - amount - FEE, got.into()));
    println!("inventory cost={amount} pool_fee={fee} tokens={got} network_fee={fees}");
    got
}

fn refuse(n: &Net, act: &MarketAct, reason: &str) {
    let before = n.see();
    let start = Instant::now();
    let error = n.post("/market", &serde_json::to_value(act).unwrap()).unwrap_err();
    println!("refused after {:?} at seq={}: {error}", start.elapsed(), before.seq);
    assert!(error.contains(reason), "{error}");
    assert_eq!(n.still().0, before.seq);
    assert_eq!(n.see().state, before.state);
}

fn withdraw(n: &Net, who: &Trader, refund: u64, tokens: u64, asset: u64) {
    let a = who.account(n);
    assert_eq!((a.nonce, a.lamports, a.holds(asset)), (4, refund + FEE, tokens.into()));
    let salt = n.salt();
    let to = hex::encode(who.payer);
    let signed = who.sign(a.nonce, json!({"leave":{"to":to}}), refund, n.still().1 + 5, salt);
    let before = n.balances(&[who.payer]);
    assert_eq!(before, [EXTRA - L1_FEE], "the payer has its deposit rent back");
    let seq = n.act(|_| MempoolAction::TransferOrExit {
        salt, from: who.at, from_new_commitment: COMMITMENT, to: None, to_new_commitment: None, to_new_vk: None,
        exit_recipient_hex: Some(to.clone()), lamports: refund, asset: NATIVE, token_amount: 0, fee: FEE,
        auth_hex: text(&signed["auth"][0]).to_owned(), signer_pubkey_hex: None,
    });
    n.paid_out(seq, &[(who.payer, refund)], &before);
    assert_eq!(n.balances(&[who.payer]), [before[0] + refund]);
    assert!(n.l1.unclaimed(seq, 1).unwrap().is_empty());
    let end = who.account(n);
    assert_eq!((end.nonce, end.lamports, end.holds(asset)), (5, 0, tokens.into()));
    println!("claimed batch={seq} payer={to} L1 before={} after={} returned={refund} tokens={tokens}",
        before[0], before[0] + refund);
}

#[test]
fn independent_makers_recover_after_a_public_sweep() {
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM);
        o.provers = 1;
        o.relays = Some(0);
    });
    assert_eq!(n.status()["settled_by"], "proof");
    assert!(n.m().custody.is_none());
    n.still();
    let mut venue = Venue::new(&n);
    let asset = venue.key.asset;
    // Each maker has exactly enough cash for its two bids and five fees.
    let makers = [Trader::funded(&n, 9 * LOT + 5 * FEE), Trader::funded(&n, 11 * LOT + 5 * FEE)];
    let seller = Trader::funded(&n, 400_000_000 + 3 * FEE);
    let owners = makers.each_ref().map(|m| m.at);
    assert_ne!(owners[0], owners[1]);
    assert!(!owners.contains(&seller.at));
    assert_ne!(makers[0].payer, makers[1].payer);
    let bought = inventory(&n, &seller, asset);
    for (i, (who, price)) in BIDS.into_iter().enumerate() {
        let id = i as u64 + 1;
        let maker = &makers[who];
        venue.trade(&n, maker, bid(id, price), Answer::Moved([-((price * LOT) as i64), 0]));
        fs::write(maker.dir.path().join(format!("order-{}", i % 2)), id.to_string()).unwrap();
    }
    for m in &makers {
        assert_eq!(m.account(&n).lamports, 3 * FEE);
    }
    // One atom over the first three bids needs the fourth. The seller
    // has that much and the lower price is within its signed limit.
    let fourth = venue.quote(&n, 3 * LOT + 1).unwrap_err();
    assert!(fourth.contains("not enough liquidity in three makers"), "{fourth}");
    println!("fourth crossing refused: {fourth}");
    venue.trade(&n, &seller, sell(SOLD), Answer::Paid(PAID));
    check_sweep(&venue.book, owners);
    let sold = seller.account(&n);
    assert_eq!((sold.nonce, sold.lamports, sold.holds(asset)), (2, PAID + FEE, (bought - SOLD).into()));

    // A genuine signed take for one token still fits after the maker
    // collects. Only the payout changes. Never sign again at this nonce.
    let (stale, quoted) = venue.sign(&n, &seller, sell(SCALE));
    assert_eq!(quoted.answer, Answer::Paid(4_995_000));
    let MarketAct::Order { until, .. } = &stale else { unreachable!() };
    // Throw away the observer's book. Recover using only the settled
    // balances, public slots, known fee and order history above.
    venue.book = Book::default();
    venue.book = venue.reload(&n, BOOK_FEE);
    check_sweep(&venue.book, owners);
    // Restart the wallets from their own journals and collect by saved ID.
    // The first collection removes the remaining better bid.
    for (who, index, gain) in [
        (1, 0, [62_499_995, 12_500_001]),
        (0, 0, [100_000_000, 0]),
        (0, 1, [0, 25_000_000]),
        (1, 1, [0, 25_000_000]),
    ] {
        let maker = &makers[who];
        let id = num(&read(maker.dir.path().join(format!("order-{index}"))));
        let r = venue.book.receipt(id).unwrap();
        assert_eq!((r.owner, r.once), (maker.at, index));
        let claim = venue.trade(&n, maker, collect(id), Answer::Moved(gain));
        assert!(venue.book.receipt(id).is_none());
        if id == 3 {
            assert!(n.still().1 <= *until);
            assert_eq!(num(&venue.quote(&n, SCALE).unwrap()["pays"]), 3_996_000);
            refuse(&n, &stale, "the book changed");
            assert_eq!(seller.account(&n).nonce, sold.nonce);
            refuse(&n, &claim, "sign the current account nonce");
            assert_eq!(venue.reload(&n, BOOK_FEE), venue.book);
        }
    }
    assert!(venue.book.leaves.iter().all(|r| r.slot.maker == 0));
    assert_eq!(venue.book.reserves, Pool { lamports: 0, tokens: 0, fees: BOOK_FEE, withheld: 0 });
    withdraw(&n, &makers[0], 100_000_000, LOT, asset);
    withdraw(&n, &makers[1], 62_499_995, SOLD - LOT, asset);
    let (book, fees) = opened(&n, venue.market);
    assert_eq!((book.nonce, book.lamports, book.holds(asset), fees), (9, BOOK_FEE, 0, 12 * FEE));
    assert_eq!(seller.account(&n).account, sold.account);
    assert_eq!(n.balances(&[seller.payer]), [EXTRA - L1_FEE]);
    println!("public shared book: gross={GROSS} paid={PAID} retained={BOOK_FEE} ledger_fees={fees}");
}

// Cheap wallet check independent of the socket test. The second process
// must sign the partial payout under the next nonce, for the same owner.
#[test]
fn restarted_wallet_signs_the_updated_receipt() {
    let (inst, market) = ([27; 4], [28; 4]);
    let who = Trader::new(json!({"bridge":hex::encode([97;32]),"vault":hex::encode([8;32]),
        "chain":hex::encode([11;50]),"instance":hex_of(&inst)}));
    let key = PoolKey { terms: terms(), asset: 7777 };
    let mut b = Book::default();
    for (nonce, op, slip) in [
        (0, bid(1, 5), [6, 5*SCALE, LOT, 0, 1, (-125_000_000i64) as u64, 0, 0]),
        (1, collect(1), [7, 0, 0, 0, 1, 62_499_995, 12_500_001, 0]),
    ] {
        if nonce == 1 {
            let a = Action { market, actor: [29; 4], op: sell(12_500_001), once: 0 };
            b = shared::preview(&b, &key, a).unwrap().after;
        }
        let a = Action { market, actor: who.at, op, once: nonce };
        let f = shared::preview(&b, &key, a).unwrap();
        let what = json!({"sharedListing":{"market":hex_of(&market),"asset":"7777","slip":slip.map(|x| x.to_string())}});
        let signed = who.sign(nonce, what, 0, 21, [0; 4]);
        let sig = Signature::from_bytes(&unhex(&signed["auth"][0])).unwrap();
        let leg = Claim::Leg { tx:f.tx, key:who.at, before:COMMITMENT, commitment:COMMITMENT,
            moves:f.other(FEE).unwrap(), nonce, slot:21, vk:who.vk };
        assert!(sig_ok(&who.vk, nonce, &leg.digest(&inst).unwrap(), &sig));
        b = f.after;
    }
    assert!(b.receipt(1).is_none());
}
