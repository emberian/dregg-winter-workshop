// SPDX-License-Identifier: AGPL-3.0-or-later
//! A public, synchronous account batch for signed root orders.
//! Reserve the maximum outlay from the pre-state, solve the packed book,
//! and settle the net difference in the same draft. No note opening
//! supplied by a client counts as evidence of an account balance.

use super::*;
use panzk_zkvm::solana_squared::blind_combinatorial::funded::ClearingReport;
use panzk_zkvm::solana_squared::step::{Signature, orders::{Group, ORDERS}};
use panzk_zkvm::solana_squared::blind_combinatorial::funded::{RootFill, fill_message};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Order {
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub signer_pubkey_hex: String,
    /// Cash first, then one account per good in schedule order. A funded
    /// group uses distinct accounts and distinct one-time signing keys.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub accounts_hex: Vec<String>,
    /// Channel-major, then tier, as in BlindCombinatorialClearing.slot.
    pub lots: Vec<u64>,
}

impl Order {
    pub(super) fn accounts(&self, e: &MarketsEnv) -> Result<Vec<Root>, String> {
        if self.accounts_hex.is_empty() {
            let owner = decode_hex_exact("root signer", &self.signer_pubkey_hex)?;
            return Ok(std::iter::once(holding(&owner, 0)).chain(e.goods.iter().map(|g| holding(&owner, g.asset))).collect());
        }
        if self.accounts_hex.len() != e.goods.len() + 1 || !self.signer_pubkey_hex.is_empty() {
            return Err("one funding account for cash and each good, without an Ed25519 signer".into());
        }
        self.accounts_hex.iter().map(|a| decode_hex_exact("root account", a).map(|b| key_of(&b))).collect()
    }
}

/// Per-signer solver input derived from the checked ledger balances.
struct RootBookOrderRecord {
    owner: Hash,
    lots: Vec<u64>,
    cash_amount: u64,
    cash_salt: [u8; 24],
    good_amounts: Vec<u64>,
    good_salts: Vec<[u8; 24]>,
    cash_escrow_cm: Hash,
    good_escrow_cms: Vec<Hash>,
}

impl RootBookOrderRecord {
    fn notes(&self, book: &RootSystemFlowBook) -> Result<(DrgPool5Note, Vec<DrgPool5Note>), String> {
        let terms = book.escrow_terms(&self.lots).map_err(|err| format!("root book order: {err:?}"))?;
        if self.cash_amount < terms.cash {
            return Err(format!("insufficient cash escrow: have {}, need {}", self.cash_amount, terms.cash));
        }
        if self.good_amounts.len() != book.goods() || self.good_salts.len() != book.goods() {
            return Err("amounts and salts must match root book good count".into());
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

    /// Derive commitments from the openings.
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

struct Solution {
    result: RootBookClearingRecord,
    outputs: Vec<Vec<DrgPool5Note>>,
    // The aggregate schedule and its solution. These commitments alone
    // authorize no debit from any participant.
    clearing: Option<ClearingReport>,
}

fn solve(
    env: &Env, e: &MarketsEnv, orders: &[RootBookOrderRecord], seq: u64,
    clear_scale: u64, budget: usize,
) -> Result<Solution, String> {
    if clear_scale == 0 {
        return Err("root book price scale must be positive".into());
    }
    if !(1..=MAX_ROOT_SEARCH).contains(&budget) {
        return Err("root book search budget must be between 1 and 4096".into());
    }
    let commitments: Vec<_> = orders.iter().flat_map(RootBookOrderRecord::commitments).flatten().collect();
    let seed = env.seed(b"root-book", &[&e.root_book.venue(), &seq.to_le_bytes(), &commitments]);
    let deal = FlowKeyDeal::deal_seeded(seed, 3, 2, seq, 0).map_err(|err| format!("root book key deal: {err:?}"))?;
    let key = &deal.epoch_key;
    let mut admitted = Vec::with_capacity(orders.len());
    let mut live_escrows = BTreeSet::new();
    let mut openings = Vec::with_capacity(orders.len());
    for (idx, o) in orders.iter().enumerate() {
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
        .map(|s| s.partial_decrypt(batch.aggregate(), seq))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|err| format!("root book share: {err:?}"))?;
    let (price, fills) = e.root_book.clear_funded(key, &batch, seq, &shares, clear_scale, budget)?;
    e.root_book
        .verify_clearing(key, &batch, seq, &shares, clear_scale, &price, &fills)
        .map_err(|err| format!("root book verify clearing: {err:?}"))?;
    // Use exactly the recovered channel capacities the solver received.
    // Every three-good schedule must fit the registered shape. Fail closed
    // if any slot, price or fill fails the circuit, including on replay.
    let clearing = if e.root_book.goods() == 3 {
        let report = e.root_book.clearing_report(key, &batch, seq, &shares, clear_scale, &price, &fills)?;
        report.check_registered()?;
        Some(report)
    } else {
        None
    };
    let outputs = e
        .root_book
        .verify_settlement_escrows(&batch, &price, &fills, &openings)
        .map_err(|err| format!("root book settlement escrows: {err:?}"))?;
    let order_count = orders.len();
    let result = RootBookClearingRecord {
        seq, orders: order_count, prices_num: price.num, prices_denom: price.denom, fills,
    };
    Ok(Solution { result, outputs, clearing })
}

fn summary(rec: &RootBookClearingRecord) -> Value {
    json!({
        "indicative": false, "proofMode": ProofMode::ROOT_BOOK, "seq": dec(rec.seq), "orders": rec.orders,
        "pricesNum": rec.prices_num.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
        "pricesDenom": dec(rec.prices_denom),
        "fills": rec.fills.iter().map(|n| dec(*n)).collect::<Vec<_>>(),
        "outputNotes": 0,
    })
}

pub struct Plan {
    result: RootBookClearingRecord,
    clearing: Option<[Root; 2]>,
    approval: Approval,
    slot: u64,
    transactions: Vec<Transaction>,
    // In claim order, one index into the signatures per leg.
    owners: Vec<usize>,
}

enum Approval {
    Signed { signers: Vec<Hash>, create: Vec<(Root, u64)>, message: [u8; 50] },
    Group {
        report: ClearingReport,
        number: u64,
        vk: Root,
        anchor: Transaction,
        // Both lists are in the exact payment order, without the anchor.
        nonces: Vec<u64>,
        messages: Vec<Root>,
        keys: Vec<Root>,
    },
}

fn approval(
    inst: &Root, ledger: &Ledger, slot: u64, shape: Root, report: ClearingReport, claims: &[Claim],
) -> Result<Approval, String> {
    if !(2..=ORDERS).contains(&claims.len()) {
        return Err(format!("this clearing needs {} payment legs, the proof fits 2 to {ORDERS}", claims.len()));
    }
    let vk = report.key(shape).vk();
    let (number, market) = (0..64).filter_map(|i| slot.checked_add(i))
        .map(|number| (number, home_of(&vk, None, &report.before(), number)))
        .find(|(_, market)| ledger.get(market).is_none()).ok_or("no unused root clearing address")?;
    let anchor = Transaction {
        salt: report.before(),
        legs: vec![StepLeg { key: market, commitment: report.after(), moves: Moves::lamports(0), auth: Auth::Claimed }],
        ..Transaction::default()
    };
    let group = Group { market, tx: anchor.digest(), receipt: report.after() };
    let mut messages = Vec::new();
    let mut keys = Vec::new();
    let mut nonces = Vec::new();
    for (i, claim) in claims.iter().enumerate() {
        let Claim::Leg { vk, nonce, .. } = claim else { return Err("root payment is not a leg".into()) };
        messages.push(group.said(inst, claims, i).ok_or("invalid or unbalanced root payment group")?);
        keys.push(*vk);
        nonces.push(*nonce);
    }
    Ok(Approval::Group { report, number, vk, anchor, nonces, messages, keys })
}

/// Recompute this quote from the local account snapshot before signing it.
pub fn plan(
    env: &Env, e: &MarketsEnv, ledger: &Ledger, slot: u64, seq: u64, orders: &[Order], scale: u64, budget: usize,
) -> Result<Plan, String> {
    // Every order has a cash leg. The exact count also includes the goods
    // reserved or received, and is checked after solving, before signing.
    let max_orders = if env.proved { ORDERS.min(MAX_ROOT_ORDERS) } else { MAX_ROOT_ORDERS };
    if !(2..=max_orders).contains(&orders.len()) {
        return Err(format!("a funded batch takes 2 to {max_orders} orders"));
    }
    let book = &e.root_book;
    if book.cash() != note_asset(NATIVE) || book.assets().iter().copied().ne(e.goods.iter().map(|g| note_asset(g.asset))) {
        return Err("root book and ledger goods disagree".into());
    }
    let mut opening = BinWriter::new();
    opening.fixed(&book.venue());
    opening.u64(slot);
    opening.u64(scale);
    let shape = env.world.root_clearing.filter(|_| env.proved);
    if env.proved && shape.is_none() { return Err("this network has no root clearing proof key".into()); }
    if let Some(pin) = shape {
        // Keep v1 bytes stable. Every new group also commits to its sequence
        // and proof key through every payment transaction's salt.
        opening.fixed(b"root-payments/v2");
        opening.u64(seq);
        opening.root(&pin);
    }
    let mut funding = Vec::new();
    let mut accounts = BTreeSet::new();
    let mut keys = BTreeSet::new();
    let mut signers = Vec::new();
    let mut rows = Vec::new();
    let mut used = BTreeSet::new();
    let mut total = 0;
    for o in orders {
        let addresses = o.accounts(e)?;
        let owner = if shape.is_some() {
            if o.accounts_hex.is_empty() { return Err("root payments require one-time funding accounts".into()); }
            let mut w = BinWriter::new();
            for key in &addresses {
                let v = vk_account(ledger, key)?;
                if v.floor.is_some() || !accounts.insert(*key) || !keys.insert(v.vk) {
                    return Err("distinct, plain root funding accounts and keys required".into());
                }
                w.root(key);
            }
            let id = digest50_framed(b"solana-squared.root-accounts/v1", &[&w.finish()]);
            *id.first_chunk().expect("32 bytes")
        } else {
            let owner = decode_hex_exact("root signer", &o.signer_pubkey_hex)?;
            if vk_account(ledger, &addresses[0])?.vk != wide(&vk_of(&VkDesc::Signer(owner))) {
                return Err("another root trading key".into());
            }
            owner
        };
        if signers.contains(&owner) {
            return Err("combine each signer's channels into one order".into());
        }
        let terms = book.escrow_terms(&o.lots).map_err(|err| format!("root book order: {err:?}"))?;
        let balance = |j: usize, asset| ledger.get(&addresses[j]).map_or(0, |a| net(&a.holds(), asset));
        if balance(0, NATIVE) < i128::from(terms.cash) {
            return Err("insufficient root cash backing".into());
        }
        for (j, (g, &amount)) in e.goods.iter().zip(&terms.goods).enumerate() {
            if balance(j + 1, g.asset) < i128::from(amount) {
                return Err("insufficient root source-good backing".into());
            }
        }
        funding.push(addresses);
        opening.fixed(&owner);
        opening.u64_slice(&o.lots);
        // One row per signer. These notes are the solver's accounting
        // representation only. Real cash and goods stay in the ledger.
        let salt = |asset: Hash| {
            let d = digest50_framed(b"solana-squared.root-reserve/v1", &[&terms.app_tag, &owner, &asset, &slot.to_le_bytes()]);
            d[..24].try_into().expect("24 bytes")
        };
        let row = RootBookOrderRecord {
            owner, lots: o.lots.clone(), cash_amount: terms.cash, cash_salt: salt(book.cash()),
            good_amounts: terms.goods, good_salts: book.assets().iter().copied().map(salt).collect(),
            cash_escrow_cm: [0; 32], good_escrow_cms: vec![],
        }.checked(book, &mut used, &mut total)?;
        rows.push(row);
        signers.push(owner);
    }

    let Solution { result, outputs, clearing } = solve(env, e, &rows, seq, scale, budget)?;
    if result.fills.iter().all(|&n| n == 0) { return Err("no root fills".into()); }
    opening.u64_slice(&result.prices_num);
    opening.u64(result.prices_denom);
    opening.u64_slice(&result.fills);
    // The v1 signed opening already fixes the venue, scale, owners,
    // quantities, prices and fills from which both projections are derived.
    // Keep its bytes stable so replay can check existing funded signatures.
    let header = opening.finish();
    let mut transactions = Vec::new();
    let mut owners = Vec::new();
    let mut claims = Vec::new();
    let mut create = Vec::new();
    for (j, asset) in std::iter::once(NATIVE).chain(e.goods.iter().map(|g| g.asset)).enumerate() {
        let hash = digest50_framed(b"solana-squared.root-asset/v1", &[&header, &asset.to_le_bytes()]);
        let salt = key_of(hash.first_chunk().expect("32 bytes"));
        let mut legs = Vec::new();
        let mut statements = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let input = if j == 0 { row.cash_amount } else { row.good_amounts[j - 1] };
            let out = &outputs[i][j];
            if out.owner_root != row.owner || out.asset_id != note_asset(asset) {
                return Err("root payee or asset changed".into());
            }
            let delta = signed(out.amount)? - signed(input)?;
            // A good with no reserve or payout needs no funding. A nonzero
            // reserve that nets to zero still needs its owner's authorization.
            if j != 0 && delta == 0 && (shape.is_none() || input == 0) { continue; }
            let key = funding[i][j];
            let vk = if shape.is_some() {
                narrow(&vk_account(ledger, &key)?.vk).ok_or("root funding key")?
            } else {
                vk_of(&VkDesc::Signer(row.owner))
            };
            let (before, nonce) = match ledger.get(&key) {
                Some(Account::Vk(v)) if v.vk == wide(&vk) => (narrow(&v.commitment).ok_or("a root account commitment")?, v.nonce),
                None if shape.is_none() && j != 0 && delta > 0 => {
                    create.push((vk, asset));
                    (PLAIN, 0)
                }
                _ => return Err("wrong root asset account".into()),
            };
            let moves = if delta == 0 { Moves::lamports(0) } else { moves(asset, delta) };
            legs.push(StepLeg { key, commitment: before, moves, auth: Auth::Claimed });
            statements.push((key, before, moves, vk, nonce));
            owners.push(i);
        }
        if legs.is_empty() { continue; }
        let t = Transaction { salt, legs, ..Transaction::default() };
        let tx = t.digest();
        claims.extend(statements.into_iter().map(|(key, before, moves, vk, nonce)| Claim::Leg {
            tx, key, before, commitment: before, moves, vk, nonce, slot,
        }));
        transactions.push(t);
    }
    let roots = clearing.as_ref().map(|r| [r.before(), r.after()]);
    let approval = match shape {
        Some(shape) => approval(&env.inst, ledger, slot, shape, clearing.ok_or("no registered root schedule")?, &claims)?,
        None => Approval::Signed { signers, create, message: fill_message(&env.inst, &claims)? },
    };
    Ok(Plan { result, clearing: roots, approval, slot, transactions, owners })
}

impl Plan {
    pub fn quote(&self) -> Value {
        self.view(false)
    }

    pub(super) fn view(&self, settled: bool) -> Value {
        let mut result = summary(&self.result);
        if let Some([pending, cleared]) = self.clearing {
            result["clearing"] = json!({
                "pending": hex::encode(address_of(&pending)),
                "cleared": hex::encode(address_of(&cleared)),
            });
        }
        result["settled"] = json!(settled);
        result["slot"] = json!(dec(self.slot));
        match &self.approval {
            Approval::Signed { message, .. } => result["message_hex"] = json!(hex::encode(message)),
            Approval::Group { anchor, messages, nonces, .. } => {
                result["proofMode"] = json!(ProofMode::L1Proof);
                result["anchor"] = json!(hex::encode(address_of(&anchor.legs[0].key)));
                result["messages"] = json!(messages.iter().zip(nonces).map(|(m, nonce)| json!({
                    "message_hex": hex::encode(address_of(m)), "nonce": dec(*nonce),
                })).collect::<Vec<_>>());
            }
        }
        let mut owners = self.owners.iter();
        result["legs"] = json!(self.transactions.iter().flat_map(|t| &t.legs).map(|l| {
            let i = *owners.next().expect("one signer per leg");
            json!({ "order": i, "account": hex::encode(address_of(&l.key)), "asset": dec(l.moves.asset),
                "amount": if l.moves.asset == NATIVE { l.moves.lamports } else { l.moves.amount }.to_string() })
        }).collect::<Vec<_>>());
        result
    }

    pub(super) fn settle(self, work: &mut Work, signatures: &[String]) -> Result<RootBookClearingRecord, String> {
        let (signers, create, message) = match self.approval {
            Approval::Group { report, number, vk, anchor, messages, nonces, keys } => {
                if signatures.len() != messages.len() { return Err("one signature per payment".into()); }
                let mut proofs = Vec::new();
                for (i, bytes) in signatures.iter().enumerate() {
                    let sig = Signature::from_bytes(&crate::book::unhex("root payment", bytes)?).ok_or("root payment signature")?;
                    if !panzk_zkvm::solana_squared::step::sig_ok(&keys[i], nonces[i], &messages[i], &sig) {
                        return Err("bad root payment signature".into());
                    }
                    proofs.push(Proof::RootPayment(Box::new(sig)));
                }
                let mut proofs = proofs.into_iter();
                // A fresh receipt has a distinct address. Its verifier key
                // must exist in the same ledger before the create instruction.
                if !work.batch.ledger().is_registered(&vk) {
                    work.batch.register(vk).map_err(why)?;
                }
                work.batch.create(vk, None, report.before(), number).map_err(why)?;
                for tx in self.transactions {
                    work.run(&tx, proofs.by_ref().take(tx.legs.len()).collect())?;
                }
                work.run(&anchor, vec![Proof::RootClearing(Box::new(report))])?;
                return Ok(self.result);
            }
            Approval::Signed { signers, create, message } => (signers, create, message),
        };
        if signatures.len() != signers.len() { return Err("one signature per root order".into()); }
        let count = u16::try_from(self.owners.len()).map_err(|_| "root fill length")?;
        let signed = signers.iter().zip(signatures).map(|(&signer, s)| {
            let signature = decode_hex_exact("root signature", s)?;
            if !signed_by(&signer, &message, &signature) { return Err("root fill signature".to_string()); }
            Ok(RootFill { count, signer, signature })
        }).collect::<Result<Vec<_>, String>>()?;
        for (vk, number) in create {
            work.batch.create(vk, None, PLAIN, number).map_err(why)?;
        }
        let mut owners = self.owners.into_iter();
        for t in self.transactions {
            let proofs = owners.by_ref().take(t.legs.len()).map(|i| Proof::RootFill(Box::new(signed[i].clone()))).collect();
            work.run(&t, proofs)?;
        }
        Ok(self.result)
    }
}
