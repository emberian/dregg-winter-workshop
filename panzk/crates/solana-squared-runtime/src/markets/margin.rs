// SPDX-License-Identifier: AGPL-3.0-or-later
//! A funded, two-issuer position on a recursive proof vault. The escrow,
//! each issuer and the signing account are separate legs of one transaction.
//! No prices, certificate, debit or destination come from a release request.

use super::*;
use crate::core;
use panzk_zkvm::{
    sem_vm::SemTileCounts,
    solana_squared::{
        partition_key::{Basis, MarketKey as PartitionKey, Outcome},
        polytope_margin::{self as cash, Book, PolytopeMarginCert, Settlement,
            settlement::{Destination, Position}},
        step::{Signature, closing::{Companion, FixedDemand, Place, ProgramCall, ProgramPlan}},
        venue_circuit::general::{Run, margin_plan::{self as vault, Escrow, UnilateralSide}, partition},
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Side { Claim, Refund }

impl Side {
    fn signer(self, r: &Record) -> Root {
        match self { Self::Claim => r.claimant, Self::Refund => r.payer }
    }

    fn direction(self) -> UnilateralSide {
        match self { Self::Claim => UnilateralSide::Claimant, Self::Refund => UnilateralSide::Refund }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Order {
    pub owner_key: Root,
    pub until: u64,
    pub action: Action,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "do", rename_all = "snake_case", deny_unknown_fields)]
pub enum Action {
    Fund {
        markets: [String; 2],
        coef: [[i64; 2]; 2],
        claimant: String,
        salt: Root,
        fee: u64,
        /// Zero asks for a preview. An order must name the exact positive deposit.
        posted: u64,
    },
    Release { escrow_hex: String, only: Side },
}

fn key(s: &str) -> Result<Root, String> {
    Ok(key_of(&decode_hex_exact("margin address", s)?))
}

fn hex_key(k: &Root) -> String { hex::encode(address_of(k)) }

impl Order {
    pub(crate) fn touches(&self) -> Vec<Root> {
        let mut keys = vec![self.owner_key];
        match &self.action {
            Action::Fund { markets, .. } => keys.extend(markets.iter().filter_map(|s| key(s).ok())),
            Action::Release { escrow_hex, .. } => keys.extend(key(escrow_hex)),
        }
        keys
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage { Funded, Partial(Side), Closed }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    markets: [Root; 2],
    coef: [[i64; 2]; 2],
    payer: Root,
    claimant: Root,
    salt: Root,
    stage: Stage,
}

pub type Positions = BTreeMap<Root, Record>;

// Only a fresh signature can select a new escrow. Existing positions
// recover the program from the bound account, never from the request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VaultProfile { Original, Strided }

impl VaultProfile {
    fn name(self) -> &'static str {
        match self { Self::Original => vault::SHAPE, Self::Strided => vault::STRIDED_SHAPE }
    }

    fn identify(escrow: &Escrow<'_>, home: Root, vk: Root) -> Result<(Self, Root), String> {
        let (kind, shape) = [Self::Strided, Self::Original].into_iter().find_map(|kind| {
            let shape = core::bearer_descriptor(kind.name()).ok()?.digest();
            (escrow.key(shape).bound_vk() == vk).then_some((kind, shape))
        }).ok_or("unsupported margin vault key")?;
        if home != home_of(&vk, None, &escrow.initial(), 0) {
            return Err("wrong margin vault home".into());
        }
        Ok((kind, shape))
    }

    fn prepare(self, run: Run) -> Result<Run, String> {
        match self { Self::Original => Ok(run), Self::Strided => vault::strided(run) }
    }
}

// The manifest pins the issuer and feed descriptors. Each user-created
// escrow additionally pins the installed vault descriptor in its own key.
pub(crate) fn profile(env: &Env) -> Result<Root, String> {
    checked_profile(env, VaultProfile::Strided)
}

fn checked_profile(env: &Env, kind: VaultProfile) -> Result<Root, String> {
    if !env.proved || !env.claimless || env.custody_room || !env.venues || !core::has_roots(env.profile())
        || env.pool.as_ref().is_none_or(|p| p.proved.is_none()) {
        return Err("margin requires a recursive venues proof network".into());
    }
    let pins = env.markets.as_ref().and_then(|e| e.bearer_shapes).ok_or("no bearer proof keys")?;
    let issuer = core::bearer_descriptor(vault::PARTITION_SHAPE)?;
    if pins[1] != issuer.digest()
        || pins[3] != core::bearer_descriptor(bearer::NAMES[3])?.digest()
        || env.code_below()?.tree != core::tree_keys()?.digest() {
        return Err("margin proof keys differ from the network's".into());
    }
    let vault = core::bearer_descriptor(kind.name())
        .map_err(|_| "The margin proof key is not installed on this node.")?;
    // A descriptor may be installed but too large for ordinary programs.
    // Do not offer a wallet an unusable shape before it chooses terms.
    for desc in [&vault, &issuer] {
        FixedDemand::ordinary_single_shape(desc)
            .map_err(|err| format!("The margin proof does not fit this network. {err}"))?;
    }
    Ok(vault.digest())
}

struct Model {
    markets: [(Root, PartitionKey); 2],
    position: Position,
    cert: PolytopeMarginCert,
    posted: u64,
    separable: u64,
}

impl Record {
    fn model(&self, e: &MarketsEnv, m: &Markets, ledger: &Ledger) -> Result<Model, String> {
        if self.payer == self.claimant || self.markets[0] == self.markets[1] {
            return Err("expected distinct beneficiaries and distinct margin issuers".into());
        }
        let pins = e.bearer_shapes.ok_or("no bearer proof keys")?;
        let listed = bearer::visible(e, m);
        let lookup = |issuer| {
            let x = listed.iter().find(|x| x.issuer == issuer).ok_or("unknown margin issuer")?;
            if !matches!(&x.key.basis, Basis::Ranges { cuts } if cuts.len() == 1)
                || x.key.rule != x.anchor.rule() || x.vk != partition::registration(&x.key, pins[1])?.bound_vk()
                || !bearer::keyed(e, ledger, m, x) {
                return Err("margin needs registered binary partitions".to_string());
            }
            Ok((issuer, x.key.clone()))
        };
        let markets = [lookup(self.markets[0])?, lookup(self.markets[1])?];
        let position = Position {
            salt: self.salt, coef: self.coef.iter().map(|row| row.to_vec()).collect(), prompt: false,
            destinations: Some([Destination::Account(self.claimant), Destination::Account(self.payer)]),
        };
        let mut separable = 0u64;
        let mut terms = Vec::new();
        for ((_, market), row) in markets.iter().zip(self.coef) {
            let short = row[0].min(row[1]).min(0).unsigned_abs();
            separable = short.checked_mul(market.q).and_then(|n| n.checked_add(separable))
                .ok_or("separable collateral overflow")?;
            terms.push(cash::Terms::of(market).ok_or("unsupported margin terms")?);
        }
        // The solver groups only identical observations and includes the
        // even failure payout independently for each market in every cell.
        let book = Book::new(terms, position.coef.clone(), false).ok_or("invalid margin book")?;
        let (posted, cert) = book.solve()?;
        if !(1..LIMIT).contains(&posted) || posted > separable {
            return Err("expected positive margin within the ledger limit".into());
        }
        Ok(Model { markets, position, cert, posted, separable })
    }
}

impl Model {
    fn escrow(&self) -> Result<Escrow<'_>, String> {
        Escrow::new(&self.markets, &self.position, self.posted, &self.cert)
    }

    // A published value alone is never a resolution. The issuer commitment
    // must contain the final payout vector, or action 6 must install it.
    fn outcomes(&self, m: &Markets, slot: u64) -> Result<[Outcome; 2], String> {
        let one = |i: usize| {
            let (issuer, key) = &self.markets[i];
            let s = m.bearer.get(issuer).ok_or("missing margin issuer")?;
            if let Some(prices) = &s.issuer.prices {
                if let Some(v) = s.value && key.pays(&Outcome::Valid(v)).as_ref() == Some(prices) {
                    return Ok(Outcome::Valid(v));
                }
                if slot >= key.deadline && key.pays(&Outcome::Failure).as_ref() == Some(prices) {
                    return Ok(Outcome::Failure);
                }
                return Err("issuer payout does not open its feed".to_string());
            }
            if slot < key.deadline { return Err("margin issuer has not resolved".to_string()); }
            Ok(Outcome::Failure)
        };
        Ok([one(0)?, one(1)?])
    }

    fn paid(&self, outcomes: &[Outcome; 2]) -> Result<Settlement, String> {
        let pair = |i: usize| (&self.markets[i].1, Some(outcomes[i]));
        Ok(cash::settle(self.posted, &self.position.coef, &[pair(0), pair(1)])?)
    }

    fn backed(&self, m: &Markets, ledger: &Ledger, home: Root, stage: Stage) -> Result<(VaultProfile, Root, u64), String> {
        let escrow = self.escrow()?;
        let a = vk_account(ledger, &home)?;
        let vk = narrow(&a.vk).ok_or("invalid margin vault key")?;
        let (kind, shape) = VaultProfile::identify(&escrow, home, vk)?;
        if a.vk != wide(&vk) || a.floor.is_some() || !ledger.is_registered(&vk) {
            return Err("wrong margin vault key".into());
        }
        let (nonce, commitment, locked) = match stage {
            Stage::Funded => (1, escrow.funded(), self.posted),
            Stage::Partial(side) => {
                let results = self.outcomes(m, ledger.slot)?;
                let (first, pickup) = escrow.release_unilateral(home, &results, side.direction())?;
                let pickup = pickup.ok_or("margin has no remaining share")?;
                if first.out_amount() == 0 { return Err("empty first payment".into()); }
                (2, pickup.before(), pickup.amount())
            }
            Stage::Closed => {
                let paid = self.paid(&self.outcomes(m, ledger.slot)?)?;
                let both = paid.liability_owed > 0 && paid.excess_collateral_refund > 0;
                (if both { 3 } else { 2 }, escrow.closed(), 0)
            }
        };
        // Extra L1 credits are not part of the signed collateral. They can
        // neither increase a payout nor prevent collection of a share.
        if a.nonce != nonce || a.commitment != wide(&commitment) || net(&a.port, NATIVE) < i128::from(locked) {
            return Err("wrong margin balance, nonce or commitment".into());
        }
        Ok((kind, shape, locked))
    }
}

pub fn backed(e: &MarketsEnv, m: &Markets, ledger: &Ledger) -> bool {
    if m.margin_positions.is_empty() { return true; }
    m.margin_positions.len() <= claims::MOST_COVERS && m.margin_positions.iter().all(|(&home, r)|
        r.model(e, m, ledger).and_then(|model| model.backed(m, ledger, home, r.stage)).is_ok())
}

pub(crate) fn mode(env: &Env, m: &Markets, ledger: &Ledger, home: Root, r: &Record) -> ProofMode {
    if let Some(e) = &env.markets && let Ok(model) = r.model(e, m, ledger)
        && let Ok((kind, shape, _)) = model.backed(m, ledger, home, r.stage)
        && checked_profile(env, kind) == Ok(shape) {
        ProofMode::L1Proof
    } else {
        ProofMode::Unproved
    }
}

pub fn write(w: &mut BinWriter, positions: &Positions) {
    w.u32(positions.len() as u32);
    for (home, r) in positions {
        w.root(home);
        for k in &r.markets { w.root(k); }
        for &x in r.coef.as_flattened() { w.i64(x); }
        w.root(&r.payer);
        w.root(&r.claimant);
        w.root(&r.salt);
        w.u8(match r.stage {
            Stage::Funded => 0, Stage::Partial(Side::Claim) => 1, Stage::Partial(Side::Refund) => 2, Stage::Closed => 3,
        });
    }
}

pub fn read(r: &mut BinReader<'_>) -> Option<Positions> {
    let count = r.u32()? as usize;
    if !(1..=claims::MOST_COVERS).contains(&count) { return None; }
    let mut positions = Positions::new();
    for _ in 0..count {
        let home = r.root()?;
        if positions.last_key_value().is_some_and(|(last, _)| *last >= home) { return None; }
        positions.insert(home, Record {
            markets: [r.root()?, r.root()?],
            coef: [[r.i64()?, r.i64()?], [r.i64()?, r.i64()?]],
            payer: r.root()?, claimant: r.root()?, salt: r.root()?,
            stage: match r.u8()? {
                0 => Stage::Funded, 1 => Stage::Partial(Side::Claim), 2 => Stage::Partial(Side::Refund), 3 => Stage::Closed,
                _ => return None,
            },
        });
    }
    Some(positions)
}

fn details(r: &Record, model: &Model, home: Root, shape: Root, locked: u64, paid: Option<Settlement>) -> Result<Value, String> {
    let escrow = model.escrow()?;
    let first = match r.stage { Stage::Partial(side) => Some(side), _ => None };
    Ok(json!({
        "address":hex_key(&home), "markets":r.markets.each_ref().map(hex_key),
        "coef":r.coef.map(|row| row.map(|x| x.to_string())),
        "claimant":hex_key(&r.claimant), "payer":hex_key(&r.payer),
        "positionSalt":hex_key(&r.salt), "shapeHex":hex_key(&shape),
        "systemHex":hex_key(&escrow.system()), "termsHex":hex_key(&escrow.terms()),
        "vkHex":hex_key(&escrow.key(shape).bound_vk()),
        "posted":dec(model.posted), "separableCollateral":dec(model.separable),
        "savings":dec(model.separable - model.posted), "lockedLamports":dec(locked),
        "paidAlone":first, "settled":r.stage == Stage::Closed,
        "liabilityOwed":paid.map(|p| dec(p.liability_owed)),
        "excessCollateralRefund":paid.map(|p| dec(p.excess_collateral_refund)),
    }))
}

pub fn view(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger) -> Vec<Value> {
    m.margin_positions.iter().map(|(&home, r)| {
        let opened = || -> Result<Value, String> {
            let model = r.model(e, m, ledger)?;
            let (kind, shape, locked) = model.backed(m, ledger, home, r.stage)?;
            let paid = model.outcomes(m, ledger.slot).ok().map(|o| model.paid(&o)).transpose()?;
            let mut row = details(r, &model, home, shape, locked, paid)?;
            row["salt"] = json!(hex_key(&r.salt));
            // Keep a legacy opening readable even if its own proof
            // cannot be admitted on this installation.
            row["proofMode"] = json!(if checked_profile(env, kind) == Ok(shape) {
                ProofMode::L1Proof
            } else {
                ProofMode::Unproved
            });
            Ok(row)
        };
        opened().unwrap_or_else(|_| json!({"address":hex_key(&home), "proofMode":ProofMode::Unproved}))
    }).collect()
}

struct Plan {
    kind: VaultProfile,
    tx: Transaction,
    runs: Vec<Run>,
    create: Option<(Root, Root)>,
    info: Value,
}

fn beneficiary(ledger: &Ledger, at: &Root) -> Result<(Root, u64), String> {
    let a = vk_account(ledger, at)?;
    if a.floor.is_some() || a.commitment != wide(&PLAIN) {
        return Err("margin requires an ordinary public signing account".into());
    }
    Ok((narrow(&a.vk).ok_or("beneficiary key")?, a.nonce))
}

fn place(env: &Env, slot: u64, key: Root, tx: Root, nonce: u64) -> Place {
    Place { inst: env.inst, key, slot, tx, nonce }
}

fn spec(kind: VaultProfile, i: usize) -> (&'static str, &'static SemTileCounts) {
    if i == 0 { (kind.name(), vault::room()) } else { (vault::PARTITION_SHAPE, vault::partition_room()) }
}

// Construct the quote and the transaction with the same opening. Changes
// are confined to the caller's private copy until the whole order succeeds.
fn plan(env: &Env, m: &mut Markets, l: &Ledger, slot: u64, order: &Order, preview: bool) -> Result<Plan, String> {
    let e = env.markets.as_ref().ok_or("no markets")?;
    let owner = order.owner_key;
    let (signer, nonce) = beneficiary(l, &owner)?;
    let far = order.until.checked_sub(slot).ok_or("expired margin order")?;
    dsig_solana_wire::ledger_run::leg_how(0, far).ok_or("margin signature expires too far ahead")?;
    let keys = core::tree_keys()?;
    let mut runs = vec![];
    let mut create = None;
    let (kind, home, salt, fee, cash, mut info) = match &order.action {
        Action::Fund { markets, coef, claimant, salt, fee, posted } => {
            let kind = VaultProfile::Strided;
            let shape = checked_profile(env, kind)?;
            let r = Record {
                markets: [key(&markets[0])?, key(&markets[1])?], coef: *coef, payer: owner,
                claimant: key(claimant)?, salt: *salt, stage: Stage::Funded,
            };
            beneficiary(l, &r.claimant)?;
            let model = r.model(e, m, l)?;
            // The first withdrawal consumes the vault and both issuers.
            // Check its two later companions before accepting collateral.
            let desc = core::bearer_descriptor(vault::PARTITION_SHAPE)?;
            for (issuer, key) in &model.markets {
                if slot >= key.opens || m.bearer[issuer].issuer.prices.is_some() || m.bearer[issuer].value.is_some() {
                    return Err("margin funding needs two open, unresolved issuers".into());
                }
                partition::registration(key, desc.digest())?
                    .rights_after_closing(vault::partition_book(), &desc, &keys).map_err(why)?;
            }
            if *posted != model.posted && !(preview && *posted == 0) {
                return Err("fund the exact quoted collateral".into());
            }
            let total = model.posted.checked_add(*fee).filter(|&x| x < LIMIT).ok_or("margin debit overflow")?;
            let escrow = model.escrow()?;
            let vk = escrow.key(shape).bound_vk();
            let home = home_of(&vk, None, &escrow.initial(), 0);
            if m.margin_positions.contains_key(&home) || l.get(&home).is_some() {
                return Err("margin position already used".into());
            }
            if m.margin_positions.len() >= claims::MOST_COVERS {
                let old = m.margin_positions.iter().find_map(|(&k, r)| (r.stage == Stage::Closed).then_some(k))
                    .ok_or("all margin positions are live")?;
                m.margin_positions.remove(&old);
            }
            let tx = tx_of(salt, &[], [home, owner].into_iter());
            runs.push(kind.prepare(escrow.fund(place(env, slot, home, tx, 0))?)?);
            create = Some((vk, escrow.initial()));
            let info = details(&r, &model, home, shape, model.posted, None)?;
            m.margin_positions.insert(home, r);
            (kind, home, *salt, *fee, -(total as i64), info)
        }
        Action::Release { escrow_hex, only } => {
            let home = key(escrow_hex)?;
            let mut r = m.margin_positions.get(&home).ok_or("unknown margin position")?.clone();
            if only.signer(&r) != owner { return Err("not the named beneficiary".into()); }
            if r.stage == Stage::Closed || r.stage == Stage::Partial(*only) {
                return Err("margin share already paid".into());
            }
            let model = r.model(e, m, l)?;
            let (kind, shape, locked) = model.backed(m, l, home, r.stage)?;
            if checked_profile(env, kind)? != shape { return Err("wrong installed margin proof key".into()); }
            let results = model.outcomes(m, slot)?;
            let paid = model.paid(&results)?;
            let escrow = model.escrow()?;
            let first = match r.stage { Stage::Partial(side) => side, _ => *only };
            let (release, pickup) = escrow.release_unilateral(home, &results, first.direction())?;
            let (salt, amount) = if r.stage == Stage::Funded {
                let amount = release.out_amount();
                if amount == 0 || release.receipts() != [(owner, amount)] {
                    return Err("no positive margin credit to this account".into());
                }
                let tx = release.tx();
                runs.push(kind.prepare(release.release(place(env, slot, home, tx, 1))?)?);
                for (i, (issuer, market)) in model.markets.iter().enumerate() {
                    let state = &mut m.bearer.get_mut(issuer).ok_or("missing margin issuer")?.issuer;
                    let at = place(env, slot, *issuer, tx, vk_account(l, issuer)?.nonce);
                    let read = if state.prices.is_some() {
                        release.observe(vault::partition_book(), vault::partition_terms(market), i, state.sets, at)?
                    } else {
                        let expire = release.expire_observe(vault::partition_book(), market, i, state.sets, at)?;
                        state.prices = Some(market.pays(&Outcome::Failure).ok_or("invalid failure payout")?);
                        expire
                    };
                    if read.after_root() != state.commitment(market)? { return Err("issuer did not settle".into()); }
                    runs.push(read);
                }
                r.stage = if pickup.is_some() { Stage::Partial(*only) } else { Stage::Closed };
                (release.salt(), amount)
            } else {
                // The second beneficiary signs only [escrow, recipient].
                // No fresh oracle, issuer leg or counterparty signature.
                let pickup = pickup.ok_or("no unpaid margin share")?;
                if pickup.recipient() != owner || pickup.amount() != locked {
                    return Err("wrong margin pickup".into());
                }
                runs.push(kind.prepare(pickup.run(place(env, slot, home, pickup.tx(), 2))?)?);
                r.stage = Stage::Closed;
                (pickup.salt(), pickup.amount())
            };
            let left = locked.checked_sub(amount).ok_or("margin debit exceeds collateral")?;
            let info = details(&r, &model, home, shape, left, Some(paid))?;
            m.margin_positions.insert(home, r);
            (kind, home, salt, 0, amount as i64, info)
        }
    };

    let balance = net(&vk_account(l, &owner)?.port, NATIVE) + i128::from(cash);
    if !(0..i128::from(LIMIT)).contains(&balance) { return Err("margin account balance out of range".into()); }
    let mut legs = Vec::with_capacity(runs.len() + 1);
    let row = &m.margin_positions[&home];
    for (i, run) in runs.iter().enumerate() {
        let at = if i == 0 { home } else { row.markets[i - 1] };
        legs.push(leg(at, run.after_root(), run.outputs()[1] as i64, (NATIVE, 0), Auth::Claimed));
    }
    legs.push(leg(owner, PLAIN, cash, (NATIVE, 0), Auth::Claimed));
    let tx = Transaction { salt, legs, fee, ..Transaction::default() };
    let digest = tx.digest();
    let budget = ProgramPlan::new(&keys, core::SPAN_ROOM, 0).map_err(why)?;
    for (i, run) in runs.iter().enumerate() {
        let (name, room) = spec(kind, i);
        let desc = core::bearer_descriptor(name)?;
        let g = &tx.legs[i];
        let (vk, before, nonce) = if i == 0 && let Some((vk, initial)) = create {
            (vk, initial, 0)
        } else {
            let v = vk_account(l, &g.key)?;
            (narrow(&v.vk).ok_or("margin key")?, narrow(&v.commitment).ok_or("margin commitment")?, v.nonce)
        };
        let claim = Claim::Leg { tx: digest, key: g.key, commitment: g.commitment, moves: g.moves, before, vk, nonce, slot };
        run.check_leg(&env.inst, &claim, desc.digest())?;
        if !SemTileCounts::of(&run.execute()?).fits(room) { return Err("margin proof room exceeded".into()); }
        if i == 0 {
            let demand = budget.bound(&desc, &run.key(desc.digest()), Companion::Raw).map_err(why)?;
            // Funding shares its descriptor with the eventual release.
            let left = if create.is_some() { row.markets.len() } else { runs.len() - 1 };
            demand.check_left(left).map_err(why)?;
        } else {
            run.key(desc.digest()).rights_after_closing(vault::partition_book(), &desc, &keys).map_err(why)?;
        }
    }
    let claim = Claim::Leg { tx: digest, key: owner, commitment: PLAIN, moves: Moves::lamports(cash),
        before: PLAIN, vk: signer, nonce, slot: order.until };
    let message = claim.digest(&env.inst).ok_or("margin signature digest")?;
    let fields = json!({
        "tx":hex_key(&digest), "holder":hex_key(&owner), "home":hex_key(&home),
        "keys":tx.legs.iter().map(|g| hex_key(&g.key)).collect::<Vec<_>>(), "salt":hex_key(&salt),
        "message_hex":hex_key(&message), "nonce":dec(nonce), "slot":dec(slot), "until":dec(order.until),
        "lamports":cash.to_string(), "fee":dec(fee), "asset":"0", "amount":"0",
        "closes":row.stage == Stage::Closed, "proofMode":ProofMode::L1Proof,
    });
    info.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
    Ok(Plan { kind, tx, runs, create, info })
}

pub fn quote(env: &Env, m: &Markets, ledger: &Ledger, order: &Order) -> Result<Value, String> {
    let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
    Ok(plan(env, &mut m.clone(), ledger, slot, order, true)?.info)
}

impl Work {
    pub(crate) fn margin_order(&mut self, env: &Env, order: &Order, signature_hex: &str, prove: bool) -> Result<Value, String> {
        let mut m = self.state.markets.clone().ok_or("no markets")?;
        let mut p = plan(env, &mut m, self.batch.ledger(), self.slot(), order, false)?;
        let sig = Signature::from_bytes(&hex::decode(signature_hex).map_err(why)?).ok_or("one-time margin signature")?;
        if sig.nonce != vk_account(self.batch.ledger(), &order.owner_key)?.nonce { return Err("stale margin signature".into()); }
        p.tx.legs.last_mut().ok_or("missing margin signer")?.auth = Auth::SignedUntil(sig, order.until);
        let home = p.tx.legs[0].key;
        if let Some((vk, initial)) = p.create {
            self.register(vk);
            if self.batch.create(vk, None, initial, 0).map_err(why)? != home { return Err("wrong margin home".into()); }
        }
        let first = self.batch.claims().len();
        self.run_shown(&p.tx, vec![None; p.runs.len()])?;
        self.mark_recursive();
        for (i, run) in p.runs.into_iter().enumerate() {
            let (name, room) = spec(p.kind, i);
            let desc = core::bearer_descriptor(name)?;
            let claim = &self.batch.claims()[first + i];
            run.check_leg(&env.inst, claim, desc.digest())?;
            if prove {
                let digest = claim.digest(&env.inst).ok_or("margin claim digest")?;
                let proof = run.bound(&env.inst, claim, &desc, room, env.seed(b"margin leg", &[&address_of(&digest)]))?;
                let call = ProgramCall::from_node_bytes(&proof.node_bytes().map_err(why)?)?;
                call.check_node(&env.inst, claim)?;
                self.set_proof(first + i, Proof::Proven(Box::new(call)));
            }
        }
        let r = &m.margin_positions[&home];
        if mode(env, &m, self.batch.ledger(), home, r) != ProofMode::L1Proof {
            return Err("margin movement did not open the ledger".into());
        }
        self.state.markets = Some(m);
        Ok(p.info)
    }
}

#[test]
fn original_and_strided_openings_keep_their_own_keys_and_homes() {
    use panzk_zkvm::solana_squared::venue_circuit::general::partition_feed::Anchor;
    let feed = Anchor { time: 13, reporters: [[7; 4], [8; 4], [9; 4]] };
    let markets = [3, 7].map(|cut| ([cut; 4], PartitionKey {
        basis: Basis::Ranges { cuts: vec![cut] }, q: 101, rule: feed.rule(),
        opens: 10, deadline: 18, epoch_slots: 1_000, hall: None,
    }));
    let position = Position { salt: [29; 4], coef: vec![vec![-1, 0], vec![0, -1]], prompt: false,
        destinations: Some([Destination::Account([11; 4]), Destination::Account([12; 4])]) };
    let terms = markets.iter().map(|(_, k)| cash::Terms::of(k).unwrap()).collect();
    let (posted, cert) = Book::new(terms, position.coef.clone(), false).unwrap().solve().unwrap();
    let escrow = Escrow::new(&markets, &position, posted, &cert).unwrap();
    let desc = core::bearer_descriptor(vault::STRIDED_SHAPE).unwrap();
    let (budget, wire) = FixedDemand::ordinary_single_shape(&desc).unwrap();
    eprintln!("strided margin shape {} {budget:?} {wire:?}", hex_key(&desc.digest()));
    let [old, new] = [VaultProfile::Original, VaultProfile::Strided].map(|kind| {
        let shape = core::bearer_descriptor(kind.name()).unwrap().digest();
        let vk = escrow.key(shape).bound_vk();
        let home = home_of(&vk, None, &escrow.initial(), 0);
        assert_eq!(VaultProfile::identify(&escrow, home, vk).unwrap(), (kind, shape));
        (home, vk)
    });
    assert_ne!(old.0, new.0);
    assert_ne!(old.1, new.1);
    assert!(VaultProfile::identify(&escrow, old.0, new.1).is_err());
    assert!(VaultProfile::identify(&escrow, new.0, old.1).is_err());
    let unknown = escrow.key([1; 4]).bound_vk();
    let home = home_of(&unknown, None, &escrow.initial(), 0);
    assert_eq!(VaultProfile::identify(&escrow, home, unknown).unwrap_err(), "unsupported margin vault key");
}
