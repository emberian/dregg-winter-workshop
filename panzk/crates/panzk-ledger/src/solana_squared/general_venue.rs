// SPDX-License-Identifier: AGPL-3.0-or-later
//! Witnesses for PanZk.Zkvm.GeneralVenueBook. The terms and commitments
//! below are specific to these programs. A legacy VK cannot use them.
//! A run checks the relation locally. A LastWireProof proves that run.
//! Settlement also needs the transaction's other legs in the closing.

use std::sync::OnceLock;

use super::super::dark_ladder::{DarkLadderKey, DarkLadderVault};
use super::super::scoring_dealer::{
    DealerKey, EXP2_NEG_TABLE_Q62, MAX_DEALER_LEGS, MAX_DEALER_STATES, Q62_ONE, ScoringDealerFill,
    ScoringDealerState, gross_dispersion, state_inventory, states_digest,
};
use super::super::step::{LIMIT, Root, StepRightsBook, OwingPort, chain, h, tx_of};
use super::super::step::last_wire::{LastOpening, LastWireProof};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};

/// tx, nonce, slot, account, instance. These words are compared by the closing.
pub type Context = [u64; 14];

#[path = "margin_quote.rs"]
pub mod quote;
#[path = "step/margin_plan.rs"]
pub mod margin_plan;

#[path = "autopoietic_book.rs"]
pub mod autopoietic;

#[path = "partition_feed.rs"]
pub mod partition_feed;

#[path = "partition_hall_book.rs"]
pub mod hall;

fn load(bytes: &[u8], nouts: usize) -> SemVmProgram {
    let program = SemVmProgram::from_lean_state_book_bytes(bytes).expect("general venue state book");
    assert_eq!(program.state_abi(), Some(StateAbi { nargs: 4, nouts }));
    program
}

pub fn ladder_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_ladder.semstate"), 17))
}

pub fn dealer_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_dealer.semstate"), 17))
}

/// All witnesses are private to the constructor. A caller cannot replace
/// the expected gains with those returned by an arbitrary execution.
pub struct Run {
    program: &'static SemVmProgram,
    terms: Root,
    before: Root,
    after: Root,
    outputs: Vec<u64>,
    heap: Vec<u64>,
}

impl Run {
    pub fn before_root(&self) -> Root { self.before }
    pub fn after_root(&self) -> Root { self.after }
    pub fn outputs(&self) -> &[u64] { &self.outputs }

    pub fn execute(&self) -> Result<SemExecution, String> {
        let e = self.program.execute_with_args(0, 0, 0, &self.terms, 1 << 32, self.before, self.heap.clone())
            .map_err(|e| format!("venue execution: {e:?}"))?;
        if e.statement.outcome != SemOutcome::Ok || e.statement.settled_root != self.after || e.statement.outs != self.outputs {
            return Err("venue book rejected the transition or returned another statement".into());
        }
        Ok(e)
    }

    /// Small systems still use the ordinary ROOM opening. Reserve
    /// enough hash rows for the opening's fixed initial and final folds.
    pub fn room(&self) -> Result<SemTileCounts, String> {
        let mut counts = SemTileCounts::of(&self.execute()?);
        let opening = LastOpening::ROOM.shape;
        let minimum = 6 + opening.first_fold + opening.final_vars;
        loop {
            let shape = self.program.shape_in_room(&counts);
            let layout = self.program.build_plain_layout(&shape).map_err(|e| format!("venue layout: {e:?}"))?;
            if layout.committed_vars() >= minimum {
                return Ok(counts);
            }
            counts.hash_ops = counts.hash_ops.max(1).checked_mul(2).ok_or("venue room overflow")?;
        }
    }

    /// One transparent child, regardless of the number of lots or payoffs.
    pub fn prove(&self, room: &SemTileCounts, entropy: [u8; 32]) -> Result<LastWireProof, String> {
        let e = self.execute()?;
        if !SemTileCounts::of(&e).fits(room) {
            return Err("the venue proof does not fit this room".into());
        }
        let proof = LastWireProof::of(self.program, e, LastOpening::ROOM, room, entropy)
            .map_err(|e| format!("venue proof: {e:?}"))?;
        proof.verify().map_err(|e| format!("venue verification: {e:?}"))?;
        Ok(proof)
    }
}

fn header(place: Context) -> Vec<u64> {
    let mut heap = place.to_vec();
    heap.extend([0, 0]);
    heap
}

fn words(bytes: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(bytes[8*i..][..8].try_into().unwrap()))
}

pub fn ladder_terms(key: &DarkLadderKey) -> Root {
    [0x4c414444455231, key.asset, key.lot_size, key.number]
}

pub fn ladder_commitment(key: &DarkLadderKey, vault: &DarkLadderVault) -> Result<Root, String> {
    vault.assert_backed().map_err(|e| format!("ladder: {e:?}"))?;
    let mut digest = h(ladder_terms(key), [vault.book.len() as u64, vault.last_bin_id, 0, 0]);
    for (i, lot) in vault.book.iter().enumerate() {
        digest = h(h(digest, words(&lot.owner)), [lot.bin_id, lot.price, i as u64, 0]);
    }
    let base = vault.base_x.checked_mul(key.lot_size).ok_or("ladder reserve overflow")?;
    Ok(h(digest, [vault.cursor as u64, vault.quote_y, base, 0]))
}

pub fn sweep(key: &DarkLadderKey, before: &DarkLadderVault, after: &DarkLadderVault, place: Context) -> Result<Run, String> {
    if before.book != after.book || before.last_bin_id != after.last_bin_id {
        return Err("a sweep cannot edit a resting lot".into());
    }
    let mut heap = header(place);
    heap.extend([before.book.len() as u64, before.last_bin_id, before.cursor as u64, after.cursor as u64]);
    for lot in &before.book {
        heap.extend(words(&lot.owner));
        heap.extend([lot.bin_id, lot.price, 0, 0]);
    }
    let mut outputs = vec![after.cursor as u64, after.quote_y.wrapping_sub(before.quote_y),
        after.base_x.wrapping_sub(before.base_x).wrapping_mul(key.lot_size)];
    outputs.extend(place);
    Ok(Run { program: ladder_book(), terms: ladder_terms(key), before: ladder_commitment(key, before)?,
        after: ladder_commitment(key, after)?, outputs, heap })
}

pub fn dealer_supported(s: &ScoringDealerState) -> bool {
    let k = s.inventory.len();
    (2..=MAX_DEALER_LEGS).contains(&k) && (1..=MAX_DEALER_STATES).contains(&s.states.len())
        && (1..=Q62_ONE).contains(&s.b) && (0..i128::from(LIMIT)).contains(&s.cash)
        && s.inventory.contains(&0) && s.inventory.iter().all(|&v| v < LIMIT)
        && s.states.iter().all(|r| r.len() == k && r.iter().map(|&v| u128::from(v)).sum::<u128>() == u128::from(Q62_ONE))
}

pub(crate) fn parameters(s: &ScoringDealerState) -> Root {
    [s.b, s.kappa_bps, s.kappa_prime_bps, s.inventory.len() as u64]
}

pub fn dealer_terms(key: &DealerKey, s: &ScoringDealerState) -> Result<Root, String> {
    if !dealer_supported(s) || key.b != s.b || key.kappa_bps != s.kappa_bps || key.kappa_prime_bps != s.kappa_prime_bps
        || key.states_digest != states_digest(&s.states) {
        return Err("invalid dealer parameters or payoff matrix".into());
    }
    let mut digest = h(h([0x4445414c455231, s.states.len() as u64, key.number, 0], parameters(s)), key.market);
    for (i, row) in s.states.iter().enumerate() {
        for (j, &x) in row.iter().enumerate() {
            digest = h(digest, [i as u64, j as u64, x, 0]);
        }
    }
    Ok(digest)
}

pub fn dealer_commitment(s: &ScoringDealerState) -> Result<Root, String> {
    if !dealer_supported(s) {
        return Err("invalid dealer state".into());
    }
    let start = h(parameters(s), [s.cash as u64, 0, 0, 0]);
    Ok(s.inventory.iter().enumerate().fold(start, |acc, (i, &x)| h(acc, [i as u64, x, 0, 0])))
}

/// One program leg, one holder leg, and pairs of rights cells. The
/// program comes before the signer and the reserved rights leg comes last.
#[derive(Clone, Copy)]
pub struct Parties {
    pub holder: Root,
    pub number: u64,
}

impl Parties {
    fn opening_parts(&self, home: Root, fill: &ScoringDealerFill) -> Result<(Root, Vec<Root>, Root, Root), String> {
        if home == self.holder || home[0].min(self.holder[0]) == 0 || fill.receive.len() != fill.deliver.len() {
            return Err("dealer and holder require distinct nonzero account indices".into());
        }
        let mut cells = StepRightsBook::default();
        let mut issuer = vec![];
        let mut holder = vec![];
        for (i, (&r, &d)) in fill.receive.iter().zip(&fill.deliver).enumerate() {
            if r >= LIMIT || d >= LIMIT { return Err("dealer units outside the ledger".into()); }
            if r == d { continue; }
            let kind = i as u64;
            cells.issue(home, kind, self.holder, d as i64 - r as i64).map_err(|e| format!("dealer rights: {e:?}"))?;
            issuer.extend([home, [kind, r.wrapping_sub(d), 0, 0]]);
            holder.extend([home, [kind, d.wrapping_sub(r), 0, 0]]);
        }
        let theirs = chain(&holder);
        let salt = chain(&[[26, self.number, 0, 0], home, chain(&issuer), self.holder, theirs]);
        let rights = chain(&[[28, 0, 0, 0], [0; 4], [0; 4], [5, 0, 0, 0]]);
        let cell_keys: Vec<Root> = cells.keys().collect();
        let tx = tx_of(&salt, &[], [home, self.holder].into_iter().chain(cell_keys.iter().copied()).chain([rights]));
        Ok((salt, cell_keys, tx, theirs))
    }

    fn opening(&self, home: Root, fill: &ScoringDealerFill) -> Result<(Root, Root), String> {
        let (_, _, tx, theirs) = self.opening_parts(home, fill)?;
        Ok((tx, theirs))
    }

    pub fn salt_and_cells(&self, home: Root, fill: &ScoringDealerFill) -> Result<(Root, Vec<Root>, Root), String> {
        let (salt, cell_keys, tx, _) = self.opening_parts(home, fill)?;
        Ok((salt, cell_keys, tx))
    }

    pub fn transaction(&self, home: Root, fill: &ScoringDealerFill) -> Result<Root, String> {
        Ok(self.opening(home, fill)?.0)
    }
}

/// Use physical units. Signed retired sets affect the vault's lamports,
/// while the normalized inventory change determines the scoring fee.
pub fn trade(key: &DealerKey, before: &ScoringDealerState, after: &ScoringDealerState, fill: &ScoringDealerFill,
    parties: Parties, place: Context) -> Result<Run, String> {
    let terms = dealer_terms(key, before)?;
    let k = before.inventory.len();
    if parameters(after) != parameters(before) || before.states != after.states || fill.receive.len() != k || fill.deliver.len() != k {
        return Err("another market or a different number of dealer legs".into());
    }
    let pre = dealer_commitment(before)?;
    let post = dealer_commitment(after)?;
    let delta: Vec<_> = after.inventory.iter().zip(&before.inventory).map(|(&y,&x)| i128::from(y) - i128::from(x)).collect();
    let retired = i128::from(fill.receive[0]) - i128::from(fill.deliver[0]) - delta[0];
    let gain = after.cash - before.cash - retired;
    if retired.unsigned_abs() >= u128::from(LIMIT) || gain.unsigned_abs() >= u128::from(LIMIT)
        || i128::from(fill.fee).checked_sub(fill.debit) != Some(gain) {
        return Err("invalid physical dealer debit".into());
    }
    let total: u128 = delta.iter().map(|x| (x + i128::from(Q62_ONE)) as u128).sum();
    let g = u64::try_from(gross_dispersion(&delta)).map_err(|_| "dealer dispersion overflow")?;
    let values = |s: &ScoringDealerState| s.states.iter().map(|p| state_inventory(p, &s.inventory)
        .map_err(|e| format!("state inventory: {e:?}"))).collect::<Result<Vec<_>, String>>();
    let (old, new) = (values(before)?, values(after)?);
    let low = *old.iter().min().ok_or("empty market")?;
    let high = *new.iter().min().ok_or("empty market")?;
    let mut heap = header(place);
    heap.extend(parameters(before));
    heap.extend([old.len() as u64, before.cash as u64, after.cash as u64, retired as u64]);
    heap.extend([low, high, g, fill.fee]);
    heap.extend(key.market);
    heap.extend([total as u64, (total >> 64) as u64, 0, 0, key.number, parties.number, 0, 0]);
    let home: Root = place[6..10].try_into().unwrap();
    let (tx, theirs) = parties.opening(home,fill)?;
    if place[..4] != tx { return Err("another dealer transaction".into()); }
    heap.extend(parties.holder);
    heap.extend(theirs);
    for j in 0..k {
        let (r, d) = (fill.receive[j], fill.deliver[j]);
        heap.extend([before.inventory[j], after.inventory[j], r, d]);
        for owner in [parties.holder,home] {
            heap.extend(if r == d { [0;4] } else { OwingPort { home,kind:j as u64,owner }.key() });
        }

    }
    let b = before.b;
    for (i, row) in before.states.iter().enumerate() {
        for &x in row { heap.extend([x, 0]); }
        for d in [old[i] - low, new[i] - high] {
            let frac = (u128::from(d % b) * u128::from(Q62_ONE)).div_ceil(u128::from(b));
            heap.extend([d / b, frac as u64]);
        }
    }
    let table_ptr = (heap.len() / 2) as u64;
    heap[14] = table_ptr;
    for j in 0..31 {
        heap.extend([EXP2_NEG_TABLE_Q62[2 * j + 1], EXP2_NEG_TABLE_Q62[2 * j + 2]]);
    }
    let mut outputs = vec![fill.fee, gain as u64, 0];
    outputs.extend(place);
    Ok(Run { program: dealer_book(), terms, before: pre, after: post, outputs, heap })
}

pub fn margin_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_margin.semstate"), 17))
}

pub fn bands_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_bands.semstate"), 17))
}

fn funding(program: &'static SemVmProgram, place: Context, count: u64, posted: u64, terms: Root, heap: Vec<u64>) -> Run {
    let mut outputs = vec![count, posted, 0];
    outputs.extend(place);
    Run { program, terms, before: h(terms, [0;4]), after: h(terms, [posted,1,0,0]), outputs, heap }
}

/// The receiver pins the system derived from the checked market envelopes.
/// Only multipliers are advice. A proof by itself does not validate an oracle.
pub fn margin(book: &super::super::polytope_margin::Book, posted: u64,
    cert: &super::super::polytope_margin::PolytopeMarginCert, place: Context) -> Result<Run, String> {
    book.check(posted, cert)?;
    let rows = cert.rows(posted.checked_div(cert.unit).ok_or("zero unit")?)?;
    system(&rows, &cert.weights, posted, cert.unit, place)
}

fn system(rows: &[(Vec<i64>,i64)], weights: &[u64], posted: u64, unit: u64, place: Context) -> Result<Run, String> {
    let n = rows.first().ok_or("empty margin system")?.0.len();
    if rows.len() != weights.len() || rows.iter().any(|r| r.0.len() != n) {
        return Err("inconsistent margin dimensions".into());
    }
    let mut heap = header(place);
    let a = [rows.len() as u64, n as u64, posted, unit];
    heap.extend(a);
    let mut terms = h([0x4641524b415331,0,0,0], a);
    for &w in weights { heap.extend([w,0]); }
    for j in 0..=n {
        for (i,(v,b)) in rows.iter().enumerate() {
            let x = *v.get(j).unwrap_or(b) as u64;
            heap.extend([x,0]);
            terms = h(terms, [j as u64,i as u64,x,0]);
        }
    }
    Ok(funding(margin_book(), place, a[0], posted, terms, heap))
}

/// A transparent child for a funding leg, distinct from the hiding bands4 proof.
pub fn bands(sizes: &[u64], sets: u64, salt: [u64;2], place: Context) -> Result<Run, String> {
    if sizes.is_empty() { return Err("no bands".into()); }
    let mut heap = header(place);
    let a = [sizes.len() as u64, sets, salt[0], salt[1]];
    heap.extend(a);
    let mut terms = h([0x42414e445331,0,0,0], a);
    for (i,&x) in sizes.iter().enumerate() {
        heap.extend([x,0]);
        terms = h(terms, [i as u64,x,0,0]);
    }
    Ok(funding(bands_book(), place, a[0], sets, terms, heap))
}

pub fn gauge_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_gauge.semstate"), 17))
}

use super::super::autopoietic_venue::{AutopoieticVenue, Curve, VenueKey};

/// A fixed-depth epoch between share changes. Each update must have the
/// leg slot. A zero fee represents TickGauge, which does not advance the
/// last batch clock. Clock and curve refer to
/// the selected finality feed. The two external quotes are observations,
/// never permission to pay a relayer or replace a kernel.
pub fn gauge(key: &VenueKey, venue: &AutopoieticVenue, feed: usize, updates: &[(u64,u64)], place: Context) -> Result<Run,String> {
    let d = venue.vault.depth();
    let v = &venue.vault;
    let g = &venue.gauge;
    let relay = key.feeds.get(feed).ok_or("no such feed")?.curve;
    let clock = g.heads.get(feed).ok_or("missing head")?.clock;
    if d == 0 || key.epoch_slots == 0 || key.liquidity.target == 0 || updates.is_empty() {
        return Err("empty gauge epoch".into());
    }
    let curve = |c: Curve, last| [c.grace,c.per_slot,c.cap,last];
    let params = [
        [d,key.epoch_slots,key.liquidity.target,key.liquidity.per_slot],
        [key.reserve_floor,key.epoch_cap,key.compile_bps,key.keeper_bps],
        curve(key.keeper,key.kernel.reward), curve(relay,feed as u64),
    ];
    let terms = params.into_iter().fold([0x474155474531,0,0,0], h);
    let index = |x: u128, y: u128| [x as u64,(x >> 64) as u64,y as u64,(y >> 64) as u64];
    let mut epoch = [g.epoch,g.spent,g.endowment,g.last_slot];
    let mut pots = [v.fee_pot,v.inc_pot,g.keeper_pot,g.kernel.bounty];
    let mut clocks = [g.last_batch,clock,relay.quote(g.last_slot.saturating_sub(clock)).min(g.room(key)),key.kernel.reward.min(g.kernel.bounty)];
    let (mut fees,mut income) = (v.cum_fee,v.cum_inc);
    let initial = [epoch,pots,index(fees,income),clocks];
    let before = initial.into_iter().fold(terms,h);
    let mut heap = header(place);
    heap.extend(params.as_flattened());
    heap.extend(initial.as_flattened());
    heap.extend([updates.len() as u64,0,0,0]);
    let mut gain = 0u64;
    let add = |a: u64,b| a.checked_add(b).ok_or("gauge overflow");
    let per = |x| u128::from(x) * u128::from(Q62_ONE) / u128::from(d);
    for &(slot,fee) in updates {
        let slots = slot.checked_sub(epoch[3]).ok_or("slot regression")?;
        let period = slot / key.epoch_slots;
        let spent = if epoch[0] == period {epoch[1]} else {0};
        let room = key.epoch_cap.saturating_sub(spent).min(epoch[2].saturating_sub(key.reserve_floor));
        let rate = key.liquidity.quote(d);
        let lp = rate.saturating_mul(slots).min(room);
        let part = |bps: u64| u64::try_from(u128::from(fee) * u128::from(bps) / 10000).map_err(|_| "fee overflow");
        let (compile, keeper) = (part(key.compile_bps)?,part(key.keeper_bps)?);
        let cut = add(compile,keeper)?;
        let shares = fee.checked_sub(cut).ok_or("excessive fee cut")?;
        let pot = add(pots[2],keeper)?;
        let back = key.keeper.quote(slot.saturating_sub(clocks[0])).min(pot).min(cut);
        epoch = [period,add(spent,lp)?,epoch[2]-lp,slot];
        pots = [add(pots[0],shares)?,add(pots[1],lp)?,pot-back,add(pots[3],compile)?];
        fees = fees.checked_add(per(shares)).ok_or("fee index overflow")?;
        income = income.checked_add(per(lp)).ok_or("income index overflow")?;
        let news = relay.quote(slot.saturating_sub(clock)).min(room-lp);
        let bounty = key.kernel.reward.min(pots[3]);
        clocks = [if fee > 0 {slot} else {clocks[0]},clock,news,bounty];
        gain = add(gain,fee-back)?;
        heap.extend([slot,period,rate,fee,compile,keeper,news,bounty]);
        heap.extend(index(per(lp),per(shares)));
    }
    let after = [epoch,pots,index(fees,income),clocks].into_iter().fold(terms,h);
    let mut outputs = vec![updates.len() as u64,gain,0];
    outputs.extend(place);
    Ok(Run { program: gauge_book(), terms, before, after, outputs, heap })
}

use super::super::step::claims::Claim;
use super::super::step::closing::{Place, ProvenKey, ProvenLeg};
use crate::verifier_machine::Descriptor;

/// Programs that speak for bearer cells have the rights mark last,
/// after the names of their permitted proof shapes.
pub const RIGHTS_MARK: Root = [27,0,0,0];

impl Run {
    /// The descriptor is selected by the network. Its name, the market's
    /// terms and the asset all enter the bound verification key.
    pub fn key(&self, shape: Root) -> ProvenKey {
        let mut shapes = vec![shape];
        let lp = std::ptr::eq(self.program, autopoietic::book());
        if lp || std::ptr::eq(self.program, hall::book()) || std::ptr::eq(self.program, partition_feed::issuer()) || std::ptr::eq(self.program, dealer_book()) { shapes.push(RIGHTS_MARK); }
        let asset = if lp { self.heap[16] } else if std::ptr::eq(self.program, ladder_book()) { self.terms[1] } else { 0 };
        ProvenKey { shapes, terms: self.terms, asset }
    }

    pub fn check_leg(&self, inst: &Root, claim: &Claim, shape: Root) -> Result<(),String> {
        let Claim::Leg { before, commitment, vk, moves, .. } = claim else { return Err("expected a venue leg".into()) };
        let key = self.key(shape);
        if *vk != key.bound_vk() || moves.asset != key.asset || self.before != *before || self.after != *commitment
            || self.outputs[1] != moves.lamports as u64 || self.outputs[2] != moves.amount as u64
            || self.outputs[3..] != Place::of(inst,claim).ok_or("missing venue place")?.outs() {
            return Err("the venue book does not describe this leg".into());
        }
        // SignedRights has two cells per changed kind. A wide market is
        // fine, but one delivery must fit the companion proof room.
        if std::ptr::eq(self.program, dealer_book()) {
            let inventory = &self.heap[48..48+12*self.heap[19] as usize];
            let kinds = inventory.chunks_exact(12).filter(|r| r[2] != r[3]).count();
            if kinds > 16 { return Err("more than 32 rights cells in a single trade".into()); }
        }
        Ok(())
    }

    /// Produce the child for Shown::Bound / Discharge::Bound. The
    /// closing checks the proof in the pinned descriptor. No caller
    /// supplies the ledger gain, or a replacement place, as advice.
    pub fn bound(&self, inst: &Root, claim: &Claim, shape: &Descriptor, room: &SemTileCounts, entropy: [u8;32])
        -> Result<ProvenLeg,String> {
        self.check_leg(inst,claim,shape.digest())?;
        let proof = self.prove(room,entropy)?;
        Ok(ProvenLeg { key: self.key(shape.digest()), shape: shape.clone(), proof })
    }
}

/// The default room is a deployment choice. The same loop can be
/// registered with a larger room under another descriptor.
pub const LADDER_SHAPE: &str = "general_ladder";
pub const LADDER_LOTS: usize = 64;

fn full_ladder() -> Run {
    use super::super::dark_ladder::LadderLot;
    let lots = (1..=LADDER_LOTS as u64).map(|i| LadderLot { owner: [i as u8;32], bin_id: i, price: i }).collect();
    let before = DarkLadderVault::new(lots,0).expect("ordered sizing book");
    let mut after = before.clone();
    after.move_cursor(LADDER_LOTS).expect("the full prefix");
    sweep(&DarkLadderKey { asset:1, lot_size:1, number:0 }, &before, &after, [0;14]).expect("sizing sweep")
}

pub fn ladder_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| full_ladder().room().expect("the registered sweep fits"))
}

/// One actual proof supplies the verifier emitter with its transcript layout.
pub fn ladder_shape_files() -> Result<Vec<(&'static str, String)>,String> {
    full_ladder().prove(ladder_room(), [71;32])?.files().map_err(|e| format!("ladder descriptor: {e:?}"))
}

/// Settlement of a complete dealer delivery uses two bearer cells for
/// every changed inventory entry. The 16-column preset has room for the
/// categorical rows plus a separate failure payout.
pub const DEALER_SHAPE: &str = "general_dealer";
pub const DEALER_COLUMNS: usize = 16;
pub const DEALER_ROWS: usize = DEALER_COLUMNS + 1;
/// A fixed-depth gauge is valid only between changes to the LP supply.
pub const GAUGE_SHAPE: &str = "general_gauge";
pub const GAUGE_UPDATES: usize = 16;

fn full_dealer() -> Result<Run, String> {
    use super::super::scoring_dealer::{DealerMove, ScoringDealerLeg, identity_states_q62, quote_bearer_fill};
    let n = DEALER_COLUMNS;
    let mut states = identity_states_q62(n);
    states.push(vec![Q62_ONE / n as u64; n]);
    let before = ScoringDealerState::founded_with_states(1003, 1_000_000, states, 112, 87)
        .map_err(|e| format!("dealer sizing state: {e:?}"))?;
    let key = DealerKey::of([31; 4], &before, 1);
    let fill = quote_bearer_fill(&before, vec![0; n], (1..=n as u64).collect())?;
    let action = DealerMove::Trade { fill: fill.clone() };
    let (after, _) = ScoringDealerLeg { key, before: before.clone(), action }.step()?;
    let parties = Parties { holder: [21; 4], number: 1 };
    let mut place = [11; 14];
    place[..4].copy_from_slice(&parties.transaction([11; 4], &fill)?);
    trade(&key, &before, &after, &fill, parties, place)
}

fn full_gauge() -> Result<Run, String> {
    use super::super::autopoietic_venue::{Cohort, DepthCurve, WatchedFeed, demo_kernel, kernel_digest};
    use super::super::{bounty::KernelTerms, bounty_hunter::Weights, market_rule::Feed};
    let (slbc, slrn) = demo_kernel();
    let keeper = Curve { grace: 1, per_slot: 20, cap: 100 };
    let feed = Feed::Ledger { inst: [7; 4], key: [8; 4], block: 4, way: vec![] };
    let key = VenueKey {
        base: 7, lot_size: 1, quote: 0, reward: 0, prices: vec![100],
        kappa_bps: 12, kappa_prime_bps: 18, dealer: None, compile_bps: 1500, keeper_bps: 500,
        reserve_floor: 100, epoch_cap: 1000, epoch_slots: 8,
        liquidity: DepthCurve { target: 200, per_slot: 20 },
        feeds: vec![WatchedFeed { feed, curve: keeper, slots_per_block: 1, from_block: 0 }],
        keeper, kernel: KernelTerms {
            owner: [0; 32], sponsor: [0; 32], reward: 50, given: 2, weights: Weights::default(),
            max_steps: 8, max_nodes: 64, number: 0,
        },
        first_kernel: kernel_digest(&slbc, &slrn), min_shares: 1, start_slot: 0, number: 0,
    };
    let mut venue = key.genesis(slbc, slrn)?;
    venue.gauge.endowment = 10_000;
    venue.vault.base_lots = 100;
    venue.vault.cohorts.push(Cohort { epoch: 0, shares: 100, fee_start: 0, inc_start: 0 });
    let mut place = [11; 14];
    place[5] = GAUGE_UPDATES as u64;
    let updates = (0..GAUGE_UPDATES).map(|i| (place[5], 1001 + i as u64)).collect::<Vec<_>>();
    gauge(&key, &venue, 0, &updates, place)
}

pub fn dealer_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| full_dealer().and_then(|r| r.room()).expect("registered dealer matrix"))
}

pub fn gauge_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| full_gauge().and_then(|r| r.room()).expect("registered gauge window"))
}

pub fn dealer_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    full_dealer()?.prove(dealer_room(), [72; 32])?.files().map_err(|e| format!("dealer descriptor: {e:?}"))
}

pub fn gauge_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    full_gauge()?.prove(gauge_room(), [73; 32])?.files().map_err(|e| format!("gauge descriptor: {e:?}"))
}

pub const BANDS_SHAPE: &str = "general_bands";
pub const BANDS_COUNT: usize = 32;
pub const MARGIN_SHAPE: &str = "general_margin";

fn full_bands() -> Result<Run, String> {
    bands(&[7; BANDS_COUNT], 7, [4, 8], [11; 14])
}

pub fn bands_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| full_bands().and_then(|r| r.room()).expect("registered bands room"))
}

pub fn bands_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    full_bands()?.prove(bands_room(), [76; 32])?.files().map_err(|e| format!("bands descriptor: {e:?}"))
}

pub fn margin_room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts {
        activations: vec![1, 256, 16, 1],
        arena_words: 512,
        hash_ops: 256,
    })
}

pub fn margin_shape_files() -> Result<Vec<(&'static str, String)>, String> {
    let mut rows = vec![(vec![1i64, 1], -1i64), (vec![-1, 0], 0), (vec![0, -1], 0)];
    rows.extend(vec![(vec![0, 0], 7); 14]);
    let mut w = vec![0u64; rows.len()];
    w[..3].fill(1);
    let run = system(&rows, &w, 90, 2, [11; 14])?;
    run.prove(margin_room(), [77; 32])?.files().map_err(|e| format!("margin descriptor: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::dark_ladder::LadderLot;
    use super::super::super::scoring_dealer::{DealerMove, ScoringDealerLeg, quote_bearer_fill};

    const HERE: Context = [5,6,7,8,9,10,11,12,13,14,15,16,17,18];

    fn order(k: usize) -> Run {
        let s = ScoringDealerState::founded(1_003, 1_000_000, k, 112, 87).unwrap();
        let mut deliver = vec![0; k];
        deliver[k-1] = 8_976;
        quoted(s, vec![0; k], deliver)
    }

    fn quoted(s: ScoringDealerState, receive: Vec<u64>, deliver: Vec<u64>) -> Run {
        let key = DealerKey::of([31,32,33,34], &s, 1);
        let fill = quote_bearer_fill(&s, receive, deliver).unwrap();
        let leg = ScoringDealerLeg { key, before: s.clone(), action: DealerMove::Trade { fill: fill.clone() } };
        let (after, _) = leg.step().unwrap();
        let parties = Parties { holder: [21;4], number: 55 };
        let mut place = HERE;
        place[..4].copy_from_slice(&parties.transaction([11,12,13,14], &fill).unwrap());
        trade(&key, &s, &after, &fill, parties, place).unwrap()
    }

    fn ladder(n: usize) -> Run {
        let lots = (0..n as u64).map(|i| LadderLot { owner: [i as u8;32], bin_id: i+1, price: i/2+5 }).collect();
        let before = DarkLadderVault::new(lots, n/3).unwrap();
        let mut after = before.clone();
        after.move_cursor(n.saturating_sub(1)).unwrap();
        sweep(&DarkLadderKey { asset: 17, lot_size: 13, number: 1 }, &before, &after, HERE).unwrap()
    }

    #[test]
    fn prefix_is_one_statement_including_the_unused_suffix() {
        for n in [0,1,5,19,81] {
            let mut r = ladder(n);
            assert_eq!(r.execute().unwrap().activation_counts, [1,n+1,n,1]);
            if n > 0 {
                r.heap[20+8*(n-1)] ^= 1;
                assert!(r.execute().is_err());
            }
        }
    }

    #[test]
    fn reverse_sweep_credits_the_exact_prefix_difference() {
        let lots = (0..5).map(|i| LadderLot {owner:[3;32], bin_id:i+1,price:i+10}).collect();
        let before = DarkLadderVault::new(lots, 4).unwrap();
        let mut after = before.clone();
        after.move_cursor(1).unwrap();
        let key = DarkLadderKey {asset:17,lot_size:13,number:1};
        let run = sweep(&key, &before, &after, HERE).unwrap();
        assert_eq!(run.execute().unwrap().statement.outs[..3], [1,(-36i64) as u64,39]);
    }

    #[test]
    fn matrix_and_physical_rights_are_checked_at_every_width() {
        for k in [2,3,4,17,32,64] {
            let r = order(k);
            let e = r.execute().unwrap();
            assert_eq!(e.activation_counts.len(), 12); assert_eq!(&e.activation_counts[..10], &[1,k,1,k*k,k,1,k,1,2*k*31,2*31]);
            assert_eq!(e.statement.outs.len(), 17);
            assert_eq!(&e.statement.outs[7..], &HERE[4..]);
        }
        let q = Q62_ONE;
        let rows = vec![vec![q/4,q/2,q/4,0], vec![0,q/4,q/2,q/4], vec![q/4;4]];
        let s = ScoringDealerState::founded_with_states(107, 500_000, rows, 80, 7).unwrap();
        let mut r = quoted(s, vec![7, 0, 91000, 11000], vec![0, 800, 0, 0]);
        r.execute().unwrap();
        // Old/new minimum, gross, physical movement, payoff, quotient and fractional exponent.
        for i in [0,10,24,25,26,37,40,44,50,52,96,104,105] {
            r.heap[i] ^= 1;
            assert!(r.execute().is_err(), "changed word {i}");
            r.heap[i] ^= 1;
        }
    }

    #[test]
    fn every_column_and_band_is_checked() {
        let mut rows = vec![(vec![1,1], -1), (vec![-1,0], 0), (vec![0,-1], 0)];
        rows.extend(vec![(vec![0,0], 7); 14]);
        let mut w = vec![0; rows.len()];
        w[..3].fill(1);
        let mut run = system(&rows, &w, 90, 2, HERE).unwrap();
        run.execute().unwrap();
        run.heap[22] = 0;
        assert!(run.execute().is_err());
        rows[0].1 = 0;
        assert!(system(&rows, &w, 90, 2, HERE).unwrap().execute().is_err());
        bands(&[7;33], 7, [4,8], HERE).unwrap().execute().unwrap();
        let mut sizes = [7;33];
        sizes[32] = 8;
        assert!(bands(&sizes, 7, [4,8], HERE).unwrap().execute().is_err());
    }


    #[test]
    fn closing_rejects_relocation_and_other_keys_before_proving() {
        use super::super::super::step::Moves;
        let shape = [72;4];
        for r in [order(2),ladder(8)] {
            let key = r.key(shape);
            let o = &r.outputs;
            let moves = Moves { lamports: o[1] as i64, asset:key.asset, amount:o[2] as i64 };
            let inst: Root = o[13..17].try_into().unwrap();
            let mut claim = Claim::Leg { tx:o[3..7].try_into().unwrap(), key:o[9..13].try_into().unwrap(), nonce:o[7],
                slot:o[8], before:r.before, commitment:r.after, moves, vk:key.bound_vk() };
            r.check_leg(&inst,&claim,shape).unwrap();
            assert!(r.check_leg(&[0;4],&claim,shape).is_err());
            assert!(r.check_leg(&inst,&claim,[9;4]).is_err());
            for i in 0..10 {
                let mut other = claim.clone();
                let Claim::Leg {tx,key,nonce,slot,..} = &mut other else {unreachable!()};
                match i { 0..=3 => tx[i]^=1, 4 => *nonce+=1, 5 => *slot+=1, _ => key[i-6]^=1 }
                assert!(r.check_leg(&inst,&other,shape).is_err());
            }
            let Claim::Leg {vk,..} = &mut claim else {unreachable!()};
            *vk = key.vk();
            assert!(r.check_leg(&inst,&claim,shape).is_err());
        }
    }

    #[test]
    fn venue_last_wire_proofs_have_no_skip_path() {
        for run in [ladder(13), order(2), bands(&[4;7], 5, [3,4], HERE).unwrap(),
            system(&[(vec![1],-1),(vec![-1],0)], &[1,1], 15, 1, HERE).unwrap()] {
            let counts = run.room().unwrap();
            eprintln!("{}: {:?}", run.program.name(), counts);
            let mut proof = run.prove(&counts, [0x32;32]).unwrap();
            proof.statement.outs[7] ^= 1;
            assert!(proof.verify().is_err());
        }
    }

    #[test]
    fn registered_dealer_and_gauge_bind_the_credit_and_place() {
        let dealer = full_dealer().unwrap();
        let counts = dealer.execute().unwrap().activation_counts;
        assert_eq!(counts[3], DEALER_ROWS * DEALER_COLUMNS);
        let gauge = full_gauge().unwrap();
        assert_eq!(gauge.execute().unwrap().activation_counts, [1, GAUGE_UPDATES, 1]);
        for (run, room) in [(dealer, dealer_room()), (gauge, gauge_room())] {
            let mut proof = run.prove(room, [24; 32]).unwrap();
            for i in [1, 3, 8] {
                proof.statement.outs[i] ^= 1;
                assert!(proof.verify().is_err(), "changed word {i}");
                proof.statement.outs[i] ^= 1;
            }
            proof.verify().unwrap();
        }
        assert!(order(DEALER_COLUMNS + 1).prove(dealer_room(), [27; 32]).is_err());
    }

    #[test]
    fn dealer_book_refuses_transaction_without_rights_leg() {
        let s = ScoringDealerState::founded(1_003, 1_000_000, 2, 112, 87).unwrap();
        let key = DealerKey::of([31, 32, 33, 34], &s, 1);
        let fill = quote_bearer_fill(&s, vec![0, 0], vec![0, 8_976]).unwrap();
        let (after, _) = ScoringDealerLeg {
            key, before: s.clone(), action: DealerMove::Trade { fill: fill.clone() },
        }.step().unwrap();
        let parties = Parties { holder: [21; 4], number: 55 };
        let home = [11, 12, 13, 14];
        let (salt, cells, tx_ok) = parties.salt_and_cells(home, &fill).unwrap();
        let tx_no_rights = tx_of(&salt, &[], [home, parties.holder].into_iter().chain(cells.iter().copied()));
        assert_ne!(tx_ok, tx_no_rights);
        let mut place = HERE;
        place[..4].copy_from_slice(&tx_ok);
        let mut run = trade(&key, &s, &after, &fill, parties, place).unwrap();
        run.execute().unwrap();
        run.heap[..4].copy_from_slice(&tx_no_rights);
        run.outputs[3..7].copy_from_slice(&tx_no_rights);
        assert!(run.execute().is_err());
        let tx_evil = tx_of(&salt, &[], [home, parties.holder].into_iter().chain(cells.iter().copied()).chain([[99, 88, 77, 66]]));
        run.heap[..4].copy_from_slice(&tx_evil);
        run.outputs[3..7].copy_from_slice(&tx_evil);
        assert!(run.execute().is_err());
    }
}

/// The issuer book of a complete-set market. Every change is a signed
/// bearer movement, including a losing leg worth zero after resolution.
pub mod partition {
    use super::*;
    use crate::solana_squared::{partition_key::MarketKey, step::{Moves, StepLeg, Auth, rights_proof::RightsTx}};

    pub fn registration(key: &MarketKey, shape: Root) -> Result<ProvenKey, String> {
        if !key.sound() || !(2..=16).contains(&key.basis.legs()) || !(1..LIMIT).contains(&key.q) {
            return Err("unsupported partition terms".into());
        }
        let terms = h([0x50415254495431, key.basis.legs() as u64, key.q, key.deadline], partition_feed::market_name(key));
        Ok(ProvenKey { shapes: vec![shape, RIGHTS_MARK], terms, asset: 0 })
    }

    #[derive(Clone, Default, Debug, PartialEq, Eq)]
    pub struct State {
        pub sets: u64,
        pub prices: Option<Vec<u64>>,
    }

    impl State {
        pub fn commitment(&self, key: &MarketKey) -> Result<Root, String> {
            let terms = registration(key, [0; 4])?.terms;
            if self.sets >= LIMIT || self.prices.as_ref().is_some_and(|p| p.len() != key.basis.legs()
                || p.iter().map(|&n| u128::from(n)).sum::<u128>() != u128::from(key.q)) {
                return Err("invalid partition opening".into());
            }
            Ok(margin_plan::partition_commitment(terms, self.sets, self.prices.as_deref()))
        }
    }

    #[derive(Clone, Copy)]
    pub enum Action { Mint, Merge, Redeem(usize) }

    pub struct Plan {
        pub run: Run,
        pub after: State,
        pub rights: StepRightsBook,
        pub moves: Moves,
        pub place: Place,
    }

    pub fn plan(key: &MarketKey, state: &State, action: Action, units: u64, parties: Parties, mut place: Place) -> Result<Plan, String> {
        let before = state.commitment(key)?;
        if !(1..LIMIT).contains(&units) { return Err("invalid partition units".into()); }
        let legs = key.basis.legs();
        let mut after = state.clone();
        let (mode, leg, price) = match action {
            Action::Mint if state.prices.is_none() && place.slot < key.deadline => {
                after.sets = state.sets.checked_add(units).ok_or("partition supply")?;
                (0, 0, key.q)
            }
            Action::Merge => {
                after.sets = state.sets.checked_sub(units).ok_or("not enough sets")?;
                (1, 0, key.q)
            }
            Action::Redeem(i) if i < legs => {
                let mode = if state.prices.is_some() { 2 } else if place.slot >= key.deadline { 3 }
                    else { return Err("unresolved partition".into()); };
                let prices = after.prices.get_or_insert_with(|| {
                    let part = |i: usize| (u128::from(key.q) * i as u128 / legs as u128) as u64;
                    (0..legs).map(|j| part(j+1) - part(j)).collect()
                });
                (mode, i, prices[i])
            }
            _ => return Err("closed partition or unknown leg".into()),
        };
        let cash = price.checked_mul(units).filter(|&x| x < LIMIT).ok_or("partition value")? as i64;
        let moves = Moves::lamports(if mode == 0 { cash } else { -cash });
        let mut rights = StepRightsBook::default();
        for i in 0..legs {
            if mode < 2 || leg == i {
                rights.issue(place.key, i as u64, parties.holder, if mode == 0 { units as i64 } else { -(units as i64) })
                    .map_err(|e| format!("partition right: {e:?}"))?;
            }
        }
        let owner = |key| StepLeg { key, commitment: [0; 4], moves: Moves::default(), auth: Auth::Claimed };
        let tx = RightsTx::new(parties.number, vec![owner(place.key)], vec![owner(parties.holder)], rights.clone(), 0)
            .map_err(|e| format!("partition owners: {e:?}"))?.digest();
        if place.tx != [0; 4] && place.tx != tx { return Err("wrong partition transaction".into()); }
        place.tx = tx;
        let mut heap = header(place.outs());
        heap.extend([0x50415254495431, legs as u64, key.q, key.deadline]);
        heap.extend(partition_feed::market_name(key));
        heap.extend([mode, units, leg as u64, state.sets]);
        heap.extend([parties.number, u64::from(state.prices.is_some()), 0, 0]);
        heap.extend(parties.holder);
        for i in 0..legs { heap.extend([after.prices.as_ref().map_or(0, |p| p[i]), 0, 0, 0]); }
        heap.extend(rights.keys().flatten());
        let mut outputs = vec![after.sets, moves.lamports as u64, 0];
        outputs.extend(place.outs());
        let terms = registration(key, [0; 4])?.terms;
        let run = Run { program: partition_feed::issuer(), terms, before, after: after.commitment(key)?, outputs, heap };
        Ok(Plan { run, after, rights, moves, place })
    }
}
