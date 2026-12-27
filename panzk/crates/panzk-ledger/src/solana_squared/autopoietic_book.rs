// SPDX-License-Identifier: AGPL-3.0-or-later
//! Witnesses for the two-asset ladder in AutopoieticBook. The book opens
//! all mutable balances. The unchanged feed heads and circuit are hashed
//! together. Their external evidence is outside this descriptor.
use super::*;
use crate::solana_squared::{
    NATIVE, net,
    autopoietic_venue::{AutopoieticMove as Action, Cohort, FlowFill, Route, kernel_digest, lp_kind},
    fission::Ask,
    step::{Moves, short, wide},
};

const ZERO: Root = [0; 4];
pub const SHAPE: &str = "general_autopoietic";

pub(super) fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_autopoietic.semstate"), 17))
}

fn params(k: &VenueKey) -> Result<[Root; 5], String> {
    if k.prices.len() > BINS { return Err("ladder exceeds registered price rows".into()); }
    if !k.sound() || k.quote != NATIVE || ![k.base, NATIVE].contains(&k.reward)
        || k.dealer.is_some() || k.liquidity.target == 0 {
        return Err("expected a two-asset ladder with a positive depth target".into());
    }
    Ok([
        [k.base, k.lot_size, k.reward, k.prices.len() as u64],
        [k.min_shares, k.epoch_slots, k.liquidity.target, k.liquidity.per_slot],
        [k.reserve_floor, k.epoch_cap, k.compile_bps, k.keeper_bps],
        [k.keeper.grace, k.keeper.per_slot, k.keeper.cap, k.kappa_bps + k.kappa_prime_bps],
        short(&k.digest()),
    ])
}

fn terms(k: &VenueKey) -> Result<Root, String> {
    let header = params(k)?.into_iter().fold([0x4155544f4c5031, 0, 0, 0], h);
    Ok(k.prices.iter().enumerate().fold(header, |r, (i, &price)| h(r, [i as u64, price, 0, 0])))
}

pub fn registration(k: &VenueKey, shape: Root) -> Result<ProvenKey, String> {
    Ok(ProvenKey { shapes: vec![shape, RIGHTS_MARK], terms: terms(k)?, asset: k.base })
}

fn indices(fee: u128, income: u128) -> Root {
    [fee as u64, (fee >> 64) as u64, income as u64, (income >> 64) as u64]
}

fn start(c: &Cohort) -> Root { indices(c.fee_start, c.inc_start) }

struct State {
    fields: [Root; 5],
    external: Root,
    cohorts: Root,
    balances: Root,
}

impl State {
    fn open(k: &VenueKey, s: &AutopoieticVenue) -> Result<Self, String> {
        let (v, g) = (&s.vault, &s.gauge);
        let depth = v.cohorts.iter().try_fold(0u64, |n, c| n.checked_add(c.shares)).ok_or("total depth")?;
        if v.dealer.is_some() || g.heads.len() != k.feeds.len() || g.spent > k.epoch_cap
            || g.last_batch > g.last_slot || depth >= LIMIT || v.cohorts.len() > COHORTS
            || v.cohorts.iter().any(|c| c.shares == 0 || c.epoch >= LIMIT || c.fee_start > v.cum_fee || c.inc_start > v.cum_inc)
            || !v.cohorts.windows(2).all(|cs| cs[0].epoch < cs[1].epoch) || !v.is_backed(k) {
            return Err("invalid two-asset venue opening".into());
        }
        let fields = [
            [v.cursor.into(), v.sold, v.base_lots, v.quote],
            [g.epoch, g.spent, g.endowment, g.last_slot],
            [v.fee_pot, v.inc_pot, g.keeper_pot, g.kernel.bounty],
            indices(v.cum_fee, v.cum_inc),
            [depth, g.last_batch, g.kernel.principal, g.heads.len() as u64],
        ];
        let kernel = short(&kernel_digest(&g.kernel.slbc, &g.kernel.slrn));
        let external = g.heads.iter().fold(kernel, |r, x| h(h(r, [x.block, x.clock, 0, 0]), x.value));
        let cohorts = v.cohorts.iter().fold(ZERO, |r, c| h(h(r, [c.epoch, c.shares, 0, 0]), start(c)));
        let mut cash = u128::from(v.quote) + u128::from(v.fee_pot) + u128::from(g.keeper_pot) + u128::from(g.kernel.bounty);
        let mut tokens = u128::from(v.base_lots) * u128::from(k.lot_size);
        let reward = u128::from(v.inc_pot) + u128::from(g.endowment);
        if k.reward == NATIVE { cash += reward } else { tokens += reward }
        if cash >= LIMIT.into() || tokens >= LIMIT.into() { return Err("venue balance outside the ledger".into()); }
        Ok(Self { fields, external, cohorts, balances: [cash as u64, tokens as u64, 0, 0] })
    }

    fn root(&self, terms: Root) -> Root {
        self.fields.into_iter().chain([self.external, self.cohorts, self.balances]).fold(terms, h)
    }
}

/// Bounded preimage of the same fields, cohort commitments and totals
/// as the live book. Frozen quotes do not replay the trading circuit.
pub(crate) fn write_frozen(k: &VenueKey, s: &AutopoieticVenue, out: &mut Vec<u8>) -> Result<(), String> {
    use dsig_solana_wire::ledger_run::bytes;
    let opened = State::open(k, s)?;
    for row in params(k)? { out.extend(bytes(&row)); }
    for p in &k.prices { out.extend(p.to_le_bytes()); }
    for row in opened.fields { out.extend(bytes(&row)); }
    out.extend(bytes(&opened.external));
    out.push(s.vault.cohorts.len() as u8);
    for c in &s.vault.cohorts {
        out.extend(c.epoch.to_le_bytes());
        out.extend(c.shares.to_le_bytes());
        out.extend(bytes(&start(c)));
    }
    out.extend(bytes(&opened.balances));
    Ok(())
}

pub fn commitment(k: &VenueKey, s: &AutopoieticVenue) -> Result<Root, String> {
    let terms = terms(k)?;
    Ok(State::open(k, s)?.root(terms))
}

pub struct Plan {
    pub run: Run,
    pub after: AutopoieticVenue,
    pub moves: Moves,
    pub rights: StepRightsBook,
    pub place: Place,
}

impl Plan {
    pub fn before_root(&self) -> Root { self.run.before }
    pub fn after_root(&self) -> Root { self.run.after }
}

/// Construct the same two signed changes as SignedRights. Its reserved
/// last account forces the cells to actually move, even on an exit.
fn transfer(home: Root, p: Parties, epoch: u64, units: i64) -> Result<(Root, StepRightsBook), String> {
    if epoch >= LIMIT || home[0].min(p.holder[0]) == 0 || home[0] == p.holder[0] {
        return Err("LP cohort or holder outside the rights namespace".into());
    }
    let mut cells = StepRightsBook::default();
    let kind = lp_kind(epoch);
    cells.issue(home, kind, p.holder, units).map_err(|e| format!("LP rights: {e:?}"))?;
    let digest = |n: i64| chain(&[home, [kind, n as u64, 0, 0]]);
    let salt = chain(&[[26, p.number, 0, 0], home, digest(-units), p.holder, digest(units)]);
    let last = chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]]);
    Ok((tx_of(&salt, &[], [home, p.holder].into_iter().chain(cells.keys()).chain([last])), cells))
}

/// The program must always open its whole transaction. Only the share
/// variant may end in the rights book's reserved account.
#[derive(Clone, Copy)]
pub enum Payment {
    Pair { payer: Root, salt: Root },
    Shares(Parties),
}

/// The host supplies quotients. Every quotient is rechecked in SemVM.
/// A zero tx asks for the LP transaction digest before a holder signs it.
pub fn plan(k: &VenueKey, s: &AutopoieticVenue, action: &Action, mut place: Place, payment: Payment) -> Result<Plan, String> {
    let terms = terms(k)?;
    let old = State::open(k, s)?;
    let (kind, epoch, n) = match *action {
        Action::TickGauge => (0, 0, 0),
        Action::Endow { amount } => (1, 0, amount),
        Action::TradeWithFeeSplit { route: Route::Ladder { .. } } => (2, 0, 0),
        Action::LockShieldedLp { shares, .. } => (3, place.slot / k.epoch_slots, shares),
        Action::BurnShieldedLp { epoch, shares } => (4, epoch, shares),
        _ => return Err("this action requires another proof".into()),
    };
    let mut rights = StepRightsBook::default();
    let (holder, number, salt) = match (payment, kind >= 3) {
        (Payment::Shares(p), true) if (1..LIMIT).contains(&n) => {
            let (tx, cells) = transfer(place.key, p, epoch, if kind == 3 { n as i64 } else { -(n as i64) })?;
            if place.tx != ZERO && place.tx != tx { return Err("wrong LP transaction".into()); }
            place.tx = tx;
            rights = cells;
            (p.holder, p.number, ZERO)
        }
        (Payment::Pair { payer, salt }, false) => {
            if payer == place.key { return Err("a venue cannot pay itself".into()); }
            let tx = tx_of(&salt, &[], [payer, place.key].into_iter());
            if place.tx != ZERO && place.tx != tx { return Err("wrong two-account transaction".into()); }
            place.tx = tx;
            (payer, 0, salt)
        }
        _ => return Err("a share change requires exactly one holder".into()),
    };
    let step = s.step_at(wide(&place.key), k, place.slot, action, &place.inst, &Default::default())?;
    let after = step.after;
    let new = State::open(k, &after)?;
    let (v, w) = (&s.vault, &after.vault);
    let depth = v.depth();
    let rate = k.liquidity.quote(depth);
    let lp = after.gauge.spent - if after.gauge.epoch == s.gauge.epoch { s.gauge.spent } else { 0 };
    let floor = if kind == 2 {
        (u128::from(v.quote.abs_diff(w.quote)) * u128::from(k.kappa_bps + k.kappa_prime_bps) / 10_000) as u64
    } else { 0 };
    let fee = if kind == 2 { floor + 1 } else { 0 };
    let part = |bps| (u128::from(fee) * u128::from(bps) / 10_000) as u64;
    let mut heap = header(place.outs());
    heap.extend(params(k)?.as_flattened());
    heap.extend(old.fields.as_flattened());
    heap.extend(new.fields.as_flattened());
    heap.extend(old.external);
    heap.extend(old.cohorts);
    heap.extend(new.cohorts);
    heap.extend([kind, epoch, n, number, rate, part(k.compile_bps), part(k.keeper_bps), floor]);
    heap.extend(indices(w.cum_fee - v.cum_fee, w.cum_inc - v.cum_inc));
    let mut rows = vec![];
    let mut qty = [0, 0, 0, lp];
    let mut origin = ZERO;
    if kind >= 3 {
        let mut all = v.cohorts.clone();
        let new_count = w.cohorts.iter().find(|c| c.epoch == epoch).map_or(0, |c| c.shares);
        let i = all.binary_search_by_key(&epoch, |c| c.epoch).unwrap_or_else(|i| {
            all.insert(i, Cohort { epoch, shares: 0, fee_start: w.cum_fee, inc_start: w.cum_inc });
            i
        });
        origin = start(&all[i]);
        qty = [all[i].shares, new_count, all.len() as u64, lp];
        for c in all {
            rows.extend([c.epoch, c.shares, 0, 0]);
            rows.extend(start(&c));
        }
    }
    heap.extend(origin);
    heap.extend(qty);
    heap.extend(holder);
    if kind >= 3 { heap.extend(rights.keys().flatten()); } else { heap.extend(salt); }
    heap.resize(120, 0);
    heap.extend(old.balances);
    heap.extend(new.balances);
    for &price in &k.prices { heap.extend([price, 0, 0, 0]); }
    heap.extend(rows);
    let signed = |a| i64::try_from(net(&step.moved, a)).map_err(|_| "venue gain outside the ledger");
    let moves = Moves { lamports: signed(NATIVE)?, asset: k.base, amount: signed(k.base)? };
    let mut outputs = vec![w.depth(), moves.lamports as u64, moves.amount as u64];
    outputs.extend(place.outs());
    let run = Run { program: book(), terms, before: old.root(terms), after: new.root(terms), outputs, heap };
    Ok(Plan { run, after, moves, rights, place })
}

/// Select a whole-lot residual using the ordinary flow router, then require
/// the independently stepped venue and both gains to match its answer.
pub fn pay_flow(k: &VenueKey, s: &AutopoieticVenue, place: Place, payer: Root, salt: Root, ask: &Ask) -> Result<(FlowFill, Plan), String> {
    commitment(k, s)?;
    let fill = s.flow_fill(k, place.slot, k.base, ask).ok_or("no payable residual")?;
    let action = Action::TradeWithFeeSplit { route: fill.route.clone() };
    let p = plan(k, s, &action, place, Payment::Pair { payer, salt })?;
    let (cash, amount) = if ask.sell { (-i128::from(fill.paid), i128::from(fill.gave)) }
        else { (i128::from(fill.gave), -i128::from(fill.paid)) };
    if p.after != fill.after || i128::from(p.moves.lamports) != cash || i128::from(p.moves.amount) != amount {
        return Err("residual and venue disagree".into());
    }
    Ok((fill, p))
}

/// Both trade and share actions fit the same registration. The descriptor
/// must include the non-share terminal even though the sizing run issues LP.
pub const BINS: usize = 8;
pub const COHORTS: usize = 8;

fn example() -> Result<(VenueKey, AutopoieticVenue), String> {
    use crate::solana_squared::{
        autopoietic_venue::{DepthCurve, WatchedFeed, demo_kernel}, bounty::KernelTerms, market_rule::Feed,
    };
    let (slbc, slrn) = demo_kernel();
    let keeper = Curve { grace: 1, per_slot: 20, cap: 100 };
    let feed = Feed::Ledger { inst: [7; 4], key: [8; 4], block: 4, way: vec![] };
    let k = VenueKey {
        base: 7, lot_size: 100_000, quote: 0, reward: 7,
        prices: (0..BINS as u64).map(|i| 100_000 + i * 20_000).collect(),
        kappa_bps: 120, kappa_prime_bps: 80, dealer: None, compile_bps: 1500, keeper_bps: 500,
        reserve_floor: 100, epoch_cap: 1000, epoch_slots: 8,
        liquidity: DepthCurve { target: 200, per_slot: 20 },
        feeds: vec![WatchedFeed { feed, curve: keeper, slots_per_block: 1, from_block: 0 }],
        keeper, kernel: KernelTerms {
            owner: [0; 32], sponsor: [0; 32], reward: 50, given: 2, weights: Default::default(),
            max_steps: 8, max_nodes: 64, number: 0,
        },
        first_kernel: kernel_digest(&slbc, &slrn), min_shares: 1, start_slot: 0, number: 0,
    };
    let venue = k.genesis(slbc, slrn)?;
    Ok((k, venue))
}

fn at(slot: u64) -> Place { Place { tx: ZERO, nonce: slot, slot, key: [17; 4], inst: [12; 4] } }
const HOLDER: Parties = Parties { holder: [27; 4], number: 94 };

fn sizing() -> Result<Plan, String> {
    let (k, mut s) = example()?;
    for i in 0..COHORTS as u64 - 1 {
        let action = Action::LockShieldedLp { shares: 10, open_at: (i == 0).then_some(1) };
        s = s.step(&k, i * k.epoch_slots, &action, &[12; 4], &Default::default())?.after;
    }
    plan(&k, &s, &Action::LockShieldedLp { shares: 10, open_at: None },
        at((COHORTS as u64 - 1) * k.epoch_slots), Payment::Shares(HOLDER))
}

pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let mut r = sizing().and_then(|p| p.run.room()).expect("registered LP room");
        r.activations[7] = 1;
        r
    })
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, String> {
    sizing()?.run.prove(room(), [74; 32])?.files().map_err(|e| format!("LP descriptor: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAIN: Payment = Payment::Pair { payer: [27; 4], salt: [67; 4] };

    fn execute(p: &Plan) {
        let e = p.run.execute().unwrap();
        assert!(SemTileCounts::of(&e).fits(room()));
    }

    #[test]
    fn residual_both_ways_and_bearer_exit() {
        let (k, s) = example().unwrap();
        let open = Action::LockShieldedLp { shares: 64, open_at: Some(1) };
        let mut first = plan(&k, &s, &open, at(0), Payment::Shares(HOLDER)).unwrap();
        execute(&first);
        assert_eq!(first.run.key([99; 4]).bound_vk(), registration(&k, [99; 4]).unwrap().bound_vk());
        assert_eq!(first.moves.lamports, 6_400_000);
        assert_eq!(first.moves.amount, 64 * 7 * 100_000);
        assert_eq!(first.rights.0[0].1, 64);
        assert!(plan(&k, &s, &open, at(0), PLAIN).is_err());
        for i in [0, 10, 88, 90, 100, 104, 108, 112, 116, 128] {
            first.run.heap[i] ^= 1;
            assert!(first.run.execute().is_err(), "accepted changed LP word {i}");
            first.run.heap[i] ^= 1;
        }
        let fund = plan(&k, &first.after, &Action::Endow { amount: 10_000 }, at(1), PLAIN).unwrap();
        execute(&fund);
        let buy = Ask { sell: false, amount: 1_840_320, least: 327_680 };
        let (fill, mut purchase) = pay_flow(&k, &fund.after, at(4), [27; 4], [67; 4], &buy).unwrap();
        execute(&purchase);
        assert_eq!((fill.paid, fill.fee, fill.back), (1_500_000, 36_001, 60));
        assert_eq!((purchase.moves.lamports, purchase.moves.amount), (1_835_941, -1_500_000));
        assert_eq!(purchase.after.gauge.kernel.bounty, 5_400);
        assert_eq!(purchase.after.gauge.keeper_pot, 1_740);
        assert_eq!(purchase.after.vault.fee_pot, 28_801);
        assert!(purchase.after.vault.cum_inc > 0 && purchase.after.vault.cum_fee > u128::from(u64::MAX));
        for i in [5, 16, 22, 37, 40, 48, 56, 57, 58, 59, 63, 64, 67, 68, 70, 72, 73, 76, 80, 84, 92, 93, 94, 95, 96, 98, 108, 112, 120, 125, 132] {
            purchase.run.heap[i] ^= 1;
            assert!(purchase.run.execute().is_err(), "accepted changed trade word {i}");
            purchase.run.heap[i] ^= 1;
        }
        let join = Action::LockShieldedLp { shares: 7, open_at: None };
        let add = plan(&k, &purchase.after, &join, at(5), Payment::Shares(HOLDER)).unwrap();
        execute(&add);
        let burn = Action::BurnShieldedLp { epoch: 0, shares: 7 };
        assert!(plan(&k, &add.after, &burn, at(7), Payment::Shares(HOLDER)).is_err());
        let sell = Ask { sell: true, amount: 2_100_000, least: 1 };
        let (fill, sale) = pay_flow(&k, &add.after, at(7), [27; 4], [68; 4], &sell).unwrap();
        execute(&sale);
        assert_eq!((sale.moves.lamports, sale.moves.amount), (-(fill.paid as i64), 2_100_000));
        let second = plan(&k, &sale.after, &join, at(8), Payment::Shares(HOLDER)).unwrap();
        execute(&second);
        let exit = plan(&k, &second.after, &burn, at(9), Payment::Shares(HOLDER)).unwrap();
        execute(&exit);
        assert_eq!(exit.rights.0[0].1, -7);
        let all = Action::BurnShieldedLp { epoch: 0, shares: 64 };
        let removed = plan(&k, &exit.after, &all, at(10), Payment::Shares(HOLDER)).unwrap();
        execute(&removed);
        assert_eq!(removed.after.vault.cohorts.len(), 1);
        assert_eq!(removed.after.vault.cohorts[0].epoch, 1);
        let tick = plan(&k, &removed.after, &Action::TickGauge, at(17), PLAIN).unwrap();
        execute(&tick);
        let last = Action::BurnShieldedLp { epoch: 1, shares: 7 };
        let empty = plan(&k, &tick.after, &last, at(17), Payment::Shares(HOLDER)).unwrap();
        execute(&empty);
        assert_eq!(empty.after.vault.depth(), 0);
    }

    #[test]
    fn registered_limits_leave_the_oldest_exit_available() {
        let (mut k, _) = example().unwrap();
        k.prices.push(300_000);
        assert!(registration(&k, [1; 4]).is_err());
        k.prices.pop();
        let full = sizing().unwrap();
        execute(&full);
        let at_next = at(COHORTS as u64 * k.epoch_slots);
        let lock = Action::LockShieldedLp { shares: 1, open_at: None };
        assert!(plan(&k, &full.after, &lock, at_next, Payment::Shares(HOLDER)).is_err());
        let burn = Action::BurnShieldedLp { epoch: 0, shares: 10 };
        let out = plan(&k, &full.after, &burn, at_next, Payment::Shares(HOLDER)).unwrap();
        assert_ne!(out.place.tx, ZERO);
        assert_eq!(out.rights.0[0].1, -10);
        assert_eq!(out.rights.0[1].1, 10);
        execute(&out);
        execute(&plan(&k, &out.after, &lock, at_next, Payment::Shares(HOLDER)).unwrap());
    }

    #[test]
    fn lp_wire_binds_both_assets_and_place() {
        let p = sizing().unwrap();
        eprintln!("LP room {:?}", room());
        let mut proof = p.run.prove(room(), [36; 32]).unwrap();
        for i in [1, 2, 3, 7, 8, 9, 13] {
            proof.statement.outs[i] ^= 1;
            assert!(proof.verify().is_err(), "changed output {i}");
            proof.statement.outs[i] ^= 1;
        }
        proof.verify().unwrap();
    }

    /// A one-time payer buys and sells against a funded venue. Each
    /// direction has its own ledger, so neither can rely on a previous
    /// run having consumed the payer's nonce or supplied its proof.
    #[test]
    fn residual_closes_in_lane_18() {
        use crate::solana_squared::{
            Account,
            step::{Auth, Batch, Keys as Signers, Ledger, StepLeg, Transaction, account,
                closing::{Shown, closing_book, descriptor, room as closing_room},
                fold::Keys},
        };
        let dir = std::env::var_os("SSQ_VERIFIER_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
            std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/verifier")));
        let shape = descriptor(&dir, SHAPE).unwrap();
        let keys = Keys::read(&dir).unwrap();
        let (k, s) = example().unwrap();
        let open = Action::LockShieldedLp { shares: 64, open_at: Some(1) };
        let first = plan(&k, &s, &open, at(0), Payment::Shares(HOLDER)).unwrap();
        let vk = registration(&k, shape.digest()).unwrap().bound_vk();
        let place = at(0);
        let (inst, home, payer) = (place.inst, place.key, HOLDER.holder);
        for sell in [false, true] {
            let salt = [67, u64::from(sell), 0, 0];
            let ask = Ask { sell, amount: if sell { 1_500_000 } else { 1_840_320 }, least: 1 };
            let (_, p) = pay_flow(&k, &first.after, place, payer, salt, &ask).unwrap();
            let mut market = account(&vk, &p.before_root());
            let Account::Vk(ref mut v) = market else { unreachable!() };
            v.port = vec![(NATIVE, 0), (k.base, i128::from(first.moves.amount))];
            let signer = Signers::new([1 + u8::from(sell); 32]);
            let mut trader = account(&signer.vk(), &ZERO);
            if sell {
                let Account::Vk(ref mut v) = trader else { unreachable!() };
                v.port = vec![(NATIVE, 0), (k.base, i128::from(ask.amount))];
            }
            let ledger = Ledger::genesis(vec![(home, market), (payer, trader)], &[]).unwrap();
            // The small batch has room for one keyed deposit.
            let mut seed = Batch::new(inst, &ledger);
            seed.deposit(home, first.moves.lamports as u64).unwrap();
            seed.run().unwrap();
            let mut batch = Batch::new(inst, seed.ledger());
            if !sell { batch.deposit(payer, ask.amount).unwrap(); }
            let pays = Moves { lamports: -p.moves.lamports, asset: k.base, amount: -p.moves.amount };
            let digest = batch.leg_digest(&p.place.tx, &payer, &ZERO, &pays).unwrap();
            let legs = vec![
                StepLeg { key: payer, commitment: ZERO, moves: pays, auth: Auth::Signed(signer.sign(0, &digest).unwrap()) },
                StepLeg { key: home, commitment: p.after_root(), moves: p.moves, auth: Auth::Claimed },
            ];
            batch.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
            assert_eq!(batch.claims().len(), 1);
            let claim = batch.claims()[0].clone();
            assert_eq!(Place::of(&inst, &claim), Some(p.place));
            let leg = p.run.bound(&inst, &claim, &shape, room(), [57; 32]).unwrap();

            let (batch, _) = batch.prove_child("small", [49; 32]).unwrap();
            let book = closing_book();
            let exec = book.run(&inst, &keys, &batch, &[Shown::Bound(&claim, &leg)]).unwrap();
            assert_eq!(exec.statement.outs[1..5], ZERO);
            assert_eq!(exec.activation_counts[18], 1);
            assert!(SemTileCounts::of(&exec).fits(&closing_room()));
            assert!(book.run(&inst, &keys, &batch, &[]).is_err());
            for cash in [false, true] {
                let mut changed = claim.clone();
                let Claim::Leg { moves, .. } = &mut changed else { unreachable!() };
                if cash { moves.lamports += 1 } else { moves.amount += 1 }
                assert!(p.run.check_leg(&inst, &changed, shape.digest()).is_err());
                assert!(book.run(&inst, &keys, &batch, &[Shown::Bound(&changed, &leg)]).is_err());
            }
        }
    }
}
