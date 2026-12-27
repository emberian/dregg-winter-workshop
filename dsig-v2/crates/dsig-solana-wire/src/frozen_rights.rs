// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bearer rights (`DRGRIGHT/v1`) out of a frozen vault (Lean `PanZk.Zkvm.SolanaSquared.Book.StepWindOut`).
//!
//! The settled ledger has a right in cells: a positive word at each holder and a negative one at the venue that issued it. A frozen vault pays a holder in two
//! calls, for together they hash more than a transaction has units for. [`QUOTE`] opens the venue, its debt and the registry, reads the venue's committed
//! state, and keeps what so many units are worth ([`Quote::read`]). [`REDEEM`] opens the holder's account and cell, checks who asks ([`Quote::holder`]), counts the units
//! against both cells and pays out of the venue's lamports ([`Quote::after`]). The root does not change once the vault is frozen, so a quote stays true.
//!
//! No price, asset, key or balance is taken on the word of who submits it. A venue that cannot pay all that it owes at that price pays nobody, so nobody gains by being first.

use dsig_field::keccak::{digest50_framed as hash, turboshake256};
use super::{Went, account, held, under};
use crate::claim_run::{Key, Reader, Refused, bytes, dg, signer_vk};
use crate::ledger_run::{Dg, LIMIT, ZERO, chain_from, home_of, wide};

/// Price some units. Data: a salt of eight bytes, then [`Quote::read`]'s, in the instruction or in an account (`crossing::brought`). Accounts: payer (signer), the
/// frozen vault, the quote, system program, the account that has what is not in the instruction.
pub const QUOTE: u8 = 106;
/// Pay a quote, and close it. Data: [`Quote::holder`]'s, as above. Accounts: payer (signer, whose quote it is and, of a public balance, the holder), the vault, the quote, the
/// record of what left the venue ([`crate::bridge_vault::WENT_SEED`]), the counters of the holder's and the venue's cell ([`BURN_SEED`]), who is paid, system program, the account with the
/// data. For a note also: its run, the record of what left the pool, those of the two nullifiers, the verifier program, the stage.
pub const REDEEM: u8 = 107;
/// Begin a run for a spend of a note of a right: as [`crate::note_out::OPEN`], and the run goes on by [`crate::note_out::ITEMS`]. It is of no use for a payment of lamports.
pub const OPEN_NOTE: u8 = 108;
/// Close a quote that was not used. Accounts: the payer (signer), the vault, the quote.
pub const CLOSE: u8 = 109;
/// A quote, at `[QUOTE_SEED, vault, payer, salt]`.
pub const QUOTE_SEED: &[u8; 8] = b"SSQOWE01";
/// How many units left a cell since the freeze, at `[BURN_SEED, vault, the cell's key, its owner]`: one count for every quote and every payer.
pub const BURN_SEED: &[u8; 8] = b"SSQBURN1";
/// The kinds of venue that a quote is of.
pub const COVER: u8 = 1;
pub const LADDER: u8 = 2;
pub const VENUE: u8 = 3;
pub const DEALER: u8 = 4;
pub const BOUND_VENUE: u8 = 5;
pub const BOUND_DEALER: u8 = 6;
pub const BOUND_PARTITION: u8 = 7;
type Res<T> = Result<T, Refused>;
type Record = [Dg; 6];

fn short(d: &[u8; 50]) -> Dg { dg(&d[..32]) }

fn blob<'a>(r: &mut Reader<'a>) -> Res<&'a [u8]> {
    let n = r.u32()?;
    r.take(n as usize)
}

fn add(a: u64, b: u64) -> Res<u64> { a.checked_add(b).ok_or(Refused::Amount) }

fn part(n: u64, x: u64, d: u64) -> Res<u64> {
    let v = (u128::from(n) * u128::from(x)).checked_div(d.into()).ok_or(Refused::Amount)?;
    u64::try_from(v).map_err(|_| Refused::Amount)
}

/// Same reservation as Step's OwingPort::vk. The low word alone is
/// insufficient to decide whether an opening belongs to a venue.
pub fn cell_vk(home: &Dg, kind: u64) -> Dg {
    let (h, k) = (wide(home), kind.to_le_bytes());
    let mut input = [0; 69];
    input[..11].copy_from_slice(b"DRGRIGHT/v1");
    input[11..61].copy_from_slice(&h);
    input[61..].copy_from_slice(&k);
    let mut id = [0; 8];
    turboshake256(&input, 0x1f, &mut id);
    let mut vk = short(&hash(b"solana-squared.owing-port/v1", &[&h, &k]));
    vk[0] = u64::from_le_bytes(id) | (1 << 63);
    vk
}

/// Signed word in a plain, deterministic cell. An ordinary port cannot
/// substitute for either side, even if its asset number happens to match.
pub fn rights_in(owner: &Dg, vk: &Dg, rec: &Record) -> Res<i64> {
    let at = home_of(vk, None, &[0, owner[1], owner[2], owner[3]], owner[0]);
    let n = rec[4][0] as i64;
    if rec[0] != at || rec[1] != *vk || rec[2][0] != 5 || rec[3] != ZERO ||
        rec[4][1..] != owner[1..] || n.unsigned_abs() >= LIMIT {
        return Err(Refused::Account);
    }
    Ok(n)
}

/// A checked valuation. The only way the program stores one is by read().
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Quote {
    pub home: Dg,
    pub vk: Dg,
    pub debt: u64,
    pub port: u64,
    pub units: u64,
    pub lamports: u64,
}

impl Quote {
    /// kind, units, issuer opening, debt opening, registry path, valuation.
    #[inline(never)]
    pub fn read(state: &[u8], inbox: u64, data: &[u8]) -> Res<Self> {
        let mut r = Reader(data);
        let (kind, units) = (r.u64()?, r.u64()?);
        let mut head = Reader(r.0);
        head.dg()?;
        let reg = head.dg()?;
        let rec = account(state, inbox, &mut r)?;
        let home = rec[0];
        let vk = cell_vk(&home, kind);
        let signed = rights_in(&home, &vk, &account(state, inbox, &mut r)?)?;
        if rec[2][0] != 5 || signed >= 0 || under(&vk, crate::places::element(&vk), &mut r)? != reg {
            return Err(Refused::Account);
        }
        let (debt, port) = (signed.unsigned_abs(), held(&rec[5]));
        if units == 0 || units > debt || port == 0 || port >= LIMIT {
            return Err(Refused::Amount);
        }
        let lamports = match r.u8()? {
            COVER if kind == 0 && debt == 1 => cover(&rec, &mut r)?,
            LADDER if debt == 1 => ladder(&rec, kind, &mut r)?,
            BOUND_VENUE => bound_venue(&rec, kind, units, debt, &mut r)?,
            BOUND_DEALER => bound_dealer(&rec, kind, units, debt, state, inbox, &mut r)?,
            BOUND_PARTITION => bound_partition(&rec, kind, units, &mut r)?,
            VENUE => venue(&rec, kind, units, debt, &mut r)?,
            DEALER => dealer(&rec, kind, units, debt, state, inbox, &mut r)?,
            _ => return Err(Refused::Rule),
        };
        if !r.0.is_empty() || lamports == 0 || lamports > port {
            return Err(Refused::Amount);
        }
        Ok(Self { home, vk, debt, port, units, lamports })
    }

    pub fn blocks(&self) -> [Dg; 3] {
        [self.home, self.vk, [self.debt, self.port, self.units, self.lamports]]
    }

    pub fn stored(r: &mut Reader<'_>) -> Res<Self> {
        let (home, vk) = (r.dg()?, r.dg()?);
        let [debt, port, units, lamports] = r.dg()?;
        Ok(Self { home, vk, debt, port, units, lamports })
    }

    /// Check a public holder or a finished spend of precisely these units.
    pub fn holder(&self, state: &[u8], inbox: u64, data: &[u8], by: Authority<'_>) -> Res<Holder> {
        let mut r = Reader(data);
        let [owner, signer, tag, _, _, _] = account(state, inbox, &mut r)?;
        let cell = account(state, inbox, &mut r)?;
        let balance = u64::try_from(rights_in(&owner, &self.vk, &cell)?).map_err(|_| Refused::Amount)?;
        if !r.0.is_empty() || owner == self.home || tag[0] != 5 || balance < self.units || balance > self.debt {
            return Err(Refused::Account);
        }
        match by {
            Authority::Signer(key) if signer_vk(key) == signer && balance == self.units => {}
            Authority::Spend(s) if s.account == *bytes(&owner) && s.asset == self.vk[0] && s.units == self.units => {}
            _ => return Err(Refused::Signature),
        }
        Ok(Holder { owner, balance })
    }

    /// Both burns and the venue's ordinary Went record advance together.
    pub fn after(&self, holder: &Holder, before: Paid) -> Res<Paid> {
        let units = add(before.units, self.units)?;
        let retired = add(before.retired, self.units)?;
        if units > holder.balance || retired > self.debt || before.venue.legs != 0 {
            return Err(Refused::Amount);
        }
        let mut venue = before.venue.less(self.lamports, self.port)?;
        venue.shown = add(venue.shown, 1)?;
        Ok(Paid { units, retired, venue })
    }
}

pub enum Authority<'a> {
    Signer(&'a Key),
    Spend(&'a crate::note_out::Burn),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Holder {
    pub owner: Dg,
    pub balance: u64,
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Paid {
    pub units: u64,
    pub retired: u64,
    pub venue: Went,
}

fn cover(rec: &Record, r: &mut Reader<'_>) -> Res<u64> {
    let (id, posted) = (r.dg()?, r.u64()?);
    let vk = short(&hash(b"solana-squared.vk.bearer-cover/v1", &[]));
    let init = short(&hash(b"solana-squared.polytope-escrow/v1", &[&wide(&id), &posted.to_le_bytes()]));
    if rec[1] != vk || rec[0] != home_of(&vk, None, &init, 0) || rec[2][1] != 1
        || rec[4] != chain_from(ZERO, &[init, [1, 0, 0, 0]]) {
        return Err(Refused::Rule);
    }
    Ok(posted)
}

fn ladder(rec: &Record, kind: u64, r: &mut Reader<'_>) -> Res<u64> {
    let key = hash(b"solana-squared.vk.dark-ladder/v1", &[r.take(24)?]);
    let raw = blob(r)?;
    if rec[1] != short(&hash(b"solana-squared.vk.bearer-ladder/v1", &[&key])) ||
        rec[4] != short(&hash(b"solana-squared.dark-ladder.state/v2", &[raw])) {
        return Err(Refused::Rule);
    }
    let mut b = Reader(raw);
    if b.take(4)? != b"DLV2" { return Err(Refused::Shape); }
    b.u64()?;
    let (lots, cursor, base, quote) = (b.u32()?, b.u32()?, b.u64()?, b.u64()?);
    let (mut sum, mut due) = (0, 0);
    for i in 0..lots {
        let (owner, bin, price) = (b.dg()?, b.u64()?, b.u64()?);
        if bin == kind >> 1 && owner != [kind, 0, 0, 0] { return Err(Refused::Rule); }
        if i < cursor {
            sum = add(sum, price)?;
            if bin == kind >> 1 { due = add(due, price)?; }
        }
    }
    if !b.0.is_empty() || cursor > lots || u64::from(lots - cursor) > base || sum > quote || quote > held(&rec[5]) {
        return Err(Refused::Amount);
    }
    Ok(due)
}

fn large(r: &mut Reader<'_>) -> Res<u128> {
    Ok(u128::from(r.u64()?) | u128::from(r.u64()?) << 64)
}

fn earned(cum: u128, start: u128, units: u64) -> Res<u64> {
    let delta = cum.checked_sub(start).ok_or(Refused::Amount)?;
    let whole = (delta >> 62).checked_mul(units.into()).ok_or(Refused::Amount)?;
    let fraction = ((delta & ((1 << 62) - 1)) * u128::from(units)) >> 62;
    whole.checked_add(fraction).and_then(|n| n.try_into().ok()).ok_or(Refused::Amount)
}

/// The native component of ShieldedLpVault::worth, including the fee
/// and patronage indices of the actual cohort. Gauge funds are separate.
#[inline(never)]
fn venue(rec: &Record, kind: u64, units: u64, debt: u64, r: &mut Reader<'_>) -> Res<u64> {
    let (key, books, kernel) = (blob(r)?, blob(r)?, r.take(50)?);
    if rec[1] != short(&hash(b"solana-squared.vk.autopoietic-venue/v1", &[key])) ||
        rec[4] != short(&hash(b"solana-squared.autopoietic-venue.state/v1", &[books, kernel])) {
        return Err(Refused::Rule);
    }
    let mut k = Reader(key);
    let (base, lot, quote, reward) = (k.u64()?, k.u64()?, k.u64()?, k.u64()?);
    let mut b = Reader(books);
    b.take(16)?;
    let (lots, cash) = (b.u64()?, b.u64()?);
    let dealer = match b.u8()? {
        0 => 0,
        1 => {
            b.u64()?;
            let (cash, n) = (b.u64()?, b.u32()?);
            b.take(n as usize * 8)?;
            cash
        }
        _ => return Err(Refused::Shape),
    };
    let (mut depth, mut cohort) = (0, None);
    for _ in 0..b.u32()? {
        let (epoch, fee, inc, shares) = (b.u64()?, large(&mut b)?, large(&mut b)?, b.u64()?);
        depth = add(depth, shares)?;
        if epoch.wrapping_add(1 << 62) == kind {
            if shares != debt || cohort.is_some() { return Err(Refused::Amount); }
            cohort = Some((fee, inc));
        }
    }
    let (fee, inc) = cohort.ok_or(Refused::Rule)?;
    let (cum_fee, cum_inc, fees, incentives) = (large(&mut b)?, large(&mut b)?, b.u64()?, b.u64()?);
    let (mut due, mut reserve) = (0, 0);
    if base == 0 {
        due = part(units, lots, depth)?.checked_mul(lot).ok_or(Refused::Amount)?;
        reserve = lots.checked_mul(lot).ok_or(Refused::Amount)?;
    }
    if quote == 0 {
        due = add(add(part(units, cash, depth)?, part(units, dealer, depth)?)?, earned(cum_fee, fee, units)?)?;
        reserve = add(add(cash, dealer)?, fees)?;
    }
    if reward == 0 {
        due = add(due, earned(cum_inc, inc, units)?)?;
        reserve = add(reserve, incentives)?;
    }
    if reserve > held(&rec[5]) || due > reserve { return Err(Refused::Amount); }
    Ok(due)
}

fn word(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[8*i..8*i+8].try_into().expect("word in checked slice"))
}

/// Read the market's actual terminal state. A frozen unresolved market
/// uses its published failure split. A dealer unit is a fraction of ONE
/// lamport of normalized collateral, not a whole market set of q.
#[inline(never)]
fn dealer(rec: &Record, kind: u64, units: u64, debt: u64, state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Res<u64> {
    let (terms, matrix, raw) = (r.take(64)?, r.take(50)?, blob(r)?);
    if rec[1] != short(&hash(b"solana-squared.vk.scoring-dealer/v1", &[terms, matrix])) ||
        rec[4] != short(&hash(b"solana-squared.scoring-dealer.state/v1", &[raw, matrix])) || raw.len() < 44 {
        return Err(Refused::Rule);
    }
    let mut inv = Reader(&raw[40..]);
    let count = inv.u32()? as usize;
    if !(2..=64).contains(&count) || kind >= count as u64 || inv.0.len() != count * 8 {
        return Err(Refused::Shape);
    }
    dealer_payout(rec, dg(&terms[..32]), inv.0, kind, units, debt, state, inbox, r)
}

#[inline(never)]
fn dealer_payout(rec: &Record, at: Dg, inventory: &[u8], kind: u64, units: u64, debt: u64,
    state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Res<u64> {
    let count = inventory.len() / 8;
    let market = account(state, inbox, r)?;
    let (spend_key, splits, key) = (r.take(50)?, r.take(200)?, blob(r)?);
    let (view, numbers, hall) = (r.take(32)?, r.take(24)?, blob(r)?);
    if market[0] != at || market[2][0] != 5 ||
        market[1] != short(&hash(b"solana-squared.vk.partition/v4", &[spend_key, splits, key])) ||
        market[4] != short(&hash(b"solana-squared.partition/v2", &[view, numbers, hall])) {
        return Err(Refused::Account);
    }
    let mut prices = [0; 64];
    let scale = payouts(key, numbers, &mut prices[..count])?;
    // Normalization subtracts the same number of complete sets at every
    // leg. Recover it from the checked debt and inventory at this leg.
    let sets = add(debt, word(inventory, kind as usize))?;
    let mut needed = 0;
    for (i, price) in prices[..count].iter().enumerate() {
        let outstanding = sets.checked_sub(word(inventory, i)).ok_or(Refused::Amount)?;
        needed = add(needed, part(outstanding, *price, scale)?)?;
    }
    if needed > held(&rec[5]) { return Err(Refused::Amount); }
    part(units, prices[kind as usize], scale)
}

/// Only these registered descriptor digests authorize the corresponding
/// economic reading. The integration tests compare them to verifier.desc.
pub const LP_SHAPE: Dg = [915373690251448108, 7054734343182928762, 11042614247164033715, 1291710383576860259];
pub const DEALER_SHAPE: Dg = [7269538081555845930, 11379583656338159761, 17148085025048807097, 17837520404294629440];
pub const PARTITION_SHAPE: Dg = [7419906384682074027, 17059333968266401170, 11751783028784926022, 7245336461683988078];

fn bound(shape: Dg, terms: Dg, asset: u64) -> Dg {
    crate::escape_item::program::bound_key(chain_from(ZERO, &[shape, [27, 0, 0, 0]]), terms, asset)
}

fn index(x: Dg) -> (u128, u128) {
    (u128::from(x[0]) | (u128::from(x[1]) << 64), u128::from(x[2]) | (u128::from(x[3]) << 64))
}

/// Open exactly general::autopoietic::State::root. External data and
/// unrelated pots remain committed. Only LP-owned lamports are priced.
#[inline(never)]
fn bound_venue(rec: &Record, kind: u64, units: u64, debt: u64, r: &mut Reader<'_>) -> Res<u64> {
    let first = r.dg()?;
    let [base, _, reward, bins] = first;
    if base == 0 || (reward != 0 && reward != base) || !(1..=8).contains(&bins) { return Err(Refused::Rule); }
    let mut terms = chain_from([0x4155544f4c5031, 0, 0, 0], &[first]);
    for _ in 0..4 { terms = chain_from(terms, &[r.dg()?]); }
    for i in 0..bins { terms = chain_from(terms, &[[i, r.u64()?, 0, 0]]); }
    if rec[1] != bound(LP_SHAPE, terms, base) { return Err(Refused::Rule); }
    let (vault, clock, pots, indices, totals) = (r.dg()?, r.dg()?, r.dg()?, r.dg()?, r.dg()?);
    let external = r.dg()?;
    let n = r.u8()?;
    if !(1..=8).contains(&n) { return Err(Refused::Shape); }
    let (mut cohorts, mut depth, mut start) = (ZERO, 0, None);
    for _ in 0..n {
        let (epoch, shares, origin) = (r.u64()?, r.u64()?, r.dg()?);
        if epoch >= LIMIT || shares == 0 { return Err(Refused::Amount); }
        depth = add(depth, shares)?;
        cohorts = chain_from(cohorts, &[[epoch, shares, 0, 0], origin]);
        if epoch + LIMIT == kind {
            if shares != debt || start.is_some() { return Err(Refused::Amount); }
            start = Some(index(origin));
        }
    }
    let balances = r.dg()?;
    let root = chain_from(terms, &[vault, clock, pots, indices, totals, external, cohorts, balances]);
    if rec[4] != root || totals[0] != depth || depth >= LIMIT { return Err(Refused::Account); }
    let (fees, income) = index(indices);
    let (old_fee, old_income) = start.ok_or(Refused::Rule)?;
    let mut due = add(part(units, vault[3], depth)?, earned(fees, old_fee, units)?)?;
    let mut reserve = add(vault[3], pots[0])?;
    if reward == 0 {
        due = add(due, earned(income, old_income, units)?)?;
        reserve = add(reserve, pots[1])?;
    }
    if reserve > held(&rec[5]) || due > reserve { return Err(Refused::Amount); }
    Ok(due)
}

/// The issuer's state contains either a committed price vector or no
/// outcome. At freeze use the same cumulative failure split as action 3.
#[inline(never)]
fn bound_partition(rec: &Record, kind: u64, units: u64, r: &mut Reader<'_>) -> Res<u64> {
    let t = r.dg()?;
    let [tag, n, q, _] = t;
    if tag != 0x50415254495431 || !(2..=16).contains(&n) || kind >= n || !(1..LIMIT).contains(&q) {
        return Err(Refused::Shape);
    }
    let terms = chain_from(t, &[r.dg()?]);
    if rec[1] != bound(PARTITION_SHAPE, terms, 0) { return Err(Refused::Rule); }
    let (sets, paid) = (r.u64()?, r.u8()?);
    if sets >= LIMIT || paid > 1 { return Err(Refused::Shape); }
    let mut prices = ZERO;
    let (mut sum, mut value) = (0, 0);
    for i in 0..n {
        let price = if paid == 1 {
            let p = r.u64()?;
            prices = chain_from(prices, &[[i, p, 0, 0]]);
            p
        } else { part(i+1, q, n)? - part(i, q, n)? };
        sum = add(sum, price)?;
        if kind == i { value = price; }
    }
    if sum != q || rec[4] != chain_from(terms, &[[sets, paid.into(), 0, 0], prices]) {
        return Err(Refused::Account);
    }
    value.checked_mul(units).ok_or(Refused::Amount)
}

#[inline(never)]
fn bound_dealer(rec: &Record, kind: u64, units: u64, debt: u64, state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Res<u64> {
    let (market, params, number, rows) = (r.dg()?, r.dg()?, r.u64()?, r.u64()?);
    let count = params[3];
    if !(2..=16).contains(&count) || !(1..=17).contains(&rows) || kind >= count { return Err(Refused::Shape); }
    let mut terms = chain_from([0x4445414c455231, rows, number, 0], &[params, market]);
    for i in 0..rows {
        for j in 0..count { terms = chain_from(terms, &[[i, j, r.u64()?, 0]]); }
    }
    if rec[1] != bound(DEALER_SHAPE, terms, 0) { return Err(Refused::Rule); }
    let mut root = chain_from(params, &[[r.u64()?, 0, 0, 0]]);
    let inventory = r.take(count as usize * 8)?;
    for i in 0..count { root = chain_from(root, &[[i, word(inventory, i as usize), 0, 0]]); }
    if rec[4] != root { return Err(Refused::Account); }
    dealer_payout(rec, market, inventory, kind, units, debt, state, inbox, r)
}

/// MarketKey::pays using bounded arrays. First compute the cumulative
/// payout at every boundary, then take differences in reverse order.
#[inline(never)]
fn payouts(key: &[u8], numbers: &[u8], p: &mut [u64]) -> Res<u64> {
    let mut k = Reader(key);
    let (basis, n) = (k.u8()?, k.u64()?);
    if n > 71 { return Err(Refused::Shape); }
    let n = n as usize;
    let args = k.take(n * 8)?;
    let (q, legs, x) = (k.u64()?, p.len(), word(numbers, 2));
    if q == 0 || q >= LIMIT { return Err(Refused::Amount); }
    // EscapeBasis.prices derives the number of legs from the key even
    // when a missing outcome pays equal parts. Inventory cannot choose it.
    let valid_shape = match basis {
        0 | 1 => n + 1 == legs,
        2 => n == legs,
        3 if n == 3 => {
            let (cells, width, degree) = (word(args, 0), word(args, 1), word(args, 2));
            (1..=64).contains(&cells) && width != 0 && degree <= 4 && cells + degree == legs as u64
        }
        4 => legs == 2 && n == 0,
        5 if n >= 5 => {
            let degree = word(args, 1);
            word(args, 0) != 0 && degree <= 3 && n == legs + 3 + degree as usize
        }
        _ => false,
    };
    if !(2..=64).contains(&legs) || !valid_shape { return Err(Refused::Shape); }
    match word(numbers, 1) {
        0 | 2 => {
            for (i, end) in p.iter_mut().enumerate() {
                *end = part(i as u64 + 1, q, legs as u64)?;
            }
        }
        1 => match basis {
            0 if n + 1 == legs => {
                for i in 0..n { p[i] = if x < word(args, i) { q } else { 0 }; }
            }
            4 if legs == 2 && n == 0 => {
                p[usize::from(x != 0)] = q;
                return Ok(q);
            }
            1 if n + 1 == legs => {
                for i in 0..n { p[i] = word(args, i).min(x).min(q); }
            }
            2 if n == legs => {
                for i in 1..n {
                    let cost = u128::from(word(args, i)) * u128::from(word(args, 0));
                    p[i-1] = if cost == 0 { 0 } else if x == 0 { q } else { cost.div_ceil(x.into()).min(q.into()) as u64 };
                }
            }
            3 if n == 3 => spline(p, args, x, q)?,
            5 if n >= 4 => knots(p, args, x, q)?,
            _ => return Err(Refused::Shape),
        },
        _ => return Err(Refused::State),
    }
    p[legs-1] = q;
    for i in (1..legs).rev() { p[i] = p[i].checked_sub(p[i-1]).ok_or(Refused::Amount)?; }
    Ok(q)
}

fn spline(p: &mut [u64], args: &[u8], x: u64, q: u64) -> Res<()> {
    let (cells, width, d) = (word(args, 0), word(args, 1), word(args, 2));
    if cells == 0 || width == 0 || d > 4 || add(cells, d)? != p.len() as u64 { return Err(Refused::Shape); }
    let cell = (x / width).min(cells - 1);
    let h = u128::from(width);
    let r = u128::from((x - cell * width).min(width));
    let mut w = [0u128; 5];
    w[0] = 1;
    let mut mass = 1u128;
    for j in 0..d as usize {
        mass = mass.checked_mul((j + 1) as u128 * h).ok_or(Refused::Amount)?;
        for i in (0..=j).rev() {
            w[i+1] += w[i] * (r + (j - i) as u128 * h);
            w[i] *= (i + 1) as u128 * h - r;
        }
    }
    let mut sum = 0u128;
    for (i, end) in p.iter_mut().enumerate().skip(cell as usize) {
        sum += w.get(i-cell as usize).copied().unwrap_or(0);
        *end = (sum.checked_mul(q.into()).ok_or(Refused::Amount)? / mass) as u64;
    }
    Ok(())
}

/// Q62 Cox–de Boor, with the normalization remainder on the first
/// coordinate as in ScoringDealer. All knot weights are equal.
#[inline(never)]
fn knots(p: &mut [u64], args: &[u8], x: u64, q: u64) -> Res<()> {
    let (step, d, l) = (word(args, 0), word(args, 1) as usize, p.len());
    if step == 0 || d > 3 || args.len() != (l + d + 3) * 8 || l <= d { return Err(Refused::Shape); }
    let k = |i| word(args, i+2);
    let (lo, hi) = (k(d), k(l));
    if hi <= lo || (1..=l+d).any(|i| k(i) < k(i-1)) { return Err(Refused::Shape); }
    let x = x.clamp(lo, hi);
    let x = x - (x - lo) % step;
    let span = (d..l).rev().find(|&i| k(i) < k(i+1) && k(i) <= x).ok_or(Refused::Shape)?;
    let mut w = [0u64; 67];
    w[span] = LIMIT;
    let frac = |v, a, b| if b == 0 { Ok(0) } else { part(v, a, b) };
    for j in 1..=d {
        for i in span-j..=span {
            let left = frac(w[i], x.saturating_sub(k(i)), k(i+j) - k(i))?;
            let right = if i == span { 0 } else { frac(w[i+1], k(i+j+1).saturating_sub(x), k(i+j+1) - k(i+1))? };
            w[i] = add(left, right)?;
        }
    }
    let sum = w[..l].iter().copied().try_fold(0, add)?;
    let mut end = LIMIT;
    for i in (0..l).rev() {
        p[i] = part(q, end, LIMIT)?;
        end = end.checked_sub(part(w[i], LIMIT, sum)?).ok_or(Refused::Amount)?;
    }
    Ok(())
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::ledger_run::{DEPTH, compress};
    use crate::note_out::Burn;
    use alloc::vec;
    use alloc::vec::Vec;

    #[test]
    fn frozen_prices_cover_the_last_of_sixty_four_legs() {
        // A linear spline clamped at both ends. The last span needs
        // both the larger key and a weight beyond the old scratch area.
        let words = [1u64, 1, 0].into_iter().chain(0..=63).chain([63]).collect::<Vec<_>>();
        let mut key = vec![5];
        key.extend((words.len() as u64).to_le_bytes());
        key.extend(words.into_iter().flat_map(u64::to_le_bytes));
        key.extend(101u64.to_le_bytes());
        let numbers = [1u64, 1, 63].into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
        let mut prices = [0; 64];
        assert_eq!(payouts(&key, &numbers, &mut prices).unwrap(), 101);
        assert_eq!(prices[63], 101);
        assert_eq!(prices[..63], [0; 63]);
        assert!(payouts(&key, &numbers, &mut prices[..63]).is_err());
        let failure = [1u64, 2, 0].into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
        assert!(payouts(&key, &failure, &mut prices[..63]).is_err());
        assert_eq!(payouts(&key, &failure, &mut prices).unwrap(), 101);
        assert_eq!((prices.iter().sum::<u64>(), prices[63]), (101, 2));
        key[0] = 6;
        assert!(payouts(&key, &failure, &mut prices).is_err());

        let mut ranges = vec![0];
        ranges.extend([2u64, 90, 10, 101].into_iter().flat_map(u64::to_le_bytes));
        assert!(payouts(&ranges, &numbers, &mut prices[..3]).is_err());
    }

    const PK: Key = [7; 32];
    const ALICE: Dg = [1, 21, 22, 23];
    const POOL: Dg = [2, 31, 32, 33];
    const COVER_ID: Dg = [41; 4];
    const POSTED: u64 = 100;
    const INBOX: u64 = 3;

    /// The root of a tree with these leaves, and the siblings of each.
    fn tree(leaves: &[(u64, Dg)]) -> (Dg, Vec<Vec<Dg>>) {
        let (mut nodes, mut empty) = (leaves.to_vec(), ZERO);
        let mut paths = vec![vec![]; leaves.len()];
        for l in 0..DEPTH {
            let get = |k: u64| nodes.iter().find(|n| n.0 == k).map_or(empty, |n| n.1);
            paths.iter_mut().zip(leaves).for_each(|(p, (at, _))| p.push(get(at >> l ^ 1)));
            let mut up: Vec<(u64, Dg)> = vec![];
            for h in nodes.iter().map(|n| n.0 >> 1) {
                if up.iter().all(|u| u.0 != h) {
                    up.push((h, compress(&get(2 * h), &get(2 * h + 1))));
                }
            }
            empty = compress(&empty, &empty);
            nodes = up;
        }
        (nodes[0].1, paths)
    }

    fn flat(words: &[Dg]) -> Vec<u8> {
        words.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    fn cell(vk: &Dg, owner: &Dg, n: i64) -> [Dg; 6] {
        let at = home_of(vk, None, &[0, owner[1], owner[2], owner[3]], owner[0]);
        [at, *vk, [5, 1, 0, 0], ZERO, [n as u64, owner[1], owner[2], owner[3]], ZERO]
    }

    /// A settled ledger: a cover whose receipt is of kind 0, and rights of two kinds that an account and a pool have.
    struct Settled {
        state: [u8; 50],
        home: Dg,
        vk: [Dg; 2],
        /// The openings of: the cover, its two debts, the account, its cell, the pool, its two cells, and an account that somebody made with a balance in it.
        open: Vec<Vec<u8>>,
        /// The way of each key in the registry.
        registry: Vec<Vec<u8>>,
    }

    const VENUE_AT: usize = 0;
    const DEBT: usize = 1;
    const HER: usize = 3;
    const HERS: usize = 4;
    const THE_POOL: usize = 5;
    const POOLS: usize = 6;
    const MADE: usize = 8;

    fn settled(debt: i64, hers: i64, release: u64) -> Settled {
        let key = short(&hash(b"solana-squared.vk.bearer-cover/v1", &[]));
        let init = short(&hash(b"solana-squared.polytope-escrow/v1", &[&wide(&COVER_ID), &POSTED.to_le_bytes()]));
        let home = home_of(&key, None, &init, 0);
        let vk = [0, 1].map(|kind| cell_vk(&home, kind));
        let records = [
            [home, key, [5, 1, 0, 0], ZERO, chain_from(ZERO, &[init, [release, 0, 0, 0]]), [1, POSTED, 0, 0]],
            cell(&vk[0], &home, debt),
            cell(&vk[1], &home, -6),
            [ALICE, signer_vk(&PK), [5, 0, 0, 0], ZERO, ZERO, ZERO],
            cell(&vk[0], &ALICE, hers),
            [POOL, [9; 4], [5, 0, 0, 0], ZERO, ZERO, ZERO],
            cell(&vk[0], &POOL, 6),
            cell(&vk[1], &POOL, 6),
            // Anybody may make an account under a cell's key, with any commitment to begin with. Its address is of that commitment, and a cell's is of the word 0.
            [home_of(&vk[0], None, &[4, ALICE[1], ALICE[2], ALICE[3]], ALICE[0]), vk[0], [5, 0, 0, 0], ZERO, [4, ALICE[1], ALICE[2], ALICE[3]], ZERO],
        ];
        let at = |k: &Dg| crate::places::digit(&crate::places::place(k), 0);
        let (accounts, paths) = tree(&records.map(|r| (at(&r[0]), chain_from(ZERO, &r))));
        let (reg, ways) = tree(&vk.map(|k| (at(&k), crate::places::element(&k))));
        let top = [[0; 4], reg, [1_000, 0, 5, 0]];
        let a = chain_from(ZERO, &[accounts, top[0], [0, INBOX, 0, 0]]);
        let state = wide(&chain_from(ZERO, &[a, reg, [1_000, 5, 0, 0]]));
        let open = records.iter().zip(&paths).map(|(r, p)| [flat(&top), flat(r), 1u64.to_le_bytes().to_vec(), flat(p)].concat()).collect();
        Settled { state, home, vk, open, registry: ways.iter().map(|w| [1u64.to_le_bytes().to_vec(), flat(w)].concat()).collect() }
    }

    impl Settled {
        fn quote(&self, units: u64) -> Quote {
            Quote { home: self.home, vk: self.vk[0], debt: 10, port: POSTED, units, lamports: units }
        }

        fn holder(&self, q: &Quote, open: [usize; 2], by: Authority<'_>) -> Res<Holder> {
            q.holder(&self.state, INBOX, &open.map(|i| &self.open[i][..]).concat(), by)
        }

        fn cover(&self, kind: u64, units: u64, open: [usize; 2], way: &[u8], posted: u64) -> Res<Quote> {
            let valued = [&[COVER][..], bytes(&COVER_ID), &posted.to_le_bytes()].concat();
            Quote::read(&self.state, INBOX, &[&kind.to_le_bytes()[..], &units.to_le_bytes(), &self.open[open[0]], &self.open[open[1]], way, &valued].concat())
        }
    }

    /// A public holder signs, and claims all that its own cell of this right has.
    #[test]
    fn a_holder_claims_its_own_balance() {
        let s = settled(-10, 4, 1);
        let hers = [HER, HERS];
        assert_eq!(s.holder(&s.quote(4), hers, Authority::Signer(&PK)), Ok(Holder { owner: ALICE, balance: 4 }));
        assert_eq!(s.holder(&s.quote(4), hers, Authority::Signer(&[8; 32])), Err(Refused::Signature));
        // More than there is, and a part.
        assert_eq!(s.holder(&s.quote(5), hers, Authority::Signer(&PK)), Err(Refused::Account));
        assert_eq!(s.holder(&s.quote(3), hers, Authority::Signer(&PK)), Err(Refused::Signature));
        // She has a signature and no balance: another's cell is not hers, nor is the debt, nor an account that is no cell.
        for other in [POOLS, DEBT, HER] {
            assert_eq!(s.holder(&s.quote(if other == POOLS { 6 } else { 4 }), [HER, other], Authority::Signer(&PK)), Err(Refused::Account));
        }
        assert_eq!(settled(-10, 0, 1).holder(&s.quote(4), hers, Authority::Signer(&PK)), Err(Refused::Account));
        // Nor is an account that she made with four units in it from the first.
        assert_eq!(s.holder(&s.quote(4), [HER, MADE], Authority::Signer(&PK)), Err(Refused::Account));
        // A quote of another right, or of another issuer's right of the same kind.
        assert_eq!(s.holder(&Quote { vk: s.vk[1], ..s.quote(4) }, hers, Authority::Signer(&PK)), Err(Refused::Account));
        assert_eq!(s.holder(&Quote { home: POOL, vk: cell_vk(&POOL, 0), ..s.quote(4) }, hers, Authority::Signer(&PK)), Err(Refused::Account));
        // The issuer is no holder, and nobody has more than is owed.
        assert!(s.holder(&s.quote(4), [VENUE_AT, DEBT], Authority::Signer(&PK)).is_err());
        assert_eq!(s.holder(&Quote { debt: 3, ..s.quote(4) }, hers, Authority::Signer(&PK)), Err(Refused::Account));
    }

    /// A spend is of the pool that has the units, of the right that is quoted, and of as many as are paid.
    #[test]
    fn a_spend_is_of_this_right_and_this_pool() {
        let s = settled(-10, 4, 1);
        let burn = |account: &Dg, asset: u64, units: u64| Burn { account: *bytes(account), asset, units };
        let by = |q: &Quote, open, b: &Burn| s.holder(q, open, Authority::Spend(b));
        let (q, pools) = (s.quote(6), [THE_POOL, POOLS]);
        assert_eq!(by(&q, pools, &burn(&POOL, s.vk[0][0], 6)), Ok(Holder { owner: POOL, balance: 6 }));
        assert_eq!(by(&q, pools, &burn(&POOL, s.vk[1][0], 6)), Err(Refused::Signature));
        assert_eq!(by(&q, pools, &burn(&ALICE, s.vk[0][0], 6)), Err(Refused::Signature));
        assert_eq!(by(&q, pools, &burn(&POOL, s.vk[0][0], 5)), Err(Refused::Signature));
        // The pool has as many of the other right: a note of the first does not redeem those.
        let other = Quote { vk: s.vk[1], ..q };
        assert_eq!(by(&other, [THE_POOL, POOLS + 1], &burn(&POOL, s.vk[0][0], 6)), Err(Refused::Signature));
        assert_eq!(by(&other, [THE_POOL, POOLS + 1], &burn(&POOL, s.vk[1][0], 6)), Ok(Holder { owner: POOL, balance: 6 }));
    }

    /// Lean `redeem_sound`, `spent_cell`: units leave a cell once, and no more are paid for than the venue owes, nor with more than it has.
    #[test]
    fn units_are_redeemed_once() {
        let q = Quote { home: POOL, vk: [1; 4], debt: 10, port: 20, units: 4, lamports: 8 };
        let four = Holder { owner: ALICE, balance: 4 };
        let first = q.after(&four, Paid::default()).unwrap();
        assert_eq!(first, Paid { units: 4, retired: 4, venue: Went { paid: 8, shown: 1, ..Went::default() } });
        assert_eq!(q.after(&four, first), Err(Refused::Amount));
        // Another holder has a counter of its own, and the venue's go on.
        let six = Quote { units: 6, lamports: 12, ..q };
        let second = six.after(&Holder { owner: POOL, balance: 6 }, Paid { units: 0, ..first }).unwrap();
        assert_eq!((second.units, second.retired, second.venue.paid), (6, 10, 20));
        let one = Quote { units: 1, lamports: 0, ..q };
        assert_eq!(one.after(&four, Paid { units: 0, ..second }), Err(Refused::Amount));
        assert_eq!(q.after(&four, Paid { venue: Went { paid: 13, ..Went::default() }, ..Paid::default() }), Err(Refused::Amount));
        assert_eq!(q.after(&four, Paid { venue: Went { legs: 1, ..Went::default() }, ..Paid::default() }), Err(Refused::Amount));
    }

    /// The quote is of the account that owes the right, of the key that the registry has, and of the state it is in.
    #[test]
    fn a_quote_is_of_what_the_issuer_owes() {
        let s = settled(-1, 1, 1);
        let way = &s.registry[0][..];
        assert_eq!(s.cover(0, 1, [VENUE_AT, DEBT], way, POSTED), Ok(Quote { home: s.home, vk: s.vk[0], debt: 1, port: POSTED, units: 1, lamports: POSTED }));
        // Another kind has another cell. The cell of a holder is no debt, and the account of a holder no issuer.
        assert_eq!(s.cover(1, 1, [VENUE_AT, DEBT], way, POSTED), Err(Refused::Account));
        assert_eq!(s.cover(0, 1, [VENUE_AT, HERS], way, POSTED), Err(Refused::Account));
        assert_eq!(s.cover(0, 1, [HER, DEBT], way, POSTED), Err(Refused::Account));
        assert_eq!(s.cover(0, 1, [HER, HERS], way, POSTED), Err(Refused::Account));
        // Who has units of its own right owes nothing by them.
        let has = settled(1, 1, 1);
        assert_eq!(has.cover(0, 1, [VENUE_AT, DEBT], &has.registry[0], POSTED), Err(Refused::Account));
        // Not in the registry by this path.
        let mut bent = way.to_vec();
        bent[40] ^= 1;
        assert_eq!(s.cover(0, 1, [VENUE_AT, DEBT], &bent, POSTED), Err(Refused::Account));
        assert_eq!(s.cover(0, 1, [VENUE_AT, DEBT], &s.registry[1], POSTED), Err(Refused::Account));
        assert_eq!(s.cover(0, 0, [VENUE_AT, DEBT], way, POSTED), Err(Refused::Amount));
        assert_eq!(s.cover(0, 2, [VENUE_AT, DEBT], way, POSTED), Err(Refused::Amount));
        assert_eq!(s.cover(0, 1, [VENUE_AT, DEBT], way, POSTED + 1), Err(Refused::Rule));
        // A cover that was released, and another state.
        let gone = settled(-1, 1, 2);
        assert_eq!(gone.cover(0, 1, [VENUE_AT, DEBT], &gone.registry[0], POSTED), Err(Refused::Rule));
        assert_eq!(Settled { state: gone.state, ..s }.cover(0, 1, [VENUE_AT, DEBT], &gone.registry[0], POSTED), Err(Refused::Account));
    }
}
