// SPDX-License-Identifier: AGPL-3.0-or-later
//! Uniform-price clearing in which every crossing unit at the price trades, of one book or of
//! several books tied by a complete-set conversion, on integers and on `(t, N)` Shamir shares.
//!
//! **The clamp.** A seller of `q` units at limit `L` is a holder of `q` units who bids `L` to keep
//! them. An order then ends up holding `x`, a buyer has bought `x` and a seller has sold `q - x`,
//! and the price is the least `p` at which the units bid strictly above `p` are at most the units
//! for sale. Rationing the units bid exactly at `p` in slot order is wrong: a seller in an early
//! slot buys its own units back ahead of a later buyer, and neither trades. [`side_aware_clamp`]
//! serves the marginal buyers first, in slot order, and then the marginal sellers' bids to keep
//! their units, in reverse slot order. The volume is `min(B(>= p), A(<= p) + added)`, the shorter
//! side fills completely, the longer side is served in slot order, and no unit is lost. Lean:
//! `Dsig.DarkCoord.SideAwareClearing`.
//!
//! **Coupled books.** The venue turns `set` units of money into one unit of every good, and back.
//! With `y` more units of each good for sale, book `g` clears at any price between its least price
//! `lo_g(y)` and `lo_g(y - 1)`. [`clear_coupled`] mints the least `y` with `sum_g lo_g(y) <= set`
//! (negative: it merges) and raises the prices, in the order of the goods, until they add up to
//! `set`. Units nobody bids for may be left over at price 0.
//!
//! **On shares.** [`SharedClearing`] computes the same outcome over `GF(p)`. It opens masked
//! values, the bits that locate the price (or the number of sets), the prices, and the certificate.
//! A product takes a Beaver triple; a comparison takes a one-time truth table: a random `r` and,
//! shared, the sign of `c - r` for every `c`, of which the opened `c = x + r` selects one entry.
//! Every opening is decoded with up to `f` wrong or missing shares among `N <= 3f + 1`, and those
//! who posted wrong shares are named. The triples, the tables and the orders' sharings come from a
//! dealer that this type plays itself, and it holds the shares of all parties: it is the reference
//! evaluation of the online protocol, and gives no secrecy against whoever runs it.
//!
//! **The certificate.** A nonzero random combination over `GF(p^d)` of equations on the fills:
//! units are conserved, every unit bid at the price is served whole or not at all, and none is
//! served after one that was not. Together they admit one vector of fills. At `p = 8191`, `d = 13`
//! a wrong vector passes with probability at most `1 / (p^d - 1) < 2^-168`
//! (`nonzero_linear_comb_roots_bound`). Conservation and whole units alone would also accept the
//! slot-order outcome in which nothing trades.

use crate::Error;
use dsig_field::rng::XofRng;
use std::collections::BTreeSet;

/// One value per party, or per coordinate.
pub type Row = Vec<u32>;

// ---------------------------------------------------------------------------------------------
// The field, its binomial extension, and the Shamir code

/// `GF(p)` for `p` in `{7, 31, 127, 251, 8191, 524287}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MersenneField {
    p: u32,
}

impl MersenneField {
    pub fn new(p: u32) -> Result<Self, Error> {
        if matches!(p, 7 | 31 | 127 | 251 | 8191 | 524287) { Ok(Self { p }) } else { Err(Error::Shape) }
    }
    pub fn modulus(self) -> u32 {
        self.p
    }
    pub fn add(self, x: u32, y: u32) -> u32 {
        let t = x + y;
        if t >= self.p { t - self.p } else { t }
    }
    pub fn sub(self, x: u32, y: u32) -> u32 {
        if x >= y { x - y } else { x + self.p - y }
    }
    pub fn mul(self, x: u32, y: u32) -> u32 {
        (u64::from(x) * u64::from(y) % u64::from(self.p)) as u32
    }
    pub fn pow(self, mut x: u32, mut e: u32) -> u32 {
        let mut r = 1;
        while e > 0 {
            if e & 1 == 1 {
                r = self.mul(r, x);
            }
            x = self.mul(x, x);
            e >>= 1;
        }
        r
    }
    /// The inverse; `None` at zero.
    pub fn inv(self, x: u32) -> Option<u32> {
        (x != 0).then(|| self.pow(x, self.p - 2))
    }
    /// The residue of a signed integer.
    pub fn embed(self, x: i64) -> u32 {
        x.rem_euclid(i64::from(self.p)) as u32
    }
    fn axpy(self, out: &mut [u32], c: u32, x: &[u32]) {
        for (a, &b) in out.iter_mut().zip(x) {
            *a = self.add(*a, self.mul(c, b));
        }
    }
    fn uniform(self, rng: &mut XofRng) -> u32 {
        let mask = self.p.next_power_of_two() - 1;
        loop {
            let x = rng.next_u64() as u32 & mask;
            if x < self.p {
                return x;
            }
        }
    }
    /// A solution of the linear system whose augmented rows are `m` (`unknowns` columns, then the
    /// right-hand side), with its free unknowns zero; `None` if there is none.
    fn solve(self, mut m: Vec<Row>, unknowns: usize) -> Option<Row> {
        let mut pivots = vec![];
        for col in 0..unknowns {
            let at = pivots.len();
            let Some(r) = (at..m.len()).find(|&r| m[r][col] != 0) else { continue };
            m.swap(at, r);
            let inv = self.inv(m[at][col])?;
            m[at].iter_mut().for_each(|x| *x = self.mul(*x, inv));
            let pivot = m[at].clone();
            for (r, line) in m.iter_mut().enumerate() {
                if r != at && line[col] != 0 {
                    let c = self.sub(0, line[col]);
                    self.axpy(line, c, &pivot);
                }
            }
            pivots.push(col);
        }
        if m[pivots.len()..].iter().any(|r| r[unknowns] != 0) {
            return None;
        }
        let mut x = vec![0; unknowns];
        for (r, &col) in pivots.iter().enumerate() {
            x[col] = m[r][unknowns];
        }
        Some(x)
    }
}

fn prime_factors(mut n: u32) -> Vec<u32> {
    let mut out = vec![];
    let mut q = 2;
    while q * q <= n {
        if n.is_multiple_of(q) {
            out.push(q);
            while n.is_multiple_of(q) {
                n /= q;
            }
        }
        q += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

/// `GF(p)[X] / (X^d - g)`, an element being its `d` coordinates, the constant first. `g` generates
/// `GF(p)*`, every prime factor of `d` divides `p - 1`, and `4 | d` only if `p = 1 mod 4`, so
/// `X^d - g` is irreducible (Lidl and Niederreiter, *Finite Fields*, Theorem 3.75).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinomialExt {
    base: MersenneField,
    d: usize,
    g: u32,
}

impl BinomialExt {
    /// The least such extension with at least `bits` bits: degree 13 at `p = 8191` and 9 at
    /// `p = 524287` for 136 bits.
    pub fn new(base: MersenneField, bits: u32) -> Self {
        let p = base.p;
        let qs = prime_factors(p - 1);
        let g = (2..p)
            .find(|&g| qs.iter().all(|&q| base.pow(g, (p - 1) / q) != 1))
            .expect("the multiplicative group is cyclic");
        let least = (f64::from(bits) / f64::from(p).log2()).ceil() as usize;
        let fits = |d: &usize| {
            prime_factors(*d as u32).iter().all(|q| qs.contains(q)) && (!d.is_multiple_of(4) || p % 4 == 1)
        };
        // Powers of an odd prime factor of p - 1 fit, so the search ends.
        let d = (least.max(2)..).find(fits).expect("a degree");
        Self { base, d, g }
    }
    pub fn degree(&self) -> usize {
        self.d
    }
    pub fn embed(&self, x: u32) -> Row {
        let mut out = vec![0; self.d];
        out[0] = x;
        out
    }
    pub fn mul(&self, a: &[u32], b: &[u32]) -> Row {
        let k = self.base;
        let mut out = vec![0; self.d];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                let t = k.mul(x, y);
                let (at, t) = if i + j < self.d { (i + j, t) } else { (i + j - self.d, k.mul(t, self.g)) };
                out[at] = k.add(out[at], t);
            }
        }
        out
    }
    /// The inverse, by solving `a x = 1` over the base field; `None` at zero.
    pub fn inv(&self, a: &[u32]) -> Option<Row> {
        let columns: Vec<Row> = (0..self.d)
            .map(|j| {
                let mut x = vec![0; self.d];
                x[j] = 1;
                self.mul(a, &x)
            })
            .collect();
        let rows = (0..self.d)
            .map(|i| columns.iter().map(|c| c[i]).chain([u32::from(i == 0)]).collect())
            .collect();
        self.base.solve(rows, self.d)
    }
}

/// Shamir shares of degree `f` at the points `1..=n`, `2f + 1 <= n <= 3f + 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShamirCode {
    field: MersenneField,
    n: usize,
    f: usize,
}

impl ShamirCode {
    pub fn new(field: MersenneField, n: usize, f: usize) -> Result<Self, Error> {
        if f == 0 || n < 2 * f + 1 || n > 3 * f + 1 || n >= field.p as usize {
            return Err(Error::Shape);
        }
        Ok(Self { field, n, f })
    }
    fn eval(&self, poly: &[u32], x: u32) -> u32 {
        poly.iter().rev().fold(0, |acc, &c| self.field.add(self.field.mul(acc, x), c))
    }
    /// Append a sharing of `secret` to `out`.
    fn share_into(&self, secret: u32, rng: &mut XofRng, poly: &mut Row, out: &mut Row) {
        poly.clear();
        poly.push(secret);
        poly.extend((0..self.f).map(|_| self.field.uniform(rng)));
        out.extend((1..=self.n as u32).map(|x| self.eval(poly, x)));
    }
    pub fn share(&self, secret: u32, rng: &mut XofRng) -> Row {
        let mut out = Vec::with_capacity(self.n);
        self.share_into(secret, rng, &mut Vec::with_capacity(self.f + 1), &mut out);
        out
    }
    /// The secret behind posted shares, and the parties whose posts are wrong. It takes `2f + 1`
    /// shares on one polynomial of degree `f`, whatever is missing: of `m` posts at most
    /// `m - (2f + 1)` may be wrong, which is within the unique decoding radius as `m <= 3f + 1`
    /// (Berlekamp and Welch).
    pub fn decode(&self, posts: &[Option<u32>]) -> Result<(u32, Vec<usize>), Error> {
        let k = self.field;
        if posts.len() != self.n || posts.iter().flatten().any(|&y| y >= k.p) {
            return Err(Error::Shape);
        }
        let present: Vec<(usize, u32)> = posts.iter().enumerate().filter_map(|(i, y)| Some((i, (*y)?))).collect();
        let e = present.len().checked_sub(2 * self.f + 1).ok_or(Error::Share)?;
        // Q(x) - y E'(x) = y x^e with deg Q <= f + e, and E = x^e + E' vanishing at the errors.
        let q_len = self.f + e + 1;
        let rows = present
            .iter()
            .map(|&(i, y)| {
                let x = i as u32 + 1;
                let powers: Row = (0..q_len as u32).map(|j| k.pow(x, j)).collect();
                let minus_y = k.sub(0, y);
                let locator = powers[..e].iter().map(|&v| k.mul(v, minus_y));
                powers.iter().copied().chain(locator).chain([k.mul(y, powers[e])]).collect()
            })
            .collect();
        let solution = k.solve(rows, q_len + e).ok_or(Error::Share)?;
        let mut rest = solution[..q_len].to_vec();
        let mut locator = solution[q_len..].to_vec();
        locator.push(1);
        // The quotient Q / E; `rest` keeps the remainder.
        let mut poly = vec![0; self.f + 1];
        for i in (0..=self.f).rev() {
            let c = rest[i + e];
            poly[i] = c;
            k.axpy(&mut rest[i..=i + e], k.sub(0, c), &locator);
        }
        let wrong: Vec<usize> =
            present.iter().filter(|&&(i, y)| self.eval(&poly, i as u32 + 1) != y).map(|&(i, _)| i).collect();
        if rest.iter().any(|&c| c != 0) || wrong.len() > e {
            return Err(Error::Share);
        }
        Ok((poly[0], wrong))
    }
}

// ---------------------------------------------------------------------------------------------
// Clearing on integers

/// A limit order: a buyer pays at most `limit`, a seller takes at least `limit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitOrder {
    pub limit: usize,
    pub quantity: u64,
    pub sell: bool,
}

impl LimitOrder {
    fn supply(&self) -> i128 {
        if self.sell { i128::from(self.quantity) } else { 0 }
    }
    /// Units traded by an order that ends up holding `held`: bought, or sold.
    pub fn traded(&self, held: u64) -> u64 {
        if self.sell { self.quantity - held } else { held }
    }
}

/// Units for sale at price `p` beyond those bid strictly above it (a seller bids for its own):
/// `added + S - D(> p) = added + A(<= p) - B(> p)`.
fn left_at(orders: &[LimitOrder], added: i128, p: usize) -> i128 {
    orders.iter().fold(added, |left, o| {
        left + o.supply() - if o.limit > p { i128::from(o.quantity) } else { 0 }
    })
}

/// The least price below `levels` at which the units bid strictly above it are at most the units
/// for sale, `added` of them the venue's. `None` if there is none.
pub fn first_cross(orders: &[LimitOrder], added: i128, levels: usize) -> Option<usize> {
    (0..levels).find(|&p| left_at(orders, added, p) >= 0)
}

/// The units each order holds at the end, and the units left over.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clamped {
    pub held: Vec<u64>,
    pub left: u64,
}

/// The fills at price `price` with `added` more units for sale. The residual starts at the units
/// left by the bids above the price and falls by each marginal buyer's units in slot order, then by
/// each marginal seller's in reverse slot order; an order holds the fall of the residual's positive
/// part over its own step. [`Error::Certificate`] if more units are bid above the price than are
/// for sale.
pub fn side_aware_clamp(orders: &[LimitOrder], price: usize, added: i128) -> Result<Clamped, Error> {
    let mut left = left_at(orders, added, price);
    if left < 0 {
        return Err(Error::Certificate);
    }
    let mut held: Vec<u64> = orders.iter().map(|o| if o.limit > price { o.quantity } else { 0 }).collect();
    let buyers = (0..orders.len()).filter(|&o| !orders[o].sell);
    let sellers = (0..orders.len()).rev().filter(|&o| orders[o].sell);
    for o in buyers.chain(sellers).filter(|&o| orders[o].limit == price) {
        let next = left - i128::from(orders[o].quantity);
        held[o] = (left.max(0) - next.max(0)) as u64;
        left = next;
    }
    let left = u64::try_from(left.max(0)).map_err(|_| Error::Shape)?;
    Ok(Clamped { held, left })
}

/// The price and the units held in one book.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BookClearing {
    pub price: usize,
    pub held: Vec<u64>,
}

/// Clear one book over the prices `0..levels`.
pub fn clear_book(orders: &[LimitOrder], levels: usize) -> Result<BookClearing, Error> {
    if orders.iter().any(|o| o.limit >= levels) {
        return Err(Error::Shape);
    }
    let price = first_cross(orders, 0, levels).ok_or(Error::Shape)?;
    let Clamped { held, left } = side_aware_clamp(orders, price, 0)?;
    if left != 0 {
        return Err(Error::Certificate);
    }
    Ok(BookClearing { price, held })
}

/// `goods` books, and a venue that converts `set` units of money into one unit of every good and
/// back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coupling {
    pub goods: usize,
    pub set: usize,
}

/// The coupled outcome: the sets minted (merged, if negative), and per book its price, the units
/// held and the units left over, which are zero unless the price is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoupledClearing {
    pub minted: i64,
    pub books: Vec<BookClearing>,
    pub left: Vec<u64>,
}

/// Clear one book per good over the prices `0..levels`.
pub fn clear_coupled(books: &[Vec<LimitOrder>], levels: usize, coupling: Coupling) -> Result<CoupledClearing, Error> {
    if books.len() != coupling.goods
        || books.is_empty()
        || coupling.set >= levels
        || books.iter().flatten().any(|o| o.limit >= levels)
    {
        return Err(Error::Shape);
    }
    let units: i128 = books.iter().flatten().map(|o| i128::from(o.quantity)).sum();
    let units = i64::try_from(units).map_err(|_| Error::Shape)?;
    // The least clearing price, or `levels` if no price clears.
    let low = |y: i64| -> Vec<usize> {
        books.iter().map(|b| first_cross(b, i128::from(y), levels).unwrap_or(levels)).collect()
    };
    // At `units` more units every book clears at 0.
    let (mut lo, mut hi) = (-units, units);
    while lo < hi {
        let mid = lo + (hi - lo).div_euclid(2);
        if low(mid).iter().sum::<usize>() > coupling.set { lo = mid + 1 } else { hi = mid }
    }
    let minted = lo;
    let (floor, ceiling) = (low(minted), low(minted - 1));
    let mut slack = coupling.set.checked_sub(floor.iter().sum()).ok_or(Error::Certificate)?;
    let mut out = CoupledClearing { minted, books: vec![], left: vec![] };
    for ((book, lo), hi) in books.iter().zip(floor).zip(ceiling) {
        let raise = slack.min(hi - lo);
        slack -= raise;
        let price = lo + raise;
        let Clamped { held, left } = side_aware_clamp(book, price, i128::from(minted))?;
        if left != 0 && price != 0 {
            return Err(Error::Certificate);
        }
        out.books.push(BookClearing { price, held });
        out.left.push(left);
    }
    if slack != 0 {
        return Err(Error::Certificate);
    }
    Ok(out)
}

/// Deal the certified fills of one price bucket to its orders, `(sell, quantity)` in slot order:
/// `buy_fill` units to the buyers and `sell_fill` from the sellers, each side in slot order, with
/// no unit over. Returns the units each order trades. [`Error::Certificate`] if a fill exceeds its
/// side, or if both sides are left short, so that units that cross would not trade.
pub fn allocate_bucket_side_aware(bucket: &[(bool, u64)], buy_fill: u64, sell_fill: u64) -> Result<Vec<u64>, Error> {
    let orders: Vec<LimitOrder> =
        bucket.iter().map(|&(sell, quantity)| LimitOrder { limit: 0, quantity, sell }).collect();
    let Clamped { held, .. } = side_aware_clamp(&orders, 0, i128::from(buy_fill) - i128::from(sell_fill))?;
    let traded: Vec<u64> = orders.iter().zip(held).map(|(o, held)| o.traded(held)).collect();
    let sum = |sell: bool| -> u128 {
        orders.iter().zip(&traded).filter(|(o, _)| o.sell == sell).map(|(_, &t)| u128::from(t)).sum()
    };
    if sum(false) != u128::from(buy_fill) || sum(true) != u128::from(sell_fill) {
        return Err(Error::Certificate);
    }
    Ok(traded)
}

// ---------------------------------------------------------------------------------------------
// Clearing on shares

/// How a party behaves when shares are posted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conduct {
    Honest,
    Silent,
    /// Posts its share plus this.
    Wrong(u32),
}

/// One unit of an order's public cap: per price, the shared bit "the order has this unit and its
/// limit is this price"; and the shared bit "the order has this unit and sells".
struct SharedUnit {
    at_level: Vec<Row>,
    supply: Row,
}

/// An order as the parties hold it. Its good and its cap are public.
pub struct SharedOrder {
    good: usize,
    units: Vec<SharedUnit>,
}

/// The shared units held by each order; the price and `minted` are public.
#[derive(Clone, Debug)]
pub struct SharedOutcome {
    pub prices: Vec<usize>,
    pub minted: i64,
    held: Vec<Row>,
}

/// One book between the price and the certificate: units bid above the price, units for sale, and
/// the places of the residual sequence as `(units bid here, units served)`.
struct SharedBook {
    price: usize,
    added: i64,
    unsold: bool,
    strict: Row,
    supply: Row,
    places: Vec<(Row, Row)>,
    left: Row,
}

/// The parties of the shared evaluation (see the module header).
pub struct SharedClearing {
    code: ShamirCode,
    ext: BinomialExt,
    rng: XofRng,
    levels: usize,
    conduct: Vec<Conduct>,
    faulty: BTreeSet<usize>,
}

impl SharedClearing {
    pub fn new(code: ShamirCode, levels: usize, rng: XofRng) -> Result<Self, Error> {
        if levels == 0 {
            return Err(Error::Shape);
        }
        Ok(Self {
            code,
            ext: BinomialExt::new(code.field, 136),
            rng,
            levels,
            conduct: vec![Conduct::Honest; code.n],
            faulty: BTreeSet::new(),
        })
    }
    pub fn set_conduct(&mut self, party: usize, conduct: Conduct) -> Result<(), Error> {
        if matches!(conduct, Conduct::Wrong(d) if d >= self.code.field.p) {
            return Err(Error::Shape);
        }
        *self.conduct.get_mut(party).ok_or(Error::Shape)? = conduct;
        Ok(())
    }
    /// The parties that posted a wrong share so far.
    pub fn faulty(&self) -> &BTreeSet<usize> {
        &self.faulty
    }

    /// Share an order of at most `cap` units for the book of `good`.
    pub fn share_order(&mut self, order: &LimitOrder, good: usize, cap: u64) -> Result<SharedOrder, Error> {
        if order.limit >= self.levels || order.quantity > cap {
            return Err(Error::Admission);
        }
        let mut units = vec![];
        for u in 0..cap {
            let live = u < order.quantity;
            let at_level = (0..self.levels).map(|m| self.share(u32::from(live && m == order.limit))).collect();
            units.push(SharedUnit { at_level, supply: self.share(u32::from(live && order.sell)) });
        }
        Ok(SharedOrder { good, units })
    }

    fn share(&mut self, x: u32) -> Row {
        self.code.share(x, &mut self.rng)
    }
    fn constant(&self, x: i64) -> Row {
        vec![self.code.field.embed(x); self.code.n]
    }
    fn add(&self, a: &[u32], b: &[u32]) -> Row {
        a.iter().zip(b).map(|(&x, &y)| self.code.field.add(x, y)).collect()
    }
    fn sub(&self, a: &[u32], b: &[u32]) -> Row {
        a.iter().zip(b).map(|(&x, &y)| self.code.field.sub(x, y)).collect()
    }
    fn sum<'a>(&self, rows: impl Iterator<Item = &'a Row>) -> Row {
        rows.fold(self.constant(0), |acc, r| self.add(&acc, r))
    }

    fn open(&mut self, row: &[u32]) -> Result<u32, Error> {
        let k = self.code.field;
        let posts: Vec<Option<u32>> = row
            .iter()
            .zip(&self.conduct)
            .map(|(&x, c)| match *c {
                Conduct::Honest => Some(x),
                Conduct::Silent => None,
                Conduct::Wrong(d) => Some(k.add(x, d)),
            })
            .collect();
        let (value, wrong) = self.code.decode(&posts)?;
        self.faulty.extend(wrong);
        Ok(value)
    }

    /// `x y`, from a fresh Beaver triple.
    fn product(&mut self, x: &[u32], y: &[u32]) -> Result<Row, Error> {
        let k = self.code.field;
        let (a, b) = (k.uniform(&mut self.rng), k.uniform(&mut self.rng));
        let (sa, sb, mut out) = (self.share(a), self.share(b), self.share(k.mul(a, b)));
        let d = self.open(&self.sub(x, &sa))?;
        let e = self.open(&self.sub(y, &sb))?;
        k.axpy(&mut out, d, &sb);
        k.axpy(&mut out, e, &sa);
        let de = k.mul(d, e);
        out.iter_mut().for_each(|v| *v = k.add(*v, de));
        Ok(out)
    }

    /// The bit `x > 0` for a value within `±p/2`, from a fresh truth table.
    fn positive(&mut self, x: &[u32]) -> Result<Row, Error> {
        let (k, n) = (self.code.field, self.code.n);
        let r = k.uniform(&mut self.rng);
        let mut table = Vec::with_capacity(k.p as usize * n);
        let mut poly = vec![];
        for c in 0..k.p {
            let v = k.sub(c, r);
            self.code.share_into(u32::from(v > 0 && v <= k.p / 2), &mut self.rng, &mut poly, &mut table);
        }
        let mask = self.share(r);
        let c = self.open(&self.add(x, &mask))? as usize;
        Ok(table[c * n..(c + 1) * n].to_vec())
    }

    fn open_bit(&mut self, x: &[u32]) -> Result<bool, Error> {
        let bit = self.positive(x)?;
        match self.open(&bit)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::Deviation),
        }
    }

    /// Per price `m`: the units of one book bid strictly above `m`, less those for sale.
    fn excess(&self, units: &[&SharedUnit]) -> Vec<Row> {
        let mut row = self.sub(&self.constant(0), &self.sum(units.iter().map(|u| &u.supply)));
        let mut out = vec![row.clone()];
        for m in (1..self.levels).rev() {
            row = self.add(&row, &self.sum(units.iter().map(|u| &u.at_level[m])));
            out.push(row.clone());
        }
        out.reverse();
        out
    }

    /// The clamp of one book at its public price.
    fn clamp(&mut self, units: &[&SharedUnit], price: usize, added: i64, unsold: bool) -> Result<SharedBook, Error> {
        let mut buys = vec![];
        let mut sells = vec![];
        for u in units {
            let sell = self.product(&u.at_level[price], &u.supply)?;
            buys.push(self.sub(&u.at_level[price], &sell));
            sells.push(sell);
        }
        let strict = self.sum(units.iter().flat_map(|u| &u.at_level[price + 1..]));
        let supply = self.sum(units.iter().map(|u| &u.supply));
        let mut left = self.add(&self.constant(added), &self.sub(&supply, &strict));
        let bids: Vec<Row> = buys.into_iter().chain(sells.into_iter().rev()).collect();
        let mut kept = Vec::with_capacity(bids.len() + 1);
        for bid in &bids {
            kept.push(self.positive_part(&left)?);
            left = self.sub(&left, bid);
        }
        kept.push(if unsold { self.positive_part(&left)? } else { self.constant(0) });
        let served: Vec<Row> = kept.windows(2).map(|w| self.sub(&w[0], &w[1])).collect();
        let left = kept.pop().ok_or(Error::Shape)?;
        Ok(SharedBook { price, added, unsold, strict, supply, places: bids.into_iter().zip(served).collect(), left })
    }

    fn positive_part(&mut self, x: &[u32]) -> Result<Row, Error> {
        let sign = self.positive(x)?;
        self.product(&sign, x)
    }

    /// Open one nonzero random combination over `GF(p^d)` of the equations that the fills of every
    /// book satisfy; [`Error::Certificate`] unless it is zero. With `(y_k, t_k)` the places of a
    /// book and `t` after the last place the units left over: units are conserved;
    /// `t_k (y_k - t_k) = 0`; `(y_k - t_k) sum_{j > k} t_j = 0`; and nothing is left over unless it
    /// is allowed and the price is 0. For bits `y_k`, and at a price above 0, only the clamp's
    /// fills satisfy them. The bits themselves, and the sign of what is left over at price 0, rest
    /// on the dealer's sharings.
    fn certify(&mut self, books: &[SharedBook]) -> Result<(), Error> {
        let mut errors = vec![];
        for b in books {
            let served = self.sum(b.places.iter().map(|p| &p.1).chain([&b.strict, &b.left]));
            errors.push(self.sub(&served, &self.add(&b.supply, &self.constant(b.added))));
            if !b.unsold || b.price > 0 {
                errors.push(b.left.clone());
            }
            let mut later = b.left.clone();
            for (bid, served) in b.places.iter().rev() {
                let short = self.sub(bid, served);
                errors.push(self.product(served, &short)?);
                errors.push(self.product(&short, &later)?);
                later = self.add(&later, served);
            }
        }
        // The weights open only now that every equation is fixed.
        let k = self.code.field;
        let mut acc = vec![self.constant(0); self.ext.d];
        for error in &errors {
            let mut weight = vec![0; self.ext.d];
            while weight.iter().all(|&w| w == 0) {
                for w in &mut weight {
                    let coin = k.uniform(&mut self.rng);
                    let coin = self.share(coin);
                    *w = self.open(&coin)?;
                }
            }
            for (limb, &w) in acc.iter_mut().zip(&weight) {
                k.axpy(limb, w, error);
            }
        }
        for limb in &acc {
            if self.open(limb)? != 0 {
                return Err(Error::Certificate);
            }
        }
        Ok(())
    }

    /// Certify the books, then add up what each order holds.
    fn settle(&mut self, orders: &[SharedOrder], books: &[SharedBook], minted: i64) -> Result<SharedOutcome, Error> {
        self.certify(books)?;
        let mut at = vec![0; books.len()];
        let mut held = vec![];
        for o in orders {
            let b = &books[o.good];
            let mut row = self.constant(0);
            for u in &o.units {
                let k = at[o.good];
                at[o.good] += 1;
                let above = self.sum(u.at_level[b.price + 1..].iter());
                let marginal = self.add(&b.places[k].1, &b.places[b.places.len() - 1 - k].1);
                row = self.add(&row, &self.add(&above, &marginal));
            }
            held.push(row);
        }
        Ok(SharedOutcome { prices: books.iter().map(|b| b.price).collect(), minted, held })
    }

    /// The units of each of `goods` books, in slot order, and their number; refused unless every
    /// compared value, at most `bound(units)`, fits within `±p/2`.
    fn books<'a>(
        &self,
        orders: &'a [SharedOrder],
        goods: usize,
        bound: impl Fn(usize) -> usize,
    ) -> Result<(Vec<Vec<&'a SharedUnit>>, i64), Error> {
        let mut books = vec![vec![]; goods];
        for o in orders {
            books.get_mut(o.good).ok_or(Error::Shape)?.extend(&o.units);
        }
        let units: usize = books.iter().map(Vec::len).sum();
        if books.iter().flatten().any(|u| u.at_level.len() != self.levels || u.supply.len() != self.code.n)
            || 2 * bound(units) + 1 > self.code.field.p as usize
        {
            return Err(Error::Shape);
        }
        Ok((books, units as i64))
    }

    /// [`clear_book`] on shares. The bits opened are `m < price` at the points of a binary search.
    pub fn clear(&mut self, orders: &[SharedOrder]) -> Result<SharedOutcome, Error> {
        let (books, _) = self.books(orders, 1, |units| units)?;
        let excess = self.excess(&books[0]);
        let (mut lo, mut hi) = (0, self.levels - 1);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.open_bit(&excess[mid])? { lo = mid + 1 } else { hi = mid }
        }
        let book = self.clamp(&books[0], lo, 0, false)?;
        self.settle(orders, &[book], 0)
    }

    /// Per book, the shared least clearing price with `y` more units for sale: the number of
    /// prices at which more is bid above than is for sale.
    fn low(&mut self, excess: &[Vec<Row>], y: i64) -> Result<Vec<Row>, Error> {
        let y = self.constant(y);
        let mut out = vec![];
        for book in excess {
            let mut count = self.constant(0);
            for e in book {
                let sign = self.positive(&self.sub(e, &y))?;
                count = self.add(&count, &sign);
            }
            out.push(count);
        }
        Ok(out)
    }

    /// [`clear_coupled`] on shares. The bits opened are `y < minted` at the points of a binary
    /// search over the public cap on units; the least prices stay hidden.
    pub fn clear_coupled(&mut self, orders: &[SharedOrder], coupling: Coupling) -> Result<SharedOutcome, Error> {
        let Coupling { goods, set } = coupling;
        let levels = self.levels;
        if goods == 0 || set >= levels {
            return Err(Error::Shape);
        }
        let (books, units) = self.books(orders, goods, |units| (2 * units + 1).max(goods * levels))?;
        let excess: Vec<Vec<Row>> = books.iter().map(|b| self.excess(b)).collect();
        let set = self.constant(set as i64);
        let (mut lo, mut hi) = (-units, units);
        while lo < hi {
            let mid = lo + (hi - lo).div_euclid(2);
            let low = self.low(&excess, mid)?;
            if self.open_bit(&self.sub(&self.sum(low.iter()), &set))? { lo = mid + 1 } else { hi = mid }
        }
        let minted = lo;
        let (floor, ceiling) = (self.low(&excess, minted)?, self.low(&excess, minted - 1)?);
        // The raise is a clamp too: what is left of the slack after each good's room.
        let mut slack = self.sub(&set, &self.sum(floor.iter()));
        let mut kept = slack.clone();
        let mut settled = vec![];
        for (g, units) in books.iter().enumerate() {
            slack = self.sub(&slack, &self.sub(&ceiling[g], &floor[g]));
            // The ceilings add up to more than the set's price.
            let next = if g + 1 == goods { self.constant(0) } else { self.positive_part(&slack)? };
            let price = self.open(&self.add(&floor[g], &self.sub(&kept, &next)))? as usize;
            kept = next;
            if price >= levels {
                return Err(Error::Deviation);
            }
            settled.push(self.clamp(units, price, minted, true)?);
        }
        self.settle(orders, &settled, minted)
    }

    /// The units order `i` holds, decoded by its owner from the parties' shares.
    pub fn held(&mut self, outcome: &SharedOutcome, i: usize) -> Result<u64, Error> {
        let row = outcome.held.get(i).ok_or(Error::Shape)?;
        self.open(row).map(u64::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn order(limit: usize, quantity: u64, sell: bool) -> LimitOrder {
        LimitOrder { limit, quantity, sell }
    }
    fn below(rng: &mut XofRng, n: u64) -> u64 {
        rng.next_u64() % n
    }
    fn random_order(rng: &mut XofRng, levels: usize, cap: u64) -> LimitOrder {
        order(below(rng, levels as u64) as usize, below(rng, cap + 1), below(rng, 2) == 1)
    }
    fn volume(orders: &[LimitOrder], sell: bool, keep: impl Fn(usize) -> bool) -> i128 {
        orders.iter().filter(|o| o.sell == sell && keep(o.limit)).map(|o| i128::from(o.quantity)).sum()
    }

    /// Units traded at `p`, each side dealt separately in slot order: the volume is the shorter of
    /// the two curves, and no residual sequence is involved.
    fn two_sided(orders: &[LimitOrder], p: usize, added: i128) -> Vec<u64> {
        let bought = volume(orders, false, |l| l >= p).min(volume(orders, true, |l| l <= p) + added);
        let mut left = [bought - volume(orders, false, |l| l > p), bought - added - volume(orders, true, |l| l < p)];
        orders
            .iter()
            .map(|o| {
                if o.limit == p {
                    let left = &mut left[usize::from(o.sell)];
                    let take = i128::from(o.quantity).min(*left);
                    *left -= take;
                    u64::try_from(take).unwrap()
                } else if (o.limit < p) == o.sell {
                    o.quantity
                } else {
                    0
                }
            })
            .collect()
    }

    /// The clamp in plain slot order, a seller's bid for its own units taking its turn.
    fn slot_order_held(orders: &[LimitOrder], p: usize) -> Vec<u64> {
        let mut left = left_at(orders, 0, p);
        orders
            .iter()
            .map(|o| {
                let bid = if o.limit == p { i128::from(o.quantity) } else { 0 };
                let take = bid.min(left.max(0));
                left -= bid;
                take as u64 + if o.limit > p { o.quantity } else { 0 }
            })
            .collect()
    }

    fn traded(orders: &[LimitOrder], held: &[u64]) -> Vec<u64> {
        orders.iter().zip(held).map(|(o, &h)| o.traded(h)).collect()
    }

    #[test]
    fn crossing_seller_ahead_of_buyer_at_clearing_price_trades_full_volume() {
        let orders = [order(4, 5, true), order(4, 5, false)];
        let cleared = clear_book(&orders, 8).unwrap();
        assert_eq!(cleared, BookClearing { price: 4, held: vec![0, 5] });
        assert_eq!(traded(&orders, &cleared.held), [5, 5]);
        assert_eq!(traded(&orders, &slot_order_held(&orders, 4)), [0, 0]);
        assert_eq!(allocate_bucket_side_aware(&[(true, 5), (false, 5)], 5, 5).unwrap(), [5, 5]);
    }

    fn check_book(orders: &[LimitOrder], levels: usize, seen: &mut [usize; 3]) {
        let BookClearing { price, held } = clear_book(orders, levels).unwrap();
        // An equilibrium price, and the least one.
        let clears = |p: usize| {
            volume(orders, false, |l| l > p) <= volume(orders, true, |l| l <= p)
                && volume(orders, true, |l| l < p) <= volume(orders, false, |l| l >= p)
        };
        assert_eq!((0..levels).find(|&p| clears(p)), Some(price), "{orders:?}");
        let got = traded(orders, &held);
        assert_eq!(got, two_sided(orders, price, 0), "{orders:?}");
        let (bids, asks) = (volume(orders, false, |l| l >= price), volume(orders, true, |l| l <= price));
        let side = |sell: bool| -> i128 {
            orders.iter().zip(&got).filter(|(o, _)| o.sell == sell).map(|(_, &t)| i128::from(t)).sum()
        };
        assert_eq!((side(false), side(true)), (bids.min(asks), bids.min(asks)));
        for (o, &t) in orders.iter().zip(&got) {
            let eligible = if o.sell { o.limit <= price } else { o.limit >= price };
            if eligible && if o.sell { asks <= bids } else { bids <= asks } {
                assert_eq!(t, o.quantity, "the shorter side fills: {orders:?}");
            }
        }
        seen[match bids.cmp(&asks) {
            std::cmp::Ordering::Greater => 0,
            std::cmp::Ordering::Less => 1,
            std::cmp::Ordering::Equal => 2,
        }] += 1;
    }

    #[test]
    fn shorter_side_100pct_and_longer_side_forward_slot_priority_both_directions() {
        let mut seen = [0; 3];
        // Every book of three orders over three prices and up to two units.
        let kinds: Vec<LimitOrder> =
            (0..18).map(|c| order(c % 3, (c / 3 % 3) as u64, c / 9 == 1)).collect();
        for a in &kinds {
            for b in &kinds {
                for c in &kinds {
                    check_book(&[*a, *b, *c], 3, &mut seen);
                }
            }
        }
        let mut rng = XofRng::from_seed([31; 32]);
        for _ in 0..4000 {
            let n = 1 + below(&mut rng, 12);
            let levels = 1 + below(&mut rng, 6) as usize;
            let orders: Vec<LimitOrder> = (0..n).map(|_| random_order(&mut rng, levels, 1 << 40)).collect();
            check_book(&orders, levels, &mut seen);
        }
        assert!(seen.iter().all(|&n| n > 500), "buyers rationed, sellers rationed, neither: {seen:?}");

        // Buyers rationed, then sellers rationed, in slot order either way.
        let buyers = [order(1, 4, true), order(1, 3, false), order(1, 3, false), order(1, 3, false)];
        assert_eq!(traded(&buyers, &clear_book(&buyers, 2).unwrap().held), [4, 3, 1, 0]);
        let sellers = [order(1, 3, true), order(1, 3, true), order(1, 4, false), order(1, 3, true)];
        assert_eq!(traded(&sellers, &clear_book(&sellers, 2).unwrap().held), [3, 1, 4, 0]);

        // A bucket's fills are dealt to the last unit, and a fill that leaves crossing units on
        // both sides, or that exceeds a side, is refused.
        let bucket = [(true, 3), (false, 7), (true, 9), (false, 2)];
        assert_eq!(allocate_bucket_side_aware(&bucket, 9, 11).unwrap(), [3, 7, 8, 2]);
        assert_eq!(allocate_bucket_side_aware(&bucket, 8, 12).unwrap(), [3, 7, 9, 1]);
        for (buy, sell) in [(8, 11), (0, 0), (10, 12), (9, 13)] {
            assert_eq!(allocate_bucket_side_aware(&bucket, buy, sell), Err(Error::Certificate));
        }
    }

    /// The least number of sets at which some price vector adding up to the set's price clears
    /// every book, and the lexicographically greatest such vector, by trying them all.
    fn coupled_reference(books: &[Vec<LimitOrder>], levels: usize, set: usize) -> (i64, Vec<usize>) {
        let units: i128 = books.iter().flatten().map(|o| i128::from(o.quantity)).sum();
        for y in -units - 1..=units + 1 {
            let clears = |g: usize, p: usize| {
                let sale = volume(&books[g], true, |_| true) + y;
                let bid = |least: usize| volume(&books[g], true, |l| l >= least) + volume(&books[g], false, |l| l >= least);
                sale >= 0 && bid(p + 1) <= sale && (p == 0 || sale <= bid(p))
            };
            let vectors = levels.pow(books.len() as u32);
            for code in (0..vectors).rev() {
                let prices: Vec<usize> =
                    (0..books.len()).rev().map(|g| code / levels.pow(g as u32) % levels).collect();
                if prices.iter().sum::<usize>() == set && (0..books.len()).all(|g| clears(g, prices[g])) {
                    return (y as i64, prices);
                }
            }
        }
        panic!("no equilibrium: {books:?}")
    }

    fn check_coupled(books: &[Vec<LimitOrder>], levels: usize, set: usize) -> CoupledClearing {
        let out = clear_coupled(books, levels, Coupling { goods: books.len(), set }).unwrap();
        let (minted, prices) = coupled_reference(books, levels, set);
        assert_eq!((out.minted, out.books.iter().map(|b| b.price).collect::<Vec<_>>()), (minted, prices), "{books:?}");
        for ((orders, b), &left) in books.iter().zip(&out.books).zip(&out.left) {
            let sale = volume(orders, true, |_| true) + i128::from(minted);
            assert_eq!(b.held.iter().map(|&h| i128::from(h)).sum::<i128>() + i128::from(left), sale);
            assert!(left == 0 || b.price == 0);
            // With units left over at price 0 the venue has fewer to sell than it minted.
            assert_eq!(traded(orders, &b.held), two_sided(orders, b.price, i128::from(minted) - i128::from(left)));
        }
        out
    }

    #[test]
    fn coupled_unimodular_books_mint_merge_and_free_disposal_at_zero() {
        let mut rng = XofRng::from_seed([32; 32]);
        let (mut signs, mut leftover) = ([0; 3], 0);
        for i in 0..600 {
            let goods = 2 + i % 3;
            let levels = 2 + below(&mut rng, 4) as usize;
            let set = if i % 4 == 3 { levels - 1 } else { below(&mut rng, levels as u64) as usize };
            let books: Vec<Vec<LimitOrder>> = (0..goods)
                .map(|_| {
                    (0..below(&mut rng, 4))
                        .map(|_| {
                            let mut o = random_order(&mut rng, levels, 3);
                            // Cheap sellers and a dear set make the venue merge.
                            if i % 4 == 3 {
                                o.sell |= below(&mut rng, 2) == 1;
                                o.limit = if o.sell { 0 } else { o.limit };
                            }
                            o
                        })
                        .collect()
                })
                .collect();
            let out = check_coupled(&books, levels, set);
            signs[(out.minted.signum() + 1) as usize] += 1;
            leftover += usize::from(out.left.iter().any(|&l| l > 0));
        }
        assert!(signs.iter().all(|&n| n > 30) && leftover > 30, "merged, none, minted: {signs:?}; left over: {leftover}");

        // Buyers of both goods whose bids cover the set: two sets are minted.
        let mint = [vec![order(3, 2, false)], vec![order(2, 2, false)]];
        assert_eq!(check_coupled(&mint, 4, 3).minted, 2);
        // Only good 0 is wanted, at the whole price of the set: good 1 is left over at price 0.
        let dispose = [vec![order(3, 2, false)], vec![]];
        let out = check_coupled(&dispose, 4, 3);
        assert_eq!((out.minted, out.left), (0, vec![0, 0]));
        let out = check_coupled(&dispose, 4, 2);
        assert_eq!((out.minted, out.left), (2, vec![0, 2]));
        // Both goods offered below the price of the set: the venue merges.
        let merge = [vec![order(0, 2, true)], vec![order(1, 2, true)]];
        assert_eq!(check_coupled(&merge, 4, 3).minted, -2);
        assert_eq!(clear_coupled(&mint, 4, Coupling { goods: 2, set: 4 }), Err(Error::Shape));
    }

    fn engine(p: u32, n: usize, f: usize, levels: usize, seed: u8) -> SharedClearing {
        let code = ShamirCode::new(MersenneField::new(p).unwrap(), n, f).unwrap();
        SharedClearing::new(code, levels, XofRng::from_seed([seed; 32])).unwrap()
    }

    #[test]
    fn f8191_13_extension_field_irreducibility_and_forged_fill_rejection() {
        // Toy extensions, exhaustively: every nonzero element has an inverse.
        for (p, bits, d) in [(7, 5, 2), (7, 8, 3), (31, 9, 2), (31, 12, 3), (127, 13, 2)] {
            let ext = BinomialExt::new(MersenneField::new(p).unwrap(), bits);
            assert_eq!(ext.degree(), d);
            assert_eq!(ext.inv(&ext.embed(0)), None);
            for code in 1..p.pow(d as u32) {
                let a: Row = (0..d as u32).map(|i| code / p.pow(i) % p).collect();
                let b = ext.inv(&a).expect("no zero divisor");
                assert_eq!(ext.mul(&a, &b), ext.embed(1));
            }
        }
        // In use: X has d distinct conjugates X^(p^i), so its minimal polynomial over GF(p) has
        // degree d and is X^d - g.
        for (p, d) in [(8191, 13), (524287, 9)] {
            let ext = BinomialExt::new(MersenneField::new(p).unwrap(), 136);
            assert_eq!(ext.degree(), d);
            let frobenius = |a: &Row| {
                let (mut r, mut x, mut e) = (ext.embed(1), a.clone(), p);
                while e > 0 {
                    if e & 1 == 1 {
                        r = ext.mul(&r, &x);
                    }
                    x = ext.mul(&x, &x);
                    e >>= 1;
                }
                r
            };
            let mut x = vec![0; d];
            x[1] = 1;
            let mut conjugates = vec![x.clone()];
            for _ in 1..d {
                conjugates.push(frobenius(conjugates.last().unwrap()));
            }
            assert_eq!(frobenius(conjugates.last().unwrap()), x);
            assert_eq!(conjugates.iter().collect::<BTreeSet<_>>().len(), d);
            let mut rng = XofRng::from_seed([33; 32]);
            for _ in 0..50 {
                let a: Row = (0..d).map(|_| ext.base.uniform(&mut rng)).collect();
                assert_eq!(ext.mul(&a, &ext.inv(&a).unwrap()), ext.embed(1));
            }
        }

        // One book: at price 1 the seller's three units go to the first three of four bids.
        // Whatever vector of fills replaces the clamp's, it is refused.
        let orders = [order(1, 3, true), order(1, 2, false), order(1, 2, false), order(2, 1, false)];
        let mut e = engine(8191, 4, 1, 3, 34);
        let shared: Vec<SharedOrder> = orders.iter().map(|o| e.share_order(o, 0, 3).unwrap()).collect();
        let units: Vec<&SharedUnit> = shared.iter().flat_map(|o| &o.units).collect();
        let honest = e.clamp(&units, 1, 0, false).unwrap();
        let served: Vec<u32> = honest.places.iter().map(|p| e.open(&p.1).unwrap()).collect();
        assert_eq!(served.iter().sum::<u32>(), 2);
        let mut books = [honest];
        e.certify(&books).unwrap();
        let places = served.len();
        let forge = |e: &mut SharedClearing, books: &mut [SharedBook; 1], change: &[(usize, i64)]| {
            let old: Vec<Row> = change.iter().map(|&(k, _)| books[0].places[k].1.clone()).collect();
            for &(k, by) in change {
                books[0].places[k].1 = e.add(&books[0].places[k].1, &e.constant(by));
            }
            let verdict = e.certify(books);
            for (&(k, _), row) in change.iter().zip(old) {
                books[0].places[k].1 = row;
            }
            verdict
        };
        for k in 0..places {
            for by in [-1, 1] {
                assert_eq!(forge(&mut e, &mut books, &[(k, by)]), Err(Error::Certificate), "place {k} by {by}");
            }
            // One unit moved, so that units are still conserved; some of these moves only break
            // the order of service.
            for to in (0..places).filter(|&to| to != k) {
                assert_eq!(forge(&mut e, &mut books, &[(k, -1), (to, 1)]), Err(Error::Certificate), "{k} to {to}");
            }
        }
        e.certify(&books).unwrap();
        // The slot-order outcome of a crossing seller and buyer conserves units and serves whole
        // units, and nothing trades.
        let crossing = [order(1, 1, true), order(1, 1, false)];
        let shared: Vec<SharedOrder> = crossing.iter().map(|o| e.share_order(o, 0, 1).unwrap()).collect();
        let units: Vec<&SharedUnit> = shared.iter().flat_map(|o| &o.units).collect();
        let mut books = [e.clamp(&units, 1, 0, false).unwrap()];
        assert_eq!(forge(&mut e, &mut books, &[(1, -1), (2, 1)]), Err(Error::Certificate));
        // A price that is no equilibrium.
        for price in [0, 2] {
            let book = e.clamp(&units, price, 0, false).unwrap();
            assert_eq!(e.certify(&[book]), Err(Error::Certificate), "price {price}");
        }
    }

    #[test]
    fn side_aware_berlekamp_welch_corrects_f_parties_and_keeps_the_quorum() {
        let k = MersenneField::new(8191).unwrap();
        let mut rng = XofRng::from_seed([35; 32]);
        for (n, f) in [(3, 1), (4, 1), (5, 2), (6, 2), (7, 2), (10, 3)] {
            let code = ShamirCode::new(k, n, f).unwrap();
            for set in 0u32..1 << n {
                for wrong in 0u32..1 << n {
                    // `set` posts nothing; `wrong`, among the others, posts something else.
                    if set & wrong != 0 || (n > 7 && below(&mut rng, 16) != 0) {
                        continue;
                    }
                    let (missing, errors) = (set.count_ones() as usize, wrong.count_ones() as usize);
                    if missing + errors > f + 1 {
                        continue;
                    }
                    let secret = k.uniform(&mut rng);
                    let mut posts: Vec<Option<u32>> = code.share(secret, &mut rng).into_iter().map(Some).collect();
                    for (i, post) in posts.iter_mut().enumerate() {
                        if set >> i & 1 == 1 {
                            *post = None;
                        } else if wrong >> i & 1 == 1 {
                            *post = post.map(|y| k.add(y, 1 + below(&mut rng, 8190) as u32));
                        }
                    }
                    let names: Vec<usize> = (0..n).filter(|i| wrong >> i & 1 == 1).collect();
                    let want = if n - missing >= 2 * f + 1 + errors { Ok((secret, names)) } else { Err(Error::Share) };
                    assert_eq!(code.decode(&posts), want, "n {n} f {f} missing {set:b} wrong {wrong:b}");
                }
            }
        }
        for (n, f) in [(2, 1), (5, 1), (3, 0)] {
            assert_eq!(ShamirCode::new(k, n, f), Err(Error::Shape));
        }
    }

    #[test]
    fn side_aware_clearing_on_shares_matches_the_integers() {
        let mut rng = XofRng::from_seed([36; 32]);
        for i in 0..24u8 {
            let (n, f) = if i % 3 == 2 { (7, 2) } else { (4, 1) };
            let mut e = engine(8191, n, f, 4, i);
            // Up to f parties misbehave, a different set each time.
            let mut wrong = BTreeSet::new();
            for j in 0..usize::from(i) % (f + 1) {
                let party = (usize::from(i) + j) % n;
                let conduct = if (i + j as u8) % 4 == 3 { Conduct::Silent } else { Conduct::Wrong(1 + u32::from(i)) };
                e.set_conduct(party, conduct).unwrap();
                if conduct != Conduct::Silent {
                    wrong.insert(party);
                }
            }
            if i % 2 == 0 {
                let orders: Vec<LimitOrder> = (0..4).map(|_| random_order(&mut rng, 4, 2)).collect();
                let shared: Vec<SharedOrder> = orders.iter().map(|o| e.share_order(o, 0, 2).unwrap()).collect();
                let out = e.clear(&shared).unwrap();
                let clear = clear_book(&orders, 4).unwrap();
                assert_eq!(out.prices, [clear.price]);
                let held: Vec<u64> = (0..orders.len()).map(|o| e.held(&out, o).unwrap()).collect();
                assert_eq!(held, clear.held, "{orders:?}");
            } else {
                let goods = 2 + usize::from(i) % 2;
                let coupling = Coupling { goods, set: usize::from(i) % 4 };
                let mut books = vec![vec![]; goods];
                let (mut shared, mut at) = (vec![], vec![]);
                for _ in 0..3 {
                    let o = random_order(&mut rng, 4, 1);
                    let g = below(&mut rng, goods as u64) as usize;
                    shared.push(e.share_order(&o, g, 1).unwrap());
                    at.push((g, books[g].len()));
                    books[g].push(o);
                }
                let out = e.clear_coupled(&shared, coupling).unwrap();
                let clear = clear_coupled(&books, 4, coupling).unwrap();
                assert_eq!(out.minted, clear.minted);
                assert_eq!(out.prices, clear.books.iter().map(|b| b.price).collect::<Vec<_>>());
                for (o, (g, slot)) in at.into_iter().enumerate() {
                    assert_eq!(e.held(&out, o).unwrap(), clear.books[g].held[slot]);
                }
            }
            assert_eq!(e.faulty(), &wrong);
        }
        // One party too many.
        let mut e = engine(8191, 4, 1, 2, 99);
        let shared = [e.share_order(&order(1, 1, true), 0, 1).unwrap()];
        e.set_conduct(0, Conduct::Silent).unwrap();
        e.set_conduct(1, Conduct::Wrong(1)).unwrap();
        assert_eq!(e.clear(&shared).unwrap_err(), Error::Share);
    }
}
