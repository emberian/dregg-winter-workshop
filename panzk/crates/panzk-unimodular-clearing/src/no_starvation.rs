// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clearing a window of the log so that the clearer has nothing to choose (Lean `PanZk.Zkvm.NoStarvationClearing`).
//!
//! The orders are those of the log from `settled` to `next`, bound by the chain over its entries ([`fold_order_window`]). They decide the
//! price: of the whole prices that clear, the one in the middle, the lower of two ([`canonical_clearing_price`]). At it, an order with a
//! better limit is filled whole and one with a worse limit gets nothing. Orders at the price are served in the order of [`tie_key`], as
//! many lots as the two sides can match. [`check_no_starve_kkt_cert`] accepts exactly that price and those fills, and
//! [`solve_no_starve_clearing`] finds them. [`statement_words`] is what a proof of it says in the open: a fixed number of words,
//! however many orders there are.

use dsig_field::drglink::ts12_words;

/// Four words: a digest, a ticket, a beacon.
pub type Hash256 = [u64; 4];

/// Orders a window may have.
pub const MAX_WINDOW: u64 = 1 << 32;

/// The first word of the block an order's terms are hashed in (Lean `domOrder`).
pub const DOM_ORDER: u64 = u64::from_le_bytes(*b"SSQORDR1");

/// The tag of an entry taken in, and the kind of an order: the last block of its entry is `(tag, lots, kind, 0)`.
const TAG_IN: u64 = 1;
const KIND_ORDER: u64 = 4;

/// Whether an order buys the good or sells it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    Buy,
    Sell,
}

/// An order as the log has it (Lean `SequencedOrder`). A buyer's limit is the most it pays a lot, a seller's the least it takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SequencedOrder {
    pub log_seq: u64,
    pub ticket_id: Hash256,
    pub market: u64,
    pub side: Side,
    pub limit: u64,
    pub capacity: u64,
}

/// The part of the log that is settled and the market it is settled for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub settled: u64,
    pub next: u64,
    /// The chain before the window, and the one after it that the log's host holds.
    pub prev_chain: Hash256,
    pub chain: Hash256,
    /// Drawn after the window ended.
    pub beacon: Hash256,
    pub market: u64,
    /// What the good and its complement cost together.
    pub scale: u64,
}

/// The good's price; `lots` are the fills in the order of the log. As many are bought as sold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStarveCert {
    pub price: u64,
    pub lots: Vec<u64>,
}

/// What an accepted certificate comes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoStarveVerdict {
    /// Lots that changed hands.
    pub volume: u128,
    /// The surplus, which is also the dual bound: no feasible fills have more. `u128::MAX` stands for that much or more.
    pub surplus: u128,
}

/// Why fills are refused. An index is a place in the window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NoStarveRefusal {
    /// The orders are not those numbered `settled .. next`, or there are too many.
    WindowMismatch { index: usize },
    /// The orders are not the ones in the log.
    ChainDigestMismatch { got: Hash256, expected: Hash256 },
    /// Not one fill for each order.
    LengthMismatch { orders: usize, lots: usize },
    /// Not the price the orders decide.
    NotCanonicalPrice { price: u64, canonical: u64 },
    CapacityExceeded { index: usize, lots: u64, capacity: u64 },
    /// The limit is better than the price and the order is not filled whole.
    InTheMoneyUnderfilled { index: usize, lots: u64, capacity: u64 },
    /// The limit is worse than the price and the order got something.
    OutOfTheMoneyFilled { index: usize, lots: u64 },
    /// At the price, `served` got something and `passed_over`, of its side and before it in the tie order, is not full.
    PriorityInversion { passed_over: usize, served: usize },
    /// At the price, a buyer and a seller both have room.
    CrossingLeftOpen { buyer: usize, seller: usize },
    /// Not as many lots are sold as bought.
    InfeasibleNetSupply { bought: u128, sold: u128 },
    /// No whole price from 0 to `scale` clears the window.
    NoClearingPrice,
}

impl core::fmt::Display for NoStarveRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for NoStarveRefusal {}

fn pair(a: Hash256, b: Hash256) -> Hash256 {
    ts12_words([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

impl SequencedOrder {
    fn side_word(&self) -> u64 {
        match self.side {
            Side::Buy => 0,
            Side::Sell => 1,
        }
    }

    /// The digest of the order's terms, which is its entry's `data`.
    pub fn commitment(&self) -> Hash256 {
        ts12_words([DOM_ORDER, self.log_seq, self.market, self.side_word(), self.limit, 0, 0, 0])
    }

    /// The chain after this entry: its blocks `to`, `data` and `(tag, lots, kind, 0)`, one compression each (Lean `entryStep`).
    pub fn chain_after(&self, chain: Hash256) -> Hash256 {
        let to = pair(chain, self.ticket_id);
        pair(pair(to, self.commitment()), [TAG_IN, self.capacity, KIND_ORDER, 0])
    }

    /// What it may get in `market`. An order of another market gets nothing there.
    fn capacity_in(&self, market: u64) -> u64 {
        if self.market == market { self.capacity } else { 0 }
    }
}

/// The chain over the entries of a window, from the chain before it (Lean `foldOrderWindow`).
pub fn fold_order_window(prev_chain: Hash256, orders: &[SequencedOrder]) -> Hash256 {
    orders.iter().fold(prev_chain, |chain, o| o.chain_after(chain))
}

/// The place of an order among those tied with it, lower first: 32 bits of its ticket's draw against the beacon, then its place in the
/// window, so no two are the same (Lean `tieKey`). `None` for an order outside a window that begins at `settled`.
pub fn tie_key(settled: u64, beacon: Hash256, order: &SequencedOrder) -> Option<u64> {
    let place = order.log_seq.checked_sub(settled).filter(|p| *p < MAX_WINDOW)?;
    Some((pair(order.ticket_id, beacon)[0] >> 32 << 32) | place)
}

/// Where an order's limit is against the price.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Band {
    Better,
    At,
    Worse,
}

fn band(order: &SequencedOrder, price: u64) -> Band {
    let limit = order.limit;
    let (worth, cost) = match order.side {
        Side::Buy => (limit, price),
        Side::Sell => (price, limit),
    };
    match worth.cmp(&cost) {
        core::cmp::Ordering::Greater => Band::Better,
        core::cmp::Ordering::Equal => Band::At,
        core::cmp::Ordering::Less => Band::Worse,
    }
}

/// The orders are the window's, all of them and as they are in the log; their tie keys.
fn check_log(window: &Window, orders: &[SequencedOrder]) -> Result<Vec<u64>, NoStarveRefusal> {
    let count = window.next.checked_sub(window.settled).filter(|n| *n <= MAX_WINDOW);
    if count != Some(orders.len() as u64) {
        return Err(NoStarveRefusal::WindowMismatch { index: orders.len() });
    }
    let keys = orders
        .iter()
        .enumerate()
        .map(|(index, o)| {
            (o.log_seq == window.settled + index as u64)
                .then(|| tie_key(window.settled, window.beacon, o))
                .flatten()
                .ok_or(NoStarveRefusal::WindowMismatch { index })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let got = fold_order_window(window.prev_chain, orders);
    if got != window.chain {
        return Err(NoStarveRefusal::ChainDigestMismatch { got, expected: window.chain });
    }
    Ok(keys)
}

/// Accept `cert` when it is the price of the window and its fills, and say which rule it breaks otherwise.
///
/// Lean `checkWindow`: the price the orders decide, each order's band, the tie order on each side, no buyer and seller at the price both left with room, and as many
/// lots sold as bought.
pub fn check_no_starve_kkt_cert(
    window: &Window,
    orders: &[SequencedOrder],
    cert: &NoStarveCert,
) -> Result<NoStarveVerdict, NoStarveRefusal> {
    let keys = check_log(window, orders)?;
    check_fills(window, orders, &keys, cert, None)
}

fn check_fills(
    window: &Window,
    orders: &[SequencedOrder],
    keys: &[u64],
    cert: &NoStarveCert,
    known_price: Option<u64>,
) -> Result<NoStarveVerdict, NoStarveRefusal> {
    let &NoStarveCert { price, ref lots } = cert;
    if lots.len() != orders.len() {
        return Err(NoStarveRefusal::LengthMismatch { orders: orders.len(), lots: lots.len() });
    }
    let canonical = known_price
        .or_else(|| canonical_clearing_price(window, orders))
        .ok_or(NoStarveRefusal::NoClearingPrice)?;
    if price != canonical {
        return Err(NoStarveRefusal::NotCanonicalPrice { price, canonical });
    }
    // Of the orders at the price, by side: the first in the tie order with room, and the last that got something.
    let mut open: [Option<usize>; 2] = [None; 2];
    let mut served: [Option<usize>; 2] = [None; 2];
    let mut sums = [0u128; 2];
    let mut surplus = 0u128;
    for (index, (o, &got)) in orders.iter().zip(lots).enumerate() {
        let capacity = o.capacity_in(window.market);
        if got > capacity {
            return Err(NoStarveRefusal::CapacityExceeded { index, lots: got, capacity });
        }
        let side = o.side_word() as usize;
        match band(o, price) {
            Band::Better if got < capacity => {
                return Err(NoStarveRefusal::InTheMoneyUnderfilled { index, lots: got, capacity });
            }
            Band::Worse if got > 0 => return Err(NoStarveRefusal::OutOfTheMoneyFilled { index, lots: got }),
            Band::At => {
                if got < capacity && open[side].is_none_or(|i| keys[index] < keys[i]) {
                    open[side] = Some(index);
                }
                if got > 0 && served[side].is_none_or(|i| keys[index] > keys[i]) {
                    served[side] = Some(index);
                }
            }
            _ => {}
        }
        sums[side] += u128::from(got);
        // With as many bought as sold the payments cancel, and nobody who got something is at a loss.
        surplus = surplus.saturating_add(u128::from(o.limit.abs_diff(price)) * u128::from(got));
    }
    for side in 0..2 {
        if let (Some(passed_over), Some(last)) = (open[side], served[side])
            && keys[passed_over] < keys[last]
        {
            return Err(NoStarveRefusal::PriorityInversion { passed_over, served: last });
        }
    }
    let [bought, sold] = sums;
    if bought != sold {
        return Err(NoStarveRefusal::InfeasibleNetSupply { bought, sold });
    }
    if let [Some(buyer), Some(seller)] = open {
        return Err(NoStarveRefusal::CrossingLeftOpen { buyer, seller });
    }
    Ok(NoStarveVerdict { volume: bought, surplus })
}

/// Lots strictly wanted above `price` less those offered up to it. It falls as the price rises (Lean `excess`).
fn excess(window: &Window, orders: &[SequencedOrder], price: u64) -> i128 {
    orders.iter().fold(0, |sum, o| {
        let capacity = i128::from(o.capacity_in(window.market));
        match o.side {
            Side::Buy if o.limit > price => sum + capacity,
            Side::Sell if o.limit <= price => sum - capacity,
            _ => sum,
        }
    })
}

/// The least price from 0 to `most` at which `holds`, which stays so from there on. `None`: at none.
fn first_price(most: u64, holds: impl Fn(u64) -> bool) -> Option<u64> {
    if !holds(most) {
        return None;
    }
    let (mut low, mut high) = (0, most);
    while low < high {
        let mid = low + (high - low) / 2;
        if holds(mid) { high = mid } else { low = mid + 1 }
    }
    Some(low)
}

/// The price of the window (Lean `canonicalClearingPrice`): the middle of the whole prices from 0 to `scale` that clear it, the lower of two.
///
/// They are all those from the least at which no more is wanted above than is offered up to it, to the greatest that has as much wanted at
/// it or above as is offered below. Every one of them matches as many lots, and none of the others clears. `None`: none does, for more is
/// wanted at more than `scale` than is offered at all.
pub fn canonical_clearing_price(window: &Window, orders: &[SequencedOrder]) -> Option<u64> {
    let least = first_price(window.scale, |p| excess(window, orders, p) <= 0)?;
    // The greatest is the first price at which more is offered than wanted, or the scale.
    let greatest = first_price(window.scale, |p| p == window.scale || excess(window, orders, p) < 0)?;
    Some(least + (greatest - least) / 2)
}

/// The fills at the whole price `price`, if it clears: the better limits whole, and of those at the price as many lots as the two
/// sides can match, in the tie order.
fn fills_at(window: &Window, orders: &[SequencedOrder], keys: &[u64], price: u64) -> Option<Vec<u64>> {
    let mut lots = vec![0u64; orders.len()];
    let mut whole = [0u128; 2];
    let mut tied: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
    let mut room = [0u128; 2];
    for (i, o) in orders.iter().enumerate() {
        let (side, capacity) = (o.side_word() as usize, o.capacity_in(window.market));
        match band(o, price) {
            Band::Better => {
                lots[i] = capacity;
                whole[side] += u128::from(capacity);
            }
            Band::At => {
                tied[side].push(i);
                room[side] += u128::from(capacity);
            }
            Band::Worse => {}
        }
    }
    let volume = (whole[0] + room[0]).min(whole[1] + room[1]);
    for side in 0..2 {
        let mut left = volume.checked_sub(whole[side])?;
        tied[side].sort_unstable_by_key(|&i| keys[i]);
        for &i in &tied[side] {
            let take = left.min(u128::from(orders[i].capacity_in(window.market)));
            lots[i] = take as u64;
            left -= u128::from(take);
        }
    }
    Some(lots)
}

/// The price of the window and the fills at it, as [`check_no_starve_kkt_cert`] accepts them.
///
/// The orders alone decide both: whoever runs this has the same answer.
pub fn solve_no_starve_clearing(window: &Window, orders: &[SequencedOrder]) -> Result<NoStarveCert, NoStarveRefusal> {
    solve_with_verdict(window, orders).map(|(cert, _)| cert)
}

pub(crate) fn solve_with_verdict(
    window: &Window,
    orders: &[SequencedOrder],
) -> Result<(NoStarveCert, NoStarveVerdict), NoStarveRefusal> {
    let keys = check_log(window, orders)?;
    let price = canonical_clearing_price(window, orders).ok_or(NoStarveRefusal::NoClearingPrice)?;
    let lots = fills_at(window, orders, &keys, price).ok_or(NoStarveRefusal::NoClearingPrice)?;
    let cert = NoStarveCert { price, lots };
    let verdict = check_fills(window, orders, &keys, &cert, Some(price))?;
    Ok((cert, verdict))
}

/// Words of [`statement_words`].
pub const STATEMENT_WORDS: usize = 18;

/// The public words of a proof that a window was cleared (Lean `windowStatement`), the same number for every window: the scale, the price,
/// the lots that changed hands, the verdict 1, where the window begins, its market, the chain before and after it, and the beacon.
///
/// The fills are not among them. These words and the log decide them, so whoever has the log computes them. `None` for a volume of
/// 2^64 lots or more: such a window has no proof.
pub fn statement_words(window: &Window, cert: &NoStarveCert, verdict: &NoStarveVerdict) -> Option<[u64; STATEMENT_WORDS]> {
    let mut words = [0; STATEMENT_WORDS];
    let volume = u64::try_from(verdict.volume).ok()?;
    words[..6].copy_from_slice(&[window.scale, cert.price, volume, 1, window.settled, window.market]);
    words[6..10].copy_from_slice(&window.prev_chain);
    words[10..14].copy_from_slice(&window.chain);
    words[14..].copy_from_slice(&window.beacon);
    Some(words)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SETTLED: u64 = 700;
    const MARKET: u64 = 9;

    /// Orders `(side, limit, capacity)` as entries of the log, and their window.
    fn logged(scale: u64, rows: &[(Side, u64, u64)]) -> (Window, Vec<SequencedOrder>) {
        let orders: Vec<_> = rows
            .iter()
            .enumerate()
            .map(|(i, &(side, limit, capacity))| SequencedOrder {
                log_seq: SETTLED + i as u64,
                ticket_id: [i as u64 + 1, 2, 3, 4],
                market: MARKET,
                side,
                limit,
                capacity,
            })
            .collect();
        (window_of(scale, &orders), orders)
    }

    fn window_of(scale: u64, orders: &[SequencedOrder]) -> Window {
        let prev_chain = [5, 6, 7, 8];
        Window {
            settled: SETTLED,
            next: SETTLED + orders.len() as u64,
            prev_chain,
            chain: fold_order_window(prev_chain, orders),
            beacon: [11, 12, 13, 14],
            market: MARKET,
            scale,
        }
    }

    fn cert(price: u64, lots: &[u64]) -> NoStarveCert {
        NoStarveCert { price, lots: lots.to_vec() }
    }

    /// Two orders, first and second in the tie order.
    fn tied(w: &Window, orders: &[SequencedOrder], a: usize, b: usize) -> (usize, usize) {
        let key = |i: usize| tie_key(w.settled, w.beacon, &orders[i]).unwrap();
        if key(a) < key(b) { (a, b) } else { (b, a) }
    }

    #[test]
    fn a_buyer_above_the_price_cannot_be_left_out() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 6, 2), (Buy, 5, 2), (Sell, 4, 2)]);
        // Two lots bought and two sold, and the best buyer has none of them.
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &[0, 2, 2])),
            Err(NoStarveRefusal::InTheMoneyUnderfilled { index: 0, lots: 0, capacity: 2 })
        );
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &[1, 1, 2])),
            Err(NoStarveRefusal::InTheMoneyUnderfilled { index: 0, lots: 1, capacity: 2 })
        );
        let ok = check_no_starve_kkt_cert(&w, &orders, &cert(5, &[2, 0, 2])).unwrap();
        assert_eq!(ok, NoStarveVerdict { volume: 2, surplus: 4 });
    }

    #[test]
    fn an_order_worse_than_the_price_gets_nothing() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 6, 1), (Buy, 4, 1), (Sell, 5, 2)]);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &[1, 1, 2])),
            Err(NoStarveRefusal::OutOfTheMoneyFilled { index: 1, lots: 1 })
        );
    }

    #[test]
    fn tied_orders_are_served_in_the_order_of_their_draws() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 5, 2), (Buy, 5, 2), (Sell, 4, 3)]);
        let (first, second) = tied(&w, &orders, 0, 1);
        let mut good = [0, 0, 3];
        (good[first], good[second]) = (2, 1);
        check_no_starve_kkt_cert(&w, &orders, &cert(5, &good)).unwrap();
        let mut turned = [0, 0, 3];
        (turned[first], turned[second]) = (1, 2);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &turned)),
            Err(NoStarveRefusal::PriorityInversion { passed_over: first, served: second })
        );
    }

    #[test]
    fn the_beacon_turns_the_tie_order() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 5, 1), (Buy, 5, 1), (Sell, 4, 1)]);
        let firsts: Vec<_> =
            (0..64).map(|b| tied(&Window { beacon: [b, 0, 0, 0], ..w }, &orders, 0, 1).0).collect();
        assert!(firsts.contains(&0) && firsts.contains(&1));
    }

    #[test]
    fn a_buyer_and_a_seller_at_the_price_are_not_both_left_with_room() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 5, 1), (Sell, 5, 1)]);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &[0, 0])),
            Err(NoStarveRefusal::CrossingLeftOpen { buyer: 0, seller: 1 })
        );
        check_no_starve_kkt_cert(&w, &orders, &cert(5, &[1, 1])).unwrap();
    }

    #[test]
    fn lots_bought_are_lots_sold() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 6, 2), (Sell, 4, 1)]);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(6, &[2, 1])),
            Err(NoStarveRefusal::InfeasibleNetSupply { bought: 2, sold: 1 })
        );
    }

    #[test]
    fn a_window_that_is_not_the_log_is_refused() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 6, 1), (Buy, 6, 1), (Sell, 4, 1)]);
        let all = cert(6, &[1, 0, 1]);

        // An order left out, with and without the numbers made to fit.
        let mut without = orders.clone();
        without.remove(1);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &without, &cert(6, &[1, 1])),
            Err(NoStarveRefusal::WindowMismatch { index: 2 })
        );
        let shorter = Window { next: w.next - 1, ..w };
        assert_eq!(
            check_no_starve_kkt_cert(&shorter, &without, &cert(6, &[1, 1])),
            Err(NoStarveRefusal::WindowMismatch { index: 1 })
        );
        without[1].log_seq = SETTLED + 1;
        assert!(matches!(
            check_no_starve_kkt_cert(&shorter, &without, &cert(6, &[1, 1])),
            Err(NoStarveRefusal::ChainDigestMismatch { .. })
        ));

        // Any field of an order changed.
        let changes: [fn(&mut SequencedOrder); 5] = [
            |o| o.ticket_id[3] ^= 1,
            |o| o.market += 1,
            |o| o.side = Side::Sell,
            |o| o.limit -= 1,
            |o| o.capacity += 1,
        ];
        for change in changes {
            let mut other = orders.clone();
            change(&mut other[1]);
            assert!(matches!(
                check_no_starve_kkt_cert(&w, &other, &all),
                Err(NoStarveRefusal::ChainDigestMismatch { .. })
            ));
        }
    }

    #[test]
    fn an_order_of_another_market_gets_nothing_and_stays_in_the_chain() {
        use Side::*;
        let (_, mut orders) = logged(10, &[(Buy, 6, 1), (Buy, 9, 1), (Sell, 4, 1)]);
        orders[1].market = MARKET + 1;
        let w = window_of(10, &orders);
        let solved = solve_no_starve_clearing(&w, &orders).unwrap();
        assert_eq!(solved.lots, [1, 0, 1]);
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(5, &[1, 1, 1])),
            Err(NoStarveRefusal::CapacityExceeded { index: 1, lots: 1, capacity: 0 })
        );
    }

    #[test]
    fn the_price_is_the_middle_of_those_that_clear_and_no_other_is_taken() {
        use Side::*;
        let rows: [(&[(Side, u64, u64)], u64); 6] = [
            // From 5 to 6, of which the lower; from 4 to 6; one alone.
            (&[(Buy, 6, 1), (Sell, 5, 1)], 5),
            (&[(Buy, 6, 1), (Sell, 4, 1)], 5),
            (&[(Buy, 6, 2), (Sell, 4, 1)], 6),
            // Nobody to trade with: from 3 to the scale, from 0 to 3, and any price at all.
            (&[(Buy, 3, 1)], 6),
            (&[(Sell, 3, 1)], 1),
            (&[], 5),
        ];
        for (rows, price) in rows {
            let (w, orders) = logged(10, rows);
            let solved = solve_no_starve_clearing(&w, &orders).unwrap();
            assert_eq!(solved.price, price, "{rows:?}");
            for other in (0..=11).filter(|p| *p != price) {
                assert_eq!(
                    check_no_starve_kkt_cert(&w, &orders, &NoStarveCert { price: other, ..solved.clone() }),
                    Err(NoStarveRefusal::NotCanonicalPrice { price: other, canonical: price })
                );
            }
        }
        // More is wanted at more than the scale than there is.
        let (w, orders) = logged(10, &[(Buy, 11, 2), (Sell, 4, 1)]);
        assert_eq!(solve_no_starve_clearing(&w, &orders), Err(NoStarveRefusal::NoClearingPrice));
    }

    #[test]
    fn no_limit_and_no_amount_stops_a_window() {
        use Side::*;
        let most = u64::MAX;
        let (w, orders) = logged(most, &[(Buy, most, most), (Buy, most, most), (Sell, 0, most), (Sell, 0, most)]);
        let solved = solve_no_starve_clearing(&w, &orders).unwrap();
        let verdict = check_no_starve_kkt_cert(&w, &orders, &solved).unwrap();
        assert_eq!((solved.price, &solved.lots[..]), (most / 2, &[most; 4][..]));
        assert_eq!((verdict.volume, verdict.surplus), (2 * u128::from(most), u128::MAX));
        assert_eq!(statement_words(&w, &solved, &verdict), None);
    }

    #[test]
    fn a_free_good_is_sold_as_far_as_it_is_wanted() {
        use Side::*;
        let (w, orders) = logged(10, &[(Buy, 0, 1), (Sell, 0, 1), (Sell, 0, 1)]);
        let solved = solve_no_starve_clearing(&w, &orders).unwrap();
        let (first, second) = tied(&w, &orders, 1, 2);
        assert_eq!((solved.price, solved.lots[0], solved.lots[first], solved.lots[second]), (0, 1, 1, 0));
        assert_eq!(
            check_no_starve_kkt_cert(&w, &orders, &cert(0, &[1, 1, 1])),
            Err(NoStarveRefusal::InfeasibleNetSupply { bought: 1, sold: 2 })
        );
    }

    /// The tie order and the chain, computed as the Lean definitions say, on numbers written out.
    #[test]
    fn the_chain_is_one_compression_a_block() {
        use Side::*;
        let (w, orders) = logged(10, &[(Sell, 6, 3)]);
        let data = ts12_words([u64::from_le_bytes(*b"SSQORDR1"), 700, 9, 1, 6, 0, 0, 0]);
        let a = ts12_words([5, 6, 7, 8, 1, 2, 3, 4]);
        let b = ts12_words([a[0], a[1], a[2], a[3], data[0], data[1], data[2], data[3]]);
        assert_eq!(w.chain, ts12_words([b[0], b[1], b[2], b[3], 1, 3, 4, 0]));
        let draw = ts12_words([1, 2, 3, 4, 11, 12, 13, 14]);
        assert_eq!(tie_key(700, w.beacon, &orders[0]), Some(draw[0] >> 32 << 32));
        assert_eq!(DOM_ORDER, 0x3152_4452_4F51_5353);
    }

    /// The window of a `#guard` in Lean, whose circuit computes these words.
    #[test]
    fn the_statement_is_leans() {
        use Side::*;
        let (_, mut orders) = logged(10, &[(Buy, 6, 2), (Buy, 5, 3), (Buy, 9, 1), (Sell, 4, 3)]);
        orders[2].market = 8;
        let w = window_of(10, &orders);
        let cert = solve_no_starve_clearing(&w, &orders).unwrap();
        assert_eq!((cert.price, &cert.lots[..]), (5, &[2, 1, 0, 3][..]));
        let verdict = check_no_starve_kkt_cert(&w, &orders, &cert).unwrap();
        let chain = [8948119820727306691, 3852691811875356240, 15026739598997680711, 16954930192338354432];
        let mut words = vec![10, 5, 3, 1, 700, 9, 5, 6, 7, 8];
        words.extend(chain);
        words.extend([11, 12, 13, 14]);
        assert_eq!(statement_words(&w, &cert, &verdict).unwrap()[..], words[..]);
    }

    struct Rng(u64);
    impl Rng {
        fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }
    }

    /// Every way to fill up to four small orders: at the price the solver finds, exactly its own fills are accepted, and no
    /// fills that balance have more surplus. That price is the middle of all that clear, and the fills are the same at every one.
    #[test]
    fn at_the_solved_price_one_vector_of_fills_is_accepted_and_none_has_more_surplus() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut solved_windows = 0;
        for _ in 0..600 {
            let rows: Vec<_> = (0..1 + rng.below(4))
                .map(|_| {
                    let side = if rng.below(2) == 0 { Side::Buy } else { Side::Sell };
                    (side, rng.below(5), 1 + rng.below(2))
                })
                .collect();
            let (w, orders) = logged(4, &rows);
            let solved = match solve_no_starve_clearing(&w, &orders) {
                Ok(solved) => solved,
                Err(e) => {
                    assert_eq!(e, NoStarveRefusal::NoClearingPrice);
                    continue;
                }
            };
            solved_windows += 1;
            let keys = check_log(&w, &orders).unwrap();
            let clears: Vec<_> = (0..=4).filter_map(|p| Some((p, fills_at(&w, &orders, &keys, p)?))).collect();
            assert_eq!(clears[(clears.len() - 1) / 2].0, solved.price);
            assert!(clears.iter().all(|(_, lots)| *lots == solved.lots), "{clears:?}");
            let best = check_no_starve_kkt_cert(&w, &orders, &solved).unwrap().surplus as i128;
            let mut accepted = Vec::new();
            let count: u64 = rows.iter().map(|r| r.2 + 1).product();
            for mut code in 0..count {
                let lots: Vec<u64> = rows
                    .iter()
                    .map(|r| {
                        let got = code % (r.2 + 1);
                        code /= r.2 + 1;
                        got
                    })
                    .collect();
                let (mut net, mut surplus) = (0i128, 0i128);
                for (r, &got) in rows.iter().zip(&lots) {
                    let sign = if r.0 == Side::Buy { 1 } else { -1 };
                    net += sign * i128::from(got);
                    surplus += sign * i128::from(got) * i128::from(r.1);
                }
                assert!(net != 0 || surplus <= best);
                if check_no_starve_kkt_cert(&w, &orders, &cert(solved.price, &lots)).is_ok() {
                    accepted.push(lots);
                }
            }
            assert_eq!(accepted, [solved.lots]);
        }
        assert!(solved_windows > 300, "{solved_windows}");
    }
}
