// SPDX-License-Identifier: AGPL-3.0-or-later
//! Certificates of an auction cleared in the open. Whoever holds one sees every order. The private
//! auction is the parent module's: its proof shows the clearing and not the book.
//!
//! Lean `Dsig.DarkCoord.DarkFbaSound.checkDarkFbaCert_sound` is about the checks of
//! [`DarkFbaClearingCert::verify`].

use dsig_certs::lrat_farkas::Inequality;
use sha2::{Digest as _, Sha256};

use super::{HistogramScan, K, Order, histogram, scan_histogram};

/// Orders a certificate holds at most.
pub const MAX_CERT_ORDERS: usize = 2000;
/// Domain tag of [`compute_book_root`].
pub const BOOK_DOMAIN: &[u8] = b"dreggference/fba/book/v1";
/// Domain tag of [`compute_fill_root`].
pub const FILL_DOMAIN: &[u8] = b"dreggference/fba/fills/v1";
/// The payment tick of a batch that trades nothing.
pub const EMPTY_TICK: u8 = K as u8;
const DARK_FBA_CERT_MAGIC: &[u8; 4] = b"DFB1";
/// Why a clearing certificate is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DarkFbaError {
    InvalidBatchSize,
    InvalidOrder { slot: usize },
    InvalidPrice { price: u8, dual: u8 },
    FillExceedsQuantity { slot: usize, fill: u16, quantity: u16 },
    UnbalancedFills { buy_filled: u32, sell_filled: u32 },
    IndividualRationalityViolation { slot: usize },
    ComplementarySlacknessViolation { slot: usize },
    MarginalPriorityViolation { slot: usize },
    NonOptimalClearing {
        claimed_price: u8,
        claimed_dual: u8,
        claimed_volume: u32,
    },
    SurplusDualityGap { realized: u64, dual_bound: u64 },
    BookRootMismatch,
    FillRootMismatch,
    Encoding,
}

/// The commitment to a frozen, salted book:
/// `SHA256("dreggference/fba/book/v1" || batch_address || (n as u16).to_le_bytes() || salt || packed_orders)`.
pub fn compute_book_root(
    batch_address: &[u8; 32],
    n: u16,
    salt: &[u8; 32],
    packed_orders: &[u8],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(BOOK_DOMAIN);
    h.update(batch_address);
    h.update(n.to_le_bytes());
    h.update(salt);
    h.update(packed_orders);
    h.finalize().into()
}

/// The commitment to the settled fills:
/// `SHA256("dreggference/fba/fills/v1" || batch_address || book_root || price || dual || volume_le || packed_fills)`.
pub fn compute_fill_root(
    batch_address: &[u8; 32],
    book_root: &[u8; 32],
    price: u8,
    dual: u8,
    volume: u32,
    packed_fills: &[u8],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(FILL_DOMAIN);
    h.update(batch_address);
    h.update(book_root);
    h.update([price, dual]);
    h.update(volume.to_le_bytes());
    h.update(packed_fills);
    h.finalize().into()
}

/// A cleared uniform-price batch auction with the book in the open: the orders, the fills, and the
/// dual price that shows no other fills reach more surplus.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkFbaClearingCert {
    /// The address of the batch, bound into `book_root` and `fill_root`.
    pub batch_address: [u8; 32],
    /// 32-byte salt prepended to the frozen order book before committing `book_root`.
    pub salt: [u8; 32],
    /// Frozen limit orders in admission order (3 bytes per order on the wire).
    pub orders: Vec<Order>,
    /// Cleared fill quantities `f_i in [0, Q_i]` in admission order (2 bytes per order).
    pub fills: Vec<u16>,
    /// Uniform payment tick `p*` (lowest maximum-volume tick, or `64` when `volume == 0`).
    pub price: u8,
    /// Canonical Farkas / LP dual price `d* in 0..64` (first tick where cumulative supply
    /// covers strictly higher demand). Compresses the `2N`-vector of box multipliers into 1 byte.
    pub dual: u8,
    /// Exact cleared volume `V* = sum_{buy} f_i = sum_{sell} f_i = max_t min(supply(t), demand(t))`.
    pub volume: u32,
    /// Exact realized trade surplus `sum_{buy} tick_i * f_i - sum_{sell} tick_i * f_i`, equal to
    /// the closed-form Farkas dual upper bound `sum_i lambda_i(d*) * Q_i`.
    pub surplus: u64,
    /// [`compute_book_root`] of the orders.
    pub book_root: [u8; 32],
    /// [`compute_fill_root`] of the fills.
    pub fill_root: [u8; 32],
}

impl DarkFbaClearingCert {
    /// Non-negative dual upper-bound multiplier `lambda_i >= 0` for `f_i <= Q_i` at dual `d`.
    #[inline]
    pub fn dual_lambda(dual: u8, order: Order) -> u64 {
        if order.buy {
            u64::from(order.tick.saturating_sub(dual))
        } else {
            u64::from(dual.saturating_sub(order.tick))
        }
    }

    /// Non-negative dual lower-bound multiplier `mu_i >= 0` for `-f_i <= 0` at dual `d`.
    #[inline]
    pub fn dual_mu(dual: u8, order: Order) -> u64 {
        if order.buy {
            u64::from(dual.saturating_sub(order.tick))
        } else {
            u64::from(order.tick.saturating_sub(dual))
        }
    }

    /// Dual LP upper bound `D(d) = sum_i lambda_i(d) * Q_i`.
    pub fn dual_upper_bound(dual: u8, orders: &[Order]) -> u64 {
        orders
            .iter()
            .map(|&o| Self::dual_lambda(dual, o) * u64::from(o.quantity))
            .sum()
    }

    /// Realized signed primal surplus `sum_{buy} tick_i * f_i - sum_{sell} tick_i * f_i`.
    pub fn realized_surplus(orders: &[Order], fills: &[u16]) -> i128 {
        orders
            .iter()
            .zip(fills)
            .map(|(o, &f)| {
                let term = i128::from(o.tick) * i128::from(f);
                if o.buy { term } else { -term }
            })
            .sum()
    }

    /// Clears a book: the lowest tick of maximum volume, strictly better orders filled whole, and
    /// orders at the crossing tick in slot order.
    pub fn clear(batch_address: [u8; 32], salt: [u8; 32], orders: Vec<Order>) -> Result<Self, DarkFbaError> {
        if orders.is_empty() || orders.len() > MAX_CERT_ORDERS {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        if let Some(slot) = orders.iter().position(|o| usize::from(o.tick) >= K) {
            return Err(DarkFbaError::InvalidOrder { slot });
        }
        let (bids, asks) = histogram(&orders);
        let HistogramScan { volume, first_best, first_cross } = scan_histogram(&bids, &asks);
        let volume = u32::try_from(volume).map_err(|_| DarkFbaError::InvalidBatchSize)?;
        let mut fills = vec![0u16; orders.len()];
        let mut rem = [volume; 2];
        for (fill, o) in fills.iter_mut().zip(&orders) {
            if o.tick != first_cross && (o.tick > first_cross) == o.buy {
                *fill = o.quantity;
                rem[usize::from(o.buy)] -= u32::from(o.quantity);
            }
        }
        for (fill, o) in fills.iter_mut().zip(&orders) {
            if o.tick == first_cross {
                let side = &mut rem[usize::from(o.buy)];
                *fill = (*side).min(u32::from(o.quantity)) as u16;
                *side -= u32::from(*fill);
            }
        }
        Self::from_cleared_book(batch_address, salt, orders, fills, first_best, first_cross, volume)
    }

    /// A certificate for given fills, if they are the optimal ones.
    pub fn from_cleared_book(
        batch_address: [u8; 32],
        salt: [u8; 32],
        orders: Vec<Order>,
        fills: Vec<u16>,
        price: u8,
        dual: u8,
        volume: u32,
    ) -> Result<Self, DarkFbaError> {
        let n = orders.len();
        if n == 0 || n > MAX_CERT_ORDERS || fills.len() != n {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        let mut packed_orders = Vec::with_capacity(3 * n);
        for (slot, &o) in orders.iter().enumerate() {
            let b = o
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            packed_orders.extend_from_slice(&b);
        }
        let mut packed_fills = Vec::with_capacity(2 * n);
        for &f in &fills {
            packed_fills.extend_from_slice(&f.to_le_bytes());
        }
        let book_root = compute_book_root(&batch_address, n as u16, &salt, &packed_orders);
        let fill_root = compute_fill_root(
            &batch_address,
            &book_root,
            price,
            dual,
            volume,
            &packed_fills,
        );
        let realized = Self::realized_surplus(&orders, &fills);
        let surplus = u64::try_from(realized).map_err(|_| DarkFbaError::SurplusDualityGap {
            realized: 0,
            dual_bound: Self::dual_upper_bound(dual, &orders),
        })?;
        let cert = Self {
            batch_address,
            salt,
            orders,
            fills,
            price,
            dual,
            volume,
            surplus,
            book_root,
            fill_root,
        };
        cert.verify()?;
        Ok(cert)
    }

    /// Verify all primal-dual / Farkas optimality, individual rationality, volume conservation,
    /// marginal slot-priority, and SHA-256 wire commitment invariants.
    pub fn verify(&self) -> Result<(), DarkFbaError> {
        let n = self.orders.len();
        if n == 0 || n > MAX_CERT_ORDERS || self.fills.len() != n {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        if self.price > EMPTY_TICK || self.dual >= EMPTY_TICK {
            return Err(DarkFbaError::InvalidPrice {
                price: self.price,
                dual: self.dual,
            });
        }

        let mut filled = [0u32; 2];
        let mut marginal_closed = [false; 2];
        let mut packed_orders = Vec::with_capacity(3 * n);
        let mut packed_fills = Vec::with_capacity(2 * n);

        for (slot, (&order, &fill)) in self.orders.iter().zip(&self.fills).enumerate() {
            let wire = order
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            packed_orders.extend_from_slice(&wire);
            packed_fills.extend_from_slice(&fill.to_le_bytes());
            if fill > order.quantity {
                return Err(DarkFbaError::FillExceedsQuantity {
                    slot,
                    fill,
                    quantity: order.quantity,
                });
            }
            let side = usize::from(order.buy);
            filled[side] += u32::from(fill);

            // (ii) Individual rationality at uniform clearing price `p*`.
            if fill != 0
                && (self.price == EMPTY_TICK
                    || (order.buy && order.tick < self.price)
                    || (!order.buy && order.tick > self.price))
            {
                return Err(DarkFbaError::IndividualRationalityViolation { slot });
            }

            // (iii) Complementary slackness at Farkas dual `d*` + marginal slot-priority.
            if order.tick == self.dual {
                if marginal_closed[side] && fill != 0 {
                    return Err(DarkFbaError::MarginalPriorityViolation { slot });
                }
                marginal_closed[side] |= fill < order.quantity;
            } else {
                let expected = if (order.tick > self.dual) == order.buy {
                    order.quantity
                } else {
                    0
                };
                if fill != expected {
                    return Err(DarkFbaError::ComplementarySlacknessViolation { slot });
                }
            }
        }

        // (i) Exact volume conservation: sum buy_fills == sum sell_fills.
        if filled[0] != filled[1] {
            return Err(DarkFbaError::UnbalancedFills {
                buy_filled: filled[1],
                sell_filled: filled[0],
            });
        }

        // Clearing tick & volume optimality (ties-low max volume, lowest dual crossing).
        let (bids, asks) = histogram(&self.orders);
        let scan = scan_histogram(&bids, &asks);
        if scan.first_best != self.price
            || scan.first_cross != self.dual
            || scan.volume != u64::from(filled[0])
            || scan.volume != u64::from(self.volume)
        {
            return Err(DarkFbaError::NonOptimalClearing {
                claimed_price: self.price,
                claimed_dual: self.dual,
                claimed_volume: self.volume,
            });
        }

        // Exact strong duality: realized primal surplus == closed-form Farkas dual bound.
        let dual_bound = Self::dual_upper_bound(self.dual, &self.orders);
        let realized_signed = Self::realized_surplus(&self.orders, &self.fills);
        let realized = u64::try_from(realized_signed).map_err(|_| DarkFbaError::SurplusDualityGap {
            realized: 0,
            dual_bound,
        })?;
        if realized != dual_bound || realized != self.surplus {
            return Err(DarkFbaError::SurplusDualityGap {
                realized,
                dual_bound,
            });
        }

        let expected_book = compute_book_root(
            &self.batch_address,
            n as u16,
            &self.salt,
            &packed_orders,
        );
        if expected_book != self.book_root {
            return Err(DarkFbaError::BookRootMismatch);
        }
        let expected_fill = compute_fill_root(
            &self.batch_address,
            &self.book_root,
            self.price,
            self.dual,
            self.volume,
            &packed_fills,
        );
        if expected_fill != self.fill_root {
            return Err(DarkFbaError::FillRootMismatch);
        }
        Ok(())
    }

    /// Materialize the exact integer Farkas infeasibility proof (`rows`, `multipliers`) showing
    /// that NO rational (or integer) feasible fill vector `f in [0, Q]` with balanced buys/sells
    /// can achieve strictly greater surplus `>= surplus + 1`.
    pub fn farkas_unsat_proof(&self) -> (Vec<Inequality>, Vec<i128>) {
        let n = self.orders.len();
        let mut rows = Vec::with_capacity(2 * n + 3);
        let mut mults = Vec::with_capacity(2 * n + 3);
        // Box upper bounds: f_i <= Q_i with multiplier lambda_i >= 0.
        for (i, &o) in self.orders.iter().enumerate() {
            let mut coeff = vec![0i128; n];
            coeff[i] = 1;
            rows.push(Inequality {
                coeff,
                bound: i128::from(o.quantity),
            });
            mults.push(i128::from(Self::dual_lambda(self.dual, o)));
        }
        // Box lower bounds: -f_i <= 0 with multiplier mu_i >= 0.
        for (i, &o) in self.orders.iter().enumerate() {
            let mut coeff = vec![0i128; n];
            coeff[i] = -1;
            rows.push(Inequality { coeff, bound: 0 });
            mults.push(i128::from(Self::dual_mu(self.dual, o)));
        }
        // Volume conservation: sum_buy f_i - sum_sell f_i <= 0 (multiplier d* >= 0).
        let bal_pos: Vec<i128> = self
            .orders
            .iter()
            .map(|o| if o.buy { 1 } else { -1 })
            .collect();
        let bal_neg: Vec<i128> = bal_pos.iter().map(|&c| -c).collect();
        rows.push(Inequality {
            coeff: bal_pos,
            bound: 0,
        });
        mults.push(i128::from(self.dual));
        rows.push(Inequality {
            coeff: bal_neg,
            bound: 0,
        });
        mults.push(0);
        // Strict-improvement cutoff: -Surplus(f) <= -(surplus + 1) (multiplier 1).
        let neg_surplus: Vec<i128> = self
            .orders
            .iter()
            .map(|o| {
                let t = i128::from(o.tick);
                if o.buy { -t } else { t }
            })
            .collect();
        rows.push(Inequality {
            coeff: neg_surplus,
            bound: -(i128::from(self.surplus) + 1),
        });
        mults.push(1);
        (rows, mults)
    }

    /// Check the same Farkas combination as `farkas_unsat_proof` in one
    /// pass. Every column has just two box terms, one signed balance term
    /// and one signed objective term. Only the upper box and cutoff rows
    /// contribute to the bound. Multipliers are nonnegative by construction.
    pub fn verify_farkas_unsat(&self) -> bool {
        let mut bound = -(i128::from(self.surplus) + 1);
        for &order in &self.orders {
            let lambda = i128::from(Self::dual_lambda(self.dual, order));
            let mu = i128::from(Self::dual_mu(self.dual, order));
            let signed = i128::from(self.dual) - i128::from(order.tick);
            if lambda - mu + (if order.buy { signed } else { -signed }) != 0 {
                return false;
            }
            // Lambda is at most 255 and quantities are u16. Even usize::MAX
            // entries on a 64-bit host fit well inside the i128 accumulator.
            bound += lambda * i128::from(order.quantity);
        }
        bound < 0
    }

    /// Compact archival binary encoding (`148 + 5 * N` bytes).
    pub fn to_bytes(&self) -> Result<Vec<u8>, DarkFbaError> {
        let n = u16::try_from(self.orders.len()).map_err(|_| DarkFbaError::InvalidBatchSize)?;
        let mut out = Vec::with_capacity(148 + 5 * self.orders.len());
        out.extend_from_slice(DARK_FBA_CERT_MAGIC);
        out.extend_from_slice(&self.batch_address);
        out.extend_from_slice(&self.salt);
        out.extend_from_slice(&n.to_le_bytes());
        out.push(self.price);
        out.push(self.dual);
        out.extend_from_slice(&self.volume.to_le_bytes());
        out.extend_from_slice(&self.surplus.to_le_bytes());
        out.extend_from_slice(&self.book_root);
        out.extend_from_slice(&self.fill_root);
        for (slot, &o) in self.orders.iter().enumerate() {
            let wire = o
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            out.extend_from_slice(&wire);
        }
        for &f in &self.fills {
            out.extend_from_slice(&f.to_le_bytes());
        }
        Ok(out)
    }

    /// Decode a compact archival `DarkFbaClearingCert` and verify all invariants.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DarkFbaError> {
        if bytes.len() < 148 || &bytes[0..4] != DARK_FBA_CERT_MAGIC {
            return Err(DarkFbaError::Encoding);
        }
        let mut batch_address = [0u8; 32];
        batch_address.copy_from_slice(&bytes[4..36]);
        let mut salt = [0u8; 32];
        salt.copy_from_slice(&bytes[36..68]);
        let n = u16::from_le_bytes([bytes[68], bytes[69]]) as usize;
        if n == 0 || n > MAX_CERT_ORDERS || bytes.len() != 148 + 5 * n {
            return Err(DarkFbaError::Encoding);
        }
        let price = bytes[70];
        let dual = bytes[71];
        let volume = u32::from_le_bytes(bytes[72..76].try_into().expect("4 bytes"));
        let surplus = u64::from_le_bytes(bytes[76..84].try_into().expect("8 bytes"));
        let mut book_root = [0u8; 32];
        book_root.copy_from_slice(&bytes[84..116]);
        let mut fill_root = [0u8; 32];
        fill_root.copy_from_slice(&bytes[116..148]);
        let orders_slice = &bytes[148..148 + 3 * n];
        let fills_slice = &bytes[148 + 3 * n..];
        let mut orders = Vec::with_capacity(n);
        for (slot, chunk) in orders_slice.chunks_exact(3).enumerate() {
            let o = Order::from_wire_bytes([chunk[0], chunk[1], chunk[2]])
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            orders.push(o);
        }
        let fills: Vec<u16> = fills_slice
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        let cert = Self {
            batch_address,
            salt,
            orders,
            fills,
            price,
            dual,
            volume,
            surplus,
            book_root,
            fill_root,
        };
        cert.verify()?;
        Ok(cert)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fill_bytes(fills: &[u16]) -> Vec<u8> {
        fills.iter().flat_map(|f| f.to_le_bytes()).collect()
    }

    fn sample_book(n: usize) -> Vec<Order> {
        (0..n)
            .map(|i| Order {
                buy: i % 2 == 0,
                tick: ((i * 19 + 7) % K) as u8,
                quantity: (1 + (i * 13 + 3) % 47) as u16,
            })
            .collect()
    }

    #[test]
    fn funded_payout_and_expiry() {
        use crate::dark_fba::funded::*;
        let bid = Order { buy: true, tick: 5, quantity: 1 };
        let orders = [Order { buy: false, tick: 2, quantity: 1 }, bid, bid];
        let address = [0x42; 32];
        let salt = [0xa5; 32];
        let terms = Terms { lot: 10, base: 100, step: 5 };
        let locks = [0u8, 1, 2].map(|i| FundedOrder {
            order: orders[i as usize],
            held: Holdings {
                key: [i + 1; 32],
                owner: [i + 10; 32],
                goods: if i == 0 { 10 } else { 0 },
                quote: if i == 0 { 0 } else { 125 },
            },
            expiry: 8,
        });
        let freeze = |items: &[FundedOrder]| FundedBatch::freeze(address, salt, terms, items);
        let mut batch = freeze(&locks).unwrap();
        let cert = DarkFbaClearingCert::clear(address, salt, orders.to_vec()).unwrap();
        assert_eq!((cert.price, cert.dual), (2, 5));
        assert_eq!(cert.fills, [1, 1, 0]);
        let mut short = locks;
        short[1].held.quote -= 1;
        assert!(matches!(freeze(&short), Err(FundingError::WrongReserve)));
        assert!(matches!(freeze(&[locks[1]; 2]), Err(FundingError::DuplicateKey)));
        let mut edited = cert.clone();
        edited.fills.swap(1, 2);
        assert!(matches!(batch.settle(&edited, 7), Err(FundingError::InvalidCertificate(_))));
        assert_eq!(batch.recover(2, 7), Err(FundingError::StillLive));
        let issued = batch.settle(&cert, 7).unwrap();
        assert_eq!(issued, [
            Holdings { goods: 0, quote: 110, ..locks[0].held },
            Holdings { goods: 10, quote: 15, ..locks[1].held },
            locks[2].held,
        ]);
        assert_eq!(batch.settle(&cert, 7), Err(FundingError::SpentOrMissing));
        assert_eq!(batch.recover(1, 8), Err(FundingError::SpentOrMissing));

        let mut expired = freeze(&locks).unwrap();
        assert_eq!(expired.settle(&cert, 8), Err(FundingError::Expired));
        for (i, lock) in locks.iter().enumerate() {
            assert_eq!(expired.recover(i, 8), Ok(lock.held));
            assert_eq!(expired.recover(i, 8), Err(FundingError::SpentOrMissing));
        }
    }

    #[test]
    fn clears_16_64_and_256_orders_with_a_farkas_proof() {
        let batch_addr = [0x42u8; 32];
        let salt = [0xA5u8; 32];
        for &n in &[16usize, 64, 256] {
            let orders = sample_book(n);
            let cert = &DarkFbaClearingCert::clear(batch_addr, salt, orders.clone()).unwrap();
            assert_eq!(cert.orders, orders, "N={n} orders");
            cert.verify().unwrap();
            assert!(cert.verify_farkas_unsat(), "N={n} Farkas UNSAT lock");
            for (dual, surplus) in [(cert.dual, cert.surplus), (0, 0), (255, 0), (cert.dual, 1)] {
                let mut trial = (*cert).clone();
                trial.dual = dual;
                trial.surplus = surplus;
                let (rows, weights) = trial.farkas_unsat_proof();
                assert_eq!(trial.verify_farkas_unsat(), dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &weights));
            }

            let raw = cert.to_bytes().unwrap();
            assert_eq!(raw.len(), 148 + 5 * n);
            let decoded = DarkFbaClearingCert::from_bytes(&raw).unwrap();
            assert_eq!(&decoded, cert);
        }
    }

    #[test]
    fn rejects_mev_underfill_of_in_the_money_order() {
        // Crossed book with strictly in-the-money buy (tick 50) and sell (tick 10),
        // plus marginal orders at tick 30.
        let orders = vec![
            Order { buy: true, tick: 50, quantity: 10 },
            Order { buy: true, tick: 30, quantity: 5 },
            Order { buy: false, tick: 10, quantity: 10 },
            Order { buy: false, tick: 30, quantity: 5 },
        ];
        let honest = DarkFbaClearingCert::clear([0x33; 32], [0x44; 32], orders).unwrap();
        assert_eq!(honest.volume, 15);
        assert_eq!(honest.fills, vec![10, 5, 10, 5]);
        assert!(honest.verify_farkas_unsat());

        // MEV attack: underfill the strictly in-the-money buy (slot 0: 10 -> 9) and matching
        // sell (slot 2: 10 -> 9) to skim surplus, keeping fills balanced and individually rational.
        let mut forged = honest.clone();
        forged.fills[0] = 9;
        forged.fills[2] = 9;
        forged.volume = 14;
        forged.surplus = DarkFbaClearingCert::realized_surplus(&forged.orders, &forged.fills) as u64;
        forged.fill_root = compute_fill_root(
            &forged.batch_address,
            &forged.book_root,
            forged.price,
            forged.dual,
            forged.volume,
            &fill_bytes(&forged.fills),
        );
        assert!(
            forged.surplus < DarkFbaClearingCert::dual_upper_bound(forged.dual, &forged.orders),
            "MEV underfill creates strict positive duality gap"
        );
        assert_eq!(
            forged.verify(),
            Err(DarkFbaError::ComplementarySlacknessViolation { slot: 0 })
        );

        // MEV attack on strictly in-the-money sell (slot 2: 10 -> 9) while shifting buy fill to marginal slot.
        let mut forged_sell = honest.clone();
        forged_sell.fills[2] = 9;
        forged_sell.fills[1] = 4;
        forged_sell.volume = 14;
        forged_sell.surplus =
            DarkFbaClearingCert::realized_surplus(&forged_sell.orders, &forged_sell.fills) as u64;
        forged_sell.fill_root = compute_fill_root(
            &forged_sell.batch_address,
            &forged_sell.book_root,
            forged_sell.price,
            forged_sell.dual,
            forged_sell.volume,
            &fill_bytes(&forged_sell.fills),
        );
        assert_eq!(
            forged_sell.verify(),
            Err(DarkFbaError::ComplementarySlacknessViolation { slot: 2 })
        );
    }

    #[test]
    fn rejects_unbalanced_fills() {
        let orders = vec![
            Order { buy: true, tick: 40, quantity: 10 },
            Order { buy: true, tick: 25, quantity: 8 },
            Order { buy: false, tick: 15, quantity: 10 },
            Order { buy: false, tick: 25, quantity: 6 },
        ];
        let honest = DarkFbaClearingCert::clear([0x55; 32], [0x66; 32], orders).unwrap();
        assert_eq!(honest.dual, 25);
        assert_eq!(honest.volume, 16);
        assert_eq!(honest.fills, vec![10, 6, 10, 6]);

        // Unbalanced buy > sell (inflate marginal buy fill from 6 -> 7, keeping 0 <= f <= Q and IR).
        let mut more_buys = honest.clone();
        more_buys.fills[1] = 7;
        more_buys.fill_root = compute_fill_root(
            &more_buys.batch_address,
            &more_buys.book_root,
            more_buys.price,
            more_buys.dual,
            more_buys.volume,
            &fill_bytes(&more_buys.fills),
        );
        assert_eq!(
            more_buys.verify(),
            Err(DarkFbaError::UnbalancedFills {
                buy_filled: 17,
                sell_filled: 16,
            })
        );

        // Unbalanced sell > buy (deflate marginal buy fill from 6 -> 5).
        let mut more_sells = honest.clone();
        more_sells.fills[1] = 5;
        more_sells.fill_root = compute_fill_root(
            &more_sells.batch_address,
            &more_sells.book_root,
            more_sells.price,
            more_sells.dual,
            more_sells.volume,
            &fill_bytes(&more_sells.fills),
        );
        assert_eq!(
            more_sells.verify(),
            Err(DarkFbaError::UnbalancedFills {
                buy_filled: 15,
                sell_filled: 16,
            })
        );
    }

    #[test]
    fn rejects_individual_rationality_marginal_priority_and_root_forgeries() {
        // Two marginal sells at tick 20 competing for remaining buy volume 3.
        let orders = vec![
            Order { buy: true, tick: 20, quantity: 3 },
            Order { buy: false, tick: 20, quantity: 2 },
            Order { buy: false, tick: 20, quantity: 2 },
        ];
        let honest = DarkFbaClearingCert::clear([0x77; 32], [0x88; 32], orders).unwrap();
        assert_eq!(honest.fills, vec![3, 2, 1]);

        // Marginal slot-priority violation: give slot 1 fill=1 and slot 2 fill=2.
        let mut bad_prio = honest.clone();
        bad_prio.fills = vec![3, 1, 2];
        assert_eq!(
            bad_prio.verify(),
            Err(DarkFbaError::MarginalPriorityViolation { slot: 2 })
        );

        // Individual rationality violation: bump uniform payment price above buyer limit (20 -> 21).
        let mut bad_ir = honest.clone();
        bad_ir.price = 21;
        assert_eq!(
            bad_ir.verify(),
            Err(DarkFbaError::IndividualRationalityViolation { slot: 0 })
        );

        // Forged book_root & fill_root & truncated encoding.
        let mut bad_book = honest.clone();
        bad_book.book_root[0] ^= 1;
        assert_eq!(bad_book.verify(), Err(DarkFbaError::BookRootMismatch));

        let mut bad_fill = honest.clone();
        bad_fill.fill_root[31] ^= 1;
        assert_eq!(bad_fill.verify(), Err(DarkFbaError::FillRootMismatch));

        let mut raw = honest.to_bytes().unwrap();
        raw.pop();
        assert_eq!(DarkFbaClearingCert::from_bytes(&raw), Err(DarkFbaError::Encoding));
    }

    #[test]
    fn wire_limits_one_sided_books_and_maximum_surplus() {
        let bid = Order { buy: true, tick: 63, quantity: u16::MAX };
        let ask = Order { buy: false, tick: 0, quantity: u16::MAX };
        let pad = Order { buy: false, tick: 0, quantity: 0 };
        let cert = |orders, fills, price, dual, volume| {
            DarkFbaClearingCert::from_cleared_book([1; 32], [2; 32], orders, fills, price, dual, volume)
        };
        assert_eq!(cert(vec![], vec![], 64, 0, 0), Err(DarkFbaError::InvalidBatchSize));
        for (order, dual) in [(bid, 63), (ask, 0), (pad, 0)] {
            assert!(cert(vec![order], vec![0], 64, dual, 0).unwrap().verify_farkas_unsat());
        }
        assert!(Order { tick: 64, ..bid }.to_wire_bytes().is_err());
        assert!(Order::from_wire_bytes([1, 0, 0x80]).is_err());
        assert!(Order::from_wire_bytes([0, 0, 0x40]).is_err());
        let n = MAX_CERT_ORDERS;
        let orders = [vec![bid; n / 2], vec![ask; n / 2]].concat();
        let volume = (n / 2) as u32 * u32::from(u16::MAX);
        let max_book = cert(orders, vec![u16::MAX; n], 0, 0, volume).unwrap();
        assert_eq!(max_book.surplus, u64::from(volume) * 63);
    }

    #[test]
    fn handles_no_trade_and_zero_quantity_padding_orders() {
        let orders = vec![
            Order { buy: true, tick: 10, quantity: 5 },
            Order { buy: false, tick: 20, quantity: 7 },
            Order { buy: false, tick: 0, quantity: 0 },
            Order { buy: true, tick: 12, quantity: 3 },
        ];
        let cert = DarkFbaClearingCert::clear([0x99; 32], [0xAA; 32], orders).unwrap();
        assert_eq!(cert.price, EMPTY_TICK);
        assert_eq!(cert.volume, 0);
        assert_eq!(cert.surplus, 0);
        assert_eq!(cert.fills, vec![0, 0, 0, 0]);
        cert.verify().unwrap();
        assert!(cert.verify_farkas_unsat());
    }
}
