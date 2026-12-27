// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stateless verification of a public hall result, shared with the spends worker.
use crate::json::{Int, Num};
use panzk_unimodular_clearing::account::shared_back;
use panzk_unimodular_clearing::unimodular::{
    BasketShape, DualOrderWitness, OrderSide, TightArc, UnimodularOrder, WalrasianCertificate, verify_least_prefix_witness, verify_walrasian_certificate,
};

// --- A result of the hall ---

crate::record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Filled {
        pub sell: bool,
        pub first: u8,
        pub last: u8,
        /// Lamports a lot.
        pub limit: Num,
        pub lots: Num,
        /// Lots that a buyer gets, or that a seller keeps.
        pub fill: Num,
    }
}

crate::record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Arc {
        pub kind: u8,
        pub at: usize,
    }
}

crate::record! {
    /// A batch as a node says it was cleared.
    #[derive(Clone, Debug)]
    pub told struct Cleared {
        pub goods: usize,
        pub prices: Vec<Int>,
        pub orders: Vec<Filled>,
        pub least: Vec<Arc>,
    }
}

crate::record! {
    /// What the check found: the same number twice, once from what orders are worth and once from the prices, and what each order gains. `back`: the lots of each
    /// good of an order's bundle that nobody took and it has back.
    #[derive(Debug)]
    pub struct Checked {
        pub primal: String,
        pub dual: String,
        pub gains: Vec<String>,
        pub back: Vec<Vec<String>>,
    }
}

impl Cleared {
    /// Goods that sellers brought and nobody took, by good. The result says nothing of them: they follow from the fills, and the certificate has to hold with them.
    fn left(&self) -> Option<Vec<u64>> {
        let mut left = vec![0i128; self.goods];
        for o in &self.orders {
            let n = if o.sell { i128::from(o.lots.0) } else { 0 } - i128::from(o.fill.0);
            left.get_mut(usize::from(o.first)..=usize::from(o.last))?.iter_mut().for_each(|l| *l += n);
        }
        left.into_iter().map(|n| u64::try_from(n).ok()).collect()
    }

    /// Check that no other fills are worth more to these orders, that each has what it wants at the prices, that what nobody took has no price, and that no lower
    /// prices clear.
    pub fn check(&self) -> Result<Checked, String> {
        let k = self.goods;
        let one = |o: &Filled| {
            let shape = BasketShape::IntervalBasket { start: o.first.into(), end: o.last.into() };
            UnimodularOrder::limit(shape, if o.sell { OrderSide::Sell } else { OrderSide::Buy }, i64::try_from(o.limit.0).map_err(|_| "an amount")?, o.lots.0).map_err(|_| "An order that is none.".to_string())
        };
        let orders = self.orders.iter().map(one).collect::<Result<Vec<_>, String>>()?;
        let prices: Vec<i64> = self.prices.iter().map(|p| p.0).collect();
        if prices.len() != k || orders.iter().any(|o| o.basket.span(k).is_err()) {
            return Err("Prices of other goods.".into());
        }
        let gains = orders.iter().map(|o| o.evaluate_at_prices(&prices).map(|x| x.0)).collect::<Result<Vec<_>, _>>().map_err(|_| "Prices that are none.")?;
        let left = self.left().ok_or("More was bought than sold.")?;
        let c = WalrasianCertificate {
            prices, lot_allocations: self.orders.iter().map(|o| o.fill.0).collect(), dual_witnesses: gains.iter().map(|g| DualOrderWitness { indirect_utility: *g }).collect(),
            venue_minted_sets: 0, free_disposal: left.clone(),
        };
        let v = verify_walrasian_certificate(k, &orders, &vec![0; k], None, &c, false).map_err(|_| "The batch was not cleared as the node says.")?;
        let arc = |a: &Arc| match a.kind {
            0 => Ok(TightArc::ZeroPrice { good: a.at }),
            1 => Ok(TightArc::Disposal { good: a.at }),
            2 => Ok(TightArc::OrderExpand { order_index: a.at }),
            3 => Ok(TightArc::OrderRelease { order_index: a.at }),
            _ => Err("Not a part of a certificate.".to_string()),
        };
        let least = self.least.iter().map(arc).collect::<Result<Vec<_>, _>>()?;
        verify_least_prefix_witness(k, &orders, None, &c, &least).map_err(|_| "It is not shown that no lower prices clear this batch.")?;
        let back = shared_back(&self.orders.iter().map(|o| (o.sell, (o.first, o.last), o.lots.0, o.fill.0)).collect::<Vec<_>>(), &left, 0).ok_or("More is left over than was sold.")?;
        let text = |l: &Vec<u64>| l.iter().map(ToString::to_string).collect();
        Ok(Checked {
            primal: v.total_primal_welfare.to_string(), dual: v.lyapunov_dual_potential.to_string(), gains: gains.iter().map(ToString::to_string).collect(), back: back.iter().map(text).collect(),
        })
    }
}
