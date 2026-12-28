// SPDX-License-Identifier: AGPL-3.0-or-later
//! The signer derives the funding account from its two signed rows. Only a
//! positive, fee-free receipt can use an already existing escrow directly.
use super::*;

choice! {
    #[derive(Clone, Debug)]
    pub enum Margin {
        Fund { escrow: H32, system: H32, shape: H32, payer: H32, claimant: H32, markets: [H32; 2], coef: [[Int; 2]; 2] },
        Receive { escrow: H32, markets: Option<[H32; 2]> },
    }
}

impl Margin {
    pub(super) fn escrow(&self) -> H32 {
        match self { Self::Fund { escrow, .. } | Self::Receive { escrow, .. } => *escrow }
    }

    // Bind the salt as well as the home. For a receipt the two accounts
    // following the escrow are present only on the first release.
    pub(super) fn shown(&self, salt: H32) -> Vec<u8> {
        let mut out = [&self.escrow().0[..], &salt.0].concat();
        match self {
            Self::Fund { payer, claimant, markets, coef, system, shape, .. } => {
                for k in [payer, claimant, system, shape, &markets[0], &markets[1]] { out.extend(k.0); }
                for n in coef.iter().flatten() { out.extend(n.0.to_le_bytes()); }
            }
            Self::Receive { markets, .. } => for k in markets.iter().flatten() { out.extend(k.0); },
        }
        out
    }

    pub(super) fn check(&self, u: &Update) -> Result<(), String> {
        let bad = "Invalid portfolio payment";
        let home = self.escrow();
        if u.lamports.0 == 0 || u.lamports.0.checked_add(u.fee.0).is_none_or(|n| n >= 1 << 62)
            || u.max_fee != Some(u.fee) || u.until.0 == 0 || home.0 == [0; 32] || u.salt.0 == [0; 32]
            || u.commitment.0 != wide(&step::PLAIN) {
            return Err(bad.into());
        }
        let markets = match self {
            Self::Fund { payer, claimant, markets, coef, system, shape, .. } => {
                if payer == claimant || [payer, claimant].iter().any(|k| k.0 == [0; 32] || **k == home || markets.contains(k))
                    || shape.0 == [0; 32] || system.0 == [0; 32] || coef.iter().any(|row| row.iter().all(|n| n.0 == 0)) {
                    return Err(bad.into());
                }
                // step/margin_plan.rs Escrow::new, non-prompt. Signed i64
                // coefficients occupy their two's-complement u64 words.
                let h = |a, b| compress(&a, &b);
                let mut scope = h([0x4d5247504f533031, 2, u.lamports.0, 0], short(&u.salt.0));
                scope = h(h(scope, short(&claimant.0)), short(&payer.0));
                for (market, row) in markets.iter().zip(coef) {
                    scope = h(h(scope, short(&market.0)), [2, 0, 0, 0]);
                    for (j, c) in row.iter().enumerate() { scope = h(scope, [j as u64, c.0 as u64, 0, 0]); }
                }
                let terms = h(short(&system.0), scope);
                let mut vk = h(h([23, 0, 0, 0], chain(&[short(&shape.0)])), terms);
                for _ in 0..10 { vk = h(vk, [19, 0, 0, 0]); }
                if step::home_of(&vk, None, &h(terms, [0; 4]), 0) != short(&home.0) {
                    return Err("Portfolio terms do not match the escrow".into());
                }
                Some(markets)
            }
            Self::Receive { markets, .. } => {
                if u.fee.0 != 0 { return Err(bad.into()); }
                markets.as_ref()
            }
        };
        if let Some([a, b]) = markets {
            if a == b || a.0 == [0; 32] || b.0 == [0; 32] || *a == home || *b == home { return Err(bad.into()); }
        }
        Ok(())
    }

    pub(super) fn effects(&self, me: &Account, n: String, fee: Effect) -> (&'static str, Vec<Effect>) {
        let at = |k: H32| account(&solana_key(&k.0), &me.public_key.0);
        let escrow = info("Escrow", at(self.escrow()));
        match self {
            Self::Fund { claimant, payer, markets, coef, .. } => (
                "Fund a two-market portfolio",
                vec![
                    effect(Level::Pay, "Locks", n), fee, escrow,
                    info("Claimant", at(*claimant)), info("Refund to", at(*payer)),
                    info("Market A", at(markets[0])), info("Units below / at or above", format!("{} / {}", coef[0][0].0, coef[0][1].0)),
                    info("Market B", at(markets[1])), info("Units below / at or above", format!("{} / {}", coef[1][0].0, coef[1][1].0)),
                    warn("Public position", "Negative units pay the claimant after offsets. Either market can fail. Both outcomes are needed for release."),
                ],
            ),
            Self::Receive { .. } => ("Receive a portfolio payment", vec![effect(Level::Receive, "Receives", n), escrow]),
        }
    }

    pub(super) fn leg(&self, here: [u8; 32], amount: i64) -> Result<(Vec<Root>, i64), String> {
        let mut keys = vec![short(&self.escrow().0)];
        let cash = match self {
            Self::Fund { payer, .. } => {
                if payer.0 != here { return Err("The refund account must be this wallet".into()); }
                -amount
            }
            Self::Receive { markets, .. } => {
                keys.extend(markets.iter().flatten().map(|k| short(&k.0)));
                amount
            }
        };
        let at = short(&here);
        if keys.contains(&at) { return Err("Overlapping portfolio accounts".into()); }
        keys.push(at);
        Ok((keys, cash))
    }
}
