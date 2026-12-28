// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

/// What the faucet pays at once, of what the genesis gives it: 5 SOL, and 1,000 of a token of six decimals.
const FAUCET_PAYS: [u64; 2] = [5_000_000_000, 1_000_000_000];

/// The accounts and keys of the public pool and the shielded account.
#[derive(Clone, Debug)]
pub struct PoolEnv {
    pub amm: PoolKey,
    pub shielded: ShieldedKey,
    /// Their addresses, and the ledger's keys of them.
    pub pool: Root,
    pub notes: Root,
    pub notes_address: [u8; 32],
    pub faucet: [u8; 32],
    /// What the faucet pays at once: lamports, and the token.
    pub pays: [u64; 2],
    /// The prices of the pool's flow curve.
    pub ladder: FlowLadder,
    pub flow_key: Option<FlowEpochKey>,
    /// Owner of each (unit-weight) Flow share, in genesis roster order.
    pub flow_seating: Option<crate::slots::Seating>,
    /// The members' keys by which their shares of a sum are checked, where the manifest has them.
    pub flow_checks: Option<panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys>,
    /// True when flow clearing runs the `(t, N)` zero-depth-leak clamped price-only MPC instead of full 256-tick `flow_shares_hex`.
    pub zero_leak_clearing: bool,
    /// The pool of the accounts under one-time keys, where L1 checks proofs.
    pub proved: Option<ProvedPoolEnv>,
}

/// A pool whose account's key names the shape of the proofs of its orders ([`fission_child`]). Whoever proves a batch takes that proof in, with one of the orders' legs ([`crate::core::prove_span`]), and L1 checks the one
/// that comes of it. Its orders are signed with one-time keys, which that proof reads.
#[derive(Clone, Copy, Debug)]
pub struct ProvedPoolEnv {
    pub key: PoolKey,
    pub shape: Root,
    pub at: Root,
    pub begins: Pool,
}

impl ProvedPoolEnv {
    pub fn vk(&self) -> Root {
        fission_child::key_of(&self.key, self.shape).vk()
    }
}

impl PoolEnv {
    pub(crate) fn proved_of(g: &GenesisPoolConfig) -> Result<Option<ProvedPoolEnv>, String> {
        let Some(p) = &g.proved else { return Ok(None) };
        let terms = Terms { fee: Rate { parts: g.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        Ok(Some(ProvedPoolEnv {
            key: PoolKey { terms, asset: g.usd_asset },
            shape: dsig_solana_wire::claim_run::dg(&decode_hex_exact::<32>("shape_hex", &p.shape_hex)?),
            at: key_of(&decode_hex_exact("address_hex", &p.address_hex)?),
            begins: Pool { lamports: p.lamports, tokens: p.tokens, fees: 0, withheld: 0 },
        }))
    }

    pub(crate) fn quote_flow(&self, pool: &Pool, sell: bool, amount: u64) -> Result<Value, String> {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        if amount >= LIMIT {
            return Err("an amount".into());
        }
        // Quote a whole-lot Flow order at the pool's indicative tick. The
        // actual tick comes from the batch. The fee depends only on submitted lots.
        if self.flow_key.is_none() || pool.tokens == 0 || pool.lamports == 0 {
            return Err("no flow market".into());
        }
        let ladder = self.ladder;
        let spot = u128::from(pool.lamports) * u128::from(ladder.size);
        let ticks = 0..128u8;
        let at = |t| ladder.price(t).map(|price| u128::from(price) * u128::from(pool.tokens));
        let tick = if sell {
            ticks.rev().find(|&t| at(t).is_some_and(|v| v <= spot))
        } else {
            ticks.into_iter().find(|&t| at(t).is_some_and(|v| v >= spot))
        }.ok_or("the pool price lies outside the ladder")?;
        let money = ladder.collateral(FlowSide::Buy, tick).ok_or("a price")?;
        let goods = ladder.collateral(FlowSide::Sell, tick).ok_or("a lot")?;
        let rate = if sell { 0 } else { CLEARING_FEE };
        let (cost, pays) = if sell { (goods, money) } else { (money.checked_add(rate).ok_or("a price")?, goods) };
        let lots = amount.checked_div(cost).filter(|v| *v > 0 && *v <= panzk_zkvm::solana_squared::flow_admit::FLOW_ADMIT_MAX_LOTS)
            .ok_or("the budget must fund a whole lot and fit the order limit")?;
        if sell && !amount.is_multiple_of(goods) {
            return Err("a sale must be in whole lots".into());
        }
        let pays = lots.checked_mul(pays).filter(|v| *v < LIMIT).ok_or("an amount")?;
        Ok(json!({ "pays": pays.to_string(), "lots": lots.to_string(), "tick": tick, "indicative": true,
            "fee": (lots * rate).to_string(), "feePerLot": rate.to_string() }))
    }

    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(g) = &m.genesis_pool else { return Ok(None) };
        let pool: [u8; 32] = decode_hex_exact("pool_address_hex", &g.pool_address_hex)?;
        let notes_address = decode_hex_exact("notes_address_hex", &g.notes_address_hex)?;
        let terms = Terms { fee: Rate { parts: g.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        // The public venue's quote asset does not select the verifier of the
        // private notes account. Read the registration from the pinned genesis.
        let mut shielded = ShieldedKey {
            asset: g.usd_asset,
            pool: solana_key(&pool),
            slack: g.shielded_slack,
            floor: g.shielded_floor,
            epoch_slots: g.epoch_slots,
            out: Some(g.way_out()?),
        };
        if !shielded.on_l1()
            && let Some(account) = m.genesis_ledger()?.get(&key_of(&notes_address)).and_then(Account::as_vk)
            && account.vk != wide(&vk_of(&VkDesc::Shielded(shielded)))
        {
            let candidate = ShieldedKey::masp(shielded.pool, shielded.slack, shielded.floor, shielded.epoch_slots, shielded.out);
            if account.vk == wide(&private_notes::masp_vk(&candidate)?) {
                shielded = candidate;
            }
        }
        let flow_key = g.flow_key()?;
        let flow_checks = g.flow_share_keys()?;
        if flow_key.as_ref().is_some_and(|k| !k.opens_any_batch()) && flow_checks.is_none() {
            return Err("a finite Flow deal needs its committed proof window".into());
        }
        let flow_seating = flow_key.as_ref().map(|key| {
            crate::flow_member::checked_seating(key, m.members.len(), &m.stakes(), 0)
        }).transpose()?;
        if flow_seating.as_ref().is_some_and(|s| s.seats.iter().any(|&w| w > 1))
            && (g.zero_leak_clearing || flow_checks.is_none())
        {
            return Err("weighted Flow requires sum clearing and committed share checks".into());
        }
        Ok(Some(PoolEnv {
            amm: PoolKey { terms, asset: g.usd_asset },
            shielded,
            pool: key_of(&pool),
            notes: key_of(&notes_address),
            notes_address,
            faucet: decode_hex_exact("faucet_pubkey_hex", &g.faucet_pubkey_hex)?,
            pays: [FAUCET_PAYS[0].min(g.faucet_lamports), FAUCET_PAYS[1].min(g.faucet_tokens)],
            ladder: FlowLadder::around(g.pool_lamports, g.pool_tokens),
            flow_key,
            flow_seating,
            flow_checks,
            zero_leak_clearing: g.zero_leak_clearing,
            proved: Self::proved_of(g)?,
        }))
    }
}
