// SPDX-License-Identifier: AGPL-3.0-or-later
//! Founding accounts of a disposable rehearsal. Native cash always enters via
//! the vault queue. Rebuild the public openings from the same terms on replay.
use super::*;
use panzk_zkvm::solana_squared::{
    autopoietic_venue::{AutopoieticLeg, AutopoieticMove, lp_kind},
    bounty::{KernelContract, KernelMove, KernelTerms},
    bounty_hunter::{Circuit, Order, Weights},
    scoring_dealer::subsidy_of,
    solana_key,
    step::{StepRightsBook, asset_of},
};
use solana_address::Address as Pubkey;

const SHARES: i64 = 64;
const ENDOWMENT: u64 = 100_000_000;

pub(crate) struct Genesis {
    pub venue: AutopoieticLeg,
    pub contract: (Root, (KernelTerms, KernelContract)),
    pub accounts: Vec<(Root, Account)>,
    pub registry: Vec<Root>,
    pub cash: Vec<([u8; 32], u64)>,
    pub locked: u64,
}

impl MarketsConfig {
    pub(crate) fn rich(mut self, mint: &[u8; 32]) -> Result<Self, String> {
        self.cohort_mint_hex = Some(hex::encode(mint));
        let e = MarketsEnv::of(&self)?;
        for c in self.claims.iter_mut().filter(|c| c.rule_hex.is_some()) {
            let key = c.key(e.clmm, &e.chains)?;
            let mut dealer = claims::DealerConfig::for_basis(&key.basis, 100_000_000).ok_or("no dealer for this basis")?;
            // The canonical payout matrix includes the failure outcome.
            dealer.subsidy = subsidy_of(dealer.b, claims::key_dealer_states(&key)?.0.len()).map_err(why)?;
            c.dealer = Some(dealer);
        }
        Ok(self)
    }

    pub(crate) fn cohort(&self) -> Result<Option<Genesis>, String> {
        let Some(mint) = &self.cohort_mint_hex else { return Ok(None) };
        let mint = decode_hex_exact("cohort mint", mint)?;
        let asset = asset_of(&short(&solana_key(&mint)));
        let mut env = MarketsEnv::of(self)?;
        if [NATIVE, env.asset].contains(&asset) || self.goods.iter().any(|g| g.asset == asset) {
            return Err("cohort mint collides with another asset".into());
        }
        // The gauge pays in the same asset its LPs lock. It has one ordinary
        // token port and its shares live in the two signed bearer cells.
        env.asset = asset;
        let mut venue = crate::demo_seed::market_seed::venue(&env)?;
        let home = short(&venue.key.home());
        let holder = holding(&env.house, asset);
        for action in [
            AutopoieticMove::LockShieldedLp { shares: SHARES as u64, open_at: Some(1) },
            AutopoieticMove::Endow { amount: ENDOWMENT },
        ] {
            venue.before = venue.before.step(&venue.key, 0, &action, &env.inst, &Default::default())?.after;
        }
        let held = venue.before.holds(&venue.key);
        let locked = u64::try_from(net(&held, asset)).map_err(why)?;
        let quote = u64::try_from(net(&held, NATIVE)).map_err(why)?;
        let venue_vk = short(&venue.key.digest());
        let keyed = |vk: Root, floor: Option<Root>, state: Root, tokens: u64| {
            Account::Vk(VkAccount { vk: wide(&vk), floor: floor.as_ref().map(wide), commitment: wide(&state),
                port: vec![(NATIVE, 0), (asset, i128::from(tokens))], nonce: 0 })
        };
        let mut accounts = vec![
            (home, keyed(venue_vk, None, short(&venue.before.commitment()), locked)),
            (holder, keyed(vk_of(&VkDesc::Signer(env.house)), None, PLAIN, 0)),
        ];
        let mut rights = StepRightsBook::default();
        rights.issue(home, lp_kind(0), holder, SHARES).map_err(why)?;
        let mut registry = vec![venue_vk, rights.0[0].0.vk()];
        for (cell, n) in rights.0 {
            let word = [n as u64, cell.owner[1], cell.owner[2], cell.owner[3]];
            accounts.push((cell.key(), panzk_zkvm::solana_squared::step::account(&cell.vk(), &word)));
        }

        // Two ULEB128 loops, priced at the third input. A finder has a
        // multiplication to save and can derive the witness from /bounties.
        let slbc = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
        let slrn = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");
        let circuit = Circuit::decode(slbc).map_err(why)?;
        let order = Order::decode(slrn).map_err(why)?;
        let terms = KernelTerms {
            owner: env.house, sponsor: env.house, reward: 100_000, given: 3,
            weights: Weights { mul: 16, and: 0, shifted: 0, shout: 0 },
            max_steps: order.defs.len() as u64, max_nodes: circuit.nodes(&order), number: 0,
        };
        let first = KernelContract::new(slbc.to_vec(), slrn.to_vec());
        first.direct(&terms)?;
        let vk = vk_of(&VkDesc::KernelBounty(terms));
        let floor = short(&terms.floor_digest());
        let at = home_of(&vk, Some(&floor), &short(&first.commitment(&terms)?), 0);
        let (funded, amount, _) = first.after(&terms, &KernelMove::Fund { principal: 1_000_000, bounty: 10_000_000 })?;
        registry.push(vk);
        accounts.push((at, Account::Vk(VkAccount {
            vk: wide(&vk), floor: Some(wide(&floor)), commitment: wide(&short(&funded.commitment(&terms)?)),
            port: vec![(NATIVE, 0)], nonce: 0,
        })));
        let cash = vec![(address_of(&home), quote), (address_of(&at), u64::try_from(amount).map_err(why)?)];
        Ok(Some(Genesis { venue, contract: (at, (terms, funded)), accounts, registry, cash, locked }))
    }
}

/// The public book only gives indicative clearings. Give each good a bid
/// and an ask, using the same opening checks as an order from the gateway.
pub(super) fn orders(e: &MarketsEnv) -> Result<Vec<RootBookOrderRecord>, String> {
    let book = &e.root_book;
    let mut used = BTreeSet::new();
    let mut total = 0;
    (0..2 * book.goods()).map(|i| {
        let mut lots = vec![0; book.channels().len() * book.tiers()];
        lots[i * book.tiers()] = 2;
        let terms = book.escrow_terms(&lots).map_err(why)?;
        let tag = |n: usize| dsig_field::keccak::digest50_framed(
            b"solana-squared.indicative-order/v1",
            &[&e.house, &book.venue(), &(i as u64).to_le_bytes(), &(n as u64).to_le_bytes()],
        );
        let salt = |n| tag(n)[..24].try_into().unwrap();
        RootBookOrderRecord {
            owner: tag(0)[..32].try_into().unwrap(), lots, cash_amount: terms.cash,
            cash_salt: salt(1), good_amounts: terms.goods, good_salts: (0..book.goods()).map(|j| salt(j+2)).collect(),
            cash_escrow_cm: [0; 32], good_escrow_cms: vec![],
        }.checked(book, &mut used, &mut total)
    }).collect()
}

/// Park the corresponding test tokens at an address with no signing key.
/// This reserve has no withdrawal instruction and confers no voting stake.
pub(crate) fn reserve(m: &crate::config::NetworkManifest) -> Result<Option<([u8; 32], u64)>, String> {
    let Some(c) = m.genesis_markets.as_ref().filter(|c| c.cohort_mint_hex.is_some()) else { return Ok(None) };
    if c.cohort_mint_hex.as_ref() != Some(&m.dregg_mint_hex) {
        return Err("the cohort uses another bond mint".into());
    }
    let g = c.cohort()?.ok_or("no cohort")?;
    let owner = Pubkey::find_program_address(&[b"SSQ-DEMO-LP", &m.vault_address()?, &address_of(&short(&g.venue.key.home()))], &m.program_id()?.into()).0;
    Ok(Some((owner.to_bytes(), g.locked)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_network};
    use panzk_zkvm::solana_squared::{bounty_hunter::supercompile_slbc_slrn, step::OwingPort};

    #[test]
    fn rich_genesis_backs_the_books_and_the_signed_lp_cells() {
        let tmp = tempfile::tempdir().unwrap();
        let options = KeygenOptions {
            max_seqs: 2, max_rounds: 1, tickets: 0, agent_lamports: crate::agent::DESK_LAMPORTS,
            ..KeygenOptions::new(tmp.path())
        };
        let made = generate_network(&options, true).unwrap();
        let m = &made.manifest;
        let env = Env::new(m, None, &tmp.path().join("state")).unwrap();
        let desk = crate::book::DeskState::genesis(&env, m).unwrap();
        let cfg = m.genesis_markets.as_ref().unwrap();
        let e = MarketsEnv::of(cfg).unwrap();
        let g = cfg.cohort().unwrap().unwrap();
        let orders = &desk.markets.as_ref().unwrap().root_orders;
        assert_eq!(orders.len(), 2 * e.root_book.goods());
        assert_eq!(orders, &super::orders(&e).unwrap());
        assert_eq!(orders[0].cash_amount, 160);
        assert_eq!(orders[1].good_amounts[0], 2);
        let home = short(&g.venue.key.home());
        let cell = |owner| OwingPort { home, kind: lp_kind(0), owner }.balance(&desk.ledger).unwrap();
        assert_eq!(cell(home), -SHARES);
        assert_eq!(cell(holding(&e.house, env.dregg_asset)), SHARES);
        let (owner, locked) = reserve(m).unwrap().unwrap();
        assert_eq!(net(&desk.ledger.get(&home).unwrap().holds(), env.dregg_asset), i128::from(locked));
        assert!(m.holders().unwrap().contains(&(owner, locked)));
        assert!(locked > ENDOWMENT);
        assert_eq!(desk.agents.len(), 1);
        assert_eq!(desk.kernel_contracts.len(), 1);
        let (t, c) = &desk.kernel_contracts[&g.contract.0];
        let up = supercompile_slbc_slrn(&c.slbc, &c.slrn, &t.weights).unwrap().unwrap();
        let finder = [7; 32];
        let certificate = up.certificate(&c.slbc, &c.slrn, &finder);
        let (after, gain, _) = c.after(t, &KernelMove::Improve {
            slbc: up.slbc, slrn: up.slrn, certificate, finder,
        }).unwrap();
        assert!(gain < 0 && after.bounty < c.bounty);
        assert_eq!(i128::from(c.bounty - after.bounty), -gain);
        // Two markets on Ethereum's price and one on Base's. The one on SOL is opened on slots whose anchors are given (`demo_cohort_markets`), and here are none.
        assert_eq!(cfg.claims.iter().filter(|c| c.rule_hex.is_some() && c.dealer.is_some()).count(), 3);
        assert!(cfg.chains.solana.is_empty());
        let cash = cfg.deposits().unwrap();
        for (to, n) in g.cash {
            assert!(n > 0);
            assert_eq!(cash.iter().filter(|x| x.0 == to).collect::<Vec<_>>(), [&(to, n)]);
            assert_eq!(net(&desk.ledger.get(&key_of(&to)).unwrap().holds(), NATIVE), 0);
        }
    }
}
