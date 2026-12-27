// SPDX-License-Identifier: AGPL-3.0-or-later
//! A feed-only, zero-flow market. The ledger account commits to the
//! checkpoint, the request, all accepted heads, the price and all eleven
//! payouts. There is no instruction to mint, sell or redeem a note here.
//! The ordinary market object and Followed are projections of those facts.
use super::*;
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::{
    l2_rollup_finality::{
        self as rollup,
        leg::State,
        port::{Action, Market as FeedMarket, Transition},
    },
    market_rule::{Rule, Window},
    step::{
        closing::{Place, ProgramCall, ProvenKey, descriptor},
        span::recursive::mosaic::commitment as state_root,
    },
};
use panzk_zkvm::verifier_machine::Descriptor;
use std::sync::OnceLock;

struct Registry {
    books: Vec<SemVmProgram>,
    shapes: Vec<Descriptor>,
    key: ProvenKey,
}

/// Installation is local, never taken from an order, a proof or the
/// network. Pin the whole list when the account is created.
fn registry() -> Result<&'static Registry, String> {
    static INSTALLED: OnceLock<Result<Registry, String>> = OnceLock::new();
    INSTALLED
        .get_or_init(|| {
            let root = crate::core::rooms_dir().parent().ok_or("missing program directory")?.join("finality");
            let mut books = Vec::new();
            let mut shapes = Vec::new();
            for name in rollup::port::BOOKS {
                let file = root.join(format!("{name}.semstate"));
                let bytes = std::fs::read(&file).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/finality-descriptors)", file.display()))?;
                books.push(SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("invalid {name}: {e:?}"))?);
                shapes.push(descriptor(&root, name).map_err(|e| format!("{e} (scripts/emit-all panzk/finality-descriptors)"))?);
            }
            let key = ProvenKey { shapes: shapes.iter().map(|d| d.digest()).collect(), terms: rollup::port::TERMS, asset: 0 };
            Ok(Registry { books, shapes, key })
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn request(of: &ClaimsConfig, key: &MarketKey) -> Result<(u64, u64), String> {
    let (Basis::Knots { knots, .. }, Rule::Path(path)) = (&key.basis, &key.rule) else {
        return Err("a single canonical Base WETH/USDC observation is required".into());
    };
    let height = path.window.start;
    let centre = *knots.get(7).ok_or("missing density centre")?;
    let canonical = canonical_markets::base_weth_usdc(centre, Window::at(height), key.opens, key.deadline).ok_or("invalid Base density")?;
    if &cohort_feeds::config(&canonical)? != of
        || canonical.key.basis != key.basis
        || canonical.key.rule != key.rule
        || canonical.key.q != key.q
    {
        return Err("only the canonical one-height Base WETH/USDC market can settle by this proof".into());
    }
    Ok((height, centre))
}

pub(super) fn opening(pins: &Pins, of: &ClaimsConfig, key: &MarketKey) -> Result<FeedMarket, String> {
    let (height, centre) = request(of, key)?;
    // The default is deterministic even when the configuration is extended.
    let pin = *pins.blocks(1).next().ok_or("no Ethereum checkpoint")?;
    FeedMarket::open(registry()?.key.bound_vk(), pins.blocks(1), pin, height, centre, key.opens, key.deadline)
}

pub(super) fn resume(of: &ClaimsConfig, key: &MarketKey, s: &State) -> Result<FeedMarket, String> {
    let (height, centre) = request(of, key)?;
    FeedMarket::resume(registry()?.key.bound_vk(), rollup::leg::checkpoint(s), height, centre, key.opens, key.deadline)
}

pub(super) fn matches(open: &FeedMarket, at: &Root, s: &State, market: &Market) -> bool {
    if *at != open.key() || s[..8] != open.initial()[..8] || market.state.sets != 0 || !market.opened().is_empty() {
        return false;
    }
    match &market.state.outcome {
        None => s[8] < 16 && (s[8] & 8 != 0 || s[32] == 0) && s[33..].iter().all(|w| *w == 0),
        Some(out) => {
            let done = match out {
                Outcome::Valid(x) => s[8] & 56 == 24 && *x == s[32],
                Outcome::Failure => s[8] & 48 == 32,
            };
            done && market.key.pays(out).is_some_and(|pays| pays[..] == s[33..])
        }
    }
}

pub(super) fn holds(h: &Held, at: &Root, s: &State, v: &VkAccount) -> bool {
    let Ok(reg) = registry() else { return false };
    let vk = reg.key.bound_vk();
    let mut initial = *s;
    initial[8..].fill(0);
    h.dealer.is_none()
        && h.cleared.is_none()
        && v.floor.is_none()
        && v.vk == wide(&vk)
        && v.commitment == wide(&state_root(s))
        && *at == home_of(&vk, None, &state_root(&initial), 0)
}

/// An isolated trial and a member run the book, but only the batch
/// maker builds a proof. Never accept a generic empty proof slot.
#[derive(Clone)]
pub(crate) struct Pending {
    index: usize,
    entry: usize,
    transition: Transition,
}

impl Pending {
    pub(crate) fn matches(&self, index: usize, claim: &Claim) -> bool {
        self.index == index && self.transition.claim() == *claim
    }

    pub(crate) fn prove(self, env: &Env, w: &mut Work) -> Result<(), String> {
        let claim = w.batch.claims().get(self.index).ok_or("missing finality claim")?;
        let reg = registry()?;
        let t = self.transition;
        let entropy = env.seed(b"canonical-base", &[&wide(&claim.digest(&env.inst).ok_or("missing claim digest")?)]);
        let by = t.prove_book(&reg.books[self.entry], &reg.key, &reg.shapes[self.entry], claim, entropy)?;
        let bytes = by.node_bytes().map_err(|e| format!("finality transmission: {e:?}"))?;
        let receipt = ProgramCall::from_node_bytes(&bytes)?;
        receipt.check_node(&env.inst, claim)?;
        w.set_proof(self.index, Proof::Proven(Box::new(receipt)));
        Ok(())
    }
}

struct Checked {
    salt: Root,
    entry: usize,
    transition: Transition,
}

fn check(w: &Work, env: &Env, at: Root, h: &Held, i: usize, action: Action<'_>) -> Result<Checked, String> {
    let reg = registry()?;
    let s = h.finality.as_ref().ok_or("no finality account")?;
    let m = resume(&h.of, &h.market.key, s)?;
    let held = vk_account(w.batch.ledger(), &at)?;
    if !matches(&m, &at, s, &h.market) || !holds(h, &at, s, held) {
        return Err("another finality account".into());
    }
    let salt = [u64::from_le_bytes(*b"ssq-base"), i as u64, w.slot(), held.nonce];
    let place = Place { inst: env.inst, key: at, nonce: held.nonce, slot: w.slot(), tx: tx_of(&salt, &[], [at].into_iter()) };
    let t = m.transition(s, state_root(s), place, action)?;
    let exec = t.execute(&reg.books[i], reg.key.terms)?;
    t.room(&reg.books[i], &exec)?;
    Ok(Checked { salt, entry: i, transition: t })
}

fn append(w: &mut Work, at: Root, checked: Checked) -> Result<State, String> {
    let Checked { salt, entry: i, transition: t } = checked;
    let claim = t.claim();
    let start = w.batch.claims().len();
    let tx = Transaction { salt, legs: vec![leg(at, state_root(t.after()), 0, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() };
    w.run_shown(&tx, vec![None])?;
    if w.batch.claims()[start..] != [claim] {
        return Err("mismatched finality claim".into());
    }
    w.mark_recursive();
    let post = *t.after();
    w.finality.push(Pending { index: start, entry: i, transition: t });
    Ok(post)
}

/// One proof per Follow. Re-presenting the same authenticated anchor
/// can advance a second interested account without inserting the same
/// chain head twice. A fully consumed anchor remains a duplicate.
pub(super) fn follow(w: &mut Work, env: &Env, all: &mut All, a: &Anchor) -> Result<Option<Root>, String> {
    let (header, anchor);
    let (i, act, under, parent, height) = match a {
        Anchor::Ethereum { chain_id: 1, under_hex, headers_hex } if headers_hex.len() == 1 => {
            header = unhex("Ethereum header", &headers_hex[0])?;
            (0, Action::Ethereum(&header), Some(decode_hex_exact::<32>("under_hex", under_hex)?), None, None)
        }
        Anchor::Rollup { chain_id, at: parent, headers_hex, proof } if headers_hex.is_empty() => {
            anchor = proof.read().ok_or("malformed rollup path")?;
            let (i, height) = match (*chain_id, &anchor) {
                (canonical_markets::BASE, rollup::Anchor::OpStack(p)) => (1, Some(rollup::port::base_height(p)?)),
                (canonical_markets::ROBINHOOD, rollup::Anchor::Orbit(_)) => (2, None),
                _ => return Err("wrong rollup for the finality market".into()),
            };
            (i, Action::Rollup(&anchor), None, Some(*parent), height)
        }
        _ => return Err("expected the single pinned parent or one of its two rollup anchors".into()),
    };
    for (&at, h) in all.iter_mut() {
        let Some(s) = h.finality.as_ref() else { continue };
        if w.slot() >= s[7]
            || h.market.state.outcome.is_some()
            || s[8] & (1 << i) != 0
            || under.is_some_and(|pin| rollup::leg::checkpoint(s) != pin)
            || parent.is_some_and(|n| s[8] & 1 == 0 || s[9] != n)
            || height.is_some_and(|n| s[4] != n)
        {
            continue;
        }
        let checked = check(w, env, at, h, i, act)?;
        h.finality = Some(append(w, at, checked)?);
        return Ok(Some(at));
    }
    Ok(None)
}

pub(super) fn observe(w: &mut Work, env: &Env, chains: &Followed, at: Root, h: &mut Held) -> Result<(), String> {
    let [obs @ Shown::Evm { .. }] = h.shown.as_slice() else { return Err("the market needs one storage proof".into()) };
    if w.slot() >= h.market.key.opens {
        let mut seen = env.world.seen.clone();
        chains.seen(&mut seen);
        let action = cohort_feeds::settle(&h.market, &h.shown, &env.inst, &seen).ok_or("incomplete price evidence")?;
        settle(w, env, at, h, action)?;
        h.shown.clear();
    } else {
        let Shown::Evm { time, account, storage, .. } = obs.clone() else { unreachable!() };
        if Some(time) != h.finality.map(|s| s[4]) {
            return Err("wrong observation height".into());
        }
        // Before the window opens, store only the untrusted evidence as
        // in other Show actions. No ledger leg, accepted price or outcome
        // yet. At the opening slot the single combined proof must verify
        // the storage path again, under the ledger's authenticated head.
        check(w, env, at, h, 3, Action::Slot0 { account: &account, storage: &storage })?;
    }
    Ok(())
}

pub(super) fn settle(w: &mut Work, env: &Env, at: Root, h: &mut Held, action: Move) -> Result<(), String> {
    let made = h.market.leg(action.clone(), w.slot())?;
    if made.moved != 0 {
        return Err("a finality account cannot pay or receive".into());
    }
    let checked = match action {
        Move::Resolve { number, shown } => {
            let [Shown::Evm { time, account, storage, feed: Feed::Evm { chain: canonical_markets::BASE, account: pool, slot } }] =
                shown.as_slice()
            else {
                return Err("expected a Base storage observation".into());
            };
            if pool != &canonical_markets::BASE_WETH_USDC || slot != &[0; 32] || Some(*time) != h.finality.map(|s| s[4]) {
                return Err("another pool, slot or height".into());
            }
            let checked = if h.finality.is_some_and(|s| s[8] & 8 != 0) {
                check(w, env, at, h, 4, Action::Resolve)?
            } else {
                check(w, env, at, h, 3, Action::SettleSlot0 { account, storage })?
            };
            if number != checked.transition.after()[32] {
                return Err("the observed price differs from the market rule".into());
            }
            checked
        }
        Move::Unwind => check(w, env, at, h, 4, Action::Unwind)?,
        _ => return Err("not a finality resolution".into()),
    };
    let post = checked.transition.after();
    if !matches(&resume(&h.of, &h.market.key, post)?, &at, post, &made.after) {
        return Err("the ledger and partition market disagree on the outcome".into());
    }
    let state = append(w, at, checked)?;
    h.take(at, made.after, &[], &mut w.state.records);
    h.finality = Some(state);
    Ok(())
}

/// The conventional hall resolver also takes unsigned market legs
/// outside this registry. A proof-settled vault considers only finality
/// accounts here and takes a single due proof per batch. Run under
/// tried() so the ledger, staged proof and projection roll back together.
pub(crate) fn due(w: &mut Work, env: &Env) -> Result<bool, String> {
    let Some(mut markets) = w.state.markets.take() else { return Ok(false) };
    let mut seen = env.world.seen.clone();
    markets.chains.seen(&mut seen);
    let slot = w.slot();
    let mut changed = false;
    for (&at, h) in &mut markets.claims {
        if h.finality.is_none() || h.market.state.outcome.is_some() {
            continue;
        }
        let k = &h.market.key;
        let action = if (k.opens..k.deadline).contains(&slot) {
            cohort_feeds::settle(&h.market, &h.shown, &env.inst, &seen)
        } else if slot >= k.deadline {
            Some(Move::Unwind)
        } else {
            None
        };
        let Some(action) = action else { continue };
        settle(w, env, at, h, action)?;
        h.shown.clear();
        changed = true;
        break;
    }
    w.state.markets = Some(markets);
    Ok(changed)
}

pub(crate) fn waits(w: &Work) -> bool {
    w.state.markets.as_ref().is_some_and(|m| {
        m.claims.values().any(|h| {
            h.finality.is_some()
                && h.market.state.outcome.is_none()
                && ((!h.shown.is_empty() && w.slot() >= h.market.key.opens) || w.slot() >= h.market.key.deadline)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::Batch;

    #[test]
    fn a_checkpoint_belongs_to_the_opening() {
        let cfg = cohort_feeds::demo_chains(None);
        let pins = Pins::of(&cfg).unwrap();
        let (pool, inst) = ([9; 4], [7; 4]);
        let mut batch = Batch::new(inst, &Ledger::genesis(vec![], &[]).unwrap());
        let mut all = All::new();
        for centre in [1_500_000_000, 1_600_000_000] {
            let c = canonical_markets::base_weth_usdc(centre, Window::at(73_104_360), 10, 70).unwrap();
            let of = cohort_feeds::config(&c).unwrap();
            let key = of.key(pool, &pins).unwrap();
            let open = opening(&pins, &of, &key).unwrap();
            open.create(&mut batch).unwrap();
            let at = open.key();
            let market = Market::new(key, &inst, &at, 1);
            assert!(
                all.insert(at, Held { finality: Some(*open.initial()), of, market, cleared: None, shown: vec![], dealer: None }).is_none()
            );
        }
        assert!(super::super::holds(&all, batch.ledger()));
        let mut w = BinWriter::new();
        super::super::write(&mut w, &all);
        let bytes = w.finish();
        let mut changed = cfg;
        changed.ethereum[0].final_blocks_hex = vec![hex::encode([1; 32]), hex::encode([2; 32])];
        let newer = Pins::of(&changed).unwrap();
        let recovered = super::super::read(&inst, pool, &newer, &mut BinReader::new(&bytes)).unwrap();
        assert!(all == recovered);
        assert!(super::super::holds(&recovered, batch.ledger()));
        let (&at, h) = all.first_key_value().unwrap();
        assert_ne!(opening(&newer, &h.of, &h.market.key).unwrap().key(), at);
        let mut bad = all.clone();
        bad.get_mut(&at).unwrap().finality.as_mut().unwrap()[0] ^= 1;
        assert!(!super::super::holds(&bad, batch.ledger()));
        let mut w = BinWriter::new();
        super::super::write(&mut w, &bad);
        assert!(super::super::read(&inst, pool, &newer, &mut BinReader::new(&w.finish())).is_none());
    }
}
