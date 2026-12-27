// SPDX-License-Identifier: AGPL-3.0-or-later
//! The agent that a network begins with, in the ledger: a sequencer that proves and a member that does not make the same batches of what is done with it.

use panzk_zkvm::solana_squared::agent::{Act, Agent, Brain, Letter, Move, Opening};

use super::*;
use crate::agent::{DESK_LAMPORTS, brain_shown, moves_of, shown, word_moving};
use crate::wire::{AgentAct, AgentParty};

const FEE: u64 = 5_000;

/// A network of four producers after its first deposits, and the agent that it began with.
fn open_slot(manifest: &crate::config::NetworkManifest, keys_dir: &std::path::Path, slot: u64) -> Opening {
    let cfg = manifest.agent_beacon.as_ref().expect("agent beacon");
    let mut all = crate::beacon::Beacon::open(Some(cfg), None).unwrap();
    for i in 0..manifest.members.len() {
        let p = keys_dir.join(format!("committee-{i}.master.key.{}", crate::beacon::FILE));
        let mut b = crate::beacon::Beacon::open(Some(cfg), Some(&p)).unwrap();
        for (s, own) in b.due(std::iter::once(slot), slot, 0, 100) {
            for (j, x) in own {
                all.take(s, j, x).unwrap();
            }
        }
    }
    all.opening(slot).expect("all beacon secrets opened")
}

fn desk() -> (Net, Root, crate::config::NetworkManifest, std::path::PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, producers: vec![30, 25, 25, 20], seats: 5, agent_lamports: DESK_LAMPORTS,
        execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = crate::cli::generate_network(&o, true).unwrap();
    // As a node reads it.
    let m = crate::config::NetworkManifest::load(&made.network).unwrap();
    let env = |n: u8| Env::local_steps(&m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    sequencer.house = Some(load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap());
    let state = DeskState::genesis(&member, &m).unwrap();
    let key = *state.agents.keys().next().expect("an agent from the beginning");
    let mut n = Net { _dir: dir, sequencer, member, state, told: vec![] };
    let mut first = m.genesis_markets.as_ref().unwrap().deposits().unwrap();
    first.push(m.genesis_agent.as_ref().unwrap().deposit().unwrap());
    let keys_dir = made.keys_dir.clone();
    n.batch(&first, vec![]);
    (n, key, m, keys_dir)
}

impl Net {

    fn agent(&self, key: &Root) -> &Agent {
        &self.state.agents[key].agent
    }

    /// A move with the account of `u`, which gains `moves`.
    fn agent_move(&self, key: &Root, u: &User, what: AgentAct, of: impl Fn([u8; 50]) -> Move, moves: Moves, number: u64) -> MempoolAction {
        let account = u.at(0);
        let vk = vk_of(&VkDesc::Signer(u.pk()));
        let m = word_moving(&self.member.inst, key, self.agent(key), &of(wide(&account)), number, &account, moves, (PLAIN, self.nonce(&account), self.slot()), vk).unwrap();
        let with = Some(AgentParty { account, new_commitment: PLAIN, auth_hex: u.sign(&wide(&m)), signer_pubkey_hex: Some(u.hex()) });
        MempoolAction::AgentMove { address_hex: hex::encode(address_of(key)), what, number, with }
    }

    fn mail(&self, key: &Root, u: &User, words: &[u64], number: u64) -> MempoolAction {
        let words = words.to_vec();
        let of = |sender| Move::Mail(Letter { sender, words: words.clone(), fee: FEE });
        self.agent_move(key, u, AgentAct::Mail { words: words.clone(), fee: FEE }, of, Moves::lamports(-(FEE as i64)), number)
    }

    /// A batch of `actions`, after which the ledger's account has what the agent says that it holds.
    fn done(&mut self, key: &Root, actions: Vec<MempoolAction>) -> Vec<Value> {
        let said = self.batch(&[], actions).results.into_iter().map(Result::unwrap).collect();
        let (usd, a) = (self.e().asset, self.agent(key));
        assert_eq!(self.has(key, usd), [a.held() as i128, a.held_of(usd) as i128]);
        said
    }

    fn why_not(&mut self, action: MempoolAction) -> String {
        Draft::new(&mut self.sequencer, &self.state, &[]).unwrap().offer(&mut self.sequencer, action.into()).map(|_| ()).unwrap_err()
    }
}

#[test]
fn a_network_begins_with_an_agent_that_pays_two_assets_and_makes_promises() {
    let (mut n, key, manifest, keys_dir) = desk();
    let usd = n.e().asset;
    let terms = n.state.agents[&key].terms.clone();
    assert_eq!((terms.reserve, terms.epoch_cap, n.agent(&key).treasury), (10 * SOL, 3 * SOL / 2, DESK_LAMPORTS));
    let had = n.agent(&key).asset_vaults[0];
    assert_eq!(had.asset, usd);
    assert_eq!(n.has(&key, usd), [i128::from(DESK_LAMPORTS), i128::from(had.treasury)], "a deposit is behind its lamports");

    let (a, b) = (User(SigningKey::from_bytes(&[0x61; 32])), User(SigningKey::from_bytes(&[0x62; 32])));
    n.done(&key, vec![a.create(), b.create()]);
    let gifts = [&a, &b].map(|u| MempoolAction::Market { act: n.fund(u) }).to_vec();
    n.done(&key, gifts);

    // Somebody gives it tokens, and nobody gives it an asset that its terms do not name.
    let give = |n: &Net, asset: u64, number: u64| {
        let deltas = vec![(asset, 500)];
        let of = |from| Move::FundVec { from, deltas: vec![(asset, 500)] };
        n.agent_move(&key, &a, AgentAct::FundVec { deltas }, of, Moves { lamports: 0, asset, amount: -500 }, number)
    };
    let (before, other) = (n.has(&a.at(0), usd), give(&n, usd + 1, 1));
    assert!(n.why_not(other).contains("its terms name"));
    let gift = give(&n, usd, 2);
    assert_eq!(n.done(&key, vec![gift])[0], json!({ "lamports": "0", "asset": usd.to_string(), "amount": "500" }));
    assert_eq!((n.agent(&key).asset_vaults[0].treasury, n.has(&a.at(0), usd)[1]), (had.treasury + 500, before[1] - 500));

    // A grant and tokens within the caps, and more of each than an epoch has.
    let (asks_tokens, asks_grant) = (n.mail(&key, &a, &[2, 1_000], 3), n.mail(&key, &b, &[1, 70_000], 4));
    n.done(&key, vec![asks_tokens, asks_grant]);
    let (more_tokens, more_sol) = (n.mail(&key, &a, &[2, had.treasury], 5), n.mail(&key, &b, &[3, 2 * SOL], 6));
    n.done(&key, vec![more_tokens, more_sol]);
    let cut = MempoolAction::AgentMove { address_hex: hex::encode(address_of(&key)), what: AgentAct::Cut, number: 7, with: None };
    n.done(&key, vec![cut]);
    n.done(&key, vec![]);
    let op = open_slot(&manifest, &keys_dir, n.agent(&key).cut.as_ref().unwrap().slot + 1);
    let crank = n.agent_move(&key, &b, AgentAct::Crank { opening_hex: Some(hex::encode(op.to_bytes())), shown_hex: None }, |keeper| Move::Crank { keeper, opening: Opening::default(), shown: None }, Moves::lamports(4 * FEE as i64), 8);
    n.done(&key, vec![crank]);

    let kept = &n.state.agents[&key];
    let o = &kept.last.as_ref().expect("an episode").outcome;
    assert_eq!((o.refused.len(), o.acts.iter().filter(|x| matches!(x, Act::Soon(_))).count()), (2, 4));
    assert_eq!((kept.agent.treasury, kept.agent.spent), (DESK_LAMPORTS - 70_000, 70_000));
    assert_eq!((kept.agent.asset_vaults[0].treasury, kept.agent.asset_vaults[0].spent), (had.treasury - 500, 1_000));
    let v = shown(&key, kept, n.slot(), &crate::beacon::Beacon::default());
    assert_eq!(v["asset_treasury"][0]["treasury"], (had.treasury - 500).to_string());
    assert_eq!(v["asset_dues"][0]["deltas"], json!([{ "asset": usd.to_string(), "amount": "1000" }]));
    let ports: Vec<_> = v["soon_ports"].as_array().unwrap().iter().map(|p| (p["name"].as_str().unwrap(), p["last"]["id"].as_str().unwrap())).collect();
    assert_eq!(ports, [("grant", "1"), ("market", "2"), ("patronage", "3")]);
    let promises = |out: &panzk_zkvm::solana_squared::agent::Outcome| {
        out.acts.iter().filter_map(|act| match act {
            Act::Soon(p) => Some(p.soon_id),
            _ => None,
        }).collect::<std::collections::BTreeSet<_>>()
    };
    let first = promises(o);
    assert_eq!(first.len(), 4, "the market rule fired twice");

    // The tokens are for whoever wrote, and go once.
    let collect = |n: &Net, u: &User, number| n.agent_move(&key, u, AgentAct::CollectAsset { place: 0 }, |_| Move::CollectAsset { place: 0 }, Moves { lamports: 0, asset: usd, amount: 1_000 }, number);
    let stranger = collect(&n, &b, 9);
    assert!(n.why_not(stranger).contains("is not here"));
    let (before, hers) = (n.has(&a.at(0), usd), collect(&n, &a, 10));
    n.done(&key, vec![hers]);
    assert_eq!((n.has(&a.at(0), usd)[1], n.agent(&key).asset_dues.len()), (before[1] + 1_000, 0));

    // A second episode under the same rule produces a new port ID on both replicas.
    let again = n.mail(&key, &a, &[2, 1_000], 11);
    n.done(&key, vec![again]);
    let cut = MempoolAction::AgentMove { address_hex: hex::encode(address_of(&key)), what: AgentAct::Cut, number: 12, with: None };
    n.done(&key, vec![cut]);
    n.done(&key, vec![]);
    let op = open_slot(&manifest, &keys_dir, n.agent(&key).cut.as_ref().unwrap().slot + 1);
    let crank = n.agent_move(&key, &b, AgentAct::Crank { opening_hex: Some(hex::encode(op.to_bytes())), shown_hex: None }, |keeper| Move::Crank { keeper, opening: Opening::default(), shown: None }, Moves::lamports(FEE as i64), 13);
    n.done(&key, vec![crank]);
    let second = promises(&n.state.agents[&key].last.as_ref().unwrap().outcome);
    assert_eq!(second.len(), 1);
    assert!(first.is_disjoint(&second));
}

/// Exercise real Step account records. Each holds only one token even across
/// transactions, so both the treasury and the recipient need separate accounts.
#[test]
fn three_asset_pay_vec_settles_in_three_step_transactions() {
    use panzk_zkvm::solana_squared::agent::{Amount, AssetCap, Does, Mind, Rule, Whom, store_key};
    use panzk_zkvm::solana_squared::basket_market::Store;
    use crate::agent::{home, word_for_tx};

    let (mut n, genesis, manifest, keys_dir) = desk();
    let house = User(n.sequencer.house.as_ref().unwrap().clone());
    let alice = User(SigningKey::from_bytes(&[0x74; 32]));
    let assets: [u64; 3] = std::array::from_fn(|i| n.e().goods[i].asset);
    let [a, b, c] = assets;
    let mut terms = n.state.agents[&genesis].terms.clone();
    terms.asset_caps = assets.map(|asset| AssetCap { asset, epoch_cap: 20, reserve: 1 }).to_vec();
    let pay = Does::PayVec { to: Whom::Sender, deltas: vec![(a, Amount::Lit(1)), (b, Amount::Lit(5)), (a, Amount::Lit(2)), (c, Amount::Lit(7))] };
    let mind = Mind::Reflex(vec![Rule { tag: Some(4), odds: 256, times: 1, does: vec![pay] }]);
    let key = home(&terms, &mind, 42, None);
    let address_hex = hex::encode(address_of(&key));
    let create = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 42, brain: None };
    let account = |number| MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(alice.pk())), commitment: PLAIN, number, signer_pubkey_hex: Some(alice.hex()) };
    n.done(&key, vec![create, alice.create(), account(b), account(c)]);
    n.batch(&[(address_of(&alice.at(0)), FEE)], vec![]);

    let party = |n: &Net, u: &User, at, tx, moves| {
        let account = u.at(at);
        let msg = word_for_tx(&n.member.inst, tx, &account, moves, (PLAIN, n.nonce(&account), n.slot()), vk_of(&VkDesc::Signer(u.pk()))).unwrap();
        AgentParty { account, new_commitment: PLAIN, auth_hex: u.sign(&wide(&msg)), signer_pubkey_hex: Some(u.hex()) }
    };
    let treasury = |asset| if asset == a { key } else { store_key(&Store { market: wide(&key), asset }) };
    for (number, asset) in (1..).zip(assets) {
        let deltas = vec![(asset, 10)];
        let fund = Move::FundVec { from: wide(&house.at(asset)), deltas: deltas.clone() };
        let tx = fund.step_asks(&wide(&key), n.agent(&key), number, None).unwrap().tx();
        let with = Some(party(&n, &house, asset, tx, Moves { lamports: 0, asset, amount: -10 }));
        n.done(&key, vec![MempoolAction::AgentMove { address_hex: address_hex.clone(), what: AgentAct::FundVec { deltas }, number, with }]);
        assert_eq!(n.has(&treasury(asset), asset)[1], 10);
    }
    let letter = n.mail(&key, &alice, &[4], 4);
    n.done(&key, vec![letter]);
    n.done(&key, vec![MempoolAction::AgentMove { address_hex: address_hex.clone(), what: AgentAct::Cut, number: 5, with: None }]);
    n.done(&key, vec![]);
    let op = open_slot(&manifest, &keys_dir, n.agent(&key).cut.as_ref().unwrap().slot + 1);
    let crank = n.agent_move(&key, &alice, AgentAct::Crank { opening_hex: Some(hex::encode(op.to_bytes())), shown_hex: None }, |keeper| Move::Crank { keeper, opening: Opening::default(), shown: None }, Moves::lamports(FEE as i64), 6);
    n.done(&key, vec![crank]);
    assert_eq!(n.agent(&key).asset_dues.len(), 3);
    for (number, (asset, amount)) in (7..).zip([(a, 3), (b, 5), (c, 7)]) {
        let collect = Move::CollectAsset { place: 0 };
        let receiver = (asset != a).then(|| wide(&alice.at(asset)));
        let tx = collect.step_asks(&wide(&key), n.agent(&key), number, receiver).unwrap().tx();
        let credit = Moves { lamports: 0, asset, amount };
        let (what, moves, at) = if receiver.is_some() {
            let receiver = party(&n, &alice, asset, tx, credit);
            (AgentAct::CollectAssetInto { place: 0, receiver }, Moves::default(), asset)
        } else {
            (AgentAct::CollectAsset { place: 0 }, credit, 0)
        };
        let with = Some(party(&n, &alice, 0, tx, moves));
        let action = MempoolAction::AgentMove { address_hex: address_hex.clone(), what, number, with };
        let touched = crate::book::touches(&n.sequencer, &action);
        assert!(touched.contains(&key) && touched.contains(&alice.at(0)) && touched.contains(&alice.at(at)));
        let result = n.done(&key, vec![action]);
        assert_eq!(result[0]["amount"], amount.to_string());
        assert_eq!(n.has(&alice.at(at), asset)[1], i128::from(amount));
        assert_eq!(n.has(&treasury(asset), asset)[1], 10 - i128::from(amount));
        assert_eq!(n.agent(&key).held_of(asset), 10 - amount as u128);
    }
    assert!(n.agent(&key).asset_dues.is_empty());
}

#[test]
fn a_leg_moves_one_asset_beside_lamports_and_a_brain_is_read_by_its_key() {
    assert_eq!(moves_of(-3, &[(7, 5), (7, 6), (9, 0)]).unwrap(), Moves { lamports: -3, asset: 7, amount: 11 });
    assert_eq!(moves_of(4, &[]).unwrap(), Moves::lamports(4));
    assert!(moves_of(0, &[(7, 5), (9, 1)]).unwrap_err().contains("one other asset"));

    let n = Net::new();
    let key = Brain::letters().digest();
    let v = brain_shown(&n.state, &key);
    let part = |what: &str| hex::decode(v[what].as_str().unwrap()).unwrap();
    assert_eq!(Brain::load(part("slbc_hex"), part("slrn_hex")).unwrap().digest(), key);
    assert_eq!(brain_shown(&n.state, &[1; 50]), Value::Null);
}
