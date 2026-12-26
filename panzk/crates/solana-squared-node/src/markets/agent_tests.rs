// SPDX-License-Identifier: AGPL-3.0-or-later
//! The agent that a network begins with, in the ledger: a sequencer that proves and a member that does not make the same batches of what is done with it.

use panzk_zkvm::solana_squared::agent::{Act, Agent, Brain, Letter, Move};

use super::*;
use crate::agent::{DESK_LAMPORTS, brain_shown, moves_of, shown, word_moving};
use crate::wire::{AgentAct, AgentParty};

const FEE: u64 = 5_000;

/// A network of four producers after its first deposits, and the agent that it began with.
fn desk() -> (Net, Root) {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, producers: vec![30, 25, 25, 20], seats: 5, agent_lamports: DESK_LAMPORTS, ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&o).unwrap();
    // As a node reads it.
    let m = crate::config::NetworkManifest::load(&made.network).unwrap();
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    sequencer.house = Some(load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap());
    let state = DeskState::genesis(&member, &m).unwrap();
    let key = *state.agents.keys().next().expect("an agent from the beginning");
    let mut n = Net { _dir: dir, sequencer, member, state, told: vec![] };
    let mut first = m.genesis_markets.as_ref().unwrap().deposits().unwrap();
    first.push(m.genesis_agent.as_ref().unwrap().deposit().unwrap());
    n.next_block();
    n.batch(&first, vec![]);
    (n, key)
}

impl Net {
    /// The draw of the block before the batch that is made next.
    fn next_block(&mut self) {
        let drawn = Some([self.state.seq + 1, 0xd4a3, 5, 6]);
        (self.sequencer.drawn, self.member.drawn) = (drawn, drawn);
    }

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
        self.next_block();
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
    let (mut n, key) = desk();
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
    let crank = n.agent_move(&key, &b, AgentAct::Crank { shown_hex: None }, |keeper| Move::Crank { keeper, shown: None }, Moves::lamports(4 * FEE as i64), 8);
    n.done(&key, vec![crank]);

    let kept = &n.state.agents[&key];
    let o = &kept.last.as_ref().expect("an episode").outcome;
    assert_eq!((o.refused.len(), o.acts.iter().filter(|x| matches!(x, Act::Soon(_))).count()), (2, 4));
    assert_eq!((kept.agent.treasury, kept.agent.spent), (DESK_LAMPORTS - 70_000, 70_000));
    assert_eq!((kept.agent.asset_vaults[0].treasury, kept.agent.asset_vaults[0].spent), (had.treasury - 500, 1_000));
    let v = shown(&key, kept, n.slot());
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
    let crank = n.agent_move(&key, &b, AgentAct::Crank { shown_hex: None }, |keeper| Move::Crank { keeper, shown: None }, Moves::lamports(FEE as i64), 13);
    n.done(&key, vec![crank]);
    let second = promises(&n.state.agents[&key].last.as_ref().unwrap().outcome);
    assert_eq!(second.len(), 1);
    assert!(first.is_disjoint(&second));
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
