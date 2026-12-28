// SPDX-License-Identifier: AGPL-3.0-or-later
//! One letter, one episode, two asset deliveries and one Soonvar promise.
use super::*;
use panzk_zkvm::solana_squared::{
    Deposit, evidence::Proof, agent::{Amount, AssetCap, Does, Letter, Mind, Move, Opening, Rule, Whom, store_key}, basket_market::Store,
};
use solana_squared_node::{
    agent::{DESK_LAMPORTS, home, shown}, book::Draft, markets::holding,
    wire::{AgentAct, AgentParty, decode_claim_proof, encode_claim_proof},
};

impl Pair {
    fn balance(&self, key: Root, asset: u64) -> i128 {
        net(&self.state.ledger.get(&key).unwrap().holds(), asset)
    }

    fn sign(&self, by: &SigningKey, id: u64, tx: Root, moves: Moves) -> AgentParty {
        let account = holding(&addr(by), id);
        let a = self.state.ledger.get(&account).unwrap().as_vk().unwrap();
        let claim = Claim::Leg { tx, key: account, commitment: COMMITMENT, moves, before: COMMITMENT,
            vk: vk_of(&VkDesc::Signer(addr(by))), nonce: a.nonce, slot: self.state.ledger.slot + 1 };
        let msg = wide(&claim.digest(&self.member.inst).unwrap());
        AgentParty { account, new_commitment: COMMITMENT,
            auth_hex: hex::encode(by.sign(&msg).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(by))) }
    }

    fn episode_batch(&mut self, entries: &[Entry], actions: Vec<MempoolAction>) -> Vec<Value> {
        let moves = actions.iter().filter(|a| matches!(a, MempoolAction::AgentMove { .. })).count();
        let a = self.batch(entries, actions);
        let proofs: Vec<_> = a.proofs.iter().map(|proof|
            decode_claim_proof(&encode_claim_proof(proof).unwrap()).unwrap()).collect();
        assert_eq!(proofs.iter().filter(|p| matches!(p, Proof::Agent(_))).count(), moves);
        self.member.prepare(a.batch.claims().iter().zip(&proofs)).unwrap();
        assert!(step::claims::stripped(&self.member.world, &self.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
        a.results.into_iter().map(Result::unwrap).collect()
    }
}

#[test]
fn proof_keygen_refuses_an_agent_without_a_verified_transition() {
    let dir = tempfile::tempdir().unwrap();
    // A proof room whose vault takes no roots cannot verify SovereignBook agent moves.
    let no_roots = KeygenOptions {
        producers: vec![30, 25, 25, 20], seats: 5, agent_lamports: DESK_LAMPORTS,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("no-roots"))
    };
    let why = generate_cluster_configs(&no_roots).unwrap_err();
    assert_eq!(why, "the batch proof cannot verify a native agent's moves");
    assert!(!no_roots.out_dir.join("network.toml").exists());

    // A proof room with roots generates a proved SovereignBook reflex genesis agent and beacon.
    let proved = KeygenOptions {
        producers: vec![30, 25, 25, 20], seats: 5, agent_lamports: DESK_LAMPORTS,
        ..KeygenOptions::new(dir.path().join("proved"))
    };
    let made = generate_cluster_configs(&proved).unwrap();
    assert!(made.manifest.takes_agents().unwrap());
    assert!(made.manifest.agent_shape().unwrap().is_some());
    assert!(made.manifest.agent_beacon.is_some());
    let g = made.manifest.genesis_agent.as_ref().expect("proved genesis agent");
    assert!(!g.shape_hex.is_empty());
}

/// Exercise native agent semantics, admission of its evidence by the member, and script replay in memory.
#[test]
fn two_assets_and_a_soonvar_in_one_episode() {
    let dir = tempfile::tempdir().unwrap();
    let made = solana_squared_node::cli::generate_network(&KeygenOptions {
        producers: vec![30,25,25,20], seats: 5, agent_lamports: DESK_LAMPORTS,
        max_seqs: 1, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(step::closed::mosaic::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    }, true).unwrap();
    let m = &made.manifest;
    let mut n = Pair::new(m, dir.path());
    // Both replicas verify native claims locally. No L1 settlement is attempted in this exercise.
    // The network must not offer this capability to wallets.
    let network = m.cipherclerk_network_json().unwrap();
    assert_eq!(network["settledBy"], "proof");
    assert!(network.get("agents").is_none());
    assert!(network.get("agentBrainShape").is_none() && network.get("agentBrainPin").is_none());
    let cfg = m.genesis_markets.as_ref().unwrap();
    let (a, b) = (cfg.goods[0].asset, cfg.goods[1].asset);
    let house = load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap();
    let alice = user(84);
    let fee = 5_000u64;
    let deposit = |(to, amount)| Entry { of: Deposit::value(amount, solana_key(&to)), brings: vec![] };
    let mut funding = cfg.deposits().unwrap();
    funding.push(m.genesis_agent.as_ref().unwrap().deposit().unwrap());

    let template = n.state.agents.values().next().unwrap();
    let mut terms = template.terms.clone();
    terms.asset_caps = [a,b].map(|asset| AssetCap { asset, epoch_cap: 20, reserve: 1 }).to_vec();
    let Mind::Reflex(rules) = &template.agent.mind else { unreachable!() };
    let promise = rules.iter().find(|r| r.tag == Some(2)).unwrap().does.iter()
        .find(|d| matches!(d, Does::Soon(_))).unwrap().clone();
    let pay = Does::PayVec { to: Whom::Sender,
        deltas: vec![(a, Amount::Lit(1)), (b, Amount::Lit(5)), (a, Amount::Lit(2))] };
    let mind = Mind::Reflex(vec![Rule { tag: Some(4), odds: 256, times: 1, does: vec![pay, promise] }]);
    let key = home(&terms, &mind, 42, None);
    let make = MempoolAction::AgentCreate {
        terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 42, brain: None,
    };
    // The unmodified proof environment must refuse this very agent.
    let mut draft = Draft::new(&mut n.maker, &n.state, &[]).unwrap();
    let why = draft.offer(&mut n.maker, make.clone().into()).unwrap_err();
    assert!(why.contains("manifest names no proof of an agent's moves"), "{why}");

    // Switch only these in-memory replicas to native evidence. Leaving
    // proved set would still require a proof for each unshaped leg.
    for replica in [&mut n.maker, &mut n.member] {
        assert!(replica.proved && replica.claimless);
        assert!(replica.world.agents.shape.is_none() && replica.world.agents.brain_shape.is_none());
        replica.claimless = false;
        replica.proved = false;
    }
    n.episode_batch(&funding.into_iter().map(deposit).collect::<Vec<_>>(), vec![]);
    let account = |number| MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(addr(&alice))), commitment: COMMITMENT,
        number, signer_pubkey_hex: Some(hex::encode(addr(&alice))) };
    n.episode_batch(&[], vec![make, account(0), account(b)]);
    let recipient = account_of(&alice);
    n.episode_batch(&[deposit((address_of(&recipient), fee))], vec![]);
    let tx = |n: &Pair, action: Move, number, into|
        action.step_asks(&wide(&key), &n.state.agents[&key].agent, number, into).unwrap().tx();
    let step = |what, number, with| MempoolAction::AgentMove { address_hex: hex_of(&key), what, number, with };
    let treasury = |asset| if asset == a { key } else { store_key(&Store { market: wide(&key), asset }) };
    for (number, asset) in [(1, a), (2, b)] {
        let deltas = vec![(asset, 10)];
        let source = holding(&addr(&house), asset);
        let before = n.balance(source, asset);
        let fund = Move::FundVec { from: wide(&source), deltas: deltas.clone() };
        let party = n.sign(&house, asset, tx(&n, fund, number, None), Moves { lamports: 0, asset, amount: -10 });
        n.episode_batch(&[], vec![step(AgentAct::FundVec { deltas }, number, Some(party))]);
        assert_eq!(n.balance(source, asset), before - 10);
        assert_eq!(n.balance(treasury(asset), asset), 10);
    }

    let letter = Move::Mail(Letter { sender: wide(&recipient), words: vec![4], fee });
    let from = n.sign(&alice, 0, tx(&n, letter, 3, None), Moves::lamports(-(fee as i64)));
    n.episode_batch(&[], vec![step(AgentAct::Mail { words: vec![4], fee }, 3, Some(from))]);
    n.episode_batch(&[], vec![step(AgentAct::Cut, 4, None)]);
    n.episode_batch(&[], vec![]);
    let cut_slot = n.state.agents[&key].agent.cut.as_ref().unwrap().slot + 1;
    let cfg = m.agent_beacon.as_ref().unwrap();
    let mut beacon = solana_squared_node::beacon::Beacon::open(Some(cfg), None).unwrap();
    for i in 0..m.members.len() {
        let p = made.keys_dir.join(format!("committee-{i}.master.key.{}", solana_squared_node::beacon::FILE));
        let mut b = solana_squared_node::beacon::Beacon::open(Some(cfg), Some(&p)).unwrap();
        for (s, own) in b.due(std::iter::once(cut_slot), cut_slot, 0, 100) {
            for (j, x) in own { beacon.take(s, j, x).unwrap(); }
        }
    }
    let opening = beacon.opening(cut_slot).unwrap();
    let crank = Move::Crank { keeper: wide(&recipient), opening: Opening::default(), shown: None };
    let keeper = n.sign(&alice, 0, tx(&n, crank, 5, None), Moves::lamports(fee as i64));
    n.episode_batch(&[], vec![step(AgentAct::Crank { opening_hex: Some(hex::encode(opening.to_bytes())), shown_hex: None }, 5, Some(keeper))]);
    assert_eq!(n.balance(recipient, NATIVE), i128::from(fee));
    let v = shown(&key, &n.state.agents[&key], n.state.ledger.slot, &solana_squared_node::beacon::Beacon::default());
    assert_eq!(num(&v["episodes"]), 1);
    assert_eq!(v["last"]["refused"], json!([]));
    assert_eq!(v["asset_dues"].as_array().unwrap().len(), 2);
    let market = v["soon_ports"].as_array().unwrap().iter().find(|p| p["name"] == "market").unwrap();
    assert_eq!(market["last"]["key"], market["key"]);
    assert_eq!(market["last"]["mode"], "arg");
    assert!(num(&market["last"]["id"]) > 0);
    let root = n.state.ledger.commitment();
    let wrong = step(AgentAct::CollectAsset { place: 0 }, 6, None);
    let mut draft = Draft::new(&mut n.maker, &n.state, &[]).unwrap();
    let why = draft.offer(&mut n.maker, wrong.into()).unwrap_err();
    assert!(why.contains("is not here"), "{why}");
    assert_eq!(n.state.ledger.commitment(), root);

    for (number, asset, amount, id) in [(6, a, 3, 0), (7, b, 5, b)] {
        let into = holding(&addr(&alice), id);
        let digest = tx(&n, Move::CollectAsset { place: 0 }, number, (id != 0).then(|| wide(&into)));
        let credit = Moves { lamports: 0, asset, amount };
        let (what, moves) = if id == 0 {
            (AgentAct::CollectAsset { place: 0 }, credit)
        } else {
            let receiver = n.sign(&alice, id, digest, credit);
            (AgentAct::CollectAssetInto { place: 0, receiver }, Moves::default())
        };
        let party = n.sign(&alice, 0, digest, moves);
        let r = n.episode_batch(&[], vec![step(what, number, Some(party))]);
        assert_eq!(num(&r[0]["amount"]), amount as u64);
        assert_eq!(n.balance(into, asset), i128::from(amount));
        assert_eq!(n.balance(treasury(asset), asset), 10 - i128::from(amount));
    }
    let settled = &n.state.agents[&key].agent;
    assert!(settled.asset_dues.is_empty());
    assert_eq!([settled.held_of(a), settled.held_of(b)], [7,5]);
    assert_eq!(n.state.ledger.get(&key).unwrap().as_vk().unwrap().commitment, wide(&step::short(&settled.commitment())));
}
