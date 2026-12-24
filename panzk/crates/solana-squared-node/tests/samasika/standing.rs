// SPDX-License-Identifier: AGPL-3.0-or-later
//! What `/status` and `/light/batch` say of the producers, the final blocks and the sealed orders, in a network of four producers.

use std::cell::Cell;

use super::*;

/// The chain as the first producer holds it.
fn chain(s: &Sim) -> &[Block] {
    s.producer(0).chain().unwrap().blocks()
}

/// Two orders sealed to one round, by two payers, one of whom spoils its own: the number of the batch that has both, and the most that a producer said of them on the way, waiting
/// and in a block.
fn two_orders(s: &mut Sim, u: &[SigningKey]) -> (u64, [u64; 2]) {
    let sender = SlotSender::new(&s.manifest).unwrap();
    for _ in 0..5 {
        s.until("an open round", 60_000, |s| s.agree() && !s.producer(2).status()["slot_orders"].is_null());
        let status = s.producer(2).status();
        let id = s.ask(PeerId::Producer(2), RpcRequest::GetSlotColumns);
        let columns = s.replies[&id].clone().unwrap();
        let p = |k: &str| status["prices"][k].as_u64().unwrap();
        let asks = Asks { bits: transfer_bits(1, 1), tip: 10, prices: Prices { byte: p("byte"), bit: p("bit"), margin: p("margin") } };
        let (slot, inst) = (s.producer(2).head().unwrap().ledger.slot + 1, s.producer(2).env().inst);
        let sent = [0, 1].map(|n: usize| {
            let by = Payer { key: &u[n], account: key_of(&address(&u[n])), commitment: PLAIN, nonce: s.account(&u[n]).nonce, slot };
            let hidden = s.pay(&u[n], [0x77; 32], 2_000_000, 1);
            let (lane, ticket, mut ct) = sender.seal(&columns, &address(&u[n]), &blind_payload(&hidden)).unwrap();
            ct[1_000] ^= 4 * n as u8;
            let o = sender.order(&inst, &by, &asks, (lane, ticket, ct)).unwrap();
            let mut w = BinWriter::new();
            write_sealed_order(&mut w, &o);
            let action = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) };
            // To two producers, neither of whom knows who makes the batch.
            (s.ask(PeerId::Producer(2 + n as u32), RpcRequest::SubmitAction { action }), lane.seq)
        });
        let most = Cell::new([0; 2]);
        s.until("an answer to both", 60_000, |s| {
            for i in 0..4 {
                let r = &s.producer(i).status()["sealed_round"];
                let [waiting, proposed] = most.get();
                most.set([waiting.max(r["waiting"].as_u64().unwrap()), proposed.max(r["proposed"].as_u64().unwrap_or(0))]);
            }
            sent.iter().all(|o| s.replies.contains_key(&o.0))
        });
        let seq = sent[0].1;
        if sent.iter().all(|o| s.replies[&o.0].is_ok()) && s.tickets(seq).len() == 2 {
            return (seq, most.get());
        }
    }
    panic!("no round took the orders");
}

/// What `/status` and `/light/batch` say of the producers, the final blocks and the sealed orders is what the nodes have, at a light client too, which checks it itself.
#[test]
fn the_nodes_say_who_made_a_block_and_what_became_of_its_orders() {
    const FOUR: [u64; 4] = [30, 25, 25, 20];
    let mut s = Sim::staked(&FOUR, 96, None, 5);
    let u: Vec<SigningKey> = (0..USERS).map(user).collect();
    let light = PeerId::LightClient(0);
    let status = |s: &Sim, p: PeerId| s.nodes[&p].as_ref().unwrap().status();
    let num = |v: &Value| v.as_str().unwrap().parse::<u64>().unwrap();
    s.until("the deposits", 60_000, |s| s.settled() >= 2 && s.lamports(&u[1]) > 0);
    let (seq, [waiting, proposed]) = two_orders(&mut s, &u);
    assert!((1..=2).contains(&waiting) && proposed == 2, "{waiting} waited and {proposed} were in a block");
    s.until("the batch final everywhere, and its orders known to the light client", 60_000, |s| {
        s.agree() && s.live().filter(|n| !matches!(n.0, PeerId::Prover(_))).all(|n| n.1.last_certified().is_some_and(|f| f.number > seq))
            && status(s, light)["certified_seq"].as_u64() >= Some(seq) && status(s, light)["sealed"]["batches"].as_array().unwrap().iter().any(|b| b["seq"] == seq)
    });

    for p in [light, PeerId::Producer(0), PeerId::Producer(3), PeerId::Committee(1)] {
        let v = status(&s, p);
        // The producers, with the stake that counts for the next block.
        let list = v["producers"]["list"].as_array().unwrap();
        assert_eq!(list.iter().map(|x| num(&x["stake"])).collect::<Vec<_>>(), FOUR.map(|x| x * BOND), "{p:?}");
        assert_eq!(list.iter().map(|x| x["seats"].as_u64().unwrap()).collect::<Vec<_>>(), [1, 1, 1, 1]);
        let of = &v["producers"];
        assert_eq!((num(&of["total"]), num(&of["needed"]), num(&of["others"])), (100 * BOND, 200 * BOND / 3 + 1, 0));
        // The last blocks, by who won their slots.
        let blocks = of["blocks"].as_array().unwrap();
        assert_eq!(blocks.len(), 8.min(s.nodes[&p].as_ref().unwrap().chain().unwrap().blocks().len()));
        for b in blocks {
            let has = &s.nodes[&p].as_ref().unwrap().chain().unwrap().blocks()[b["seq"].as_u64().unwrap() as usize];
            assert_eq!((b["slot"].as_u64().unwrap(), b["producer"].as_u64().unwrap() as usize), (has.slot(), who(&s, &has.producer)));
            assert!(s.proposed[&has.slot()].contains_key(&has.producer));
            assert_eq!(b["slot_proof_checked"], true, "{p:?} checked every proof");
            assert_eq!(b["final"].as_bool().unwrap(), has.seq < s.nodes[&p].as_ref().unwrap().last_certified().unwrap().number);
        }
        let (last, final_seq) = (&of["final"], s.nodes[&p].as_ref().unwrap().last_certified().unwrap().number - 1);
        let signed: u64 = last["signers"].as_array().unwrap().iter().map(|i| FOUR[i.as_u64().unwrap() as usize] * BOND).sum();
        assert_eq!((last["seq"].as_u64().unwrap(), num(&last["signed"])), (final_seq, signed));
        assert!(signed >= num(&last["needed"]) && num(&last["total"]) == 100 * BOND);
        // The orders: any three of the four seats open them, and of these two one was spoiled. A member that was not asked to sign the batch any more does not know.
        assert_eq!((v["sealed"]["seats"].as_u64(), v["sealed"]["threshold"].as_u64()), (Some(4), Some(3)));
        let all = v["sealed"]["batches"].as_array().unwrap();
        match all.iter().find(|b| b["seq"] == seq) {
            Some(b) => assert_eq!(["locked", "opened", "void", "empty"].map(|k| b[k].as_u64().unwrap()), [2, 1, 1, 0], "{p:?}"),
            None => assert!(matches!(p, PeerId::Committee(_)), "{p:?} does not know what became of batch {seq}: {all:?}"),
        }
        assert!(all.iter().filter(|b| b["seq"] != seq).all(|b| b["locked"] == 0));
    }

    // The batch by its number, also when the light client was started again.
    let batch = |s: &mut Sim| {
        let id = s.ask(light, RpcRequest::GetBatch { seq });
        s.replies[&id].clone().unwrap()
    };
    let was = batch(&mut s);
    let has = chain(&s)[seq as usize].clone();
    assert_eq!((was["block"]["slot"].as_u64().unwrap(), was["block"]["producer"].as_u64().unwrap() as usize), (has.slot(), who(&s, &has.producer)));
    assert_eq!((&was["block"]["final"], &was["final"]["seq"], &was["sealed"]["opened"], &was["sealed"]["void"]), (&true.into(), &seq.into(), &1.into(), &1.into()));
    s.nodes.insert(light, None);
    s.up(light);
    let again = batch(&mut s);
    assert_eq!((&again["block"], &again["sealed"]), (&was["block"], &was["sealed"]));

    // A light client that was not told asks. It takes no lock of another batch, and no opening that is not of these orders.
    let shown = WireMsg::FetchOpened { seq };
    let opened = s.nodes.get_mut(&PeerId::Producer(1)).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: light, msg: shown }).unwrap();
    let [NodeEffect::Send { to, msg: WireMsg::OpenedBatch { batch_wire_hex, lock_cert_hex, slot_part_hex } }] = &opened[..] else { panic!("{opened:?}") };
    assert_eq!(*to, light);
    s.nodes.insert(light, None);
    std::fs::remove_file(s.dir.path().join(format!("{light:?}")).join("batches").join(format!("{seq}.orders"))).unwrap();
    s.up(light);
    assert!(batch(&mut s)["sealed"].is_null());
    let node = s.nodes.get_mut(&light).unwrap().as_mut().unwrap();
    let mut give = |slot_part_hex: Option<String>| {
        let msg = WireMsg::OpenedBatch { batch_wire_hex: batch_wire_hex.clone(), lock_cert_hex: lock_cert_hex.clone(), slot_part_hex };
        node.handle(NodeIn::Net { from: PeerId::Producer(1), msg })
    };
    assert!(give(None).unwrap_err().contains("nothing opens"));
    let part = slot_part_hex.clone().unwrap();
    assert!(give(Some(format!("{}00", part))).is_err());
    assert!(batch(&mut s)["sealed"].is_null());
    s.until("what it asked for", 30_000, |s| status(s, light)["sealed"]["batches"].as_array().unwrap().iter().any(|b| b["seq"] == seq && b["void"] == 1));

    // Three of the four go on, and the certificate has their stake.
    s.nodes.insert(PeerId::Producer(3), None);
    let n = s.producer(0).last_certified().unwrap().number;
    s.until("three more final blocks", 120_000, |s| status(s, light)["producers"]["final"]["seq"].as_u64().unwrap() >= n + 3);
    let last = &status(&s, light)["producers"]["final"];
    assert_eq!((num(&last["signed"]), &last["signers"]), (80 * BOND, &serde_json::json!([0, 1, 2])));
}
