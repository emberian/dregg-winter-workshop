// SPDX-License-Identifier: AGPL-3.0-or-later
//! A maker can be the last producer to open its own locked batch.
use super::*;
use solana_squared_node::prover_market::Event as Proof;
use solana_squared_node::till::Till;
use solana_squared_node::wal::{Wal, WalRecord};
use solana_squared_node::wire::PreconfReceipt;

// Reopen the same maker at the same lock for several delivery orders.
// Only this stopped producer's local directory is copied, never the vault.
fn copy_stopped(from: &std::path::Path, to: &std::path::Path) {
    copy_prefix(from, to, false);
}

fn copy_legacy(from: &std::path::Path, to: &std::path::Path) {
    copy_prefix(from, to, true);
}

fn copy_prefix(from: &std::path::Path, to: &std::path::Path, legacy: bool) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        if legacy && entry.file_name() == "maker-credits" { continue; }
        let path = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_stopped(&entry.path(), &path);
        } else {
            std::fs::copy(entry.path(), path).unwrap();
        }
    }
}

// Only this copied producer is outside Sim::nodes. Route its requests
// and both roles' replies through Sim's actual fanout and wire codec.
// Select just the new packets so no queued live traffic is consumed.
fn responses(s: &mut Sim, maker: PeerId, seq: u64, effects: Vec<NodeEffect>) -> Vec<NodeIn> {
    let sent = s.count;
    for effect in effects {
        if matches!(&effect, NodeEffect::Broadcast { msg: WireMsg::SampleDa { seq: n, include_full_data: true }, .. } if *n == seq) {
            s.carry(maker, effect);
        }
    }
    let sent_to = |s: &mut Sim, after| {
        let keys: Vec<_> = s.queue.keys().filter(|(_, i)| *i > after).copied().collect();
        keys.into_iter().map(|key| s.queue.remove(&key).unwrap()).collect::<Vec<_>>()
    };
    let requests = sent_to(s, sent);
    let replies = s.count;
    let mut servers = BTreeSet::new();
    for packet in requests {
        let Event::Packet { from, to, msg: m @ WireMsg::SampleDa { .. } } = packet else { panic!("expected SampleDa") };
        assert_eq!(from, maker);
        assert_ne!(to, maker);
        servers.insert(to);
        s.feed(to, NodeIn::Net { from, msg: m });
    }
    for peer in s.nodes.keys().filter(|p| matches!(p, PeerId::Committee(_) | PeerId::Producer(_)) && **p != maker) {
        assert!(servers.contains(peer), "missing request to {peer:?}");
    }
    sent_to(s, replies).into_iter().map(|packet| {
        let Event::Packet { from, to, msg: msg @ WireMsg::PublishDaStrip { seq: n, .. } } = packet else { panic!("expected published batch") };
        assert_eq!((to, n), (maker, seq));
        NodeIn::Net { from, msg }
    }).collect()
}

// Each non-empty block can require a body before the next lock is
// usable. Serve real requests, including the following pages of locks.
fn catch_chain(s: &mut Sim, node: &mut NodeCore, peer: PeerId, target: u64) {
    let maker = node.peer_id;
    for _ in 0..32 {
        let k = node.chain().unwrap();
        if k.locked() >= target { return; }
        let request = WireMsg::FetchChain { from: k.lacks_from(), have: k.have(&k.tip().root()) };
        let mut asks = vec![(peer, request)];
        while let Some((to, msg)) = asks.pop() {
            let reply = s.nodes.get_mut(&to).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: maker, msg }).unwrap()
                .into_iter().find_map(|e| match e {
                    NodeEffect::Send { to: who, msg } if who == maker => Some(NodeIn::Net { from: to, msg }),
                    _ => None,
                }).expect("no chain or body at the peer");
            for e in node.handle(reply).unwrap() {
                match e {
                    NodeEffect::Send { to, msg: m @ WireMsg::FetchBody { .. } } => asks.push((to, m)),
                    NodeEffect::Broadcast { msg: m @ WireMsg::FetchBody { .. }, .. } => asks.push((peer, m)),
                    _ => {}
                }
            }
        }
        let k = node.chain().unwrap();
        eprintln!("chain catch-up: locked {}, next {}, target {target}", k.locked(), k.next_seq());
    }
    assert!(node.chain().unwrap().locked() >= target);
}

#[test]
fn void_refunds_survive_another_producer_settling() {
    let dir = tempfile::tempdir().unwrap();
    // Even when the largest producer is the maker, the rest must
    // have enough stake to finalize the opened block without it.
    let stakes = [300, 250, 200, 200, 50];
    let o = KeygenOptions {
        drawn: Some([47; 32]), pool: false, tickets: 0, lease_slots: KeygenOptions::new(dir.path()).lease_slots,
        ..options(&stakes, 32, 5, dir.path())
    };
    let mut s = Sim::with_checkpoints(dir, o, None, true, std::num::NonZeroU64::new(3));
    let producer = PeerId::Producer;
    s.until("funded accounts and an open round", 180_000, |s| {
        s.settled() > 0 && s.agree() && s.producer(0).head().unwrap().seq == s.settled()
            && !s.producer(0).status()["slot_orders"].is_null()
    });
    let seq = s.settled();
    eprintln!("refund fixture opened at batch {seq}");
    // The simulator is paused between events; no role has a writer
    // thread. Save the pre-order prefixes for the independent sharing
    // replay before we know which producer will make the batch.
    let prefixes = tempfile::tempdir().unwrap();
    for i in 0..5 {
        let name = format!("{:?}", producer(i));
        copy_stopped(&s.dir.path().join(&name), &prefixes.path().join(name));
    }
    let sender = SlotSender::new(&s.manifest).unwrap();
    let status = s.producer(0).status();
    let id = s.ask(producer(0), RpcRequest::GetSlotColumns);
    let columns = s.replies[&id].clone().unwrap();
    let price = |k: &str| status["prices"][k].as_u64().unwrap();
    let asks = Asks { bits: transfer_bits(1, 1), tip: 10, prices: Prices { byte: price("byte"), bit: price("bit"), margin: price("margin") } };
    let set = status["slot_orders"]["key_set_bytes"].as_u64().unwrap();
    let reserve = set * asks.prices.byte;
    assert!(reserve > 1);
    // Nobody can open the orders yet. Both payers sign the ordinary price and the
    // entire reserve on the bytes they send. One published key set serves both.
    let seats: Vec<_> = (0..5).map(PeerId::Committee).collect();
    s.weather.now = s.now;
    s.weather.takes(&scenario::Step::Keeps { who: seats.clone(), ms: 120_000 });
    let mut orders = [user(0), user(1)].map(|u| {
        let payer = address(&u);
        let by = Payer { key: &u, account: key_of(&payer), commitment: PLAIN, nonce: s.account(&u).nonce, slot: s.producer(0).head().unwrap().ledger.slot + 1 };
        let payload = blind_payload(&s.pay(&u, [0x77; 32], 2_000_000, 1));
        let (lane, ticket, mut ct) = sender.seal(&columns, &payer, &payload).unwrap();
        assert_eq!(lane.seq, seq);
        ct[1_000] ^= 4;
        let [normal, most] = slot_fees(&asks.prices, set, ct.len(), asks.bits, asks.tip).unwrap();
        assert_eq!(most - normal, reserve);
        let order = sender.order(&s.producer(0).env().inst, &by, &asks, (lane, ticket, ct)).unwrap();
        let mut w = BinWriter::new();
        write_sealed_order(&mut w, &order);
        let action = MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) };
        let ids = [0, 1].map(|i| s.ask(producer(i), RpcRequest::SubmitAction { action: action.clone() }));
        (ticket, payer, most, ids)
    });
    orders.sort_by_key(|o| o.0);
    s.until("the lock, before any release", 120_000, |s| (0..5).all(|i| s.producer(i).chain().unwrap().locked() > seq));
    assert_eq!(s.tickets(seq), orders.map(|o| o.0));
    let index = who(&s, &s.blocks()[seq as usize].producer) as usize;
    assert!(3 * stakes[index] < stakes.iter().sum::<u64>());
    let maker = producer(index as u32);
    // Preserve the actual signed replies to the maker, delayed across its restart.
    s.keep = true;
    s.silent.extend(seats);
    s.weather.clears();
    // Stake rounds down to zero seats for some voters. They still sign
    // the release but cannot include a slot key. Require all five replies
    // and the complete set of seats, including those beyond the threshold.
    let seating = s.manifest.slot_keys.as_ref().unwrap().seating.clone();
    let release = |to, m: &WireMsg| to == maker && matches!(m, WireMsg::TicketReleaseReply { seq: n, signature_hex: Some(_), .. } if *n == seq);
    s.until("the members answered the maker", 30_000, |s| {
        s.letters.iter().filter(|(_, to, m)| release(*to, m)).map(|(p, _, _)| p).collect::<BTreeSet<_>>().len() == 5
    });
    s.falls(maker, false, 1 << 40);
    eprintln!("batch {seq} locked by {maker:?}, releases held");
    s.silent.clear();
    let mut delayed = vec![];
    for (from, to, msg) in std::mem::take(&mut s.letters) {
        if release(to, &msg) {
            let WireMsg::TicketReleaseReply { member, slot_key_hex, .. } = &msg else { unreachable!() };
            assert_eq!(from, PeerId::Committee(*member));
            let keys = slot_key_hex.as_ref().map(|b| {
                solana_squared_node::slots::decode_slot_keys(&hex::decode(b).unwrap()).unwrap()
            }).unwrap_or_default();
            assert!(keys.iter().map(|k| k.1.member as u32).eq(seating.of(*member)));
            delayed.push(NodeIn::Net { from, msg });
        } else {
            s.send(from, to, msg);
        }
    }
    // The same locked block with a sharing policy active before the
    // lock. Reopening it with sharing disabled must preserve that split.
    let shared = prefixes.path().join(format!("{maker:?}"));
    let witness = u32::from(maker == producer(0));
    let mut shadow = s.open_with_fees(maker, shared.clone(), true);
    let before_lock_settled = s.l1.observe_vault().unwrap();
    assert_eq!(before_lock_settled.seq, seq);
    shadow.handle(NodeIn::L1Observed(before_lock_settled.clone())).unwrap();
    shadow.handle(NodeIn::Tick { now_ms: s.now, l1_slot: before_lock_settled.slot }).unwrap();
    catch_chain(&mut s, &mut shadow, producer(witness), seq + 1);
    assert_eq!(shadow.head().unwrap().seq, seq);
    let lock = format!("maker-credits/lock-{seq}");
    assert!(shared.join(&lock).is_file(), "shared liability recorded at lock");
    assert!(s.dir.path().join(format!("{maker:?}")).join(&lock).is_file(), "refund liability recorded at lock");
    assert_eq!(shadow.chain().unwrap().block(seq).unwrap().producer, s.producer(witness).chain().unwrap().block(seq).unwrap().producer);
    drop(shadow);
    let start = s.acts.len();
    s.until("another producer's proof settled the batch", 240_000, |s| s.settled() > seq);
    assert!(s.proved.contains(&seq) && s.acts[start..].iter().any(|(p, a, r)| *p != maker && a == "SettleTrustlessProof" && r.is_ok()));
    let seen = s.l1.observe_vault().unwrap();
    assert_eq!(seen.seq, seq + 1);
    eprintln!("proved by another producer, vault at {}, reserve {reserve}", seen.seq);
    for (_, payer, most, ids) in orders {
        let receipt: PreconfReceipt = serde_json::from_value(s.replies[&ids[witness as usize]].clone().unwrap()).unwrap();
        assert_eq!(receipt.seq, seq);
        let wallet = s.producer(witness).head().unwrap().ledger.get(&key_of(&payer)).unwrap().as_vk().unwrap();
        assert_eq!(net(&wallet.port, NATIVE), i128::from(100 * SOL - most));
    }

    // Ask a live producer for the actual certified script. No maker
    // release has arrived, and the signer serving the strip is not its maker.
    s.run(100);
    let from = producer(witness);
    let strip = s.nodes.get_mut(&from).unwrap().as_mut().unwrap()
        .handle(NodeIn::Net { from: maker, msg: WireMsg::SampleDa { seq, include_full_data: true } }).unwrap()
        .into_iter().find_map(|e| match e {
            NodeEffect::Send { to, msg: msg @ WireMsg::PublishDaStrip { seq: n, script_hex: Some(_), .. } }
                if to == maker && n == seq => Some(NodeIn::Net { from, msg }),
            _ => None,
        }).expect("certified DA response with the settled batch's script");
    let want = [reserve / 2, reserve.div_ceil(2)];
    let due = |t: &Till| orders.map(|o| t.owes(&o.1));
    let observe = || NodeIn::L1Observed(seen.clone());
    let tick = || NodeIn::Tick { now_ms: s.now, l1_slot: seen.slot };
    let mut results = vec![];
    for (script, crash) in [(false, true), (true, true), (false, false), (true, false)] {
        let dir = tempfile::tempdir().unwrap();
        copy_stopped(&s.dir.path().join(format!("{maker:?}")), dir.path());
        let restart = || s.open_node(maker, dir.path().to_owned());
        let open = || Till::open(&dir.path().join("provers")).unwrap();
        let (mut node, mut till) = (restart(), open());
        assert_eq!(node.head().unwrap().seq, seq);
        let mut early = false;
        for input in [observe(), tick()] {
            for effect in node.handle(input).unwrap() {
                if let NodeEffect::Proofs(event) = effect {
                    early |= matches!(event, Proof::Settled { next } if next > node.head().unwrap().seq);
                    till.hears(event.map(|_| None), 0).unwrap();
                }
            }
        }
        assert_eq!(node.head().unwrap().seq, seq);
        let mut credits = 0;
        let mut offered = None;
        // Drop the effects as a failed enclosing handler would, or crash
        // immediately after the first Credit reaches the separate journal.
        for input in script.then_some(&strip).into_iter().chain(&delayed) {
            let effects = node.handle(input.clone()).unwrap();
            if script && credits == 0 && node.head().unwrap().seq == seq {
                panic!("the certified script did not advance the locked maker");
            }
            for effect in effects {
                if let NodeEffect::Proofs(event) = effect {
                    if matches!(event, Proof::Credit { seq: n, .. } if n == seq) {
                        credits += 1;
                        if crash && credits == 1 {
                            till.hears(event.map(|_| None), 0).unwrap();
                            offered = Some(event.map(|_| None));
                        }
                    }
                }
            }
            if crash && credits >= 2 { break; }
        }
        assert_eq!(node.head().unwrap().seq, seen.seq);
        assert_eq!(due(&till), [0, 0]);
        let mut live = None;
        if !crash {
            for e in node.handle(observe()).unwrap() {
                if let NodeEffect::Proofs(event) = e {
                    till.hears(event.map(|_| None), 0).unwrap();
                }
            }
            live = Some(due(&till));
        }
        drop((node, till));
        assert!(Wal::read(dir.path()).unwrap().0.iter().any(|r| matches!(r, WalRecord::LedgerStep { seq: n, .. } if *n == seq)));
        // A late credit may return Ok even when it was discarded. Reopen
        // the journal independently to distinguish a write from an offer.
        let persisted: Vec<_> = {
            let (journal, _) = solana_squared_node::prover_journal::Journal::open(&dir.path().join("provers")).unwrap();
            journal.made.changes().filter(|e| matches!(e, Proof::Credit { seq: n, .. } if *n == seq)).collect()
        };
        if crash {
            // Simulate an upgrade after an old-format LedgerStep and a
            // partial journal commit, before any local maker records
            // existed. The original directory remains intact.
            let legacy = tempfile::tempdir().unwrap();
            copy_legacy(dir.path(), legacy.path());
            let mut node = s.open_node(maker, legacy.path().to_owned());
            let mut till = Till::open(&legacy.path().join("provers")).unwrap();
            for e in node.handle(observe()).unwrap() {
                if let NodeEffect::Proofs(event) = e { till.hears(event.map(|_| None), 0).unwrap(); }
            }
            assert_eq!(due(&till), want, "legacy step, script={script}");
        }
        let mut replay = vec![];
        for _ in 0..2 {
            let mut node = restart();
            assert_eq!(node.head().unwrap().seq, seen.seq);
            let mut till = open();
            for _ in 0..2 {
                for e in node.handle(observe()).unwrap() {
                    if let NodeEffect::Proofs(event) = e {
                        till.hears(event.map(|_| None), 0).unwrap();
                    }
                }
                replay.push(due(&till));
            }
        }
        eprintln!("script={script}, crash={crash}, premature={early}, offered={credits}, pending on disk={}, live={live:?}, replay={replay:?}, want={want:?}", persisted.len());
        results.push((script, crash, early, credits, offered, persisted, live, replay));
    }
    // An old locked prefix has a real maker and the original orders,
    // but no saved sharing policy. Enabling sharing on upgrade cannot
    // manufacture a committee, producer or prover entitlement.
    for script in [true, false] {
        let old = tempfile::tempdir().unwrap();
        copy_legacy(&s.dir.path().join(format!("{maker:?}")), old.path());
        let mut node = s.open_with_fees(maker, old.path().to_owned(), true);
        let mut till = Till::open(&old.path().join("provers")).unwrap();
        assert_eq!(node.head().unwrap().seq, seq);
        assert!(node.chain().unwrap().locked() > seq);
        let mut amounts = BTreeMap::new();
        for input in [observe(), tick()].into_iter().chain(script.then_some(strip.clone())).chain(delayed.iter().cloned()).chain([observe()]) {
            for e in node.handle(input).unwrap() {
                if let NodeEffect::Proofs(event) = e {
                    match event {
                        Proof::Collected { seq: n, .. } if n == seq => panic!("no retained policy for proving fees"),
                        Proof::Credit { seq: n, who, lamports } if n == seq => {
                            assert_eq!(*amounts.entry(who).or_insert(lamports), lamports);
                        }
                        _ => {}
                    }
                    till.hears(event.map(|_| None), 0).unwrap();
                }
            }
        }
        assert_eq!(amounts, orders.map(|o| o.1).into_iter().zip(want).collect());
        assert_eq!(due(&till), want);
        drop((node, till));
        let node = s.open_node(maker, old.path().to_owned());
        let status = node.status();
        let audit = &status["maker_credits"];
        let rest = orders.iter().map(|o| o.2 - reserve).sum::<u64>();
        assert!(rest > 0);
        assert_eq!(audit["fees_without_policy_lamports"], rest.to_string());
        assert_eq!(audit["unknown_policy_batches"], 1);
        assert_eq!(audit["unassigned_committee_lamports"], "0");
        eprintln!("old lock, script={script}, exact refunds {want:?}, {rest} fees with unknown policy");
    }
    // Sharing was on when this producer took the lock. Switch it off
    // before either the opening or certified script reaches the maker.
    let mut ordinary = None;
    for script in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        copy_stopped(&shared, dir.path());
        let mut node = s.open_node(maker, dir.path().to_owned());
        node.handle(observe()).unwrap();
        node.handle(tick()).unwrap();
        let fees = |fx: Vec<NodeEffect>| fx.into_iter().filter_map(move |e| match e {
            NodeEffect::Proofs(event @ (Proof::Collected { seq: n, .. } | Proof::Credit { seq: n, .. })) if n == seq => Some(event),
            _ => None,
        });
        let mut initial = vec![];
        for input in script.then_some(&strip).into_iter().chain(&delayed) {
            initial.extend(fees(node.handle(input.clone()).unwrap()));
            if node.head().unwrap().seq == seen.seq { break; }
        }
        assert_eq!(node.head().unwrap().seq, seen.seq);
        assert!(initial.len() > 2, "sharing must add a real allocation: {initial:?}");
        if let Some(earlier) = &ordinary { assert_eq!(&initial, earlier); }
        ordinary = Some(initial.clone());
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        till.hears(initial[0].map(|_| None), 0).unwrap();
        drop((node, till));
        let mut node = s.open_node(maker, dir.path().to_owned());
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        let fx = node.handle(observe()).unwrap();
        let mut received = vec![];
        for e in fx {
            if let NodeEffect::Proofs(event) = e {
                if let Proof::Credit { seq: n, .. } | Proof::Collected { seq: n, .. } = event
                    && n == seq
                {
                    received.push(event);
                }
                till.hears(event.map(|_| None), 0).unwrap();
            }
        }
        assert_eq!(received, initial);
        assert_eq!(due(&till), want);
        for e in received {
            if let Proof::Credit { who, lamports, .. } = e { assert_eq!(till.owes(&who), lamports); }
        }
        eprintln!("full maker allocation preserved across restart, script={script}, entries={}", initial.len());
    }
    // Settle a further batch on the same vault. The maker has seen the
    // earlier settlement, but by the time it gets the script L1 is ahead.
    // The earlier end is real. A min(head, L1) boundary could split a root.
    s.keep = false;
    for i in 0..5 { s.give(producer(i)); }
    s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
    s.until("the next proof and snapshot", 240_000, |s| s.settled() > seen.seq);
    let later = s.l1.observe_vault().unwrap();
    assert!(s.proved.contains(&seen.seq));
    assert_eq!(later.inbox, seen.inbox + 1);
    assert!(later.seq > seen.seq && (seen.seq..later.seq).all(|n| s.proved.contains(&n)));
    s.run(500);
    let dir = tempfile::tempdir().unwrap();
    copy_stopped(&s.dir.path().join(format!("{maker:?}")), dir.path());
    let (mut node, mut till) = (s.open_node(maker, dir.path().to_owned()), Till::open(&dir.path().join("provers")).unwrap());
    let poll = || NodeIn::L1Observed(later.clone());
    let mut heard = vec![];
    let record = |effects: Vec<NodeEffect>, t: &mut Till, ends: &mut Vec<u64>| {
        for e in effects {
            if let NodeEffect::Proofs(event) = e {
                if let Proof::Settled { next } = event { ends.push(next); }
                t.hears(event.map(|_| None), 0).unwrap();
            }
        }
    };
    for event in [observe(), NodeIn::Tick { now_ms: s.now, l1_slot: seen.slot }, poll()] {
        record(node.handle(event).unwrap(), &mut till, &mut heard);
    }
    assert!(heard.iter().all(|n| *n <= seq));
    assert_eq!(node.head().unwrap().seq, seq);
    record(node.handle(strip.clone()).unwrap(), &mut till, &mut heard);
    assert_eq!(node.head().unwrap().seq, seen.seq);
    record(node.handle(poll()).unwrap(), &mut till, &mut heard);
    assert_eq!(heard.last(), Some(&seen.seq));
    assert_eq!(due(&till), want, "a moving L1 tip cannot starve an earlier observed settlement");
    drop((node, till));

    // A whole state is a valid checkpoint but does not name the charged
    // void payers. Exercise the actual FetchWhole and StatePart exchange.
    let every = s.manifest.whole_every.get();
    let mut prior = 0;
    for (interrupted, renamed, after_pruning, local) in [
        (true, false, false, false), (false, true, false, false),
        (false, false, false, false), (false, false, true, false), (false, false, true, true),
    ] {
        if after_pruning && !local {
            // Force another real checkpoint on this same vault. The older
            // scripts then leave the committee shelf, but not the producers'.
            while s.settled() < prior + every {
                let before = s.l1.observe_vault().unwrap();
                s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
                s.until("another deposit proved and settled", 240_000, |s| {
                    s.l1.observe_vault().unwrap().inbox == before.inbox + 1
                });
                assert!((before.seq..s.settled()).all(|n| s.proved.contains(&n)));
            }
            s.run(500);
        }
        let later = s.l1.observe_vault().unwrap();
        let poll = || NodeIn::L1Observed(later.clone());
        let dir = tempfile::tempdir().unwrap();
        let stopped = s.dir.path().join(format!("{maker:?}"));
        copy_stopped(if local { &shared } else { &stopped }, dir.path());
        let mut node = s.open_node(maker, dir.path().to_owned());
        if local {
            // The full certified batch reached the producer before L1's
            // answer. Its checked shelf survives both ledger checkpoints.
            node.handle(NodeIn::L1Observed(before_lock_settled.clone())).unwrap();
            node.handle(NodeIn::Tick { now_ms: s.now, l1_slot: before_lock_settled.slot }).unwrap();
            node.handle(strip.clone()).unwrap();
            assert_eq!(node.head().unwrap().seq, seq);
            assert!(dir.path().join(format!("published/{seq}.script")).is_file());
        }
        node.handle(observe()).unwrap();
        node.handle(poll()).unwrap();
        node.handle(NodeIn::Tick { now_ms: s.now, l1_slot: later.slot }).unwrap();
        catch_chain(&mut s, &mut node, from, later.seq);
        assert!(node.chain().unwrap().locked() >= later.seq);
        let mut ask = |to, msg| {
            s.nodes.get_mut(&to).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: maker, msg }).unwrap()
                .into_iter().find_map(|e| match e {
                    NodeEffect::Send { to: who, msg } if who == maker => Some(NodeIn::Net { from: to, msg }),
                    _ => None,
                }).expect("the peer answered the maker")
        };
        let mut bare = strip.clone();
        let NodeIn::Net { msg: WireMsg::PublishDaStrip { script_hex, .. }, .. } = &mut bare else { unreachable!() };
        *script_hex = None;
        let whole = ask(PeerId::Committee(0), WireMsg::FetchWhole { above: seq });
        let NodeIn::Net { msg: WireMsg::PublishDaStrip { seq: last, after_hex, .. }, .. } = &whole else { panic!("no certified checkpoint") };
        let checkpoint = *last + 1;
        let signed = solana_squared_node::again::After::from_bytes(&hex::decode(after_hex).unwrap()).unwrap().whole.unwrap();
        assert!(checkpoint > seen.seq && checkpoint <= later.seq && checkpoint.is_multiple_of(every));
        if local { assert_eq!(checkpoint, prior); }
        else if after_pruning { assert!(checkpoint >= prior + every); }
        prior = checkpoint;
        eprintln!("vault {}, checkpoint {checkpoint}, {} parts, interrupted {interrupted}", later.seq, signed.parts());
        let mut receive = |n: &mut NodeCore, input| -> Result<usize, String> {
            let mut effects = n.handle(input)?;
            let mut parts = 0;
            while let Some(e) = effects.pop() {
                if let NodeEffect::Send { to, msg: m @ WireMsg::FetchStatePart { .. } } = e {
                    effects.extend(n.handle(ask(to, m))?);
                    parts += 1;
                }
            }
            Ok(parts)
        };
        let requests = node.handle(bare).unwrap();
        assert!(requests.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::FetchWhole { above }, .. } if *above == seq)));
        if interrupted {
            // The saved predecessor became durable but the new WAL could
            // not replace the old one. Reopen at the original lock.
            let temp = dir.path().join("node.wal.tmp");
            std::fs::create_dir(&temp).unwrap();
            let err = receive(&mut node, whole).unwrap_err();
            assert!(err.contains("node.wal.tmp"), "{err}");
            assert_eq!(node.head().unwrap().seq, seq);
            drop(node);
            let scripts = dir.path().join("maker-credits").join(format!("scripts-{seq}"));
            assert!(scripts.is_file());
            std::fs::remove_dir(&temp).unwrap();
            let mut node = s.open_node(maker, dir.path().to_owned());
            assert!(!scripts.exists());
            assert_eq!(node.head().unwrap().seq, seq);
            let mut till = Till::open(&dir.path().join("provers")).unwrap();
            for input in [poll(), NodeIn::Tick { now_ms: s.now, l1_slot: later.slot }, strip.clone(), poll()] {
                record(node.handle(input).unwrap(), &mut till, &mut heard);
            }
            assert_eq!(due(&till), want);
            continue;
        }
        if renamed {
            node.wal.interrupt_after_rename();
            let err = receive(&mut node, whole).unwrap_err();
            assert!(err.contains("failed at Renamed"), "{err}");
            assert_eq!(node.head().unwrap().seq, seq);
            let scripts = dir.path().join("maker-credits").join(format!("scripts-{seq}"));
            let saved = std::fs::read(&scripts).unwrap();
            // The failed jump released the flight. A tick rebuilds it
            // from the lock so the producer can accept a full script again.
            // Retrying before restart must preserve the predecessor.
            node.handle(NodeIn::Tick { now_ms: s.now + 1, l1_slot: later.slot }).unwrap();
            let err = node.handle(strip.clone()).unwrap_err();
            assert!(err.contains("until the node is started again"), "{err}");
            assert_eq!(std::fs::read(&scripts).unwrap(), saved);
        } else {
            let parts = receive(&mut node, whole).unwrap();
            assert!(parts > 0);
            assert_eq!(parts as u64, signed.parts());
            assert!(node.head().unwrap().seq >= checkpoint, "unavailable refund evidence must not stop ledger catchup");
        }
        drop(node);
        assert!(Wal::read(dir.path()).unwrap().0.iter().any(|r| matches!(r, WalRecord::LedgerBase { seq: n, whole, .. } if (*n, *whole) == (checkpoint, signed))));
        let mut node = s.open_node(maker, dir.path().to_owned());
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        heard.clear();
        let outstanding = node.handle(poll()).unwrap();
        let marker = outstanding.iter().position(|e| matches!(e, NodeEffect::Proofs(Proof::Awaiting { seq: n }) if *n == seq)).unwrap();
        let settled = outstanding.iter().position(|e| matches!(e, NodeEffect::Proofs(Proof::Settled { next }) if *next > seq)).unwrap();
        assert!(marker < settled, "record the missing liability before the observation");
        record(outstanding, &mut till, &mut heard);
        assert_eq!(heard, [if node.head().unwrap().seq < later.seq { seen.seq } else { later.seq }]);
        assert_eq!(due(&till), [0, 0]);
        drop(till);
        let (mut journal, _) = solana_squared_node::prover_journal::Journal::open(&dir.path().join("provers")).unwrap();
        journal.anew().unwrap();
        drop(journal);
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        let asks = node.handle(NodeIn::Tick { now_ms: s.now + 20_000, l1_slot: later.slot }).unwrap();
        let got = if local {
            assert!(!asks.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::SampleDa { seq: n, .. }, .. } if *n == seq)));
            let events: Vec<_> = asks.iter().filter_map(|e| match e {
                NodeEffect::Proofs(p @ (Proof::Credit { seq: n, .. } | Proof::Collected { seq: n, .. })) if *n == seq => Some(*p),
                _ => None,
            }).collect();
            assert_eq!(Some(&events), ordinary.as_ref(), "the original lock's complete split survives the checkpoint");
            eprintln!("retained local script, {} original fee entries, no SampleDa", events.len());
            asks
        } else {
            let replies = responses(&mut s, maker, seq, asks);
            let full = |p: &NodeIn| matches!(p, NodeIn::Net { msg: WireMsg::PublishDaStrip { script_hex: Some(_), .. }, .. });
            let seats: Vec<_> = replies.iter().filter(|p| matches!(p, NodeIn::Net { from: PeerId::Committee(_), .. })).collect();
            let producers: Vec<_> = replies.iter().filter(|p| matches!(p, NodeIn::Net { from: PeerId::Producer(_), .. })).collect();
            let count = |p: &[&NodeIn]| p.iter().filter(|m| full(m)).count();
            eprintln!("SampleDa full replies: committee {}/{}, producers {}/{}", count(&seats), seats.len(), count(&producers), producers.len());
            assert_eq!((seats.len(), producers.len()), (5, 4));
            assert!(count(&producers) > 0);
            assert_eq!(count(&seats) == 0, after_pruning);
            if after_pruning {
                let bare = node.handle(seats[0].clone()).unwrap();
                assert!(!bare.iter().any(|e| matches!(e, NodeEffect::Proofs(Proof::Recovered { .. }))));
                record(bare, &mut till, &mut heard);
                assert_eq!(due(&till), [0, 0], "no payment from a bare reply");
            }
            let answer = (if after_pruning { producers } else { seats }).into_iter().find(|m| full(m)).unwrap();
            let mut wrong = strip.clone();
            let NodeIn::Net { msg: WireMsg::PublishDaStrip { script_hex, .. }, .. } = &mut wrong else { unreachable!() };
            *script_hex = Some(vec![0u8].into());
            assert!(node.handle(wrong).is_err());
            record(node.handle(poll()).unwrap(), &mut till, &mut heard);
            assert!(heard.iter().all(|n| [seen.seq, later.seq].contains(n)));
            assert_eq!(due(&till), [0, 0], "bad script cannot close the gap");
            let head = node.head().unwrap().seq;
            assert!(head >= checkpoint);
            let got = node.handle(answer.clone()).unwrap();
            assert_eq!(got.iter().filter(|e| matches!(e, NodeEffect::Proofs(Proof::Credit { seq: n, .. }) if *n == seq)).count(), 2);
            assert_eq!(node.head().unwrap().seq, head, "opening the old script cannot replace the live state");
            got
        };
        assert!(got.iter().any(|e| matches!(e, NodeEffect::Proofs(Proof::Recovered { seq: n }) if *n == seq)));
        drop((node, till));
        let mut node = s.open_node(maker, dir.path().to_owned());
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        record(node.handle(poll()).unwrap(), &mut till, &mut heard);
        assert_eq!(heard.last(), Some(if node.head().unwrap().seq < later.seq { &seen.seq } else { &later.seq }));
        assert!(heard.iter().all(|n| [seen.seq, later.seq].contains(n)));
        assert_eq!(due(&till), want);
        drop((node, till));
        let (mut journal, _) = solana_squared_node::prover_journal::Journal::open(&dir.path().join("provers")).unwrap();
        journal.anew().unwrap();
        assert!(!journal.made.changes().any(|e| matches!(e, Proof::Awaiting { seq: n } if n == seq)));
        drop(journal);
        let mut till = Till::open(&dir.path().join("provers")).unwrap();
        let mut node = s.open_node(maker, dir.path().to_owned());
        record(node.handle(poll()).unwrap(), &mut till, &mut heard);
        assert_eq!(due(&till), want, "lost acknowledgement after compaction");
        if local {
            for e in ordinary.as_ref().unwrap() {
                if let Proof::Credit { who, lamports, .. } = e { assert_eq!(till.owes(who), *lamports); }
            }
        }
        eprintln!("whole state in {} parts, live head {}, replayed {:?}", signed.parts(), node.head().unwrap().seq, due(&till));
    }
    for (script, crash, early, credits, offered, persisted, live, replay) in results {
        assert_eq!(credits, 2, "script={script}");
        assert_eq!(offered.is_some(), crash);
        for amount in live.into_iter().chain(replay) {
            assert_eq!(amount, want, "idle replay, premature settlement = {early}, script={script}, crash={crash}");
        }
        assert_eq!(persisted.as_slice(), offered.as_slice(), "crash must leave the first credit pending exactly once");
        assert!(!early, "the journal advanced past the missing batch");
    }
}
