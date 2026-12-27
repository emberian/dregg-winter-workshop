// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed operations for scripts/protocol-benchmarks. Use only synthetic data.
//! Prover coins are deliberately repeatable. Never reuse them for real notes.
use std::{hint::black_box, time::Instant};

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::BinZkProfile::{Everyday80, Standard128};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, verify_slab_circuit};
use panzk_zkvm::solana_squared as ssq;

#[path = "../tests/issuers/mod.rs"]
mod issuers;

// Drop the final result outside the timer. Repeated calls include disposal of
// intermediate results. Ladder timings include cloning the initial vault.
// The driver retains every observation. Short operations use repeated calls.
fn sample<T>(name: &str, times: usize, mut f: impl FnMut() -> T) -> T {
    let start = Instant::now();
    for _ in 1..times {
        black_box(f());
    }
    let result = black_box(f());
    let ns = start.elapsed().as_nanos();
    println!("TIME {name} {times} {ns}");
    result
}

#[test]
fn sample_returns_the_last_of_the_requested_calls() {
    let mut calls = 0;
    let last = sample("counter", 3, || {
        calls += 1;
        calls
    });
    assert_eq!((calls, last), (3, 3));
}

fn shape(name: &str, circuit: &LoadedSlabCircuit) {
    let (words, and, mul, reads, calls) = circuit.mosaic_cost_counts();
    println!("SIZE {name} words={words} and_rows={and} mul_rows={mul} reads={reads} calls={calls}");
}

fn spend() {
    use ssq::shielded_note::{Owned, Spending, owner_of};
    use ssq::shielded_spend::{Proven, Spend, spend_circuit};
    let (pool, money, binding) = ([0x51; 32], [0x11; 32], [0x77; 32]);
    let (key, guard) = ([0x31; 32], [0x32; 32]);
    let owned = Owned { note: DrgPool5Note::standard(money, 5_000, owner_of(&key, &guard), [0x33; 24]), key, guard };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for i in 0..9 {
        tree.insert([0x60 + i; 32]).unwrap();
    }
    let (at, _) = tree.insert(owned.note.commitment()).unwrap();
    let made = [2_000, 3_000, 0].map(|n| DrgPool5Note::standard(money, n, [0x44; 32], [n as u8; 24]));
    let spending = Spending::new(pool, binding, &owned, at, &tree, made, 0).unwrap();
    shape("spend", spend_circuit());
    let proof = sample("spend.prove", 1, || spending.prove(Standard128, [0x55; 32]).unwrap());
    let bytes = proof.to_bytes();
    let read = Spend::from_bytes(&bytes).unwrap();
    let Proven::Here(p) = &read.proof else { panic!("expected receiver proof") };
    // Spend::check memoizes successes. Time the exact offchain verifier under it.
    let words = read.words(&pool, 0, &binding);
    sample("spend.verify", 1, || {
        verify_slab_circuit(spend_circuit(), &words, &binding, Standard128, dsig_binfield::Destination::Offchain, p).unwrap()
    });
    read.check(&pool, 0, &binding, Standard128).unwrap();
    println!("SIZE spend wire_bytes={} proof_bytes={} depth={POOL5_QUAD_DEPTH}", bytes.len(), p.to_bytes().len());
}

fn credential() {
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use panzk_zkvm::standard_vc::{
        DovetailBlindPresentation, Format, HolderMessage, MLDSA_VC_CTX, Pending, StandardVcCircuit, base64url,
        mldsa65_issuer_pair, verify_dovetail_blind,
    };
    let mut rng = XofRng::from_seed([0x91; 32]);
    let issuer = issuers::Key::new(&mut rng);
    let (mut profile, mut request, cred, holder) = issuers::sd_jwt(&mut rng, &issuer, issuers::ADA);
    request.scope = [0; 32];
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x7b; 32]));
    let public = sk.verifying_key().encode().as_slice().to_vec();
    let key = dsig_realcrypto::mldsa65_dovetail::KeyData::new(&public).unwrap();
    profile.issuer = mldsa65_issuer_pair(&public);
    let e = sha256(&[&profile.header[..], base64url(&cred.doc).as_bytes()].concat());
    let issued = sk.sign_deterministic(&e, MLDSA_VC_CTX).unwrap().encode().as_slice().to_vec();
    let message = HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 };
    let pending = Pending::new(&profile, &request, &cred, &mut rng).unwrap();
    let sig = holder.sign(&message.digest(&pending.challenge()).unwrap(), &mut rng);
    // The trade projection only removes four public word indices, preserving every row.
    shape("svp3", StandardVcCircuit::get(Format::SdJwt).unwrap().circuit());
    let mut pending = Some(pending);
    let p = sample("svp3.prove", 1, || {
        pending.take().unwrap().prove_dovetail_blind(&key, &issued, message.clone(), &sig, Everyday80, &mut rng).unwrap()
    });
    let bytes = p.to_bytes();
    assert!(bytes.starts_with(b"SVP3"));
    assert_eq!(p.scope_tag, [0; 32]);
    let read = DovetailBlindPresentation::from_bytes(&bytes, p.scope_tag, p.bus_port_commit).unwrap();
    let out = sample("svp3.verify", 1, || verify_dovetail_blind(&profile, &key, &request, Everyday80, &read).unwrap());
    assert_eq!(out.scope_tag, [0; 32]);
    let issuer_bytes = p.issuer_sig.to_bytes();
    assert!(issuer_bytes.starts_with(b"MLDZ1"));
    println!(
        "SIZE svp3 wire_bytes={} proof_bytes={} mldz1_bytes={} doc_bytes={}",
        bytes.len(),
        p.proof_bytes(),
        issuer_bytes.len(),
        cred.doc.len()
    );
}

fn bands() {
    use ssq::polytope_margin::bands;
    let (sizes, salt) = ([8, 7, 3, 5], [13, 17]);
    let registered = bands::commit(&sizes, &salt).unwrap();
    let mut rng = XofRng::from_seed([73; 32]);
    let (cm, p) = sample("bands.prove", 1, || bands::prove(8, &sizes, &salt, b"bench", Standard128, &mut rng).unwrap());
    assert_eq!(cm, registered);
    sample("bands.verify", 1, || bands::verify(8, &registered, b"bench", Standard128, &p).unwrap());
    let bytes = p.to_bytes().len();
    println!("SIZE bands wire_bytes={bytes} proof_bytes={bytes}");
    shape("bands", &LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../artifacts/polytope_margin/bands4.slbc")).unwrap());
}

fn markets() {
    use ssq::{dark_ladder::*, scoring_dealer::*};
    let spec = NurbsSpec::clamped(0, 100, &[], 2, None);
    let grid: Vec<i64> = (0..=20).map(|i| i * 5).collect();
    let cert = sample("dealer.project", 4, || {
        project_and_certify_hull_prices(black_box(&spec), 1 << 20, &[0, 500_000, 0], &grid).unwrap()
    });
    assert_eq!(cert.prices_q62.iter().sum::<u64>(), Q62_ONE);
    assert!(sample("dealer.hull", 100, || black_box(&cert).verify_exact(&spec) && cert.verify_q62_ulp(&spec)));
    let dealer = ScoringDealerState::founded_nurbs(&spec, 1 << 20, 100_000_000, &grid, true, 12, 18).unwrap();
    let fill = sample("dealer.quote", 64, || black_box(&dealer).quote_fill(vec![0, 500_000, 0], vec![0; 3]).unwrap());
    dealer.apply_fill(&fill).unwrap();
    let book = (1..=64).map(|i| LadderLot { owner: [i as u8; 32], bin_id: i, price: 100 + i }).collect();
    let mut encoded = Vec::new();
    write_ladder_vault(&mut encoded, &DarkLadderVault::new(book, 0).unwrap());
    assert!(encoded.starts_with(b"DLV2"));
    let initial = read_ladder_vault(&mut encoded.as_slice()).unwrap();
    let swept = sample("ladder.sweep", 128, || {
        let mut v = black_box(&initial).clone();
        v.clear_against_net_demand(40, 8).unwrap();
        v
    });
    assert_eq!(swept.cursor, 32);
    let (left, payout) = sample("ladder.tap", 128, || {
        let mut v = black_box(&swept).clone();
        let payout = v.tap_out([16; 32], 116).unwrap();
        (v, payout)
    });
    assert_eq!((payout.quote_out, payout.base_out, left.cursor), (116, 0, 31));
    assert!(left.is_backed() && left.book.len() == 63);
    println!("SIZE ladder wire_bytes={}", encoded.len());
}

fn gauge() {
    use ssq::{NATIVE, autopoietic_venue::*, bounty::KernelTerms, bounty_hunter::Weights, market_evidence::Seen};
    let (slbc, slrn) = demo_kernel();
    let key = VenueKey {
        base: 7,
        lot_size: 1_000_000,
        quote: NATIVE,
        reward: 7,
        prices: (0..20).map(|i| 100_000 + 5_000 * i).collect(),
        kappa_bps: 12,
        kappa_prime_bps: 18,
        dealer: None,
        compile_bps: 1500,
        keeper_bps: 500,
        reserve_floor: 100_000_000,
        epoch_cap: 50_000_000,
        epoch_slots: 1000,
        liquidity: DepthCurve { target: 5000, per_slot: 10_000 },
        feeds: vec![],
        keeper: Curve { grace: 10, per_slot: 1000, cap: 5_000_000 },
        kernel: KernelTerms {
            owner: [0; 32],
            sponsor: [0; 32],
            reward: 50_000,
            given: 2,
            weights: Weights::default(),
            max_steps: 8,
            max_nodes: 64,
            number: 0,
        },
        first_kernel: kernel_digest(&slbc, &slrn),
        min_shares: 10,
        start_slot: 10_000,
        number: 0,
    };
    let seen = Seen::default();
    let venue = key
        .genesis(slbc, slrn)
        .unwrap()
        .step(&key, 10_000, &AutopoieticMove::Endow { amount: 1_000_000_000 }, &[4; 4], &seen)
        .unwrap()
        .after
        .step(&key, 10_100, &AutopoieticMove::LockShieldedLp { shares: 2000, open_at: Some(10) }, &[4; 4], &seen)
        .unwrap()
        .after;
    let step = sample("gauge.tick", 128, || {
        black_box(&venue).step(&key, 10_150, &AutopoieticMove::TickGauge, &[4; 4], &seen).unwrap()
    });
    assert!(step.after.gauge.spent > 0);
}

// A fixed rewrite for structured_priced_lengths, independent of the current
// search heuristic. Keep both decoded quantities as named words. The checker
// validates the row identities, word numbering and schedule against the input.
fn factor_lengths(c: &ssq::bounty_hunter::Circuit, o: &ssq::bounty_hunter::Order) -> ssq::bounty_hunter::Upgrade {
    use ssq::bounty_hunter::*;
    let (m, n) = (&c.muls[0], &c.muls[1]);
    // Replace the sum of products (34 + 37 -> 39) by the sum of quantities
    // (33 + 36 -> 34), then multiply that sum by the common unit price.
    let sum = c.rows[32].clone();
    let mut one = sum.clone();
    for (w, _) in one.0.iter_mut().flat_map(|f| &mut f.terms) {
        *w = match *w {
            34 => 33,
            37 => 36,
            39 => 34,
            _ => unreachable!(),
        };
    }
    let passes = vec![
        Pass::Dead { x: 10, kind: Kind::Row, row: c.rows[7].clone() },
        Pass::Dead { x: 25, kind: Kind::Row, row: c.rows[22].clone() },
        Pass::Factor {
            c: m.0[0].clone(),
            a: m.0[1].clone(),
            b: n.0[1].clone(),
            lo1: 34,
            hi1: 35,
            lo2: 37,
            hi2: 38,
            x: 39,
            m: m.clone(),
            n: n.clone(),
            sum,
            one,
        },
        Pass::Subst(vec![]),
    ];
    let new = replay(c, &passes).unwrap();
    // Compaction drops words 10 and 25 before the products. Factor puts
    // its adder first in the row table and last among the sum definitions.
    let mut defs = Vec::new();
    for &d in &o.defs {
        if let Def::Word { kind, x, row } = d
            && ![10, 25, 39].contains(&x)
        {
            defs.push(Def::Word {
                kind,
                x: x - u32::from(x > 10) - u32::from(x > 25),
                row: row + 1 - u32::from(row > 7) - u32::from(row > 22),
            });
        }
    }
    defs.extend([Def::Word { kind: Kind::Sum, x: 32, row: 0 }, Def::Mul { row: 0 }]);
    let order = Order { inputs: o.inputs.clone(), defs };
    assert!(run_ok(&new, &order));
    Upgrade {
        slbc: new.encode(),
        slrn: order.encode(&new),
        passes,
        before: c.cost(),
        after: new.cost(),
        words: [c.words, new.words],
    }
}

fn compiler() {
    use ssq::bounty_hunter::*;
    let a = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
    let b = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");
    let (c, o) = (Circuit::decode(a).unwrap(), Order::decode(b).unwrap());
    assert!(sample("word.run_ok", 256, || run_ok(black_box(&c), &o)));
    let weights = Weights::default();
    let up = sample("word.search", 4, || supercompile_slbc_slrn(black_box(a), b, &weights).unwrap().unwrap());
    let finder = [42; 32];
    let fixed = factor_lengths(&c, &o);
    for candidate in [&fixed, &up] {
        let cert = candidate.certificate(a, b, &finder);
        check((a, b), (&candidate.slbc, &candidate.slrn), &cert, &finder, &weights, 3).unwrap();
    }
    assert!(up.after.weigh(&weights) <= fixed.after.weigh(&weights));
    for (name, k) in [("before", up.before), ("factored", fixed.after), ("after", up.after)] {
        println!(
            "SIZE word.{name} mul={} and={} shifted={} shout={}",
            k.mul_rows, k.and_rows, k.shifted_terms, k.shout_lookups
        );
    }
    println!("SIZE word slbc_bytes={} slrn_bytes={} definitions={}", a.len(), b.len(), o.defs.len());
}

fn flows(samples: usize) {
    use panzk_unimodular_clearing::unimodular::BasketShape;
    use ssq::flow_curve::*;
    use ssq::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
    let deal = FlowKeyDeal::deal_seeded([33; 32], 4, 3, 0, 1).unwrap();
    let to = FlowPayee { money_owner: [65; 32], goods_owner: [66; 32], salt: [67; 24] };
    let venue = [9; 32];
    let ladder = FlowLadder { base: 1, step: 1, size: 1 };
    let prices = std::array::from_fn(|i| ladder.price(i as u8).unwrap() as i64);
    let orders: Vec<_> = (0..=255u8)
        .map(|i| {
            let (side, limit_tick) =
                if i % 2 == 0 { (FlowSide::Buy, 64 + (i / 2) % 64) } else { (FlowSide::Sell, (i / 2) % 64) };
            let spec = FlowOrderSpec { side, limit_tick, lot_qty: 1 };
            let amount = ladder.collateral(side, limit_tick).unwrap();
            let cap = KeeperFillCap {
                venue_id: venue,
                spec,
                collateral_per_lot: amount,
                amount,
                owner: [69; 32],
                salt: [i; 24],
                to,
            };
            cap.funded(&ladder).unwrap();
            let escrow = cap.escrow(&[17; 32], &[18; 32]);
            encrypt_flow_limit_order(&deal.epoch_key, venue, spec, amount, escrow, to, &[i; 32]).unwrap().0
        })
        .collect();
    assert_eq!(deal.epoch_key.sharing_degree() + 1, 3);
    for n in [16, 64, 256] {
        // A seat may release only one aggregate per venue and log sequence.
        let seq = n as u64;
        let batch = &orders[..n];
        let name = format!("flow.{n}");
        println!("SIZE {name} orders={n} ciphertext_bytes={}", batch[0].to_bytes().len());
        for _ in 0..=samples {
            let (curve, cleared) = sample(&name, 1, || {
                let agg = try_sum_flow_batch(venue, black_box(batch)).unwrap();
                let shares = [0, 1, 2].map(|i| deal.seat_secrets[i].partial_decrypt(&agg, seq).unwrap());
                let curve = reconstruct_excess_demand(&deal.epoch_key, &agg, seq, &shares).unwrap();
                let solved = ssq::dark_ladder::clear_flow_curve_via_unimodular(
                    1,
                    BasketShape::SingleGood(0),
                    &curve,
                    &prices,
                    &[0],
                    None,
                )
                .unwrap();
                (curve, solved)
            });
            assert_eq!(curve.clearable_volume_at(63), (n / 2) as u64);
            assert_eq!(cleared.certificate.lot_allocations, [(n / 2) as u64, 0]);
        }
    }
}

fn directory(samples: usize) {
    use oblivious_naming::toprf::v4::*;
    assert_eq!((RANK, DIM), (12, 3072));
    let (p, seats) = deal(7, 2, 3, &[19; 32]).unwrap();
    let seed = input_seed(b"bench", b"desk").unwrap();
    let ids = [0, 2];
    let quorum = p.quorum(&ids).unwrap();
    let mut reference = None;
    for _ in 0..=samples {
        let (b, state) = sample("toprf.blind", 1, || blind(&p, &seed, &[21; 32]));
        // The local opening is a prerequisite, never part of the transmitted vector.
        let w = RequestWitness::of(&p, &state).unwrap();
        let req = VerifiedRequest::from_opening(&p, &b, &w.commitment(), &w).unwrap();
        let shares = sample("toprf.eval", 1, || {
            ids.map(|i| seats[usize::from(i)].share(&p, quorum, &req, &[31 + i as u8; 32]).unwrap())
        });
        let out = sample("toprf.unblind", 1, || unblind(&p, &state, &ids, &shares).unwrap());
        assert_eq!(*reference.get_or_insert(out), out);
        let payload = |polys: &[Poly]| polys.iter().flatten().map(|c| c.to_le_bytes().len()).sum::<usize>();
        println!(
            "SIZE toprf params_bytes={} vector_bytes={} commitment_bytes={} share_bytes={} result_bytes={}",
            p.to_bytes().len(),
            payload(&b[..]),
            w.commitment().len(),
            payload(&[shares[0].y]) + shares[0].proof.to_bytes().len(),
            out.len()
        );
    }
}

fn lookup(samples: usize) {
    use oblivious_naming::living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot};
    use oblivious_naming::remote::active::{RecordServer, Records};
    use oblivious_naming::vpir::seal_living_record;
    let names = 1000;
    let scope = [52; 32];
    let locator = |i: usize| {
        let mut salt256 = [1; 32];
        salt256[..8].copy_from_slice(&(i as u64).to_le_bytes());
        NameLocator::ScopedSecret { salt256, path: "desk".into() }.derive_zero_committee_keys().unwrap()
    };
    let record = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: [3; 32],
        edge_label: None,
        slots: vec![RoutedCapSlot::ShieldedPay {
            address: Box::new(oblivious_naming::PaymentAddress([1; 1_584])),
            fmd_detect_tag: [5; 32],
            pool_home: [8; 32],
        }],
    };
    let records: Vec<Vec<u8>> = (0..names)
        .map(|i| {
            let (name, k) = locator(i);
            let mut nonce = [0; 24];
            nonce[..8].copy_from_slice(&(i as u64).to_le_bytes());
            seal_living_record(&k, &scope, &name, 0, i as u64, 7, &record, nonce).unwrap()
        })
        .collect();
    let server = RecordServer::new(scope, 1, None, &records).unwrap();
    let pin = sha256(&server.descriptor);
    let i = names / 2;
    let (key, _) = locator(i);
    for _ in 0..=samples {
        let mut reader = Some(sample("vpir.read", 1, || Records::read(&server.descriptor, &pin, &scope).unwrap()));
        let (request, asked) = sample("vpir.ask", 1, || reader.take().unwrap().ask(&key, &[i as u8; 32]).unwrap());
        let reply = sample("vpir.answer", 1, || server.answer(&request).unwrap());
        let mut asked = Some(asked);
        let found = sample("vpir.finish", 1, || asked.take().unwrap().finish(&reply).unwrap());
        assert_eq!(found.as_ref(), records.get(i));
        println!(
            "SIZE vpir descriptor_bytes={} query_bytes={} reply_bytes={} record_bytes={}",
            server.descriptor.len(),
            request.len(),
            reply.len(),
            records[i].len()
        );
    }
}

fn scan(samples: usize) {
    use dsig_realcrypto::pq_multikey_fmd::{FmdTag, MultiKeyFmdSecret, SHIELDED_PAY_GAMMAS};
    let secret = MultiKeyFmdSecret::from_seed(&[24; 32], &SHIELDED_PAY_GAMMAS).unwrap();
    let pk = secret.public_key();
    let keys = secret.detection_keys();
    assert_eq!(keys.len(), 4);
    let flags: Vec<_> = (0..1000u32)
        .map(|i| {
            let payment = sha256(&i.to_le_bytes());
            (FmdTag::flag_with_seed(&pk, &payment, &sha256(&payment)), payment)
        })
        .collect();
    let snapshot = [45; 32];
    println!("SIZE fmd notes={} flag_bytes={}", flags.len(), flags[0].0.to_bytes().len());
    for _ in 0..=samples {
        let hits = sample("fmd.scan", 1, || {
            let replies: Vec<_> = keys
                .iter()
                .map(|k| k.scan_epoch(snapshot, black_box(&flags).iter().map(|(f, p)| (f, p))).unwrap())
                .collect();
            secret.intersect_epoch(&snapshot, flags.len(), &replies).unwrap()
        });
        assert!(hits.into_iter().eq(0..flags.len()));
    }
}

// Like crossing-counter-sbf/tests/lean_vault/node.rs, supply accounts on
// which the decider has already left a receipt. Count only vault execution.
fn vault() {
    use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256 as H};
    use litesvm::LiteSVM;
    use solana_account::Account;
    use solana_address::Address;
    use solana_clock::Clock;
    use solana_instruction::{AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction;

    let program = Address::new_from_array([97; 32]);
    let payer = Keypair::new_from_array([2; 32]);
    let me = payer.pubkey().to_bytes();
    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    let so = std::fs::read("dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so").unwrap();
    svm.add_program(program, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.set_sysvar(&Clock { slot: 100, ..Clock::default() });
    let send = |s: &mut LiteSVM, metas: &[v::V3AccountMeta], data: Vec<u8>| {
        let accounts = metas
            .iter()
            .map(|m| AccountMeta {
                pubkey: Address::new_from_array(m.pubkey),
                is_signer: m.is_signer,
                is_writable: m.is_writable,
            })
            .collect();
        let tx = Transaction::new_signed_with_payer(
            &[Instruction { program_id: program, accounts, data }],
            Some(&payer.pubkey()),
            &[&payer],
            s.latest_blockhash(),
        );
        s.send_transaction(tx).unwrap().compute_units_consumed
    };
    let at = |seeds: &[&[u8]]| Address::find_program_address(seeds, &program).0.to_bytes();
    let ns = [0x92; 32];
    let home = at(&[v::VAULT_SEED, &me, &ns]);
    let decider = [95; 32];
    let vk = v::settle_vk_hash_v3(&H, &decider, &[0xc1; 32], &home);
    let evk = v::escape_vk_hash_v3(&H, &decider, &[0xc2; 32], &home);
    let (pre, post, committee) = ([21; 32], [37; 32], [68; 32]);
    let sys = [0; 32];
    send(
        &mut svm,
        &v::init_vault_v3_accounts(me, home, sys),
        v::encode_init_vault_v3(&ns, &decider, &[98; 32], &vk, &evk, &committee, &[238; 32], &pre, 50, 100, 200, 0, 0).to_vec(),
    );
    let alice = Keypair::new_from_array([131; 32]).pubkey().to_bytes();
    let inbox = |i: u64| at(&[v::INBOX_V3_SEED, &home, &i.to_le_bytes()]);
    let enqueue = |s: &mut LiteSVM, i, amount| {
        send(
            s,
            &v::enqueue_sol_v3_accounts(me, home, inbox(i), sys),
            v::encode_enqueue_v3(&sys, amount, &alice, &alice, v::INBOX_KIND_DEPOSIT, 0, b""),
        )
    };
    let state = |s: &LiteSVM| v::VaultV3::from_bytes(&s.get_account(&Address::new_from_array(home)).unwrap().data).unwrap();
    let first = enqueue(&mut svm, 0, 4_000_000);
    enqueue(&mut svm, 1, 2_000_000);
    let receipt = |s: &mut LiteSVM, key, data| {
        s.set_account(
            Address::new_from_array(key),
            Account {
                lamports: 10_000_000,
                data,
                owner: Address::new_from_array(decider),
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .unwrap()
    };
    let settle = v::SettleStatementV3 {
        instance_id: home,
        pre_root: pre,
        post_root: post,
        next_committee_or_enc_update: sys,
        exits_merkle_root: sys,
        exits_count: 0,
        exits_sol_total: 0,
        proved_committee_root: committee,
        consumed_inbox_chain: state(&svm).inbox_chain,
        consumed_to: 2,
        l1_ref_slot: 100,
    };
    receipt(&mut svm, [133; 32], settle.to_verified_receipt(&[0xc1; 32], &[1; 32], &[2; 32], &me).to_vec());
    let outbox = at(&[v::OUTBOX_V3_SEED, &home, &0u64.to_le_bytes()]);
    let batch = send(&mut svm, &v::settle_v3_accounts(me, home, [133; 32], outbox, sys, home, home), vec![v::OP_SETTLE]);
    enqueue(&mut svm, 2, 2_500_000);
    svm.set_sysvar(&Clock { slot: 301, ..Clock::default() });
    let freeze =
        send(&mut svm, &v::reclaim_unconsumed_sol_v3_accounts(home, inbox(2), alice), vec![v::OP_RECLAIM_UNCONSUMED_INBOX]);
    assert!(state(&svm).frozen);
    let item = [161; 32];
    let escape = v::EscapeStatementV3 {
        instance_id: home,
        frozen_state_root: post,
        escape_item_id: item,
        mint: sys,
        recipient: alice,
        decimals: 0,
        amount: 6_000_000,
    };
    receipt(&mut svm, [134; 32], escape.to_verified_receipt(&[0xc2; 32], &[1; 32], &[2; 32], &me).to_vec());
    let mark = at(&[v::ESCAPE_SEED, &home, &item]);
    let balance = |s: &LiteSVM| s.get_balance(&Address::new_from_array(alice)).unwrap();
    let before = balance(&svm);
    let exit =
        send(&mut svm, &v::escape_frozen_sol_v3_accounts(me, home, [134; 32], mark, alice, sys), vec![v::OP_ESCAPE_FROZEN]);
    assert_eq!((balance(&svm) - before, state(&svm).sol_reserve), (6_000_000, 0));
    println!("SIZE vault enqueue_cu={first} settle_cu={batch} reclaim_cu={freeze} escape_cu={exit}");
}

fn main() {
    let samples = std::env::args().nth(1).unwrap_or_else(|| "21".into()).parse::<usize>().unwrap();
    assert!(cfg!(target_os = "linux") && !cfg!(debug_assertions) && samples > 0);
    let selected = std::env::args().nth(2);
    let run = |name| selected.as_deref().is_none_or(|x| x == name);
    if run("vault") {
        vault();
    }
    if run("markets") {
        for _ in 0..=samples {
            markets();
            gauge();
            compiler();
        }
        flows(samples);
    }
    if run("directory") {
        directory(samples);
        scan(samples);
        lookup(samples);
    }
    if run("proofs") {
        for _ in 0..=samples {
            bands();
            spend();
            credential();
        }
    }
}
