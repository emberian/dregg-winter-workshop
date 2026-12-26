// SPDX-License-Identifier: AGPL-3.0-or-later
use dreggference_wire::pool5::DrgPool5Note;
use panzk_zkvm::solana_squared::{
    blind_combinatorial::{
        AllocationOpening, BasisChannel, Bundle, PreparedSettlement, RatPrice,
        RootOrderSettlementOpening, RootSystemFlowBook,
    },
    flow_curve::{FlowError, FlowKeyDeal},
};

#[test]
fn packed_book_clears_across_slot_128_and_refuses_conflicting_releases() {
    std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(|| {
            let deal = FlowKeyDeal::deal_seeded([11; 32], 5, 3, 0, 0).unwrap();
            let key = &deal.epoch_key;
            let cash = [6; 32];
            let assets = vec![[0xA0; 32], [0xA1; 32]];
            let channel = |source, target| BasisChannel {
                source: Some(source),
                target: Some(target),
                marginal: vec![2; 128],
            };
            let book = RootSystemFlowBook::new(
                [2; 32],
                cash,
                assets.clone(),
                vec![channel(0, 1), channel(1, 0)],
                2,
            )
            .unwrap();
            let mut lots = vec![0; 256];
            lots[127] = 3;
            lots[128] = 3;
            let terms = book.escrow_terms(&lots).unwrap();
            assert_eq!(terms.cash, 12);
            assert_eq!(terms.goods, vec![3, 3]);
            let cash_note = |amount, seed| DrgPool5Note {
                asset_id: cash,
                amount,
                owner_root: [8; 32],
                app_tag: terms.app_tag,
                salt: [seed; 24],
            };
            let good_notes = |g0, g1, seed: u8| {
                vec![
                    DrgPool5Note {
                        asset_id: assets[0],
                        amount: g0,
                        owner_root: [8; 32],
                        app_tag: terms.app_tag,
                        salt: [seed + 20; 24],
                    },
                    DrgPool5Note {
                        asset_id: assets[1],
                        amount: g1,
                        owner_root: [8; 32],
                        app_tag: terms.app_tag,
                        salt: [seed + 40; 24],
                    },
                ]
            };
            assert!(
                book.encrypt(key, &lots, cash_note(11, 1), good_notes(3, 3, 1), &[1; 32])
                    .is_err()
            );
            assert_eq!(
                book.encrypt(key, &lots, cash_note(12, 1), good_notes(2, 3, 1), &[1; 32])
                    .err(),
                Some(FlowError::InsufficientEscrowCollateral { have: 2, need: 3 })
            );
            let admit = |seed| {
                let (ct, w) = book
                    .encrypt(
                        key,
                        &lots,
                        cash_note(12, seed),
                        good_notes(3, 3, seed),
                        &[seed; 32],
                    )
                    .unwrap();
                book.admit(key, ct, &w).unwrap()
            };
            let mut live = std::collections::BTreeSet::new();
            for seed in [1u8, 2u8] {
                live.insert(cash_note(12, seed).commitment());
                for n in good_notes(3, 3, seed) {
                    live.insert(n.commitment());
                }
            }
            assert!(
                book.batch(key, vec![admit(1), admit(2)], &Default::default())
                    .is_err()
            );
            assert!(book.batch(key, vec![admit(1)], &live).is_err());
            assert!(book.batch(key, vec![admit(1), admit(1)], &live).is_err());
            let b = book.batch(key, vec![admit(1), admit(2)], &live).unwrap();
            let shares: Vec<_> = deal
                .seat_secrets
                .iter()
                .map(|s| s.partial_decrypt(b.aggregate(), 9).unwrap())
                .collect();
            let prices = RatPrice {
                num: vec![1, 1],
                denom: 2,
            };
            let mut fills = vec![0; 256];
            fills[127] = 6;
            fills[128] = 6;
            book.verify_clearing(key, &b, 9, &shares, 1, &prices, &fills)
                .unwrap();
            let (discovered, actual) = book.clear(key, &b, 9, &shares, 1, 32).unwrap();
            assert_eq!(actual, fills);
            book.verify_clearing(key, &b, 9, &shares, 1, &discovered, &actual)
                .unwrap();
            let openings: Vec<_> = [1u8, 2u8]
                .into_iter()
                .map(|seed| RootOrderSettlementOpening {
                    owner: [8; 32],
                    lots: lots.clone(),
                    cash_escrow: cash_note(12, seed),
                    good_escrows: good_notes(3, 3, seed),
                    output_salts: vec![[seed + 60; 24]; 3],
                })
                .collect();
            let settled = book
                .verify_settlement_escrows(&b, &discovered, &actual, &openings)
                .unwrap();
            assert_eq!(settled.len(), 2);
            fills[128] = 5;
            assert!(
                book.verify_clearing(key, &b, 9, &shares, 1, &prices, &fills)
                    .is_err()
            );
            let sk = deal.seat_secrets[0].clone();
            assert_eq!(sk.partial_decrypt(b.aggregate(), 9).unwrap(), shares[0]);
            let mut changed = b.aggregate().clone();
            changed.u_sum[0][0] = [1, 2];
            assert_ne!(changed.batch_u_digest(), b.aggregate().batch_u_digest());
            assert_eq!(
                sk.partial_decrypt(&changed, 9),
                Err(FlowError::ConflictingRelease)
            );
            assert_eq!(
                sk.partial_decrypt_for_quorum(b.aggregate(), 9, &[0, 1, 2]),
                Err(FlowError::ConflictingRelease)
            );
            let dealer = &deal.seat_secrets[0];
            let cert = &deal.v3s_certs[0];
            assert!(cert.verify_opening(&key.matrix_seed, &cert.b_dealer_ntt, dealer));
            assert!(!cert.verify_opening(&[0; 32], &cert.b_dealer_ntt, dealer));
            let mut wrong = cert.clone();
            wrong.b_dealer_ntt[0][0][0] ^= 1;
            assert!(!wrong.verify_opening(&key.matrix_seed, &wrong.b_dealer_ntt, dealer));
            wrong.projection_v0.fill(i64::MIN);
            assert!(!wrong.verify_opening(&key.matrix_seed, &wrong.b_dealer_ntt, dealer));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn unbacked_sell_and_zero_limit_spread_are_deterministically_rejected() {
    let deal = FlowKeyDeal::deal_seeded([41; 32], 3, 2, 0, 0).unwrap();
    let key = &deal.epoch_key;
    let cash = [0xC0; 32];
    let g0 = [0xD0; 32];
    let g1 = [0xD1; 32];
    let book = RootSystemFlowBook::new(
        [9; 32],
        cash,
        vec![g0, g1],
        vec![
            // Pure sell of good 1 at negative marginal cash limits (0 cash required, MUST escrow g1).
            BasisChannel {
                source: Some(1),
                target: None,
                marginal: vec![-1, -3],
            },
            // Zero-limit spread selling good 0 for good 1 (0 cash required, MUST escrow g0).
            BasisChannel {
                source: Some(0),
                target: Some(1),
                marginal: vec![0, 0],
            },
        ],
        1,
    )
    .unwrap();
    // Case 1: Pure sell offering 10_000 lots of g1 with 0 cash outlay.
    let sell_lots = [7_000, 3_000, 0, 0];
    let sell_terms = book.escrow_terms(&sell_lots).unwrap();
    assert_eq!(sell_terms.cash, 0);
    assert_eq!(sell_terms.goods, vec![0, 10_000]);
    let zero_cash = DrgPool5Note {
        asset_id: cash,
        amount: 0,
        owner_root: [1; 32],
        app_tag: sell_terms.app_tag,
        salt: [1; 24],
    };
    let unbacked_goods = vec![
        DrgPool5Note {
            asset_id: g0,
            amount: 0,
            owner_root: [1; 32],
            app_tag: sell_terms.app_tag,
            salt: [2; 24],
        },
        DrgPool5Note {
            asset_id: g1,
            amount: 9_999, // 1 lot short of 10_000 phantom supply!
            owner_root: [1; 32],
            app_tag: sell_terms.app_tag,
            salt: [3; 24],
        },
    ];
    assert_eq!(
        book.encrypt(key, &sell_lots, zero_cash.clone(), unbacked_goods, &[7; 32])
            .err(),
        Some(FlowError::InsufficientEscrowCollateral {
            have: 9_999,
            need: 10_000
        })
    );
    // Missing good escrow note altogether is also rejected.
    assert_eq!(
        book.encrypt(key, &sell_lots, zero_cash.clone(), vec![], &[7; 32])
            .err(),
        Some(FlowError::EscrowCommitmentMismatch)
    );
    // Wrong asset ID in good escrow note is rejected.
    let spoofed_asset_goods = vec![
        DrgPool5Note {
            asset_id: g0,
            amount: 0,
            owner_root: [1; 32],
            app_tag: sell_terms.app_tag,
            salt: [2; 24],
        },
        DrgPool5Note {
            asset_id: cash, // trying to substitute cash instead of g1!
            amount: 10_000,
            owner_root: [1; 32],
            app_tag: sell_terms.app_tag,
            salt: [3; 24],
        },
    ];
    assert_eq!(
        book.encrypt(key, &sell_lots, zero_cash.clone(), spoofed_asset_goods, &[7; 32])
            .err(),
        Some(FlowError::EscrowCommitmentMismatch)
    );
    // Case 2: Zero-limit spread offering 500 lots of g0 for g1 with 0 cash outlay.
    let spread_lots = [0, 0, 500, 0];
    let spread_terms = book.escrow_terms(&spread_lots).unwrap();
    assert_eq!(spread_terms.cash, 0);
    assert_eq!(spread_terms.goods, vec![500, 0]);
    let spread_cash = DrgPool5Note {
        asset_id: cash,
        amount: 0,
        owner_root: [2; 32],
        app_tag: spread_terms.app_tag,
        salt: [11; 24],
    };
    let unbacked_spread_goods = vec![
        DrgPool5Note {
            asset_id: g0,
            amount: 0, // 0-collateral spread spoofing attempt!
            owner_root: [2; 32],
            app_tag: spread_terms.app_tag,
            salt: [12; 24],
        },
        DrgPool5Note {
            asset_id: g1,
            amount: 0,
            owner_root: [2; 32],
            app_tag: spread_terms.app_tag,
            salt: [13; 24],
        },
    ];
    assert_eq!(
        book.encrypt(
            key,
            &spread_lots,
            spread_cash.clone(),
            unbacked_spread_goods,
            &[8; 32]
        )
        .err(),
        Some(FlowError::InsufficientEscrowCollateral {
            have: 0,
            need: 500
        })
    );
    // Properly backed spread passes encrypt + admit + batch only when ALL good escrows are live!
    let backed_spread_goods = vec![
        DrgPool5Note {
            asset_id: g0,
            amount: 500,
            owner_root: [2; 32],
            app_tag: spread_terms.app_tag,
            salt: [12; 24],
        },
        DrgPool5Note {
            asset_id: g1,
            amount: 0,
            owner_root: [2; 32],
            app_tag: spread_terms.app_tag,
            salt: [13; 24],
        },
    ];
    let (ct, mut w) = book
        .encrypt(
            key,
            &spread_lots,
            spread_cash.clone(),
            backed_spread_goods.clone(),
            &[8; 32],
        )
        .unwrap();
    // Tampering good escrow amount down before admit is also deterministically rejected!
    w.good_escrows[0].amount = 499;
    assert_eq!(
        book.admit(key, ct.clone(), &w).err(),
        Some(FlowError::InsufficientEscrowCollateral {
            have: 499,
            need: 500
        })
    );
    w.good_escrows[0].amount = 500;
    let order = book.admit(key, ct, &w).unwrap();
    // Live set containing ONLY cash note (missing good escrow note) is rejected by batch()!
    let cash_only_live = [spread_cash.commitment()].into_iter().collect();
    assert_eq!(
        book.batch(key, vec![order.clone()], &cash_only_live).err(),
        Some(FlowError::EscrowCommitmentMismatch)
    );
    let full_live = [
        spread_cash.commitment(),
        backed_spread_goods[0].commitment(),
        backed_spread_goods[1].commitment(),
    ]
    .into_iter()
    .collect();
    assert_eq!(
        book.batch(key, vec![order], &full_live)
            .unwrap()
            .aggregate()
            .order_count,
        1
    );
}

fn prepare(buyer_cash: u64, seller_fill: u64) -> Result<PreparedSettlement, String> {
    let (v, c, goods) = ([4; 32], [5; 32], vec![[6; 32], [7; 32]]);
    let order = |i: u8, f| {
        let b = Bundle {
            capacity: 2,
            limit: if f > 0 { 1 } else { 0 },
            owner: [i; 32],
            legs: vec![(0, f)],
        };
        let tag = b.escrow_tag(&v, &c, &goods).unwrap();
        let escrows = [c, goods[0], goods[1]]
            .into_iter()
            .enumerate()
            .map(|(j, id)| DrgPool5Note {
                asset_id: id,
                owner_root: b.owner,
                amount: if i == 1 && j == 0 { buyer_cash } else { 10 },
                app_tag: tag,
                salt: [i + j as u8; 24],
            })
            .collect();
        AllocationOpening {
            fill: if f > 0 { 2 } else { seller_fill },
            bundle: b,
            escrows,
            output_salts: vec![[i + 10; 24]; 3],
        }
    };
    let allocations = [order(1, 1), order(2, -1)];
    PreparedSettlement::new(
        v,
        c,
        goods,
        1,
        RatPrice {
            num: vec![1, 1],
            denom: 2,
        },
        &allocations,
    )
}

#[test]
fn half_unit_quote_pays_one_cash_unit_for_two_lots() {
    assert!(prepare(10, 0).is_err());
    let p = prepare(10, 2).unwrap();
    assert_eq!(
        p.outputs
            .iter()
            .map(|ns| ns.iter().map(|n| n.amount).collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        vec![vec![9, 12, 10], vec![11, 8, 10]]
    );
}

#[test]
fn emitted_circuit_enforces_two_rational_bundles_and_their_note_outputs() {
    use dsig_binfield::BinZkProfile;
    use dsig_field::rng::XofRng;
    use panzk_zkvm::solana_squared::blind_combinatorial::ClearingKey;
    use std::path::Path;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/private_defi");
    let c = std::fs::read(dir.join("combinatorial_2x2.slbc")).unwrap();
    let ds = std::fs::read(dir.join("combinatorial_2x2.slrn")).unwrap();
    let key = ClearingKey::load(2, 2, &c, &ds, &ClearingKey::venue_pin(2, 2, &c, &ds)).unwrap();
    let mut p = prepare(1 << 63, 2).unwrap();
    let profile = BinZkProfile::Everyday80;
    let batch = [0x19; 32];
    let proof = p
        .prove(&key, &batch, profile, &mut XofRng::from_seed([17; 32]))
        .unwrap();
    let initial = p
        .settlement
        .notes
        .iter()
        .flatten()
        .map(|&(spend, _)| spend)
        .collect::<std::collections::BTreeSet<_>>();
    let mut live = initial.clone();
    key.settle(&mut live, &batch, &p.settlement, profile, &proof)
        .unwrap();
    let outputs = p
        .settlement
        .notes
        .iter()
        .flatten()
        .map(|&(_, mint)| mint)
        .collect();
    assert_eq!(live, outputs);
    assert!(
        key.settle(&mut live, &batch, &p.settlement, profile, &proof)
            .is_err()
    );
    assert_eq!(live, outputs);
    p.settlement.notes[0][0].1[0] ^= 1;
    let mut live = initial.clone();
    assert!(
        key.settle(&mut live, &batch, &p.settlement, profile, &proof)
            .is_err()
    );
    assert_eq!(live, initial);
}

#[test]
fn attested_quorum_opens_and_solves_the_bound_book() {
    use dsig_field::rng::XofRng;
    use libcrux_ml_kem::mlkem768;
    use panzk_zkvm::solana_squared::blind_combinatorial::{AttestedBlindSolver, Seat};
    use tee_verify_core::{
        SnpProduct,
        TeeVendor::{AmdSevSnp, AwsNitro, IntelTdx},
        TrustAnchors, VerifyTime, synthetic,
    };
    let now = 1_800_000_000;
    let time = VerifyTime::at(now);
    let image = [13; 48];
    let solver_image = [17; 48];
    let seats = || {
        [AmdSevSnp, AwsNitro, IntelTdx]
            .into_iter()
            .enumerate()
            .map(|(i, vendor)| Seat {
                vendor,
                operator: [i as u8; 32],
                measurement: image,
            })
            .collect()
    };
    let images = || [(AwsNitro, solver_image)].into_iter().collect();
    assert!(AttestedBlindSolver::new([3; 32], seats(), 2, 1, 1, 1, images()).is_err());
    let policy = AttestedBlindSolver::new([3; 32], seats(), 2, 1, 1, 0, images()).unwrap();
    let amd = synthetic::build_snp_pki_bundle(
        SnpProduct::Milan,
        synthetic::DEFAULT_SYNTH_SNP_TCB,
        synthetic::default_synth_chip_id(),
        None,
        false,
    );
    let aws = synthetic::vendor_pki(AwsNitro, "solver");
    let anchors = TrustAnchors {
        aws_nitro: vec![aws.root.clone()],
        amd_ark: vec![amd.pki.root.clone()],
        amd_crls: vec![amd.ark_crl(&[], 2100), amd.ask_crl(&[], 2100)],
        ..Default::default()
    };
    let recipient = mlkem768::generate_key_pair([23; 64]);
    let pk = recipient.pk();
    let challenge = [4; 32];
    let key = policy.deal_key(&challenge, &mut XofRng::from_seed([9; 32]));
    let target = synthetic::evidence(
        AwsNitro,
        &aws,
        solver_image,
        policy.report_data(None, &challenge, pk),
        now,
    )
    .unwrap();
    let mut releases = vec![];
    for (i, (vendor, pki)) in [(AmdSevSnp, &amd.pki), (AwsNitro, &aws)]
        .into_iter()
        .enumerate()
    {
        let seat = i as u16;
        let holder = synthetic::evidence(
            vendor,
            pki,
            image,
            policy.report_data(Some(seat), &challenge, pk),
            now,
        )
        .unwrap();
        assert!(
            policy
                .release(
                    seat,
                    &[5; 32],
                    pk,
                    &key.shares[i],
                    &holder,
                    &target,
                    &anchors,
                    time
                )
                .is_err()
        );
        releases.push(
            policy
                .release(
                    seat,
                    &challenge,
                    pk,
                    &key.shares[i],
                    &holder,
                    &target,
                    &anchors,
                    time,
                )
                .unwrap(),
        );
    }
    assert!(
        policy
            .open_key(&challenge, &key.confirmation, &recipient, &releases[..1])
            .is_err()
    );
    assert_eq!(
        *policy
            .open_key(&challenge, &key.confirmation, &recipient, &releases)
            .unwrap(),
        *key.key
    );
    releases[0].body[0] ^= 1;
    assert!(
        policy
            .open_key(&challenge, &key.confirmation, &recipient, &releases)
            .is_err()
    );

    let bid = |f, limit, capacity| Bundle {
        legs: vec![(0, f)],
        owner: [7; 32],
        capacity,
        limit,
    };
    let (price, fills) = policy
        .solve(2, 1, &[bid(1, 1, 2), bid(-1, 0, 2)], 32)
        .unwrap();
    assert_eq!(fills, [2, 2]);
    assert_eq!(price.num.iter().sum::<u64>(), price.denom);
    assert!(
        policy
            .solve(2, 2, &[bid(2, 1, 1), bid(-1, 0, 1)], 32)
            .is_err()
    );
}

#[test]
fn public_dealer_proof_binds_matrix_contribution_and_projection() {
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use panzk_zkvm::solana_squared::blind_combinatorial::DealerKey;
    use std::path::Path;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let file = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("artifacts/private_defi/flow_dealer.slbc");
            let bytes = std::fs::read(file).unwrap();
            let pin = *LoadedSlabCircuit::from_slbc_bytes(&bytes)
                .unwrap()
                .digest50();
            let verifier = DealerKey::load(&bytes, &pin).unwrap();
            let deal = FlowKeyDeal::deal_seeded([19; 32], 3, 2, 0, 0).unwrap();
            let cert = &deal.v3s_certs[0];
            let seed = &deal.epoch_key.matrix_seed;
            let b = &cert.b_dealer_ntt;
            let proof = verifier
                .prove(
                    cert,
                    seed,
                    b,
                    &deal.seat_secrets[0],
                    &mut XofRng::from_seed([13; 32]),
                )
                .unwrap();
            assert!(cert.verify(seed, b, &verifier, &proof));
            assert!(!cert.verify(&[2; 32], b, &verifier, &proof));
            let mut other = cert.clone();
            other.projection_v0[3] += 1;
            assert!(!other.verify(seed, b, &verifier, &proof));
            assert!(!cert.verify(seed, &deal.v3s_certs[1].b_dealer_ntt, &verifier, &proof));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn batcher_admits_a_funded_order_from_its_hiding_proof() {
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use panzk_zkvm::solana_squared::blind_combinatorial::RootAdmissionKey;
    use std::path::Path;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("artifacts/private_defi/root_admission.slbc");
            let bytes = std::fs::read(path).unwrap();
            let pin = *LoadedSlabCircuit::from_slbc_bytes(&bytes)
                .unwrap()
                .digest50();
            let vk = RootAdmissionKey::load(&bytes, &pin).unwrap();
            let key = FlowKeyDeal::deal_seeded([71; 32], 3, 2, 0, 0)
                .unwrap()
                .epoch_key;
            let assets = vec![[0x30; 32], [0x31; 32]];
            let book = RootSystemFlowBook::new(
                [7; 32],
                [2; 32],
                assets.clone(),
                vec![
                    BasisChannel {
                        source: None,
                        target: Some(0),
                        marginal: vec![3, 2],
                    },
                    BasisChannel {
                        source: Some(1),
                        target: None,
                        marginal: vec![-1, -3],
                    },
                ],
                1,
            )
            .unwrap();
            let lots = [0, 4, 3, 1];
            let terms = book.escrow_terms(&lots).unwrap();
            assert_eq!(terms.cash, 8);
            assert_eq!(terms.goods, vec![0, 4]);
            let note = DrgPool5Note {
                asset_id: [2; 32],
                amount: terms.cash,
                owner_root: [18; 32],
                app_tag: terms.app_tag,
                salt: [97; 24],
            };
            let good_notes = vec![
                DrgPool5Note {
                    asset_id: assets[0],
                    amount: 0,
                    owner_root: [18; 32],
                    app_tag: terms.app_tag,
                    salt: [98; 24],
                },
                DrgPool5Note {
                    asset_id: assets[1],
                    amount: 4,
                    owner_root: [18; 32],
                    app_tag: terms.app_tag,
                    salt: [99; 24],
                },
            ];
            let good_cms: Vec<_> = good_notes.iter().map(DrgPool5Note::commitment).collect();
            let (ct, w) = book
                .encrypt(&key, &lots, note, good_notes, &[5; 32])
                .unwrap();
            let proof = vk
                .prove(&book, &key, &ct, &w, 32, &mut XofRng::from_seed([73; 32]))
                .unwrap();
            let live = [ct.escrow_note_cm, good_cms[0], good_cms[1]]
                .into_iter()
                .collect();
            drop(w);
            assert!(
                vk.admit(&book, &key, ct.clone(), good_cms.clone(), 31, &proof)
                    .is_err()
            );
            let mut unfunded = ct.clone();
            unfunded.escrow_note_cm[0] ^= 1;
            assert!(
                vk.admit(&book, &key, unfunded, good_cms.clone(), 32, &proof)
                    .is_err()
            );
            let mut bad_good_cms = good_cms.clone();
            bad_good_cms[1][0] ^= 1;
            assert!(
                vk.admit(&book, &key, ct.clone(), bad_good_cms, 32, &proof)
                    .is_err()
            );
            let order = vk.admit(&book, &key, ct, good_cms, 32, &proof).unwrap();
            assert_eq!(
                book.batch(&key, vec![order], &live)
                    .unwrap()
                    .aggregate()
                    .order_count,
                1
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
