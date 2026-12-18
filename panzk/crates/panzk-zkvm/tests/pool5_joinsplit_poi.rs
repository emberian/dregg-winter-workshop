//! End-to-end integration tests & benchmarks for `PanZk.Pool.Pool5JoinSplitAndPoi`:
//! 1. Zero-wait Association-Set Proof-of-Innocence (`CleanInclusion`, `BadGapExclusion`, `Both`)
//!    over `MicroVoleithProver` (`d = 2, 6, 12`) and hiding `UniformPlan` (`ZKU1`).
//! 2. Atomic `Pool5JoinSplit` (`2-in / 2-out` gasless `relayer_fee` + random-nullifier dummy slot)
//!    linked via `DRGLINK/BUS/v1` to dual `Pool5AssociationProof`s (`Pool5JoinSplitWithPoiBundle`).
//! 3. Hostile tamper rejection: sanctioned deposit exclusion refusal, clean-root/gap-root flip,
//!    dummy-spoof for real JoinSplit input (`BusLinkMismatch`), and relayer fee inflation
//!    (`RelayerTermsMismatch`).

use std::time::Instant;

use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf, DrgPool5Note, SparsePool5Tree};
use dreggference_wire::pool5_joinsplit::{
    Pool5JoinSplitInput, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
    POOL5_POI_BUS_SCHEMA_V1,
};
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::MicroVoleithProfile;
use panzk_zkvm::pool5_joinsplit_poi::{
    prove_poi_micro_voleith, prove_poi_uniform, verify_poi_micro_voleith, verify_poi_uniform,
    BadDepositGapTree, CleanAssociationTree, PoiMode, Pool5JoinSplitWithPoiBundle, Pool5PoiError,
    Pool5PoiWitness,
};

#[test]
fn poi_inclusion_exclusion_both_micro_voleith_and_uniform_plan() {
    let scope = [0xAAu8; 32];
    let cm_zero = [0x10u8; 32];
    let cm_clean = [0x20u8; 32];
    let cm_bad = [0x99u8; 32];

    // Depth-6 (`4,096` leaves) clean association set + sorted-gap bad-deposits tree:
    let depth = 6usize;
    let mut clean_tree = CleanAssociationTree::new(depth).unwrap();
    let slot0 = clean_tree.insert_clean(0, cm_zero).unwrap();
    let _ = clean_tree.insert_clean(7, cm_clean).unwrap();

    let mut bad_tree = BadDepositGapTree::new(depth).unwrap();
    bad_tree.sanction_deposit(5).unwrap();
    assert_eq!(
        bad_tree.exclusion_proof(5).unwrap_err(),
        Pool5PoiError::DepositSanctioned(5)
    );
    let (lo0, hi0, gslot0, gpath0) = bad_tree.exclusion_proof(0).unwrap();
    assert_eq!((lo0, hi0), (0, 6));
    let (aslot0, apath0) = clean_tree.inclusion_proof(0, cm_zero).unwrap();
    assert_eq!(aslot0, slot0);

    let wit_both = Pool5PoiWitness {
        depth,
        pool_scope: scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root: clean_tree.root(),
        bad_gap_root: bad_tree.root(),
        mode: PoiMode::Both,
        is_dummy: false,
        note_cm: cm_zero,
        deposit_leaf_idx: 0,
        bus_salt: [0x55u8; 32],
        assoc_leaf_idx: aslot0,
        clean_path: apath0,
        bad_gap_lo: lo0,
        bad_gap_hi: hi0,
        gap_slot_idx: gslot0,
        gap_path: gpath0,
    };

    // 1. MicroVoleithProver (`Fast128`) at d=6: Both (Inclusion + Exclusion).
    let t0 = Instant::now();
    let (stmt, mv_proof) = prove_poi_micro_voleith(&wit_both, MicroVoleithProfile::Fast128).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t1 = Instant::now();
    verify_poi_micro_voleith(depth, &stmt, MicroVoleithProfile::Fast128, &mv_proof).unwrap();
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[pool5-poi d=6] MicroVoleith Fast128 Both: prove={prove_ms:.2}ms verify={verify_ms:.2}ms proof_bytes={}",
        mv_proof.to_bytes().len()
    );

    // Negative tamper checks on public statement:
    let mut bad_stmt = stmt;
    bad_stmt.clean_assoc_root[0] ^= 0x01;
    assert!(verify_poi_micro_voleith(depth, &bad_stmt, MicroVoleithProfile::Fast128, &mv_proof).is_err());

    let mut bad_stmt2 = stmt;
    bad_stmt2.bad_gap_root[0] ^= 0x01;
    assert!(verify_poi_micro_voleith(depth, &bad_stmt2, MicroVoleithProfile::Fast128, &mv_proof).is_err());

    let mut bad_mode = stmt;
    bad_mode.mode = PoiMode::CleanInclusion;
    assert!(verify_poi_micro_voleith(depth, &bad_mode, MicroVoleithProfile::Fast128, &mv_proof).is_err());

    // Inclusion-only and Exclusion-only modes:
    let mut wit_inc = wit_both.clone();
    wit_inc.mode = PoiMode::CleanInclusion;
    let (s_inc, p_inc) = prove_poi_micro_voleith(&wit_inc, MicroVoleithProfile::Fast128).unwrap();
    verify_poi_micro_voleith(depth, &s_inc, MicroVoleithProfile::Fast128, &p_inc).unwrap();

    let mut wit_exc = wit_both.clone();
    wit_exc.mode = PoiMode::BadGapExclusion;
    let (s_exc, p_exc) = prove_poi_micro_voleith(&wit_exc, MicroVoleithProfile::Fast128).unwrap();
    verify_poi_micro_voleith(depth, &s_exc, MicroVoleithProfile::Fast128, &p_exc).unwrap();

    // Sanctioned deposit 5 trying to reuse gap (0, 6) fails:
    let mut bad_dep_wit = wit_exc;
    bad_dep_wit.deposit_leaf_idx = 5;
    bad_dep_wit.note_cm = cm_bad;
    assert!(bad_dep_wit.build_statement_and_trace().is_err());

    // 2. Hiding UniformPlan (`ZKU1`, `Everyday80`) at d=2:
    let mut c2 = CleanAssociationTree::new(2).unwrap();
    let s2_slot = c2.insert_clean(3, cm_clean).unwrap();
    let (_, s2_path) = c2.inclusion_proof(3, cm_clean).unwrap();
    let mut b2 = BadDepositGapTree::new(2).unwrap();
    b2.sanction_deposit(2).unwrap();
    let (lo2, hi2, gslot2, gpath2) = b2.exclusion_proof(3).unwrap();
    let wit_d2 = Pool5PoiWitness {
        depth: 2,
        pool_scope: scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root: c2.root(),
        bad_gap_root: b2.root(),
        mode: PoiMode::Both,
        is_dummy: false,
        note_cm: cm_clean,
        deposit_leaf_idx: 3,
        bus_salt: [0x77u8; 32],
        assoc_leaf_idx: s2_slot,
        clean_path: s2_path,
        bad_gap_lo: lo2,
        bad_gap_hi: hi2,
        gap_slot_idx: gslot2,
        gap_path: gpath2,
    };
    let t2 = Instant::now();
    let (u_stmt, u_proof) = prove_poi_uniform(&wit_d2, BinZkProfile::Everyday80, [0x42; 32]).unwrap();
    let u_prove_ms = t2.elapsed().as_secs_f64() * 1000.0;
    let t3 = Instant::now();
    verify_poi_uniform(2, &u_stmt, BinZkProfile::Everyday80, &u_proof).unwrap();
    let u_verify_ms = t3.elapsed().as_secs_f64() * 1000.0;
    println!("[pool5-poi d=2] UniformPlan Everyday80 Both: prove={u_prove_ms:.2}ms verify={u_verify_ms:.2}ms");

    let mut u_bad = u_stmt;
    u_bad.poi_link_commit[0] ^= 0x80;
    assert!(verify_poi_uniform(2, &u_bad, BinZkProfile::Everyday80, &u_proof).is_err());

    // 3. Production depth-12 (`16,777,216` leaves) MicroVoleithProver timing:
    let mut c12 = CleanAssociationTree::new(12).unwrap();
    let _ = c12.insert_clean(42, cm_clean).unwrap();
    let (a12_slot, a12_path) = c12.inclusion_proof(42, cm_clean).unwrap();
    let mut b12 = BadDepositGapTree::new(12).unwrap();
    b12.sanction_deposit(41).unwrap();
    b12.sanction_deposit(43).unwrap();
    let (lo12, hi12, g12_slot, g12_path) = b12.exclusion_proof(42).unwrap();
    assert_eq!((lo12, hi12), (42, 44));
    let wit_d12 = Pool5PoiWitness {
        depth: 12,
        pool_scope: scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root: c12.root(),
        bad_gap_root: b12.root(),
        mode: PoiMode::Both,
        is_dummy: false,
        note_cm: cm_clean,
        deposit_leaf_idx: 42,
        bus_salt: [0x99u8; 32],
        assoc_leaf_idx: a12_slot,
        clean_path: a12_path,
        bad_gap_lo: lo12,
        bad_gap_hi: hi12,
        gap_slot_idx: g12_slot,
        gap_path: g12_path,
    };
    let t12 = Instant::now();
    let (s12, p12) = prove_poi_micro_voleith(&wit_d12, MicroVoleithProfile::Fast128).unwrap();
    let d12_prove_ms = t12.elapsed().as_secs_f64() * 1000.0;
    let t12v = Instant::now();
    verify_poi_micro_voleith(12, &s12, MicroVoleithProfile::Fast128, &p12).unwrap();
    let d12_verify_ms = t12v.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[pool5-poi d=12] MicroVoleith Fast128 Both: prove={d12_prove_ms:.2}ms verify={d12_verify_ms:.2}ms proof_bytes={}",
        p12.to_bytes().len()
    );

    // Compare the same deposit, set roots and link under the uniform PCS.
    let start = Instant::now();
    let (statement, proof) =
        prove_poi_uniform(&wit_d12, BinZkProfile::Standard128, [0x43; 32]).unwrap();
    let prove_ms = start.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(statement.public_words(), s12.public_words());
    let start = Instant::now();
    verify_poi_uniform(12, &statement, BinZkProfile::Standard128, &proof).unwrap();
    let verify_ms = start.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[pool5-poi d=12] UniformPlan Standard128 Both: prove={prove_ms:.2}ms verify={verify_ms:.2}ms proof_bytes={}",
        proof.to_bytes().len()
    );
}

#[test]
fn joinsplit_2x2_linked_to_zero_wait_poi_bundle_e2e() {
    let depth = 2usize;
    let sk = [0x51u8; 32];
    let guard = [0x62u8; 32];
    let pk = pool5_pk_prf(&sk);
    let owner = pool5_owner_root(&pk, &guard);
    let asset = [0x07u8; 32];
    let scope = [0xABu8; 32];

    let mut pool = SparsePool5Tree::new(depth).unwrap();
    let n0 = DrgPool5Note::standard(asset, 500, owner, [0x11; 24]);
    let idx0_u32 = pool.insert(n0.commitment()).unwrap().0;
    let idx0 = u64::from(idx0_u32);
    let cm0 = n0.commitment();
    let root = pool.root();

    let mut clean = CleanAssociationTree::new(depth).unwrap();
    clean.insert_clean(idx0, cm0).unwrap();
    let (aslot0, apath0) = clean.inclusion_proof(idx0, cm0).unwrap();

    let mut bad = BadDepositGapTree::new(depth).unwrap();
    bad.sanction_deposit(1).unwrap();
    let (lo0, hi0, gslot0, gpath0) = bad.exclusion_proof(idx0).unwrap();

    let inp0 = Pool5JoinSplitInput {
        is_dummy: false,
        sk_spend: sk,
        guardian_policy_root: guard,
        note: n0,
        leaf_idx: idx0,
        path: pool.opening(idx0_u32).unwrap().0,
        bus_salt: [0xC1; 32],
    };
    let mut os_rng = XofRng::from_os().unwrap();
    let mut dum_salt = [0u8; 24];
    let mut dum_bus_salt = [0u8; 32];
    os_rng.fill(&mut dum_salt);
    os_rng.fill(&mut dum_bus_salt);
    let inp1 = Pool5JoinSplitInput::dummy_with_salts(depth, sk, guard, asset, dum_salt, dum_bus_salt);
    let dummy_cm = inp1.note.commitment();
    let relayer_terms = Pool5JoinSplitRelayerTerms {
        recipient: [0xD1; 32],
        relayer: [0xE1; 32],
        relayer_fee: 15,
        public_withdraw_amount: 85,
        target_chain_scope: [0xF1; 32],
        memo_hash: [0x99; 32],
    };
    let js_wit = Pool5JoinSplitWitness {
        depth,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        inputs: [inp0.clone(), inp1.clone()],
        out_note0: DrgPool5Note::standard(asset, 300, owner, [0x21; 24]),
        out_note1: DrgPool5Note::standard(asset, 100, owner, [0x22; 24]),
        relayer_terms,
    };

    let poi0 = Pool5PoiWitness {
        depth,
        pool_scope: scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root: clean.root(),
        bad_gap_root: bad.root(),
        mode: PoiMode::Both,
        is_dummy: false,
        note_cm: cm0,
        deposit_leaf_idx: idx0,
        bus_salt: inp0.bus_salt,
        assoc_leaf_idx: aslot0,
        clean_path: apath0,
        bad_gap_lo: lo0,
        bad_gap_hi: hi0,
        gap_slot_idx: gslot0,
        gap_path: gpath0,
    };
    let poi1 = Pool5PoiWitness::dummy_for_joinsplit(
        depth,
        scope,
        clean.root(),
        bad.root(),
        PoiMode::Both,
        dummy_cm,
        inp1.leaf_idx,
        inp1.bus_salt,
    );

    let t0 = Instant::now();
    let (bundle, _) =
        Pool5JoinSplitWithPoiBundle::prove(&js_wit, [&poi0, &poi1], MicroVoleithProfile::Fast128)
            .unwrap();
    let bundle_prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t1 = Instant::now();
    bundle
        .verify(
            &relayer_terms,
            &clean.root(),
            &bad.root(),
            PoiMode::Both,
            MicroVoleithProfile::Fast128,
        )
        .unwrap();
    let bundle_verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[pool5-joinsplit+2xpoi d=2] MicroVoleith Fast128 bundle: prove={bundle_prove_ms:.2}ms verify={bundle_verify_ms:.2}ms"
    );

    // Negative tamper: spoofing `is_dummy = true` for real slot 0 fails DRGLINK/BUS/v1 check!
    let spoof_poi0 = Pool5PoiWitness::dummy_for_joinsplit(
        depth,
        scope,
        clean.root(),
        bad.root(),
        PoiMode::Both,
        cm0,
        idx0,
        inp0.bus_salt,
    );
    let (spoof_stmt0, spoof_proof0) =
        prove_poi_micro_voleith(&spoof_poi0, MicroVoleithProfile::Fast128).unwrap();
    let mut spoof_bundle = bundle.clone();
    spoof_bundle.poi_stmts[0] = spoof_stmt0;
    spoof_bundle.poi_proofs[0] = spoof_proof0;
    assert_eq!(
        spoof_bundle
            .verify(
                &relayer_terms,
                &clean.root(),
                &bad.root(),
                PoiMode::Both,
                MicroVoleithProfile::Fast128,
            )
            .unwrap_err(),
        Pool5PoiError::BusLinkMismatch
    );

    // Negative tamper: relayer inflating fee fails RelayerTermsMismatch!
    let mut bad_terms = relayer_terms;
    bad_terms.relayer_fee = 20;
    assert_eq!(
        bundle
            .verify(
                &bad_terms,
                &clean.root(),
                &bad.root(),
                PoiMode::Both,
                MicroVoleithProfile::Fast128,
            )
            .unwrap_err(),
        Pool5PoiError::RelayerTermsMismatch
    );
}

/// Two depth-6 association statements of one JoinSplit proved together as one SLB1 batch
/// (Standard128, Uniform), as the browser vault's `poi_pair` does. The receiver rebuilds both
/// statements from its own query (scope, clean root, gap root and the two JoinSplit links) and
/// accepts only that ordered pair: swapped links, another context or profile, any changed
/// statement word on either side, a truncated or altered proof, and a dummy-padded pair checked
/// against the two real links all fail, while the dummy-padded pair verifies against its own links.
#[test]
fn association_pair_batch_receiver_checks() {
    use dsig_slab::slab_circuit::{
        prove_slab_circuit_batch, verify_slab_circuit_batch, SlabBatchItem, SlabBatchProof,
    };
    use panzk_zkvm::pool5_joinsplit_poi::{loaded_poi_circuit, Pool5PoiPublic};

    const DEPTH: usize = 6;
    const PROFILE: BinZkProfile = BinZkProfile::Standard128;
    const CONTEXT: &[u8] = b"DWW/Pool5/PoI/SLB1/D6/both/standard128/v1";
    type Word = [u8; 32];

    #[derive(Clone, Copy)]
    struct Request {
        scope: Word,
        clean: Word,
        gap: Word,
        links: [Word; 2],
    }
    impl Request {
        fn statements(&self) -> [[u64; 18]; 2] {
            self.links.map(|poi_link_commit| {
                Pool5PoiPublic {
                    pool_scope: self.scope,
                    bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                    poi_link_commit,
                    clean_assoc_root: self.clean,
                    bad_gap_root: self.gap,
                    mode: PoiMode::Both,
                }
                .public_words()
            })
        }
    }
    fn items(words: &[[u64; 18]; 2]) -> [SlabBatchItem<'_>; 2] {
        let circuit = loaded_poi_circuit(DEPTH).unwrap();
        words.each_ref().map(|pub_io| SlabBatchItem { circuit, pub_io, context: CONTEXT })
    }
    fn check(request: &Request, bytes: &[u8]) -> bool {
        if request.links[0] == request.links[1] {
            return false;
        }
        let Ok(proof) = SlabBatchProof::from_wire_bytes(bytes) else {
            return false;
        };
        verify_slab_circuit_batch(&items(&request.statements()), PROFILE, dsig_binfield::Destination::Chain, &proof).is_ok()
    }
    fn prove(request: &Request, witnesses: &[Pool5PoiWitness; 2], seed: u8) -> Vec<u8> {
        let words = request.statements();
        let traces = witnesses.each_ref().map(|w| w.build_statement_and_trace().unwrap());
        for ((statement, _), expected) in traces.iter().zip(words) {
            assert_eq!(statement.public_words(), expected);
        }
        prove_slab_circuit_batch(
            &items(&words),
            &[&traces[0].1, &traces[1].1],
            PROFILE,
            dsig_binfield::Destination::Chain,
            &mut XofRng::from_seed([seed; 32]),
        )
        .unwrap()
        .to_wire_bytes()
    }

    // Six clean deposits; deposit 3 is sanctioned; the pair spends deposits 2 and 4.
    let scope = [19u8; 32];
    let leaves: Vec<Word> = (1..=6).map(|x| [x; 32]).collect();
    let mut tree = CleanAssociationTree::new(DEPTH).unwrap();
    let mut gaps = BadDepositGapTree::new(DEPTH).unwrap();
    for (i, &cm) in leaves.iter().enumerate() {
        tree.insert_clean(i as u64, cm).unwrap();
    }
    gaps.sanction_deposit(3).unwrap();
    let salts = [[27u8; 32], [28u8; 32]];
    let ws: [Pool5PoiWitness; 2] = std::array::from_fn(|k| {
        let idx = [2u64, 4][k];
        let note_cm = leaves[idx as usize];
        let (assoc_leaf_idx, clean_path) = tree.inclusion_proof(idx, note_cm).unwrap();
        let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = gaps.exclusion_proof(idx).unwrap();
        Pool5PoiWitness {
            depth: DEPTH,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: tree.root(),
            bad_gap_root: gaps.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm,
            deposit_leaf_idx: idx,
            bus_salt: salts[k],
            assoc_leaf_idx,
            clean_path,
            bad_gap_lo,
            bad_gap_hi,
            gap_slot_idx,
            gap_path,
        }
    });
    assert_ne!(ws[0].gap_slot_idx, ws[1].gap_slot_idx);
    let statements = ws.each_ref().map(|w| w.build_statement_and_trace().unwrap().0);
    let req = Request {
        scope,
        clean: ws[0].clean_assoc_root,
        gap: ws[0].bad_gap_root,
        links: statements.map(|s| s.poi_link_commit),
    };

    let batch = prove(&req, &ws, 0x51);
    assert!(check(&req, &batch));
    let decoded = SlabBatchProof::from_wire_bytes(&batch).unwrap();
    let ordered = req.statements();

    let mut other = items(&ordered);
    other[1].context = b"other application";
    assert!(verify_slab_circuit_batch(&other, PROFILE, dsig_binfield::Destination::Chain, &decoded).is_err());
    assert!(verify_slab_circuit_batch(&items(&ordered), BinZkProfile::Everyday80, dsig_binfield::Destination::Chain, &decoded).is_err());

    let mut reversed = req;
    reversed.links.swap(0, 1);
    assert!(!check(&reversed, &batch));
    let mut same = req;
    same.links[1] = same.links[0];
    assert!(!check(&same, &batch));

    for i in [0, 4, 5, 9, 13, 17] {
        for k in 0..2 {
            let mut wrong = req.statements();
            wrong[k][i] ^= 1;
            assert!(verify_slab_circuit_batch(&items(&wrong), PROFILE, dsig_binfield::Destination::Chain, &decoded).is_err());
        }
    }
    assert!(!check(&req, &batch[1..]));
    assert!(!check(&req, &batch[..batch.len() - 1]));
    let mut altered = batch.clone();
    *altered.last_mut().unwrap() ^= 1;
    assert!(!check(&req, &altered));

    let dummy = Pool5PoiWitness::dummy_for_joinsplit(
        DEPTH, req.scope, req.clean, req.gap, PoiMode::Both, [45; 32], 0, [55; 32],
    );
    let mut padded_req = req;
    padded_req.links[1] = dummy.build_statement_and_trace().unwrap().0.poi_link_commit;
    let padded = prove(&padded_req, &[ws[0].clone(), dummy], 0x52);
    assert!(check(&padded_req, &padded));
    assert!(!check(&req, &padded));
}
