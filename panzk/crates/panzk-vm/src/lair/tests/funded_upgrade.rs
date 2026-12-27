//! Same proposed table and proof bytes, independent hosts and authority.
mod restart;

use super::upgrade_policy::{
    MAX_NEW_MEASURE, METHODS, MIN_DROP, Requirement, UpgradePolicy, bundle,
};
use super::*;
use crate::bushel_host::{
    CallAuthority, CallEvidence, MetaRefusal, MethodEntry, Refusal, TabParams, host_bound_message,
};
use crate::floor_checker::{FloorCert, ZkLeanFloor};
use crate::pool5_cell_port::{CellAuthorityPolicy, Pool5CellPortReceipt};
use crate::prefix_umem::{BlindFrameSpine, VerifiedUmemTransition};
use dreggference_wire::pool5::{DrgPool5Note, pool5_owner_root, pool5_pk_prf};
use std::{fs, path::PathBuf, time::Instant};

const ADMIN: u64 = 10;
const CUSTOMER: u64 = 1;
const CONTRIBUTOR: u64 = 2;
const CLASS: u64 = 5;
const LAYOUT: Digest50 = [1; 50];
type Home = Lair<MacKeyring, UpgradePolicy>;

fn sign(
    home: &Home,
    k: &MacKeyring,
    who: u64,
    target: (u64, u64),
    seq: u64,
    op: HostOp,
) -> SignedCall {
    let mut c = SignedCall {
        caller: who,
        root: who,
        authority: CallAuthority::Chain(vec![]),
        evidence: CallEvidence::default(),
        bushel_id: target.0,
        instance_id: target.1,
        seq,
        op,
        tag: vec![],
    };
    c.tag = k
        .tag(
            who,
            &host_bound_message(home.bushel.host_id(), &c.message()),
        )
        .unwrap();
    c
}

fn bare(id: u8, policy: Requirement) -> (Home, MacKeyring, MlDsa44VatSigner) {
    let mut keys = MacKeyring::new();
    for who in [ADMIN, CUSTOMER, CONTRIBUTOR] {
        keys.enroll(who, [id ^ who as u8; 32]);
    }
    let signer = MlDsa44VatSigner::from_seed([id; 32]);
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: ZkLeanFloor::upgrade_gate().unwrap().digest,
        controller: ADMIN,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: LAYOUT,
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = BushelHost::new(
        keys.clone(),
        UpgradePolicy::new(policy),
        meta,
        AnchorView {
            root_era: 0,
            now_era: 0,
        },
    )
    .with_host_id([id; 32]);
    // Snapshot import requires the payment ledger to share the host domain.
    assert!(host.bind_pay_vaults(*host.host_id()));
    let home = Lair::new(id.into(), ADMIN, signer.public_key(), host);
    (home, keys, signer)
}

fn setup(id: u8, policy: Requirement, genesis: &FloorCert) -> (Home, MacKeyring, MlDsa44VatSigner) {
    let (mut home, keys, signer) = bare(id, policy);
    let class = MetaState {
        vk: table_digest(&genesis.table),
        method_table: genesis.table.clone(),
        ratchet_min_drop: Some(MIN_DROP),
        current_measure: home
            .bushel
            .floor_checker()
            .measure_of(&table_digest(&genesis.table)),
        ..home.bushel.class(META_BUSHEL_ID).unwrap().clone()
    };
    assert_eq!(class.current_measure, 9);
    let reg = sign(
        &home,
        &keys,
        ADMIN,
        (META_BUSHEL_ID, CLASS),
        0,
        HostOp::Register {
            genesis: class.clone(),
            cert: bundle(&genesis.to_bytes(), None),
        },
    );
    let result = home.bushel.register_bushel(&reg).unwrap();
    assert!(result.accepted().is_some(), "{:?}", result.refusal());
    let params = TabParams {
        asset: CLASS,
        budget: 1000,
        grace: 10,
        expiry: 100,
        payer: CUSTOMER,
        payee: CONTRIBUTOR,
    };
    let open = sign(
        &home,
        &keys,
        CUSTOMER,
        (CLASS, 3),
        0,
        HostOp::OpenTab(params),
    );
    assert!(home.bushel.submit(&open).unwrap().accepted().is_some());
    assert_eq!(home.bushel.class(CLASS), Some(&class));
    (home, keys, signer)
}

fn candidate(home: &Home, k: &MacKeyring, table: &[MethodEntry], cert: Vec<u8>) -> SignedCall {
    sign(
        home,
        k,
        CONTRIBUTOR,
        (META_BUSHEL_ID, CLASS),
        1,
        HostOp::Meta(MetaOp::RatchetOptimize {
            new_table: table.to_vec(),
            new_layout: LAYOUT,
            cert,
        }),
    )
}

// Both cell authorities are fixed before committing the first checkpoint.
fn funded(anchor: &MlDsa44VatSigner) -> (UnifiedPool5CellLedger, RatchetBounty) {
    let (mut ledger, mut bounty) = funded_ratchet_bounty(anchor);
    bounty.max_new_measure = MAX_NEW_MEASURE;
    let signer = MlDsa44VatSigner::from_seed([0x32; 32]);
    let cell = (CLASS, 9);
    let leaf = |v| {
        PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
            carrier_digest: [v; 50],
        })
    };
    let pre = PrefixRadixUmem::branch(leaf(11), leaf(12));
    ledger.register_cell(
        cell,
        pre.root(),
        CellAuthorityPolicy::MlDsa44Key(signer.public_key()),
    );
    (ledger, bounty)
}

// Spend the minted output through a second cell controlled by the contributor.
// The sponsor supplies neither a new authorization nor additional value.
fn spend(
    ledger: &mut UnifiedPool5CellLedger,
    bounty: &RatchetBounty,
    award: &Pool5CellPortReceipt,
) {
    let signer = MlDsa44VatSigner::from_seed([0x32; 32]);
    let cell = (CLASS, 9);
    let note = bounty.port.out_notes[0];
    assert_eq!(note.amount, 25);
    assert_eq!(
        note.owner_root,
        pool5_owner_root(&pool5_pk_prf(&[2; 32]), &[4; 32])
    );
    let [(idx, cm)] = award.minted_leaves.as_slice() else {
        panic!("one award")
    };
    assert_eq!(cm, &bounty.port.out_commitments[0]);
    let inputs = [Pool5NoteSpendInput {
        note,
        leaf_idx: *idx,
        sk_spend: [2; 32],
        guardian_policy_root: [4; 32],
        path: ledger.pool_tree().opening(*idx).unwrap().0,
    }];
    let leaf = |v| {
        PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
            carrier_digest: [v; 50],
        })
    };
    let pre = PrefixRadixUmem::branch(leaf(11), leaf(12));
    let post = PrefixRadixUmem::branch(leaf(13), leaf(12));
    assert_eq!(ledger.cell_root(cell), Some(pre.root()));
    let spine =
        BlindFrameSpine::of_step(Target::index(cell.0, cell.1), &BitPrefix::from_bits([false]), &pre, &post, None).unwrap();
    let turn = AuthorizedCellTurn::sign_mldsa44(
        &signer,
        cell,
        1,
        vec![],
        VerifiedUmemTransition::PublicClimb(spine),
    )
    .unwrap();
    let output = DrgPool5Note::standard(
        note.asset_id,
        25,
        pool5_owner_root(&pool5_pk_prf(&[3; 32]), &[4; 32]),
        [3; 24],
    );
    let salt = [8; 32];
    let (port, _) = Pool5CellValuePort::build_with_salt(
        ledger.registry(),
        cell,
        pre.root(),
        post.root(),
        ledger.pool_root(),
        *ledger.pool_scope(),
        vec![],
        &inputs,
        vec![output],
        salt,
    )
    .unwrap();
    let second = ledger
        .settle_cell_port_turn(&port, &turn, &inputs, &salt)
        .unwrap();
    assert_eq!(second.spent_nullifiers, port.in_nullifiers);
    assert!(ledger.is_nullifier_spent(&port.in_nullifiers[0]));
    assert!(ledger.has_commitment(&port.out_commitments[0]));
    assert_eq!(ledger.pool_supply(7), 25);
    assert!(
        ledger
            .settle_cell_port_turn(&port, &turn, &inputs, &salt)
            .is_err()
    );
    assert_eq!(ledger.journal().len(), 2);
}

#[test]
#[ignore = "requires three padded floor certificates from upgrade_producer"]
fn two_lairs_and_one_bounty() {
    let dir = PathBuf::from(std::env::var_os("DWW_FUNDED_UPGRADE").unwrap());
    let load = |name: &str| {
        let bytes = fs::read(dir.join(format!("{name}.cert"))).unwrap();
        let c = FloorCert::from_bytes(&bytes).unwrap();
        assert_eq!(c.to_bytes(), bytes);
        assert!(c.proof.smooth_bucket.is_some());
        assert_eq!(c.table.len(), METHODS.len());
        c
    };
    let start = Instant::now();
    let old = load("genesis");
    let upgrade = load("upgrade");
    let hol = load("hol");
    let lean_only = bundle(&upgrade.to_bytes(), None);
    let both = bundle(&upgrade.to_bytes(), Some(&hol.to_bytes()));
    let (mut a, ak, anchor) = setup(0xa1, Requirement::Lean, &old);
    let (mut b, bk, b_signer) = setup(0xb2, Requirement::Both, &old);
    let original = a.bushel.class(CLASS).unwrap().clone();
    let escrow = *a.bushel.tab(CLASS, 3).unwrap();
    let table = &upgrade.table;
    assert_ne!(original.vk, table_digest(table));
    let expected = a
        .bushel
        .floor_checker()
        .run(&original.vk, false, 13, 2, 8)
        .unwrap();
    assert_eq!(expected, (false, 5));
    let (ledger, bounty) = funded(&anchor);
    let funded_root = ledger.pool_root();
    a.attach_pool5_ledger(ledger);

    let offer = candidate(&a, &ak, table, lean_only.clone());
    let foreign = b.ratchet_optimize_class(&offer, None, &b_signer).unwrap();
    assert!(matches!(
        foreign.submitted.refusal(),
        Some(Refusal::Auth(_))
    ));
    let local = candidate(&b, &bk, table, lean_only.clone());
    let refusal = b.ratchet_optimize_class(&local, None, &b_signer).unwrap();
    assert_eq!(
        refusal.submitted.refusal(),
        Some(Refusal::Meta(MetaRefusal::FloorRegression))
    );
    assert_eq!(b.bushel.class(CLASS), Some(&original));
    let wrong = candidate(
        &b,
        &bk,
        table,
        bundle(&upgrade.to_bytes(), Some(&old.to_bytes())),
    );
    assert_eq!(
        b.ratchet_optimize_class(&wrong, None, &b_signer)
            .unwrap()
            .submitted
            .refusal(),
        Some(Refusal::Meta(MetaRefusal::FloorRegression))
    );
    assert_eq!(b.bushel.class_seq(CLASS), Some(1));
    eprintln!(
        "B refused foreign authority, Lean alone and unrelated evidence. Lean={} B both={} B elapsed={:?}",
        lean_only.len(),
        both.len(),
        start.elapsed()
    );

    let live = upgrade_live::park(&mut a.bushel, &ak, &original, table);
    let blocked = a
        .ratchet_optimize_class(&offer, Some(&bounty), &anchor)
        .unwrap();
    assert_eq!(
        blocked.submitted.refusal(),
        Some(Refusal::Meta(MetaRefusal::PendingHandler))
    );
    assert!(blocked.bounty.is_none());
    assert_eq!(a.bushel.class(CLASS), Some(&original));
    assert_eq!(a.pool5.as_ref().unwrap().pool_root(), funded_root);
    assert!(a.pool5.as_ref().unwrap().journal().is_empty());
    assert_eq!(a.latch.next_seq(), 0);
    live.expire_blocker(&mut a.bushel);
    let accepted = a
        .ratchet_optimize_class(&offer, Some(&bounty), &anchor)
        .unwrap();
    assert!(
        accepted.submitted.accepted().is_some(),
        "{:?}",
        accepted.submitted.refusal()
    );
    let (receipt, entry) = accepted.bounty.unwrap();
    assert!(entry.verify(&anchor.public_key()));
    assert_eq!(a.latch.history(), &[entry]);
    assert!(
        a.ratchet_optimize_class(&offer, Some(&bounty), &anchor)
            .is_err()
    );
    assert_eq!(a.pool5.as_ref().unwrap().journal().len(), 1);
    assert_eq!(a.latch.next_seq(), 1);
    assert_eq!(b.bushel.class(CLASS), Some(&original));
    live.deliver(&mut a.bushel);
    spend(a.pool5.as_mut().unwrap(), &bounty, &receipt);
    assert_eq!(*a.bushel.tab(CLASS, 3).unwrap(), escrow);

    let supplemented = candidate(&b, &bk, table, both);
    let accepted = b
        .ratchet_optimize_class(&supplemented, None, &b_signer)
        .unwrap();
    assert!(
        accepted.submitted.accepted().is_some(),
        "{:?}",
        accepted.submitted.refusal()
    );
    assert!(accepted.bounty.is_none());
    assert_eq!(b.latch.next_seq(), 0);
    assert_eq!(*b.bushel.tab(CLASS, 3).unwrap(), escrow);
    for home in [&a, &b] {
        let class = home.bushel.class(CLASS).unwrap();
        assert_eq!(class.controller, ADMIN);
        assert_eq!(class.current_measure, 1);
        assert_eq!(class.vk, table_digest(table));
        assert_eq!(home.bushel.class_seq(CLASS), Some(2));
        assert_eq!(
            home.bushel.floor_checker().run(&class.vk, false, 13, 2, 8),
            Some(expected)
        );
    }
    eprintln!(
        "Both installed; A paid 25 once, contributor spent 25, B paid 0. Source Tab constructions 9 -> 1. SpendN(8): 13 -> 5. Elapsed {:?}",
        start.elapsed()
    );
}

/// A third receiver gets the approved genesis and only HOL evidence for
/// the change. No access to the replacement's zkLean certificate is needed.
#[test]
#[ignore = "requires genesis.cert and hol.cert plus the local batch interpretation"]
fn local_batch_body() {
    let dir = PathBuf::from(std::env::var_os("DWW_FUNDED_UPGRADE").unwrap());
    assert!(!dir.join("upgrade.cert").exists());
    let old = FloorCert::from_bytes(&fs::read(dir.join("genesis.cert")).unwrap()).unwrap();
    let bytes = fs::read(dir.join("hol.cert")).unwrap();
    let (mut c, keys, signer) = setup(0xc3, Requirement::HolWithBatch, &old);
    let original = c.bushel.class(CLASS).unwrap().clone();
    let table = c.bushel.floor_checker().batch_table();
    let support = bundle(&[], Some(&bytes));
    let vk = table_digest(&table);
    let mut other = original.floor_spec;
    other[0] ^= 1;
    assert!(!c.bushel.floor_checker().check(&vk, &other, &support));
    let strict = UpgradePolicy::new(Requirement::Both);
    assert!(!strict.check(&vk, &original.floor_spec, &support));
    let mut changed = FloorCert::from_bytes(&bytes).unwrap();
    changed.table[0].reads_era = !changed.table[0].reads_era;
    for bad in [bundle(&[], None), bundle(&[], Some(&changed.to_bytes()))] {
        let request = candidate(&c, &keys, &table, bad);
        let out = c.ratchet_optimize_class(&request, None, &signer).unwrap();
        assert_eq!(
            out.submitted.refusal(),
            Some(Refusal::Meta(MetaRefusal::FloorRegression))
        );
        assert_eq!(c.bushel.class(CLASS), Some(&original));
    }
    let mut altered = table.clone();
    altered[2].reads_era = !altered[2].reads_era;
    let request = candidate(&c, &keys, &altered, support.clone());
    let out = c.ratchet_optimize_class(&request, None, &signer).unwrap();
    assert_eq!(
        out.submitted.refusal(),
        Some(Refusal::Meta(MetaRefusal::MeasureNotReduced))
    );
    let size = support.len();
    let request = candidate(&c, &keys, &table, support);
    let out = c.ratchet_optimize_class(&request, None, &signer).unwrap();
    assert!(
        out.submitted.accepted().is_some(),
        "{:?}",
        out.submitted.refusal()
    );
    assert!(out.bounty.is_none());
    assert_eq!(c.latch.next_seq(), 0);
    let installed = c.bushel.class(CLASS).unwrap();
    assert_eq!(installed.vk, vk);
    assert_eq!(installed.current_measure, 1);
    assert_eq!(
        c.bushel.floor_checker().run(&installed.vk, false, 13, 2, 8),
        Some((false, 5))
    );
    eprintln!(
        "C installed with {size} B HOL frame and local BatchExact body, no replacement zkLean receipt. No second payout."
    );
}
