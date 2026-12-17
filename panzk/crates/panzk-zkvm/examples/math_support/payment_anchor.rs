use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost,
    bushel_host::{
        AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MacKeyring, MetaState,
        OrderingDomain, table_digest,
    },
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    fixed_point_recursion::checkpoint::{CheckedSuffix, EndpointJournal},
    lair::{Lair, journal::JournalObservation},
};

struct NoUpgrades;
impl FloorChecker for NoUpgrades {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}

pub fn publish(journal: &mut EndpointJournal<'_>, update: &CheckedSuffix) {
    let signer = MlDsa44VatSigner::from_seed([16; 32]);
    let host = BushelHost::new(
        MacKeyring::new(),
        NoUpgrades,
        MetaState {
            vk: table_digest(&[]),
            floor_spec: [0; 50],
            controller: 1,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        },
        AnchorView {
            root_era: 10,
            now_era: 10,
        },
    );
    let pk = signer.public_key();
    let mut home = Lair::new(42, 1, pk, host);
    let kernel = home.journal_kernel(journal);
    let mut portal = AnchorPortalHost::new(kernel, 16, 16, true).unwrap();
    let observe = JournalObservation {
        kernel,
        lair_id: 42,
        signer: &pk,
        next_seq: home.latch.next_seq(),
        latch_head: home.latch.head(),
        before: portal.current_read_roots(),
    };
    let (receipt, entry) = home
        .anchor_journal(&mut portal, journal, update, &signer)
        .unwrap();
    assert_eq!(receipt.eternal_burned, 1);
    assert!(observe.confirms(
        update.previous_pin(),
        update.next_pin(),
        portal.current_read_roots(),
        &entry
    ));
    assert!(
        home.anchor_journal(&mut portal, journal, update, &signer)
            .is_err()
    );
    assert_eq!(home.latch.next_seq(), 1);
    println!("confirmed one local Anchorcall and refused its replay");
}
