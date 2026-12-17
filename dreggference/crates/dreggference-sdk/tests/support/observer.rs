use panzk_zkvm::{
    bushel_host::{
        table_digest, AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MetaState,
        OrderingDomain,
    },
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    lair::Lair,
    spined::Mldsa44Keyring,
};

// No floor changes or remote authority on the local observer.
pub struct Fixed;
impl FloorChecker for Fixed {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}
pub fn observer(era: u64) -> Lair<Mldsa44Keyring, Fixed> {
    let signer = MlDsa44VatSigner::from_seed([55; 32]);
    build(42, signer.public_key(), era)
}

pub fn home(p: &panzk_zkvm::lair::continuation::Policy) -> Lair<Mldsa44Keyring, Fixed> {
    build(p.lair_id, p.executor, p.start)
}

fn build(id: u64, pk: [u8; 1312], era: u64) -> Lair<Mldsa44Keyring, Fixed> {
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0; 50],
        controller: 1,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: [1; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    Lair::new(
        id,
        1,
        pk,
        BushelHost::new(
            // No keys: the observer authenticates no caller.
            Mldsa44Keyring::new(),
            Fixed,
            meta,
            AnchorView {
                root_era: era,
                now_era: era,
            },
        ),
    )
}
