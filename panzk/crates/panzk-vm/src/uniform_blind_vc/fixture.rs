// SPDX-License-Identifier: AGPL-3.0-or-later
const OPS_ALL: u64 = 0b1111;
const OPS_SETTLE: u64 = 0b0011;
const OPS_READ: u64 = 0b0001;

struct Fixture {
    circuit: UniformBlindVcCircuit,
    issuer: TabSigner,
    root_signer: TabSigner,
    mid_signer: TabSigner,
    leaf_signer: TabSigner,
    cred_tree: QuadMerkleTree,
    attestation: IssuerRootAttestation,
    registry: UniformCapRegistry,
    root_cap: UniformCapRecord,
    mid_cap: UniformCapRecord,
    leaf_cap: UniformCapRecord,
    attrs: [u64; UNIFORM_VC_ATTRS],
    holder_blind: [u64; 3],
    cred_slot: usize,
    schema_id: u64,
    issuer_epoch: u64,
}

fn setup_fixture() -> Fixture {
    let circuit = UniformBlindVcCircuit::load().expect("load Lean-emitted UniformBlindVC SLBC");
    let mut issuer = TabSigner::mldsa44([0x11; 32]);
    let mut root_signer = TabSigner::mldsa44([0x22; 32]);
    let mut mid_signer = TabSigner::mldsa44([0x33; 32]);
    let leaf_signer = TabSigner::mldsa44([0x44; 32]);

    let schema_id = 42u64;
    let issuer_epoch = 7u64;
    let attrs = [25u64, 9001, 100, 777, 1337, 99];
    let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
    let pk_dig = issuer_pk_digest(&issuer.verifier_key());
    let attr_leaf = vc_held_leaf(schema_id, issuer_epoch, &pk_dig, &attrs, &vc_hold(&holder_blind));

    let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    let cred_slot = 137usize;
    cred_tree.set_leaf(cred_slot, attr_leaf).unwrap();
    let attestation = IssuerRootAttestation::sign(&mut issuer, issuer_epoch, cred_tree.root()).unwrap();

    let mut registry = UniformCapRegistry::new();
    let root_cap = UniformCapRecord::root(root_signer.party_id(), 0, 10_000, 1_000, OPS_ALL, [1, 2]);
    registry.add_root(root_cap);
    let mid_cap = UniformCapRecord::child_of(&root_cap, mid_signer.party_id(), 100, 5_000, 900, OPS_SETTLE, [3, 4]);
    let sig_mid = UniformCapRegistry::sign_grant(&mut root_signer, &mid_cap).unwrap();
    registry.admit(&root_cap, &mid_cap, &root_signer.verifier_key(), &sig_mid).unwrap();

    let leaf_cap = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 2_500, 800, OPS_READ, [5, 6]);
    let sig_leaf = UniformCapRegistry::sign_grant(&mut mid_signer, &leaf_cap).unwrap();
    registry.admit(&mid_cap, &leaf_cap, &mid_signer.verifier_key(), &sig_leaf).unwrap();

    Fixture {
        circuit,
        issuer,
        root_signer,
        mid_signer,
        leaf_signer,
        cred_tree,
        attestation,
        registry,
        root_cap,
        mid_cap,
        leaf_cap,
        attrs,
        holder_blind,
        cred_slot,
        schema_id,
        issuer_epoch,
    }
}

fn make_witness(fx: &Fixture, hops: Vec<UniformCapRecord>, with_scope: bool, with_bus: bool) -> UniformBlindVcWitness {
    UniformBlindVcWitness {
        schema_id: fx.schema_id,
        issuer_epoch: fx.issuer_epoch,
        issuer_pk_digest: issuer_pk_digest(&fx.issuer.verifier_key()),
        attrs: fx.attrs,
        holder_blind: fx.holder_blind,
        cred_leaf_idx: fx.cred_slot as u64,
        cred_path: fx.cred_tree.path(fx.cred_slot).unwrap(),
        cred_root: fx.cred_tree.root(),
        disclose_mask: 0b010101, // disclose attrs[0], attrs[2], attrs[4]; hide attrs[1], attrs[3], attrs[5]
        range_lo: 18,
        range_hi: 65,
        scope: with_scope.then_some([0x5Cu8; 32]),
        root_cap: fx.root_cap,
        cap_hops: hops,
        bus_link: with_bus.then_some(UniformBusLink { bus_schema: 0xD001, bus_salt: [0x9Au8; 32] }),
    }
}
