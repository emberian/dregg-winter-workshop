//! A named buyer agent buys from a named operator, under grants `dregg_authmesh` checks.
//!
//! Three parties have scoped names in one oblivious directory: an operator, a buyer and the
//! buyer's agent. Each name's record pins an `ML-DSA-44` key, and each is resolved by private
//! lookup against the directory's root, as any reader resolves it. The operator signs a
//! `DRGOFFR1` offer; the deployment's serving root grants the operator's principal `SERVE` on
//! the model, and the agent accepts the offer only when that grant reaches the key its name for
//! the operator resolves to. The buyer grants its agent `PURCHASE` on the model with a cap of
//! 10; the operator admits each of the agent's purchases with `PurchaseBook::admit`, which takes
//! the buyer's principal from the buyer's name and refuses the purchase that would pass the cap.
//!
//! Not here: funding the agent's allowance notes and the paid stream itself (the funding lane and
//! `fi_journey`), and the registry accounts the offer is checked against (`full_system::
//! enrolment`, which now also requires the serving grant).

use dark_pouw::{stream_reinspire::BsgsSubringConfig, xof::SeedSource};
use dregg_authmesh::{AuthFailure, GrantRecord, PrincipalGenesis, RecordError};
use dregg_onion::hornet::{AffineSurbMode, ClientCircuit, RelayNode, SURB_E2E_TAG_LEN};
use crate::market_authority::{
    pin, present, serve_grant, serving, spend_grant, AuthorityError, Purchase, PurchaseBook, PublicKey,
};
use crate::receipt_pq::ReceiptPqKey;
use dreggference_sdk::dreggfi_router::DreggFiClientWallet;
use dreggference_sdk::oblivious_naming::{
    principal_pin, EpochPirClient, EpochPirMirror, NamingRecord, NamingScopeMode, ObliviousDirectory, ObliviousLookupResult,
    ResolvedNameRecord,
};
use dreggference_wire::operator_endpoint::{kind, push_entry};
use dreggference_wire::service_offer::authority::host_id;
use dreggference_wire::service_offer::{OfferSigner, ServiceOffer, Settlement, SignedServiceOffer};

const SCOPE: [u8; 32] = [0x6e; 32];
const PROGRAM: [u8; 32] = [0x01; 32];
const GENESIS: [u8; 32] = [0x02; 32];
const MODEL: u64 = 7;
const NOW: u64 = 1_800_000_000;
const OPERATOR_SEED: [u8; 57] = [0x44; 57];
const LABELS: [&str; 3] = ["operator", "buyer", "agent"];

fn mode(i: usize) -> NamingScopeMode {
    NamingScopeMode::ScopedSecret { secret_salt: [0x70 + i as u8; 32], label: LABELS[i].into() }
}

/// Register a scoped name for each key, then resolve each by private lookup against the
/// finalized root.
fn resolve_names(keys: [&PublicKey; 3]) -> Vec<ResolvedNameRecord> {
    let mut dir = ObliviousDirectory::new(SCOPE, 8, 50).unwrap();
    let relays = [100, 101, 102].map(RelayNode::new);
    for (i, key) in keys.iter().enumerate() {
        let circuit = ClientCircuit::setup(&relays, 199, 1, 0, 100).unwrap();
        let (surb, _) = circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 7 + i as u64, SURB_E2E_TAG_LEN + 64);
        let wallet = DreggFiClientWallet::from_webauthn_prf([0x80 + i as u8; 32], None).unwrap().descriptor();
        let record = NamingRecord {
            ek_mlkem1024: wallet.ek_1024,
            pk_prf: wallet.pk_prf,
            onion_intro_surb: surb.to_bytes(),
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: principal_pin(*key),
            lease_era: 100,
            record_seq: 0,
            solana2: None,
        };
        let NamingScopeMode::ScopedSecret { secret_salt, label } = mode(i) else { unreachable!() };
        dir.register_scoped_secret(&secret_salt, &label, wallet.owner_root, &record, [0x90 + i as u8; 32]).unwrap();
    }
    let root = dir.finalize_epoch(20).unwrap();
    let cfg = BsgsSubringConfig::everyday80();
    let crs = [65; 32];
    let mirror = EpochPirMirror::compile_snapshot(&dir, cfg, 3, crs, &SeedSource::OsEntropy).unwrap();
    let mut client = EpochPirClient::new(cfg, crs, &SeedSource::OsEntropy).unwrap();
    let (gap, records) = mirror.prestage_client(&client).unwrap();
    (0..3)
        .map(|i| {
            match client.lookup_mode(&mirror, &gap, &records, &root, &mode(i), None).unwrap() {
                ObliviousLookupResult::Found(found) => found,
                ObliviousLookupResult::NotFound(_) => panic!("{} is registered", LABELS[i]),
            }
        })
        .collect()
}

fn offer(signer: &OfferSigner) -> SignedServiceOffer {
    let mut endpoints = Vec::new();
    push_entry(&mut endpoints, kind::SESSION, b"wss://operator.example/bonsai").unwrap();
    signer
        .sign(ServiceOffer {
            program_id: PROGRAM,
            cluster_genesis: GENESIS,
            operator: [0x03; 32],
            model_id: MODEL,
            model_root: [0x04; 32],
            model_sha256: [0x36; 32],
            endpoints,
            settlement: Settlement::SolanaPool5 { pool: [0x50; 32], asset: [0; 32] },
            payee_owner: [0x1e; 32],
            unit_price: 1,
            max_ticks: 16,
            ticks_per_token: 4,
            worker_ed448_pk: dregg_id::ed448::Ed448SigningKey::from_seed(OPERATOR_SEED).verifying_key().0,
            issued_unix_s: NOW,
            expires_unix_s: NOW + 60,
            quote: None,
        })
        .unwrap()
}

#[test]
fn a_named_agent_buys_within_its_cap_from_a_named_operator_that_may_serve_the_model() {
    let host = host_id(&PROGRAM, &GENESIS);
    let registrar = ReceiptPqKey::from_xi(&[0x52; 32]);
    let other_root = ReceiptPqKey::from_xi(&[0x53; 32]);
    let operator = OfferSigner::from_ed448_seed(&OPERATOR_SEED);
    let buyer = ReceiptPqKey::from_xi(&[0x62; 32]);
    let agent = ReceiptPqKey::from_xi(&[0x63; 32]);
    let stranger = ReceiptPqKey::from_xi(&[0x64; 32]);

    // Each name resolves to the principal of the key its record pins, and to no other key's.
    let names = resolve_names([operator.pk(), buyer.pk(), agent.pk()]);
    for (name, key) in names.iter().zip([operator.pk(), buyer.pk(), agent.pk()]) {
        assert_eq!(name.principal_id(), Some(PrincipalGenesis::of_key(key).id()));
        assert_eq!(name.principal(key).map(|(id, _)| id), name.principal_id());
        assert_eq!(name.principal(stranger.pk()), None);
    }
    let [operator_name, buyer_name, agent_name] = [&names[0], &names[1], &names[2]];

    // The operator's offer: the agent takes it from the operator its name resolves to, and only
    // with the serving root's grant to that operator for this model.
    let signed = offer(&operator);
    signed.verify_signature().unwrap();
    assert!(operator_name.principal(&signed.mldsa44_pk).is_some());
    let root = pin(registrar.pk());
    let grant = serve_grant(&registrar, &host, operator.pk(), MODEL, NOW + 3600).unwrap();
    let carried = GrantRecord::from_bytes(&grant.to_bytes()).unwrap();
    let ctx = serving(&signed, &carried, &root, NOW).unwrap();
    assert_eq!(ctx.caller(), operator_name.principal_id().unwrap());

    let refusal = |record: &GrantRecord, at: u64| serving(&signed, record, &root, at).unwrap_err();
    let to_stranger = serve_grant(&registrar, &host, stranger.pk(), MODEL, NOW + 3600).unwrap();
    assert_eq!(refusal(&to_stranger, NOW), RecordError::WrongHolder);
    let other_model = serve_grant(&registrar, &host, operator.pk(), MODEL + 1, NOW + 3600).unwrap();
    assert_eq!(refusal(&other_model, NOW), RecordError::NotGranted);
    let from_other_root = serve_grant(&other_root, &host, operator.pk(), MODEL, NOW + 3600).unwrap();
    assert_eq!(refusal(&from_other_root, NOW), RecordError::WrongRoot);
    let other_deployment = serve_grant(&registrar, &host_id(&PROGRAM, &[0x09; 32]), operator.pk(), MODEL, NOW + 3600).unwrap();
    assert_eq!(refusal(&other_deployment, NOW), RecordError::Auth(AuthFailure::BadLinkTag));
    assert_eq!(refusal(&grant, NOW + 3601), RecordError::Auth(AuthFailure::GrantExpired));
    let mut widened = grant.clone();
    widened.links[0].grant.expiry_era = u64::MAX;
    assert_eq!(refusal(&widened, NOW + 3601), RecordError::Auth(AuthFailure::BadLinkTag));

    // The buyer grants its agent purchases of this model up to 10 until NOW + 600. The operator
    // takes the buyer's principal from the buyer's name and the agent's key from the agent's.
    let allowance = spend_grant(&buyer, &host, agent.pk(), Some(MODEL), 10, NOW + 600).unwrap();
    let allowance = GrantRecord::from_bytes(&allowance.to_bytes()).unwrap();
    let buyer_pin = buyer_name.record.owner_cap_commit;
    assert!(agent_name.principal(agent.pk()).is_some());
    let mut book = PurchaseBook::default();
    let buy = |book: &mut PurchaseBook, order: u8, amount: u64, who: &ReceiptPqKey, at: u64| {
        let purchase = Purchase::of_offer(&signed, [order; 32], amount);
        let tag = present(who, &allowance, &host, &purchase).unwrap();
        book.admit(&host, &buyer_pin, who.pk(), &allowance, &purchase, &tag, at)
    };

    assert_eq!(buy(&mut book, 1, 6, &agent, NOW), Ok(4));
    // The same purchase presented again (a resumed order) is answered without a second debit.
    assert_eq!(buy(&mut book, 1, 6, &agent, NOW), Ok(4));
    assert_eq!(buy(&mut book, 2, 5, &agent, NOW), Err(AuthorityError::OverCap { spent: 6, cap: 10, amount: 5 }));
    assert_eq!(buy(&mut book, 3, 4, &agent, NOW + 600), Ok(0));
    assert_eq!(buy(&mut book, 4, 1, &agent, NOW), Err(AuthorityError::OverCap { spent: 10, cap: 10, amount: 1 }));
    assert_eq!(book.spent(&allowance.links[0].grant), 10);

    // A fresh book (another counterparty) refuses what the grant never allowed.
    let mut fresh = PurchaseBook::default();
    assert_eq!(buy(&mut fresh, 5, 11, &agent, NOW), Err(AuthorityError::OverCap { spent: 0, cap: 10, amount: 11 }));
    assert_eq!(buy(&mut fresh, 5, 0, &agent, NOW), Err(AuthorityError::OverCap { spent: 0, cap: 10, amount: 0 }));
    assert_eq!(buy(&mut fresh, 6, 1, &agent, NOW + 601), Err(AuthorityError::Record(RecordError::Auth(AuthFailure::GrantExpired))));
    assert_eq!(buy(&mut fresh, 7, 1, &stranger, NOW), Err(AuthorityError::Record(RecordError::WrongHolder)));
    let other_buyer = pin(stranger.pk());
    let purchase = Purchase::of_offer(&signed, [8; 32], 1);
    let tag = present(&agent, &allowance, &host, &purchase).unwrap();
    assert_eq!(
        fresh.admit(&host, &other_buyer, agent.pk(), &allowance, &purchase, &tag, NOW),
        Err(AuthorityError::Record(RecordError::WrongRoot))
    );
    // The tag covers the purchase: the same tag for a larger amount, or another model, is refused.
    let larger = Purchase { amount: 2, ..purchase };
    assert_eq!(
        fresh.admit(&host, &buyer_pin, agent.pk(), &allowance, &larger, &tag, NOW),
        Err(AuthorityError::Record(RecordError::Auth(AuthFailure::BadCallTag)))
    );
    let elsewhere = Purchase { model_id: MODEL + 1, ..purchase };
    let tag = present(&agent, &allowance, &host, &elsewhere).unwrap();
    assert_eq!(
        fresh.admit(&host, &buyer_pin, agent.pk(), &allowance, &elsewhere, &tag, NOW),
        Err(AuthorityError::Record(RecordError::NotGranted))
    );
    assert_eq!(fresh, PurchaseBook::default(), "a refused purchase changes nothing");
}
