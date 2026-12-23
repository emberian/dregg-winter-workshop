//! One enrollment, repeatable payment requests, immutable approved destinations.
#[path = "support/named_fixture.rs"]
mod named_fixture;
use dreggference_sdk::named_recipient::{InvoiceBinding, InvoiceIssuer, INVOICE_CONTEXT};
use dreggference_sdk::{
    named_recipient::{ApprovedInvoice, ContactError, InvoiceError::*},
    oblivious_naming::{NamingScopeMode, PetnameBook},
    pool_tab::row::{RowVault, Schedule},
};
use dreggference_wire::pq_receipt::PqAttestation;
use named_fixture::{inputs, Directory};

// Deliberately bypass the honest issuer checks for malformed signed inputs.
fn sign(binding: InvoiceBinding, invoice: &[u8]) -> PqAttestation {
    use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel};
    let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[83; 32]);
    let msg = binding.message(invoice.try_into().unwrap());
    PqAttestation {
        pk: pk.try_into().unwrap(),
        signature: ml_dsa_sign_deterministic(&sk, &msg, INVOICE_CONTEXT)
            .unwrap()
            .try_into()
            .unwrap(),
    }
}

use solana_address::Address;

fn vault() -> RowVault {
    RowVault {
        verifier: Address::new_unique(),
        genesis: [8; 32],
        schedule: Schedule::Everyday80,
    }
}

#[test]
fn signed_invoice_survives_alias_replacement() {
    let v = vault();
    let pay = named_fixture::example(v, 100);
    let saved = pay.snapshot();
    let pin = pay.pin();
    assert_eq!(pay.amount(), 100);
    assert_ne!(pay.invoice_pin(), pin);
    for offset in [0, 8, 8 + 137, 200, saved.len() - 1] {
        let mut bad = saved.clone();
        bad[offset] ^= 1;
        assert!(matches!(
            ApprovedInvoice::restore(v, &bad, pin),
            Err(InvalidSnapshot)
        ));
    }
    let mut bad = v;
    bad.genesis[0] ^= 1;
    assert!(matches!(
        ApprovedInvoice::restore(bad, &saved, pin),
        Err(InvalidInvoice)
    ));
    assert!(matches!(
        ApprovedInvoice::restore(v, &saved, pay.invoice_pin()),
        Err(InvalidSnapshot)
    ));
    assert_eq!(ApprovedInvoice::restore(v, &saved, pin).unwrap().pin(), pin);
}

#[test]
fn signed_delivery_is_bound_to_contact_lease_and_chain() {
    let v = vault();
    let (descriptor, invoice) = inputs(v, 100);
    let mut d = Directory::new(
        v,
        &descriptor,
        100,
        InvoiceIssuer::from_seed(&[83; 32]).authority(),
        [62; 32],
    );
    let signed = sign(d.binding, &invoice);
    let request = d.request;
    let head = d.book.snapshot().unwrap().1;
    d.request.contact.directory_scope[0] ^= 1;
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::WrongScope))
    );
    d.request = request;
    d.request.contact.dir_id[0] ^= 1;
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::WrongKey))
    );
    d.request = request;
    d.request.contact.petname = "St0re";
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::WrongName))
    );
    d.request = request;
    d.request.issuer[0] ^= 1;
    assert_eq!(d.review(&invoice, &signed).err(), Some(WrongIssuer));
    d.request = request;
    d.request.vault.genesis[0] ^= 1;
    assert_eq!(d.review(&invoice, &signed).err(), Some(InvalidInvoice));
    d.request = request;
    let mut stale = d.binding;
    stale.record_seq += 1;
    assert_eq!(
        d.review(&invoice, &sign(stale, &invoice)).err(),
        Some(BadSignature)
    );
    let mut altered = invoice.clone();
    altered[137] ^= 1;
    assert_eq!(d.review(&altered, &signed).err(), Some(BadSignature));
    for i in [8, 41, 49, 81, 105] {
        let mut bad = invoice.clone();
        bad[i] ^= 1;
        assert_eq!(
            d.review(&bad, &sign(d.binding, &bad)).err(),
            Some(InvalidInvoice)
        );
    }
    assert_eq!(d.book.snapshot().unwrap().1, head);
    let reviewed = d.review(&invoice, &signed).unwrap();
    let pin = reviewed.pin();
    assert_eq!(
        reviewed.approve(pin, 100).err(),
        Some(Contact(ContactError::Expired))
    );
    assert_ne!(d.book.snapshot().unwrap().1, head);
    // Even an issuer-authorized replacement capsule requires fresh consent.
    let replacement = d.review(&altered, &sign(d.binding, &altered)).unwrap();
    assert_eq!(replacement.approve(pin, 20).err(), Some(ApprovalMismatch));
}

#[test]
fn missing_or_stale_directory_never_supplies_a_destination() {
    let v = vault();
    let (descriptor, invoice) = inputs(v, 100);
    let mut d = Directory::new(
        v,
        &descriptor,
        100,
        InvoiceIssuer::from_seed(&[83; 32]).authority(),
        [62; 32],
    );
    let signed = sign(d.binding, &invoice);
    d.mirror.directory_root.epoch -= 1;
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::LookupFailed))
    );
    d.mirror.directory_root = d.root;
    let owner = d
        .book
        .get_by_petname("Store")
        .unwrap()
        .unwrap()
        .owner_auth_root;
    d.book = PetnameBook::new();
    d.book
        .pin_petname("Store", owner, d.binding.name_key, None, 1)
        .unwrap();
    let (state, head) = d.book.snapshot().unwrap();
    d.book = PetnameBook::restore(&state, head).unwrap();
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::PinRejected))
    );
    d.mode = NamingScopeMode::ScopedSecret {
        secret_salt: [21; 32],
        label: "other".into(),
    };
    d.book = PetnameBook::new();
    d.book
        .pin_petname("Store", owner, d.mode.derive_name_key().unwrap(), None, 0)
        .unwrap();
    assert_eq!(
        d.review(&invoice, &signed).err(),
        Some(Contact(ContactError::Missing))
    );
}

#[test]
fn signed_eth_order() {
    use dreggference_sdk::{
        named_recipient::{ApprovedEthOrder, EthOrderLimits, IncomingEthOrder},
        oblivious_naming::UnifiedAddressResolver,
    };
    use dreggference_wire::{
        interchain::{
            evm_pool_scope, solana_pool_scope, CrossChainCoReceiptTerms as Terms, SolanaOpenOrder,
        },
        protocol::NATIVE_SOL_MINT,
        solana_fill::SolanaFillLane,
    };
    use named_fixture::{descriptor, Payer};
    let payer = Payer::new();
    let address = payer.descriptor();
    let recipient = descriptor(&inputs(vault(), 100).0);
    let issuer = InvoiceIssuer::from_seed(&[55; 32]);
    let mut dir = Directory::enroll(
        &recipient,
        issuer.authority(),
        address[1728..].try_into().unwrap(),
        |pin| pin,
    );
    let lane = SolanaFillLane {
        program: [1; 32],
        genesis: [2; 32],
        origin_pool: [3; 32],
        chain_id: 31337,
        vault: [4; 20],
        target_pool: [5; 32],
        spine_scope: [6; 32],
    };
    let limits = EthOrderLimits {
        lane,
        maker: [7; 32],
        max_lamports: 103,
        min_wei: 100,
        expiry_timestamp: 200,
    };
    let order = SolanaOpenOrder { salt: [8; 32] };
    let terms = Terms {
        origin_chain_scope: solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool),
        target_chain_scope: evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool),
        origin_nullifier: [9; 32],
        sell_asset: NATIVE_SOL_MINT,
        sell_amount: 102,
        buy_asset: [0; 32],
        min_buy_amount: 100,
        receive_precommit: recipient.owner_root,
        owner_root: limits.maker,
        target_proceeds_cm: [0; 32],
        expiry_timestamp: 200,
        drglink_bus_commit48: [10; 48],
        nonce: order.intent_nonce(lane.scope()).unwrap(),
    };
    let binding = dir.binding;
    let sign = |policy, proposal: &Terms, now| {
        issuer.attest_eth_order(binding, &recipient, policy, &order, proposal, now)
    };
    for bad in [
        Terms {
            sell_amount: 104,
            ..terms
        },
        Terms {
            min_buy_amount: 99,
            ..terms
        },
        Terms {
            receive_precommit: [1; 32],
            ..terms
        },
        Terms {
            owner_root: [1; 32],
            ..terms
        },
        Terms {
            buy_asset: [1; 32],
            ..terms
        },
        Terms {
            sell_asset: [1; 32],
            ..terms
        },
        Terms {
            expiry_timestamp: 201,
            ..terms
        },
        Terms {
            nonce: [1; 32],
            ..terms
        },
    ] {
        assert_eq!(sign(limits, &bad, 100).err(), Some(InvalidInvoice));
    }
    for wrong in [
        SolanaFillLane {
            chain_id: 1,
            ..lane
        },
        SolanaFillLane {
            vault: [1; 20],
            ..lane
        },
        SolanaFillLane {
            target_pool: [1; 32],
            ..lane
        },
        SolanaFillLane {
            genesis: [1; 32],
            ..lane
        },
    ] {
        assert_eq!(
            sign(
                EthOrderLimits {
                    lane: wrong,
                    ..limits
                },
                &terms,
                100
            )
            .err(),
            Some(InvalidInvoice)
        );
    }
    assert_eq!(sign(limits, &terms, 200).err(), Some(InvalidInvoice));
    let sealed = sign(limits, &terms, 100)
        .unwrap()
        .seal(&descriptor(&address[..1728]))
        .unwrap();
    let mut reply: IncomingEthOrder = payer.open(&sealed);
    let before = dir.book.snapshot().unwrap().1;
    let review =
        |d: &mut Directory<_>, policy, proposal: &Terms, now, response: &IncomingEthOrder| {
            d.resolve(|book, contact, mode, pir| {
                UnifiedAddressResolver::review_eth_order(
                    book,
                    contact,
                    issuer.authority(),
                    mode,
                    20,
                    pir,
                    policy,
                    &order,
                    proposal,
                    now,
                    response,
                )
            })
        };
    // The issuer accepted these terms. The payer can still refuse them.
    assert_eq!(
        review(
            &mut dir,
            EthOrderLimits {
                max_lamports: 101,
                ..limits
            },
            &terms,
            100,
            &reply
        )
        .err(),
        Some(InvalidInvoice)
    );
    assert_eq!(
        review(&mut dir, limits, &terms, 200, &reply).err(),
        Some(InvalidInvoice)
    );
    let replacement = Terms {
        sell_amount: 103,
        ..terms
    };
    assert_eq!(
        review(&mut dir, limits, &replacement, 100, &reply).err(),
        Some(InvalidInvoice)
    );
    // Even a substituted matching public pin cannot reuse the signature.
    let new_reply = sign(limits, &replacement, 100).unwrap();
    let old = std::mem::replace(&mut reply.invoice, new_reply.invoice);
    assert_eq!(
        review(&mut dir, limits, &replacement, 100, &reply).err(),
        Some(BadSignature)
    );
    reply.invoice = old;
    assert_eq!(dir.book.snapshot().unwrap().1, before);
    let original = review(&mut dir, limits, &terms, 100, &reply).unwrap();
    let pin = original.pin();
    let revised = review(&mut dir, limits, &replacement, 100, &new_reply).unwrap();
    assert_eq!(revised.approve(pin, 20).err(), Some(ApprovalMismatch));
    let approved = original.approve(pin, 20).unwrap();
    let mut saved = approved.snapshot();
    let wrong = SolanaFillLane {
        spine_scope: [33; 32],
        ..lane
    };
    assert_eq!(
        ApprovedEthOrder::restore(wrong, &saved, pin).err(),
        Some(InvalidSnapshot)
    );
    assert_eq!(
        ApprovedEthOrder::restore(lane, &saved, pin)
            .unwrap()
            .order()
            .2,
        terms
    );
    *saved.last_mut().unwrap() ^= 1;
    assert_eq!(
        ApprovedEthOrder::restore(lane, &saved, pin).err(),
        Some(InvalidSnapshot)
    );
}
