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
    use qsag_cred::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel};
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
