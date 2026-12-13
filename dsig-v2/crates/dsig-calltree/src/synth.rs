//! Hop 3: the outbound request is synthesized, not inspected.
//!
//! Each [`ActionKind`] has one fixed template. [`synthesize`] fills it from exactly
//!
//! * the template kind,
//! * the clear top-level Hop-1 fields `charge`, `amount` and `customer` ([`Declassified`]),
//! * the Hop-2 [`Manifest`] (`cap` bounds the amount; `same_customer` makes the dispute's
//!   customer the recipient),
//! * the call id,
//!
//! and takes no header, JSON member or other byte from its caller. The credential is not an
//! input either: the template carries [`CREDENTIAL_SLOT`] at one position, the value of the
//! `Authorization` header, and the transcript signer commits to the real credential there as a
//! private segment. An interpolated `charge` or `customer` is refused unless it is 1 to
//! [`MAX_ID_LEN`] bytes of `[A-Za-z0-9_]`, so a value can add neither a header line nor JSON
//! structure.
//!
//! The prover sends the synthesized request. The verifier recomputes it from the Hop-1 fields
//! its proof check revealed, the Hop-2 manifest it checked and the call id, and requires the
//! signed Hop-3 request (`prefix ‖ {{cap}} ‖ suffix`) to equal it byte for byte. Hop 3 has no
//! circuit and adds no proof bytes.
//!
//! **What this establishes.** The public bytes of the outbound request are a deterministic
//! function of (template kind, `charge`, `amount`, `customer`, manifest, call id). A request that
//! verifies carries no information beyond those inputs and the credential in its slot.
//!
//! **What it does not.** Whatever the Hop-1 server puts in `charge`, `amount` and `customer`
//! leaves in the request, within the charset and length above. Which kind is requested, among
//! those the manifest allows, is the requester's choice. The credential segment is private: the
//! receipt shows its length and the signer's commitment and nothing else about its bytes. The
//! statement covers the bytes the transcript signer signed for Hop 3 of one call, not other calls
//! and not other channels.

use crate::calltree::{AUTH_PREFIX, PublicAction, hex};
use crate::json::{Field, FieldValue};
use crate::policy::{ActionKind, Manifest};
use crate::receipt::CREDENTIAL_SLOT;

/// The host every template addresses.
pub const OUTBOUND_HOST: &str = "refunds.payments.local";
/// Longest `charge` or `customer` value a template interpolates.
pub const MAX_ID_LEN: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SynthError {
    /// A Hop-1 field the templates read is absent, redacted or not of its type.
    MissingField(&'static str),
    /// A field value is empty, longer than [`MAX_ID_LEN`] or has a byte outside `[A-Za-z0-9_]`.
    FieldRejected(&'static str),
    /// The credential is empty or has a byte outside visible ASCII.
    CredentialRejected,
}

/// The clear Hop-1 fields the templates interpolate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declassified<'a> {
    pub charge: &'a [u8],
    pub amount: u64,
    pub customer: &'a [u8],
}

fn clear_value<'a>(fields: &'a [Field], key: &'static str) -> Option<&'a FieldValue> {
    fields.iter().find(|f| f.key == key.as_bytes()).map(|f| &f.value)
}

fn clear_text<'a>(fields: &'a [Field], key: &'static str) -> Result<&'a [u8], SynthError> {
    match clear_value(fields, key) {
        Some(FieldValue::Text(t)) => Ok(t.as_slice()),
        _ => Err(SynthError::MissingField(key)),
    }
}

impl<'a> Declassified<'a> {
    /// Read `charge`, `amount` and `customer` off the top-level fields of the Hop-1 response.
    pub fn of(fields: &'a [Field]) -> Result<Self, SynthError> {
        let amount = match clear_value(fields, "amount") {
            Some(FieldValue::Uint(n)) => *n,
            _ => return Err(SynthError::MissingField("amount")),
        };
        Ok(Self { charge: clear_text(fields, "charge")?, amount, customer: clear_text(fields, "customer")? })
    }
}

/// A synthesized outbound request, split at the credential.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outbound {
    /// Request bytes before the credential, ending in `Authorization: Bearer `.
    pub prefix: Vec<u8>,
    /// Request bytes after the credential, starting with the `\r\n` that ends its header line.
    pub suffix: Vec<u8>,
    /// The action the request performs.
    pub action: PublicAction,
}

impl Outbound {
    /// `prefix ‖ {{cap}} ‖ suffix`: the request with [`CREDENTIAL_SLOT`] where the credential goes.
    pub fn template(&self) -> Vec<u8> {
        [self.prefix.as_slice(), CREDENTIAL_SLOT, self.suffix.as_slice()].concat()
    }

    /// The bytes to send: the request with `credential` in the slot.
    pub fn wire(&self, credential: &[u8]) -> Result<Vec<u8>, SynthError> {
        if credential.is_empty() || !credential.iter().all(|b| b.is_ascii_graphic()) {
            return Err(SynthError::CredentialRejected);
        }
        Ok([self.prefix.as_slice(), credential, self.suffix.as_slice()].concat())
    }
}

fn request_line(kind: ActionKind) -> &'static str {
    match kind {
        ActionKind::Refund => "POST /v1/refunds HTTP/1.1",
        ActionKind::Webhook => "POST /v1/webhooks HTTP/1.1",
    }
}

fn check_id(field: &'static str, value: &[u8]) -> Result<(), SynthError> {
    if (1..=MAX_ID_LEN).contains(&value.len()) && value.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_') {
        Ok(())
    } else {
        Err(SynthError::FieldRejected(field))
    }
}

/// The canonical outbound request of `kind` for this record, manifest and call:
///
/// ```text
/// POST /v1/refunds HTTP/1.1            (`/v1/webhooks` for a webhook)
/// Host: refunds.payments.local
/// X-Call-Id: <32 lowercase hex digits>
/// Authorization: Bearer {{cap}}
/// Content-Type: application/json
/// Content-Length: <body length>
///
/// {"charge":"<charge>","amount":<min(amount, cap)>,"customer":"<customer>"}
/// ```
///
/// Lines end in `\r\n` and the body has no trailing newline.
pub fn synthesize(
    kind: ActionKind,
    fields: &Declassified<'_>,
    manifest: &Manifest,
    call_id: &[u8; 16],
) -> Result<Outbound, SynthError> {
    check_id("charge", fields.charge)?;
    check_id("customer", fields.customer)?;
    let amount = fields.amount.min(manifest.cap);
    let body = [
        b"{\"charge\":\"".as_slice(),
        fields.charge,
        b"\",\"amount\":",
        amount.to_string().as_bytes(),
        b",\"customer\":\"",
        fields.customer,
        b"\"}",
    ]
    .concat();
    let prefix = [
        request_line(kind).as_bytes(),
        b"\r\nHost: ",
        OUTBOUND_HOST.as_bytes(),
        b"\r\nX-Call-Id: ",
        &hex(call_id),
        b"\r\n",
        AUTH_PREFIX,
    ]
    .concat();
    let mut suffix =
        format!("\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", body.len()).into_bytes();
    suffix.extend_from_slice(&body);
    let action = PublicAction { kind, amount, recipient: fields.customer.to_vec(), charge: fields.charge.to_vec() };
    Ok(Outbound { prefix, suffix, action })
}

#[cfg(test)]
mod tests {
    use super::*;

    const CALL: [u8; 16] = *b"call-0000-000001";

    fn manifest(cap: u64) -> Manifest {
        Manifest { cap, kinds: vec![ActionKind::Refund, ActionKind::Webhook], same_customer: true }
    }

    fn record<'a>(charge: &'a [u8], amount: u64, customer: &'a [u8]) -> Declassified<'a> {
        Declassified { charge, amount, customer }
    }

    fn slots(bytes: &[u8]) -> usize {
        bytes.windows(CREDENTIAL_SLOT.len()).filter(|w| *w == CREDENTIAL_SLOT).count()
    }

    #[test]
    fn templates_are_pinned_byte_for_byte() {
        let refund = synthesize(ActionKind::Refund, &record(b"ch_3Qx", 4200, b"cus_9xQ"), &manifest(5000), &CALL).unwrap();
        assert_eq!(
            refund.template(),
            b"POST /v1/refunds HTTP/1.1\r\n\
              Host: refunds.payments.local\r\n\
              X-Call-Id: 63616c6c2d303030302d303030303031\r\n\
              Authorization: Bearer {{cap}}\r\n\
              Content-Type: application/json\r\n\
              Content-Length: 54\r\n\
              \r\n\
              {\"charge\":\"ch_3Qx\",\"amount\":4200,\"customer\":\"cus_9xQ\"}"
                .to_vec()
        );
        assert_eq!(
            refund.action,
            PublicAction { kind: ActionKind::Refund, amount: 4200, recipient: b"cus_9xQ".to_vec(), charge: b"ch_3Qx".to_vec() }
        );
        let webhook = synthesize(ActionKind::Webhook, &record(b"ch_3Qx", 4200, b"cus_9xQ"), &manifest(5000), &CALL).unwrap();
        assert_eq!(
            webhook.template(),
            b"POST /v1/webhooks HTTP/1.1\r\n\
              Host: refunds.payments.local\r\n\
              X-Call-Id: 63616c6c2d303030302d303030303031\r\n\
              Authorization: Bearer {{cap}}\r\n\
              Content-Type: application/json\r\n\
              Content-Length: 54\r\n\
              \r\n\
              {\"charge\":\"ch_3Qx\",\"amount\":4200,\"customer\":\"cus_9xQ\"}"
                .to_vec()
        );
        for out in [&refund, &webhook] {
            assert_eq!(slots(&out.template()), 1);
            assert!(out.prefix.ends_with(AUTH_PREFIX) && out.suffix.starts_with(b"\r\n"));
        }
    }

    #[test]
    fn the_amount_is_the_charge_bounded_by_the_cap() {
        let amount = |charge_amount, cap| {
            synthesize(ActionKind::Refund, &record(b"ch_1", charge_amount, b"cus_1"), &manifest(cap), &CALL).unwrap().action.amount
        };
        assert_eq!((amount(4200, 5000), amount(9000, 5000), amount(5000, 5000), amount(u64::MAX, 0)), (4200, 5000, 5000, 0));
    }

    #[test]
    fn a_field_value_cannot_add_a_header_or_a_json_member() {
        let long = vec![b'a'; MAX_ID_LEN + 1];
        let bad: [&[u8]; 9] = [
            b"",
            &long,
            b"ch_1\r\nX-Leak: dG9rX2xpdmVfNTFOeg",
            b"ch_1\",\"k\":\"746f6b5f6c697665",
            b"ch 1",
            b"ch-1",
            b"ch_1\\",
            b"{{cap}}",
            "ch_\u{e9}".as_bytes(),
        ];
        for value in bad {
            assert_eq!(
                synthesize(ActionKind::Refund, &record(value, 1, b"cus_1"), &manifest(5000), &CALL).unwrap_err(),
                SynthError::FieldRejected("charge")
            );
            assert_eq!(
                synthesize(ActionKind::Webhook, &record(b"ch_1", 1, value), &manifest(5000), &CALL).unwrap_err(),
                SynthError::FieldRejected("customer")
            );
        }
        let longest = vec![b'Z'; MAX_ID_LEN];
        assert!(synthesize(ActionKind::Refund, &record(&longest, 1, &longest), &manifest(5000), &CALL).is_ok());
    }

    #[test]
    fn the_credential_fills_the_slot_and_nothing_else() {
        let out = synthesize(ActionKind::Refund, &record(b"ch_1", 1, b"cus_1"), &manifest(5000), &CALL).unwrap();
        let wire = out.wire(b"tok_test_1").unwrap();
        assert_eq!(wire, [out.prefix.as_slice(), b"tok_test_1", out.suffix.as_slice()].concat());
        assert_eq!(slots(&wire), 0);
        for bad in [b"".as_slice(), b"sk\r\nX-Leak: 1", b"sk 1", b"sk\x00"] {
            assert_eq!(out.wire(bad).unwrap_err(), SynthError::CredentialRejected);
        }
    }

    #[test]
    fn declassified_reads_only_clear_typed_fields() {
        let field = |key: &[u8], value| Field { key: key.to_vec(), value, value_span: 0..0 };
        let fields = vec![
            field(b"charge", FieldValue::Text(b"ch_1".to_vec())),
            field(b"amount", FieldValue::Uint(7)),
            field(b"customer", FieldValue::Text(b"cus_1".to_vec())),
        ];
        assert_eq!(Declassified::of(&fields), Ok(record(b"ch_1", 7, b"cus_1")));
        let mut redacted = fields.clone();
        redacted[2].value = FieldValue::Redacted { span: 0..0 };
        assert_eq!(Declassified::of(&redacted), Err(SynthError::MissingField("customer")));
        let mut retyped = fields.clone();
        retyped[1].value = FieldValue::Text(b"7".to_vec());
        assert_eq!(Declassified::of(&retyped), Err(SynthError::MissingField("amount")));
        assert_eq!(Declassified::of(&fields[1..]), Err(SynthError::MissingField("charge")));
    }
}
