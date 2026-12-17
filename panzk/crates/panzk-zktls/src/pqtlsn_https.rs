//! What a `pqtlsn` receipt says one HTTPS call returned: the receipt checked under the verifier's
//! pinned notary seats ([`verify_receipt`]) and its certificate chain validated to the verifier's own
//! roots ([`verify_chain`]), the request as every seat checked it (the attested
//! templates), and the response read as one strict HTTP/1.1 `200 OK` whose body is a JSON
//! document.
//!
//! The response is read from the plaintext opened under the disclosed `SATS_0`
//! ([`VerifiedReceipt::response`]). That disclosure is temporary: the witnessed-call proof
//! (`PanZk.WitnessedCall.Statement`) replaces it with a proof about the hidden plaintext.

use crate::http::{check_http11_response_head, response_body_pieces};
use crate::json::{extract_json_path, JsonKind, JsonPathSegment};
use crate::pqtlsn_receipt::{statement_digest, verify_chain, verify_receipt, SeatSignature, VerifiedReceipt};
use crate::ZkTlsError;

fn refused<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

/// One notarized HTTPS call whose response body is JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarizedJsonCall {
    /// The receipt as [`verify_receipt`] checked it.
    pub verified: VerifiedReceipt,
    /// The response body, chunks joined.
    pub body: Vec<u8>,
}

impl NotarizedJsonCall {
    /// Check `receipt` under `seat_pins` (SHA3-256 of each seat's ML-DSA-87 key, seat by seat),
    /// validate its certificate chain for its server name at the statement's time to one of
    /// `trust_anchors` (DER roots the verifier chooses; the seats' roots are not in the statement),
    /// and read its one request and its response. The request's attested template must open with
    /// `request_prefix` (for example `b"GET /v1/transfers/"`), every byte of it public; the
    /// response must be a complete HTTP/1.1 `200 OK` (canonical `Content-Length` or chunked) that
    /// ends with the server's `close_notify`.
    pub fn read(
        receipt: &[u8],
        seat_pins: &[[u8; 32]],
        trust_anchors: &[Vec<u8>],
        request_prefix: &[u8],
    ) -> Result<Self, ZkTlsError> {
        let verified = verify_receipt(receipt, seat_pins)?;
        verify_chain(&verified, trust_anchors)?;
        let [request] = verified.requests.as_slice() else {
            return refused("the receipt does not carry exactly one request");
        };
        if !request.text.starts_with(request_prefix)
            || request.private.iter().any(|r| r.start < request_prefix.len())
        {
            return refused("the attested request does not open with the pinned request line");
        }
        let Some(response) = &verified.response else {
            return refused("the receipt does not disclose SATS_0, so its response is not readable");
        };
        if !response.close_notify {
            return refused("the response does not end with the server's close_notify");
        }
        let content = &response.plaintext;
        let visible = vec![false; content.len()];
        let head = check_http11_response_head(content, &visible)?;
        let body = response_body_pieces(content, &visible, &head)?
            .into_iter()
            .flat_map(|r| content[r].iter().copied())
            .collect();
        Ok(Self { verified, body })
    }

    /// The JSON string at the top-level member `key`, as written (escapes are not decoded, so a
    /// string that uses one compares unequal to its decoded form).
    pub fn json_str(&self, key: &str) -> Result<&str, ZkTlsError> {
        let v = self.json_value(key)?;
        if v.kind != JsonKind::String {
            return refused(format!("JSON member {key:?} is not a string"));
        }
        core::str::from_utf8(&self.body[v.span]).or_else(|_| refused(format!("JSON member {key:?} is not UTF-8")))
    }

    /// The JSON number at the top-level member `key`, as a canonical decimal `u64` (no sign,
    /// fraction, exponent or leading zero).
    pub fn json_u64(&self, key: &str) -> Result<u64, ZkTlsError> {
        let v = self.json_value(key)?;
        let digits = &self.body[v.span];
        if v.kind != JsonKind::Number
            || digits.is_empty()
            || !digits.iter().all(u8::is_ascii_digit)
            || (digits.len() > 1 && digits[0] == b'0')
        {
            return refused(format!("JSON member {key:?} is not a canonical unsigned integer"));
        }
        core::str::from_utf8(digits)
            .ok()
            .and_then(|s| s.parse().ok())
            .map_or_else(|| refused(format!("JSON member {key:?} does not fit in u64")), Ok)
    }

    fn json_value(&self, key: &str) -> Result<crate::json::JsonValue, ZkTlsError> {
        extract_json_path(&self.body, &vec![false; self.body.len()], &[JsonPathSegment::Key(key.as_bytes())])
    }

    /// The signed statement's bytes.
    pub fn statement_bytes(&self) -> &[u8] {
        &self.verified.statement_bytes
    }

    /// Keccak-256 of the signed statement: what an application names the call by.
    pub fn statement_digest(&self) -> [u8; 32] {
        statement_digest(&self.verified.statement_bytes)
    }

    /// The seats' signatures on the statement, each with its seat's key, as a `PqTlsnFact`
    /// discharge carries them.
    pub fn seat_signatures(&self) -> Vec<SeatSignature> {
        let r = &self.verified.receipt;
        r.signatures
            .iter()
            .filter_map(|s| {
                r.seat_keys.get(s.seat).map(|k| SeatSignature { seat: s.seat, public_key: k.clone(), signature: s.signature.clone() })
            })
            .collect()
    }
}
