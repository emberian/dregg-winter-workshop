//! Strict HTTP/1.1 response framing for a TLS 1.3 record that carries one whole response.
//!
//! A proof about bytes at an offset of a record says nothing until the record is known to be one
//! complete `200 OK` response whose body starts where the verifier thinks it does. The checks
//! here run on the *header window*, the plaintext from its first byte through the `\r\n\r\n`
//! that ends the headers. An oracle receipt makes that window public, so the verifier reads the
//! headers itself and no header can hide from it:
//!
//! * the window opens with exactly `HTTP/1.1 200 OK\r\n` and its first `\r\n\r\n` is its end;
//! * every header line is `name: value` with a token name, no folding, no bare `\r` or `\n`, and
//!   printable ASCII in the value;
//! * there is no `Transfer-Encoding` header in any letter case, so the body is never chunked;
//! * there is exactly one `Content-Length`, a canonical decimal, and it equals the bytes between
//!   the header window and the record's trailing content-type byte, so the response neither
//!   stops short of the record nor runs past it.
//!
//! `Connection: close` is not asked for: on its own it lets a body run to the end of the
//! connection, across records this receipt does not cover. The exact `Content-Length` is what
//! pins the response to the one record.
//!
//! The record side is [`check_tls13_http_response`]: the inner plaintext must end in the
//! `ApplicationData` content type `0x17` (RFC 8446 §5.2), which rules out a handshake or alert
//! record and any zero padding after the content type.

use crate::{TLS13_APP_DATA_CONTENT_TYPE, ZkTlsError};

/// The only status line an oracle response may open with.
pub const HTTP11_OK_STATUS_LINE: &[u8] = b"HTTP/1.1 200 OK\r\n";

/// Where the body of a framing-valid response lies in the record's inner plaintext.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HttpResponseFraming {
    /// Length of the header window: the offset of the first body byte.
    pub body_offset: usize,
    /// The response's `Content-Length`: the body is `body_offset..body_offset + content_length`,
    /// and the byte after it is the record's content type.
    pub content_length: usize,
}

fn framing<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Framing(why.into()))
}

/// RFC 7230 §3.2.6 `tchar`.
fn is_token_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b)
}

fn parse_canonical_decimal(digits: &[u8]) -> Option<usize> {
    if digits.is_empty() || digits.len() > 10 || (digits.len() > 1 && digits[0] == b'0') {
        return None;
    }
    let mut n = 0usize;
    for &d in digits {
        if !d.is_ascii_digit() {
            return None;
        }
        n = n * 10 + (d - b'0') as usize;
    }
    Some(n)
}

/// Check the header window of a response carried by a TLS 1.3 record whose inner plaintext
/// (content and trailing content-type byte) is `inner_pt_len` bytes long.
pub fn check_http11_response_framing(header_window: &[u8], inner_pt_len: usize) -> Result<HttpResponseFraming, ZkTlsError> {
    let Some(rest) = header_window.strip_prefix(HTTP11_OK_STATUS_LINE) else {
        return framing("the response does not open with `HTTP/1.1 200 OK`");
    };
    let Some(mut lines) = rest.strip_suffix(b"\r\n") else {
        return framing("the header window does not end at a `\\r\\n\\r\\n` boundary");
    };
    let mut content_length = None;
    while !lines.is_empty() {
        let Some(end) = lines.iter().position(|&b| b == b'\r' || b == b'\n') else {
            return framing("a header line is not terminated");
        };
        if lines[end] != b'\r' || lines.get(end + 1) != Some(&b'\n') {
            return framing("a bare `\\r` or `\\n` in the headers");
        }
        let line = &lines[..end];
        lines = &lines[end + 2..];
        if line.is_empty() {
            return framing("the headers end before the header window does");
        }
        let Some(colon) = line.iter().position(|&b| b == b':') else {
            return framing("a header line without a colon");
        };
        let (name, value) = (&line[..colon], &line[colon + 1..]);
        if name.is_empty() || !name.iter().all(|&b| is_token_byte(b)) {
            return framing("a header name that is not a token");
        }
        if !value.iter().all(|&b| b == b'\t' || (0x20..=0x7E).contains(&b)) {
            return framing("a header value outside printable ASCII");
        }
        if name.eq_ignore_ascii_case(b"transfer-encoding") {
            return framing("`Transfer-Encoding` is not allowed");
        }
        if name.eq_ignore_ascii_case(b"content-length") {
            if content_length.is_some() {
                return framing("more than one `Content-Length`");
            }
            let Some(n) = parse_canonical_decimal(value.trim_ascii()) else {
                return framing("`Content-Length` is not a canonical decimal");
            };
            content_length = Some(n);
        }
    }
    let Some(content_length) = content_length else {
        return framing("no `Content-Length`");
    };
    let body_offset = header_window.len();
    if inner_pt_len.checked_sub(body_offset + 1) != Some(content_length) {
        return framing("`Content-Length` is not the length of the record's body");
    }
    Ok(HttpResponseFraming { body_offset, content_length })
}

/// Check a whole TLS 1.3 inner plaintext, as its holder sees it: it ends in the
/// `ApplicationData` content type and its header window passes
/// [`check_http11_response_framing`].
pub fn check_tls13_http_response(inner_plaintext: &[u8]) -> Result<HttpResponseFraming, ZkTlsError> {
    if inner_plaintext.last() != Some(&TLS13_APP_DATA_CONTENT_TYPE) {
        return framing("the record's inner content type is not `ApplicationData` (0x17)");
    }
    let Some(boundary) = inner_plaintext.windows(4).position(|w| w == b"\r\n\r\n") else {
        return framing("no `\\r\\n\\r\\n` header-body boundary");
    };
    check_http11_response_framing(&inner_plaintext[..boundary + 4], inner_plaintext.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(headers: &str, body: &[u8]) -> Vec<u8> {
        let mut pt = format!("HTTP/1.1 200 OK\r\n{headers}\r\n").into_bytes();
        pt.extend_from_slice(body);
        pt.push(TLS13_APP_DATA_CONTENT_TYPE);
        pt
    }

    fn refused(pt: &[u8]) -> bool {
        matches!(check_tls13_http_response(pt), Err(ZkTlsError::Framing(_)))
    }

    #[test]
    fn a_single_record_response_with_an_exact_content_length_is_framed() {
        let pt = record("Content-Type: application/json\r\ncontent-length:  7\t\r\n", b"{\"a\":1}");
        let f = check_tls13_http_response(&pt).unwrap();
        assert_eq!(f.content_length, 7);
        assert_eq!(&pt[f.body_offset..f.body_offset + f.content_length], b"{\"a\":1}");
        assert_eq!(check_http11_response_framing(&pt[..f.body_offset], pt.len()), Ok(f));
    }

    #[test]
    fn smuggling_shapes_are_refused() {
        let body = b"{\"a\":1}";
        // Chunked bodies, in any letter case and alongside a matching `Content-Length`.
        assert!(refused(&record("Content-Length: 7\r\nTransfer-Encoding: chunked\r\n", body)));
        assert!(refused(&record("tRaNsFeR-eNcOdInG: identity\r\nContent-Length: 7\r\n", body)));
        // A length that is short of the record, past it, missing, doubled or not canonical.
        for headers in [
            "Content-Length: 6\r\n",
            "Content-Length: 8\r\n",
            "Content-Type: application/json\r\n",
            "Content-Length: 7\r\nContent-Length: 7\r\n",
            "Content-Length: 07\r\n",
            "Content-Length: +7\r\n",
            "Content-Length: 7, 7\r\n",
            "Content-Length: \r\n",
        ] {
            assert!(refused(&record(headers, body)), "{headers:?}");
        }
        // Folded lines, bare line ends, a space before the colon, a name hidden behind a NUL.
        for headers in [
            "Content-Length: 7\r\n Transfer-Encoding: chunked\r\n",
            "Content-Length: 7\nX: y\r\n",
            "Content-Length: 7\rX: y\r\n",
            "Content-Length : 7\r\n",
            "X: a\0b\r\nContent-Length: 7\r\n",
            "no-colon\r\nContent-Length: 7\r\n",
        ] {
            assert!(refused(&record(headers, body)), "{headers:?}");
        }
        // Another status line or protocol version.
        let ok = record("Content-Length: 7\r\n", body);
        for status in ["HTTP/1.1 206 OK\r\n", "HTTP/1.0 200 OK\r\n", "HTTP/1.1 200 ok\r\n"] {
            let mut other = status.as_bytes().to_vec();
            other.extend_from_slice(&ok[HTTP11_OK_STATUS_LINE.len()..]);
            assert!(refused(&other), "{status:?}");
        }
        // A header window that stops at a later `\r\n\r\n`, hiding the true boundary inside it.
        let late = record("Content-Length: 11\r\n", b"ab\r\n\r\n{\"a\":1}");
        let second = late.windows(4).rposition(|w| w == b"\r\n\r\n").unwrap() + 4;
        assert!(matches!(check_http11_response_framing(&late[..second], late.len()), Err(ZkTlsError::Framing(_))));
    }

    #[test]
    fn a_record_that_is_not_unpadded_application_data_is_refused() {
        let ok = record("Content-Length: 7\r\n", b"{\"a\":1}");
        assert!(check_tls13_http_response(&ok).is_ok());
        // A handshake (0x16) or alert (0x15) inner content type.
        for content_type in [0x16, 0x15] {
            let mut other = ok.clone();
            *other.last_mut().unwrap() = content_type;
            assert!(refused(&other));
        }
        // Zero padding after the content type.
        let mut padded = ok.clone();
        padded.push(0);
        assert!(refused(&padded));
        assert!(refused(&[]));
    }
}
