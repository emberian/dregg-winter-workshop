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
//!
//! [`check_http11_response_head`] is the same discipline without a public header window. The
//! verifier holds the record's plaintext with some bytes *hidden*: header values the proof shows
//! only to be printable ASCII, which therefore contain no `\r` or `\n`. Names, colons, line ends
//! and the values of the headers that delimit the body stay visible, so the body's offset and
//! length are as pinned as before while a `Set-Cookie` value is never shown. The body may be
//! delimited by `Content-Length` or by `Transfer-Encoding: chunked` ([`response_body_pieces`]),
//! and the record may carry RFC 8446 §5.4 zero padding ([`split_tls13_padding`]).

use core::ops::Range;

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

/// Request methods whose exact method/target pair can be opened by an exchange receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpRequestMethod {
    Get,
    Post,
}

/// The public, framing-valid parts of a request carried by one TLS 1.3 record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpRequestFraming {
    /// The exact request-line prefix, for example `POST /v1/messages`.
    pub method_and_target: Vec<u8>,
    /// Length of the header window: the offset of the first body byte.
    pub body_offset: usize,
    /// The request's exact `Content-Length`; the following byte is TLS inner content type `0x17`.
    pub content_length: usize,
}

/// Placeholder stored in public request-header templates at unrevealed value positions.
pub const REDACTED_VALUE_BYTE: u8 = b' ';

/// Check a request-header template whose redacted value positions contain [`REDACTED_VALUE_BYTE`].
/// Every other request-header byte is public. Redactions may cover only values of headers other
/// than `Host` and `Content-Length`; the proof separately constrains every hidden byte to printable
/// ASCII, so no hidden CR/LF can change the template's parse or conceal another request.
pub fn check_http11_request_framing(
    header_window: &[u8],
    redacted_values: &[Range<usize>],
    inner_pt_len: usize,
    sni_hostname: &[u8],
) -> Result<HttpRequestFraming, ZkTlsError> {
    let Some(request_line_end) = header_window.windows(2).position(|w| w == b"\r\n") else {
        return framing("the request line is not terminated");
    };
    let request_line = &header_window[..request_line_end];
    let rest = if let Some(rest) = request_line.strip_prefix(b"GET ") {
        rest
    } else if let Some(rest) = request_line.strip_prefix(b"POST ") {
        rest
    } else {
        return framing("the request method is not `GET` or `POST`");
    };
    let Some(target) = rest.strip_suffix(b" HTTP/1.1") else {
        return framing("the request line does not end in ` HTTP/1.1`");
    };
    if target.first() != Some(&b'/') || !target.iter().all(|&b| (0x21..=0x7E).contains(&b)) {
        return framing("the request target is not an origin-form path of visible ASCII bytes");
    }
    let method_and_target = request_line[..request_line.len() - b" HTTP/1.1".len()].to_vec();

    let Some(headers) = header_window.strip_suffix(b"\r\n") else {
        return framing("the request header window does not end at a `\\r\\n\\r\\n` boundary");
    };
    let mut lines = &headers[request_line_end + 2..];
    let mut line_base = request_line_end + 2;
    let mut content_length = None;
    let mut host_seen = false;
    let mut redactable_values = Vec::new();
    while !lines.is_empty() {
        let Some(end) = lines.iter().position(|&b| b == b'\r' || b == b'\n') else {
            return framing("a request header line is not terminated");
        };
        if lines[end] != b'\r' || lines.get(end + 1) != Some(&b'\n') {
            return framing("a bare `\\r` or `\\n` in the request headers");
        }
        let line = &lines[..end];
        let Some(colon) = line.iter().position(|&b| b == b':') else {
            return framing("a request header line without a colon");
        };
        let (name, value) = (&line[..colon], &line[colon + 1..]);
        if name.is_empty() || !name.iter().all(|&b| is_token_byte(b)) {
            return framing("a request header name that is not a token");
        }
        if !value.iter().all(|&b| b == b'\t' || (0x20..=0x7E).contains(&b)) {
            return framing("a request header value outside printable ASCII");
        }
        let value_range = line_base + colon + 1..line_base + end;
        if name.eq_ignore_ascii_case(b"transfer-encoding") {
            return framing("request `Transfer-Encoding` is not allowed");
        }
        if name.eq_ignore_ascii_case(b"host") {
            if host_seen {
                return framing("more than one request `Host` header");
            }
            host_seen = true;
            if !value.trim_ascii().eq_ignore_ascii_case(sni_hostname) {
                return framing("request `Host` does not match the proxy-attested SNI hostname");
            }
        } else if name.eq_ignore_ascii_case(b"content-length") {
            if content_length.is_some() {
                return framing("more than one request `Content-Length`");
            }
            let Some(n) = parse_canonical_decimal(value.trim_ascii()) else {
                return framing("request `Content-Length` is not a canonical decimal");
            };
            content_length = Some(n);
        } else {
            redactable_values.push(value_range);
        }
        lines = &lines[end + 2..];
        line_base += end + 2;
    }
    if !host_seen {
        return framing("no request `Host` header");
    }
    let Some(content_length) = content_length else {
        return framing("no request `Content-Length`");
    };

    let mut floor = 0usize;
    for redacted in redacted_values {
        if redacted.is_empty()
            || redacted.start < floor
            || redacted.end > header_window.len()
            || !header_window[redacted.clone()].iter().all(|&b| b == REDACTED_VALUE_BYTE)
            || !redactable_values
                .iter()
                .any(|value| value.start <= redacted.start && redacted.end <= value.end)
        {
            return framing("a redaction is not a canonical range inside a redactable header value");
        }
        floor = redacted.end;
    }
    let body_offset = header_window.len();
    if body_offset.checked_add(1).and_then(|end| inner_pt_len.checked_sub(end)) != Some(content_length) {
        return framing("request `Content-Length` is not the length of the record's body");
    }
    Ok(HttpRequestFraming { method_and_target, body_offset, content_length })
}

/// Validate a whole request inner plaintext and return its public header template. Only the
/// requested value spans are replaced by placeholders; all other header bytes remain public.
pub fn redact_tls13_http_request(
    inner_plaintext: &[u8],
    redacted_values: &[Range<usize>],
    sni_hostname: &[u8],
) -> Result<(Vec<u8>, HttpRequestFraming), ZkTlsError> {
    if inner_plaintext.last() != Some(&TLS13_APP_DATA_CONTENT_TYPE) {
        return framing("the request record's inner content type is not `ApplicationData` (0x17)");
    }
    let Some(boundary) = inner_plaintext.windows(4).position(|w| w == b"\r\n\r\n") else {
        return framing("no request `\\r\\n\\r\\n` header-body boundary");
    };
    let body_offset = boundary + 4;
    check_http11_request_framing(&inner_plaintext[..body_offset], &[], inner_plaintext.len(), sni_hostname)?;
    let mut template = inner_plaintext[..body_offset].to_vec();
    for redacted in redacted_values {
        let Some(value) = redacted.end.checked_sub(redacted.start).and_then(|_| template.get_mut(redacted.clone())) else {
            return framing("a request redaction lies outside the header window");
        };
        if !inner_plaintext[redacted.clone()].iter().all(|&b| (0x20..=0x7E).contains(&b)) {
            return framing("a redacted request value contains a non-printable byte");
        }
        value.fill(REDACTED_VALUE_BYTE);
    }
    let framing = check_http11_request_framing(&template, redacted_values, inner_plaintext.len(), sni_hostname)?;
    Ok((template, framing))
}

/// How a response's body is delimited.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpBodyFraming {
    /// The body is exactly this many bytes.
    ContentLength(usize),
    /// The body is RFC 9112 §7.1 chunks through the zero-length last chunk.
    Chunked,
}

/// The head of a framing-valid response some of whose header values are hidden.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HttpResponseHead {
    /// Offset of the first byte after the `\r\n\r\n` that ends the headers.
    pub body_offset: usize,
    pub framing: HttpBodyFraming,
}

/// Split a TLS 1.3 inner plaintext into content, content type and RFC 8446 §5.4 zero padding,
/// and return the content's length. The content type must be `ApplicationData`, and it and every
/// padding byte must be visible: a hidden byte is not known to be zero.
pub fn split_tls13_padding(inner_plaintext: &[u8], hidden: &[bool]) -> Result<usize, ZkTlsError> {
    if hidden.len() != inner_plaintext.len() {
        return framing("the hidden-byte mask does not cover the record");
    }
    let mut end = inner_plaintext.len();
    while end > 0 && inner_plaintext[end - 1] == 0 && !hidden[end - 1] {
        end -= 1;
    }
    if end == 0 || hidden[end - 1] || inner_plaintext[end - 1] != TLS13_APP_DATA_CONTENT_TYPE {
        return framing("the record does not end in a visible `ApplicationData` content type and zero padding");
    }
    Ok(end - 1)
}

/// The visible bytes `content[at..at + 2]` are `\r\n`.
fn visible_crlf(content: &[u8], hidden: &[bool], at: usize) -> bool {
    content.get(at..at + 2) == Some(b"\r\n") && !hidden[at] && !hidden[at + 1]
}

/// Check the head of the response that `content` (a record's application bytes, padding and
/// content type removed) opens with. `hidden` marks the bytes the verifier does not see; the
/// proof constrains each of them to printable ASCII. A hidden byte is accepted only inside the
/// value of a header other than `Content-Length`, `Transfer-Encoding` and `Content-Encoding`.
///
/// Beyond [`check_http11_response_framing`]'s rules: the body is delimited by exactly one of a
/// canonical `Content-Length` and `Transfer-Encoding: chunked`, never both, and a
/// `Content-Encoding` other than `identity` is refused, since the body would then not be the
/// document.
pub fn check_http11_response_head(content: &[u8], hidden: &[bool]) -> Result<HttpResponseHead, ZkTlsError> {
    if hidden.len() != content.len() {
        return framing("the hidden-byte mask does not cover the response");
    }
    let status = HTTP11_OK_STATUS_LINE.len();
    if !content.starts_with(HTTP11_OK_STATUS_LINE) || hidden[..status].iter().any(|&h| h) {
        return framing("the response does not open with a visible `HTTP/1.1 200 OK`");
    }
    let mut pos = status;
    let mut content_length = None;
    let mut chunked = false;
    loop {
        if visible_crlf(content, hidden, pos) {
            pos += 2;
            break;
        }
        let Some(len) = (pos..content.len()).position(|i| !hidden[i] && (content[i] == b'\r' || content[i] == b'\n')) else {
            return framing("a header line is not terminated");
        };
        let end = pos + len;
        if !visible_crlf(content, hidden, end) {
            return framing("a bare `\\r` or `\\n` in the headers");
        }
        let Some(colon) = (pos..end).position(|i| !hidden[i] && content[i] == b':').map(|at| pos + at) else {
            return framing("a header line without a visible colon");
        };
        let name = &content[pos..colon];
        if name.is_empty() || hidden[pos..colon].iter().any(|&h| h) || !name.iter().all(|&b| is_token_byte(b)) {
            return framing("a header name that is not a visible token");
        }
        let value = &content[colon + 1..end];
        let value_hidden = &hidden[colon + 1..end];
        if !value.iter().zip(value_hidden).all(|(&b, &h)| h || b == b'\t' || (0x20..=0x7E).contains(&b)) {
            return framing("a header value outside printable ASCII");
        }
        let delimits = name.eq_ignore_ascii_case(b"content-length")
            || name.eq_ignore_ascii_case(b"transfer-encoding")
            || name.eq_ignore_ascii_case(b"content-encoding");
        if delimits && value_hidden.iter().any(|&h| h) {
            return framing("a header that delimits or encodes the body has a hidden value");
        }
        if name.eq_ignore_ascii_case(b"content-length") {
            if content_length.is_some() {
                return framing("more than one `Content-Length`");
            }
            let Some(n) = parse_canonical_decimal(value.trim_ascii()) else {
                return framing("`Content-Length` is not a canonical decimal");
            };
            content_length = Some(n);
        } else if name.eq_ignore_ascii_case(b"transfer-encoding") {
            if chunked || !value.trim_ascii().eq_ignore_ascii_case(b"chunked") {
                return framing("`Transfer-Encoding` is not one `chunked`");
            }
            chunked = true;
        } else if name.eq_ignore_ascii_case(b"content-encoding") && !value.trim_ascii().eq_ignore_ascii_case(b"identity") {
            return framing("a `Content-Encoding` other than `identity`");
        }
        pos = end + 2;
    }
    let framing_kind = match (content_length, chunked) {
        (Some(n), false) => HttpBodyFraming::ContentLength(n),
        (None, true) => HttpBodyFraming::Chunked,
        (Some(_), true) => return framing("both `Content-Length` and `Transfer-Encoding`"),
        (None, false) => return framing("neither `Content-Length` nor `Transfer-Encoding: chunked`"),
    };
    Ok(HttpResponseHead { body_offset: pos, framing: framing_kind })
}

/// Longest chunk-size field accepted: eight hex digits.
const MAX_CHUNK_SIZE_DIGITS: usize = 8;

/// The byte ranges of `content` that make up the response's body, in order, for a head that
/// [`check_http11_response_head`] accepted. The response must end exactly where `content` does.
///
/// A chunked body is `size-in-hex \r\n data \r\n` repeated, then `0\r\n\r\n`. Every size line and
/// every line end must be visible; sizes are canonical (no leading zero, no chunk extension) and
/// there are no trailer fields. The chunk data is where hidden bytes may be.
pub fn response_body_pieces(content: &[u8], hidden: &[bool], head: &HttpResponseHead) -> Result<Vec<Range<usize>>, ZkTlsError> {
    if hidden.len() != content.len() || head.body_offset > content.len() {
        return framing("the response head does not belong to this record");
    }
    let mut pos = head.body_offset;
    match head.framing {
        HttpBodyFraming::ContentLength(n) => {
            if content.len() - pos != n {
                return framing("`Content-Length` is not the length of the record's body");
            }
            Ok(if n == 0 { Vec::new() } else { vec![pos..content.len()] })
        }
        HttpBodyFraming::Chunked => {
            let mut pieces = Vec::new();
            loop {
                let digits = (pos..content.len())
                    .take_while(|&i| !hidden[i] && content[i].is_ascii_hexdigit())
                    .count();
                if digits == 0 || digits > MAX_CHUNK_SIZE_DIGITS || (digits > 1 && content[pos] == b'0') {
                    return framing("a chunk size is not a visible canonical hex number");
                }
                let size = content[pos..pos + digits]
                    .iter()
                    .fold(0usize, |n, &d| n * 16 + (d as char).to_digit(16).unwrap() as usize);
                pos += digits;
                if !visible_crlf(content, hidden, pos) {
                    return framing("a chunk size line does not end in a visible `\\r\\n`");
                }
                pos += 2;
                if size == 0 {
                    if !visible_crlf(content, hidden, pos) || pos + 2 != content.len() {
                        return framing("the last chunk is not followed by exactly `\\r\\n` at the end of the record");
                    }
                    return Ok(pieces);
                }
                if content.len() - pos < size {
                    return framing("a chunk runs past the record");
                }
                pieces.push(pos..pos + size);
                pos += size;
                if !visible_crlf(content, hidden, pos) {
                    return framing("chunk data is not followed by a visible `\\r\\n`");
                }
                pos += 2;
            }
        }
    }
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

#[cfg(test)]
mod request_tests {
    use super::*;

    const SNI: &[u8] = b"api.anthropic.com";

    fn request(method: &str, target: &str, host: &str, extra_headers: &str, body: &[u8]) -> Vec<u8> {
        let mut pt = format!(
            "{method} {target} HTTP/1.1\r\nHost: {host}\r\n{extra_headers}Content-Length: {}\r\n\r\n",
            body.len()
        )
        .into_bytes();
        pt.extend_from_slice(body);
        pt.push(TLS13_APP_DATA_CONTENT_TYPE);
        pt
    }

    #[test]
    fn get_and_post_requests_frame_and_redact_only_secret_values() {
        let get = request("GET", "/v1/price?mint=SOL", "API.ANTHROPIC.COM", "", b"");
        let (_, framing) = redact_tls13_http_request(&get, &[], SNI).unwrap();
        assert_eq!(framing.method_and_target, b"GET /v1/price?mint=SOL");
        assert_eq!(framing.content_length, 0);

        let secret = b"sk-ant-secret-never-public";
        let headers = format!("x-api-key: {}\r\nAuthorization: Bearer shorter-secret\r\n", String::from_utf8_lossy(secret));
        let post = request("POST", "/v1/messages", "api.anthropic.com", &headers, b"{\"messages\":[]}");
        let secret_at = post.windows(secret.len()).position(|w| w == secret).unwrap();
        let auth = b"shorter-secret";
        let auth_at = post.windows(auth.len()).position(|w| w == auth).unwrap();
        let redactions = [secret_at..secret_at + secret.len(), auth_at..auth_at + auth.len()];
        let (template, framing) = redact_tls13_http_request(&post, &redactions, SNI).unwrap();
        assert_eq!(framing.method_and_target, b"POST /v1/messages");
        assert_eq!(framing.content_length, b"{\"messages\":[]}".len());
        assert!(!template.windows(secret.len()).any(|w| w == secret));
        assert!(!template.windows(auth.len()).any(|w| w == auth));
        assert!(template.windows(b"x-api-key: ".len()).any(|w| w == b"x-api-key: "));
        assert!(template.windows(b"Authorization: Bearer ".len()).any(|w| w == b"Authorization: Bearer "));
    }

    #[test]
    fn request_smuggling_and_unsafe_redactions_are_refused() {
        for host in ["evil.example.com", "api.anthropic.com.evil.example", ""] {
            let pt = request("GET", "/v1/price", host, "", b"");
            assert!(matches!(redact_tls13_http_request(&pt, &[], SNI), Err(ZkTlsError::Framing(_))), "{host:?}");
        }
        for (method, target) in [("PUT", "/v1/messages"), ("GET", "v1/price"), ("GET", "/v1/price HTTP/1.0")] {
            let pt = request(method, target, "api.anthropic.com", "", b"");
            assert!(matches!(redact_tls13_http_request(&pt, &[], SNI), Err(ZkTlsError::Framing(_))));
        }
        let chunked = request("POST", "/v1/messages", "api.anthropic.com", "Transfer-Encoding: chunked\r\n", b"{}");
        assert!(matches!(redact_tls13_http_request(&chunked, &[], SNI), Err(ZkTlsError::Framing(_))));

        let pt = request("POST", "/v1/messages", "api.anthropic.com", "x-api-key: secret\r\n", b"{}");
        let host_at = pt.windows(4).position(|w| w == b"Host").unwrap();
        let name_at = pt.windows(9).position(|w| w == b"x-api-key").unwrap();
        let body_at = pt.windows(2).rposition(|w| w == b"{}").unwrap();
        for range in [host_at..host_at + 4, name_at..name_at + 9, body_at..body_at + 2, 0..4] {
            assert!(matches!(redact_tls13_http_request(&pt, &[range], SNI), Err(ZkTlsError::Framing(_))));
        }
        let secret_at = pt.windows(6).position(|w| w == b"secret").unwrap();
        let mut smuggled = pt.clone();
        smuggled[secret_at..secret_at + 6].copy_from_slice(b"a\r\n\r\nb");
        assert!(matches!(
            redact_tls13_http_request(&smuggled, &[secret_at..secret_at + 6], SNI),
            Err(ZkTlsError::Framing(_))
        ));
    }
}

#[cfg(test)]
mod hidden_value_tests {
    use super::*;

    /// A mask hiding every occurrence of each secret.
    fn hide(content: &[u8], secrets: &[&[u8]]) -> Vec<bool> {
        let mut mask = vec![false; content.len()];
        for secret in secrets {
            for at in 0..=content.len() - secret.len() {
                if &content[at..at + secret.len()] == *secret {
                    mask[at..at + secret.len()].fill(true);
                }
            }
        }
        mask
    }

    fn body_of(content: &[u8], hidden: &[bool]) -> Result<Vec<u8>, ZkTlsError> {
        let head = check_http11_response_head(content, hidden)?;
        Ok(response_body_pieces(content, hidden, &head)?.into_iter().flat_map(|r| content[r].to_vec()).collect())
    }

    #[test]
    fn a_cookie_value_stays_hidden_and_the_body_stays_pinned() {
        let content = b"HTTP/1.1 200 OK\r\nSet-Cookie: sid=sk_live_7f3a\r\nContent-Length: 2\r\n\r\n{}";
        let hidden = hide(content, &[b"sid=sk_live_7f3a"]);
        let head = check_http11_response_head(content, &hidden).unwrap();
        assert_eq!(head.framing, HttpBodyFraming::ContentLength(2));
        assert_eq!(&content[head.body_offset..], b"{}");
        assert_eq!(body_of(content, &hidden).unwrap(), b"{}");
        // The placeholder the verifier holds instead parses the same way.
        let mut template = content.to_vec();
        for (b, &h) in template.iter_mut().zip(&hidden) {
            if h {
                *b = REDACTED_VALUE_BYTE;
            }
        }
        assert_eq!(check_http11_response_head(&template, &hidden).unwrap(), head);
    }

    #[test]
    fn hidden_bytes_are_refused_outside_ordinary_header_values() {
        let content = b"HTTP/1.1 200 OK\r\nSet-Cookie: a=b\r\nContent-Length: 2\r\n\r\n{}";
        for secret in [&b"HTTP/1.1"[..], b"Set-Cookie", b": a", b"\r\nContent", b"Length: 2", b"\r\n\r\n"] {
            let hidden = hide(content, &[secret]);
            assert!(check_http11_response_head(content, &hidden).is_err(), "{}", String::from_utf8_lossy(secret));
        }
        let te = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
        assert!(check_http11_response_head(te, &hide(te, &[b"chunked"])).is_err());
        let ce = b"HTTP/1.1 200 OK\r\nContent-Encoding: identity\r\nContent-Length: 0\r\n\r\n";
        assert!(check_http11_response_head(ce, &vec![false; ce.len()]).is_ok());
        assert!(check_http11_response_head(ce, &hide(ce, &[b"identity"])).is_err());
        let gz = b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: 0\r\n\r\n";
        assert!(check_http11_response_head(gz, &vec![false; gz.len()]).is_err());
    }

    #[test]
    fn exactly_one_body_delimiter() {
        let both = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
        assert!(check_http11_response_head(both, &vec![false; both.len()]).is_err());
        let neither = b"HTTP/1.1 200 OK\r\nServer: x\r\n\r\n{}";
        assert!(check_http11_response_head(neither, &vec![false; neither.len()]).is_err());
        let twice = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
        assert!(check_http11_response_head(twice, &vec![false; twice.len()]).is_err());
        let gzip = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n";
        assert!(check_http11_response_head(gzip, &vec![false; gzip.len()]).is_err());
        let short = b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n{}";
        assert!(body_of(short, &vec![false; short.len()]).is_err());
    }

    #[test]
    fn a_chunked_body_is_reassembled() {
        let content = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n7\r\n{\"a\":\"h\r\nA\r\nidden\",\"b\"\r\n3\r\n:1}\r\n0\r\n\r\n";
        let hidden = hide(content, &[b"h\r\nA\r\nidden"]);
        // The secret spans a chunk boundary: the framing bytes inside it must stay visible.
        assert!(body_of(content, &hidden).is_err());
        let hidden = hide(content, &[b"idden"]);
        assert_eq!(body_of(content, &hidden).unwrap(), b"{\"a\":\"hidden\",\"b\":1}");
    }

    #[test]
    fn malformed_chunking_is_refused() {
        let ok = |body: &[u8]| {
            let content = [&b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"[..], body].concat();
            body_of(&content, &vec![false; content.len()])
        };
        assert_eq!(ok(b"2\r\n{}\r\n0\r\n\r\n").unwrap(), b"{}");
        assert_eq!(ok(b"a\r\n0123456789\r\n0\r\n\r\n").unwrap(), b"0123456789");
        for body in [
            &b"2\r\n{}\r\n"[..],
            b"2\r\n{}\r\n0\r\n",
            b"2\r\n{}\r\n0\r\n\r\nGET",
            b"02\r\n{}\r\n0\r\n\r\n",
            b"2;x=y\r\n{}\r\n0\r\n\r\n",
            b"2\n{}\r\n0\r\n\r\n",
            b"3\r\n{}\r\n0\r\n\r\n",
            b"2\r\n{}0\r\n\r\n",
            b"2\r\n{}\r\n0\r\nX-Trailer: 1\r\n\r\n",
            b"123456789\r\n{}\r\n0\r\n\r\n",
            b"\r\n0\r\n\r\n",
        ] {
            assert!(ok(body).is_err(), "{}", String::from_utf8_lossy(body));
        }
    }

    #[test]
    fn zero_padding_is_split_from_the_content() {
        let mut record = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".to_vec();
        let content_len = record.len();
        record.push(TLS13_APP_DATA_CONTENT_TYPE);
        assert_eq!(split_tls13_padding(&record, &vec![false; record.len()]).unwrap(), content_len);
        record.extend_from_slice(&[0; 9]);
        let visible = vec![false; record.len()];
        assert_eq!(split_tls13_padding(&record, &visible).unwrap(), content_len);
        // A hidden padding byte or content type is not known to be what it should be.
        let mut hidden = visible.clone();
        *hidden.last_mut().unwrap() = true;
        assert!(split_tls13_padding(&record, &hidden).is_err());
        let mut hidden = visible.clone();
        hidden[content_len] = true;
        assert!(split_tls13_padding(&record, &hidden).is_err());
        // A handshake record, an all-zero record, an empty one.
        let mut other = record.clone();
        other[content_len] = 0x16;
        assert!(split_tls13_padding(&other, &visible).is_err());
        assert!(split_tls13_padding(&[0, 0, 0], &[false; 3]).is_err());
        assert!(split_tls13_padding(&[], &[]).is_err());
    }
}
