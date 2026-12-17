//! The request a broker sends for an admitted call: `PanZk.WitnessedCall.requestBytes` of the
//! capability with its body skeleton rendered (`render`), and the byte ranges the notary's seats
//! must not see.

use core::ops::Range;

use zeroize::Zeroizing;

use crate::capability::{Capability, HeaderValue, HoleView, Piece};

/// Why a request could not be assembled for an admitted call: the broker's registration of the
/// capability lacks a value it needs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenderError {
    /// No value for hole `i`, which the capability pins.
    Pinned(u64),
    /// No credential `i`.
    Credential(u64),
    /// Credential `i` holds a byte that could end its header line (`HeaderSafe`).
    CredentialNotPrintable(u64),
    /// The caller filled no slot of this name (`callClause` refuses such a call first).
    Slot(Vec<u8>),
    /// A slot's shown view is not its value.
    Shown(Vec<u8>),
}

/// RFC 8785 §3.2.2.2: one byte of a string value as it is written inside the quotes
/// (`PanZk.WitnessedCall.escByte`).
fn esc_byte(b: u8, out: &mut Vec<u8>) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    match b {
        b'"' => out.extend_from_slice(b"\\\""),
        b'\\' => out.extend_from_slice(b"\\\\"),
        8 => out.extend_from_slice(b"\\b"),
        9 => out.extend_from_slice(b"\\t"),
        10 => out.extend_from_slice(b"\\n"),
        12 => out.extend_from_slice(b"\\f"),
        13 => out.extend_from_slice(b"\\r"),
        0..=31 => out.extend_from_slice(&[b'\\', b'u', b'0', b'0', HEX[(b >> 4) as usize], HEX[(b & 15) as usize]]),
        _ => out.push(b),
    }
}

/// A string value as it is written inside the quotes (`esc`).
pub fn esc(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for &b in s {
        esc_byte(b, &mut out);
    }
    out
}

/// One slot as a caller fills it: the name, the value, and what a verifier is told of it. A
/// committed view's commitment is `TurboSHAKE256(salt ‖ esc value, 0x2A)[0..32]` (`HoleAgrees`,
/// `dsig_calltree::commit::segment_commit` of [`esc`] of the value), which whoever holds the salt
/// checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotFill {
    pub name: Vec<u8>,
    pub value: Vec<u8>,
    pub view: HoleView,
}

/// An assembled request: its bytes and the ranges kept from the notary's seats, in order.
pub struct Filled {
    pub text: Zeroizing<Vec<u8>>,
    pub private: Vec<Range<usize>>,
}

/// A run of a request whose bytes are kept from the notary's seats.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Run {
    /// Credential header value `i`.
    Cred(u64),
    /// The escaped value of body hole `i`.
    Hole(u64),
}

/// A request as `PanZk.WitnessedCall.RequestLayout` lays it out: public literal bytes, private
/// runs, and the decimal body length of `Content-Length`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Seg {
    Lit(Vec<u8>),
    Run(Run),
    ContentLength,
}

/// The head's segments and the body's, for a call whose slot views are `args`: a shown hole is
/// the literal escaped value, any other hole a private run (`holePiece`).
fn layout(cap: &Capability, args: &[(Vec<u8>, HoleView)]) -> (Vec<Seg>, Vec<Seg>) {
    let mut head = Vec::new();
    let lit = |head: &mut Vec<Seg>, b: &[u8]| match head.last_mut() {
        Some(Seg::Lit(l)) => l.extend_from_slice(b),
        _ => head.push(Seg::Lit(b.to_vec())),
    };
    lit(&mut head, &cap.method);
    lit(&mut head, b" ");
    lit(&mut head, &cap.target);
    lit(&mut head, b" HTTP/1.1\r\nHost: ");
    lit(&mut head, &cap.server);
    lit(&mut head, b"\r\n");
    for (name, value) in &cap.headers {
        lit(&mut head, name);
        lit(&mut head, b": ");
        match value {
            HeaderValue::Shown(v) => lit(&mut head, v),
            HeaderValue::Credential(i) => head.push(Seg::Run(Run::Cred(*i))),
        }
        lit(&mut head, b"\r\n");
    }
    lit(&mut head, b"Content-Length: ");
    head.push(Seg::ContentLength);
    lit(&mut head, b"\r\n\r\n");
    let mut body = Vec::new();
    for piece in &cap.skel {
        match piece {
            Piece::Lit(s) => lit(&mut body, s),
            Piece::Hole(i) => match cap.view(args, *i) {
                HoleView::Shown(v) => lit(&mut body, &esc(&v)),
                _ => body.push(Seg::Run(Run::Hole(*i))),
            },
        }
    }
    (head, body)
}

/// Write `segs` to `out`, each private run as `run` gives it, recording its range when it is not
/// empty.
fn write_segs(
    segs: &[Seg],
    out: &mut Vec<u8>,
    private: &mut Vec<Range<usize>>,
    content_length: usize,
    run: &mut dyn FnMut(&Run) -> Result<Zeroizing<Vec<u8>>, RenderError>,
) -> Result<(), RenderError> {
    for seg in segs {
        match seg {
            Seg::Lit(b) => out.extend_from_slice(b),
            Seg::ContentLength => out.extend_from_slice(content_length.to_string().as_bytes()),
            Seg::Run(r) => {
                let bytes = run(r)?;
                let start = out.len();
                out.extend_from_slice(&bytes);
                if out.len() > start {
                    private.push(start..out.len());
                }
            }
        }
    }
    Ok(())
}

/// Assemble the request of a call on `cap` (`requestBytes cap.method cap.target cap.server
/// cap.headers cred (render σ cap.body.skel)`): `slots` fill the caller's holes, `pinned` the
/// values of the holes the capability pins (a broker's own, such as a system prompt), and
/// `credential i` the value of credential header `i`. The credential values and every hole whose
/// view is not shown are private ranges.
pub fn render(
    cap: &Capability,
    slots: &[SlotFill],
    pinned: &dyn Fn(u64) -> Option<Vec<u8>>,
    credential: &dyn Fn(u64) -> Option<Zeroizing<Vec<u8>>>,
) -> Result<Filled, RenderError> {
    if let Some(s) = slots.iter().find(|s| matches!(&s.view, HoleView::Shown(v) if *v != s.value)) {
        return Err(RenderError::Shown(s.name.clone()));
    }
    let args: Vec<(Vec<u8>, HoleView)> = slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
    let (head, body_segs) = layout(cap, &args);
    let mut run = |r: &Run| -> Result<Zeroizing<Vec<u8>>, RenderError> {
        match r {
            Run::Cred(i) => {
                let cred = credential(*i).ok_or(RenderError::Credential(*i))?;
                if cred.iter().any(|b| !(0x20..=0x7e).contains(b)) {
                    return Err(RenderError::CredentialNotPrintable(*i));
                }
                Ok(cred)
            }
            Run::Hole(i) => {
                let value = match cap.slots.iter().find(|(_, h)| h == i) {
                    Some((name, _)) => slots
                        .iter()
                        .find(|s| &s.name == name)
                        .map(|s| s.value.clone())
                        .ok_or_else(|| RenderError::Slot(name.clone()))?,
                    None => pinned(*i).ok_or(RenderError::Pinned(*i))?,
                };
                Ok(Zeroizing::new(esc(&value)))
            }
        }
    };
    let mut body = Zeroizing::new(Vec::new());
    let mut body_private = Vec::new();
    write_segs(&body_segs, &mut body, &mut body_private, 0, &mut run)?;
    let mut text = Zeroizing::new(Vec::new());
    let mut private = Vec::new();
    write_segs(&head, &mut text, &mut private, body.len(), &mut run)?;
    let at = text.len();
    text.extend_from_slice(&body);
    private.extend(body_private.into_iter().map(|r| r.start + at..r.end + at));
    Ok(Filled { text, private })
}

/// Why a notarized request template is not a call's request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplateMismatch {
    /// The public bytes differ from the capability's at this position.
    Public(usize),
    /// A private range is not where the layout has a private run, or one is left over.
    Range(usize),
    /// A private byte of the template is not zero.
    NotRedacted(usize),
    /// `Content-Length` is not the body's length.
    Length,
}

/// **Is this the request of the call?** `text` and `private` are a request as every notary seat
/// checked it (`panzk_zktls::pqtlsn_receipt::VerifiedReceipt::requests`: the plaintext with every
/// private byte zero, and the private ranges). They are the capability's request for slot views
/// `args` when every public byte is the layout's literal byte (shown slot values and pinned shown
/// holes included, `Content-Length` the body's length), and the private ranges are exactly the
/// non-empty private runs of the layout: the credential header values and the hidden and committed
/// hole values (`RequestLayout`'s pieces, whose filling is `requestBytes`, `requestPieces_fill`).
pub fn check_template(cap: &Capability, args: &[(Vec<u8>, HoleView)], text: &[u8], private: &[Range<usize>]) -> Result<(), TemplateMismatch> {
    let (head, body) = layout(cap, args);
    let mut pos = 0usize;
    let mut ranges = private.iter().peekable();
    let mut length_at = None;
    let mut body_start = 0usize;
    for (k, seg) in head.iter().chain(body.iter()).enumerate() {
        if k == head.len() {
            body_start = pos;
        }
        match seg {
            Seg::Lit(b) => {
                let end = pos.checked_add(b.len()).ok_or(TemplateMismatch::Public(pos))?;
                if text.get(pos..end) != Some(b.as_slice()) {
                    return Err(TemplateMismatch::Public(pos));
                }
                pos = end;
            }
            Seg::ContentLength => {
                let digits = text[pos.min(text.len())..].iter().take_while(|b| b.is_ascii_digit()).count();
                if digits == 0 {
                    return Err(TemplateMismatch::Public(pos));
                }
                length_at = Some(pos..pos + digits);
                pos += digits;
            }
            Seg::Run(_) => {
                if let Some(r) = ranges.peek().filter(|r| r.start == pos) {
                    if r.end <= r.start || r.end > text.len() {
                        return Err(TemplateMismatch::Range(pos));
                    }
                    if let Some(z) = (r.start..r.end).find(|&i| text[i] != 0) {
                        return Err(TemplateMismatch::NotRedacted(z));
                    }
                    pos = r.end;
                    ranges.next();
                }
            }
        }
    }
    if let Some(r) = ranges.next() {
        return Err(TemplateMismatch::Range(r.start));
    }
    if pos != text.len() {
        return Err(TemplateMismatch::Public(pos));
    }
    let length = length_at.ok_or(TemplateMismatch::Length)?;
    if text[length] != *(text.len() - body_start).to_string().as_bytes() {
        return Err(TemplateMismatch::Length);
    }
    Ok(())
}

