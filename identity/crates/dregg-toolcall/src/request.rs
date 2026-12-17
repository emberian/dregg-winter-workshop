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
    let mut body = Zeroizing::new(Vec::new());
    // Positions of private runs inside the body.
    let mut body_private = Vec::new();
    for piece in &cap.skel {
        match piece {
            Piece::Lit(s) => body.extend_from_slice(s),
            Piece::Hole(i) => {
                let slot = cap.slots.iter().find(|(_, h)| h == i);
                let value = match slot {
                    Some((name, _)) => slots
                        .iter()
                        .find(|s| &s.name == name)
                        .map(|s| s.value.clone())
                        .ok_or_else(|| RenderError::Slot(name.clone()))?,
                    None => pinned(*i).ok_or(RenderError::Pinned(*i))?,
                };
                let start = body.len();
                esc_into(&value, &mut body);
                if cap.view(&args, *i).is_private() && body.len() > start {
                    body_private.push(start..body.len());
                }
            }
        }
    }
    let mut text = Zeroizing::new(Vec::new());
    let mut private = Vec::new();
    let line = |text: &mut Vec<u8>, name: &[u8], value: &[u8]| {
        text.extend_from_slice(name);
        text.extend_from_slice(b": ");
        text.extend_from_slice(value);
        text.extend_from_slice(b"\r\n");
    };
    text.extend_from_slice(&cap.method);
    text.push(b' ');
    text.extend_from_slice(&cap.target);
    text.extend_from_slice(b" HTTP/1.1\r\n");
    line(&mut text, b"Host", &cap.server);
    for (name, value) in &cap.headers {
        match value {
            HeaderValue::Shown(v) => line(&mut text, name, v),
            HeaderValue::Credential(i) => {
                let cred = credential(*i).ok_or(RenderError::Credential(*i))?;
                if cred.iter().any(|b| !(0x20..=0x7e).contains(b)) {
                    return Err(RenderError::CredentialNotPrintable(*i));
                }
                text.extend_from_slice(name);
                text.extend_from_slice(b": ");
                let start = text.len();
                text.extend_from_slice(&cred);
                if text.len() > start {
                    private.push(start..text.len());
                }
                text.extend_from_slice(b"\r\n");
            }
        }
    }
    line(&mut text, b"Content-Length", body.len().to_string().as_bytes());
    text.extend_from_slice(b"\r\n");
    let at = text.len();
    text.extend_from_slice(&body);
    private.extend(body_private.into_iter().map(|r| r.start + at..r.end + at));
    Ok(Filled { text, private })
}

fn esc_into(s: &[u8], out: &mut Vec<u8>) {
    for &b in s {
        esc_byte(b, out);
    }
}
