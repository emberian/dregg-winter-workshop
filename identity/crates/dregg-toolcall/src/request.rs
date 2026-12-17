//! The request a broker sends for an admitted call: `PanZk.WitnessedCall.requestBytes` of the
//! capability with its body skeleton rendered (`render`), the byte ranges the notary's seats must
//! not see, and the layout blocks a witnessed-call proof checks the request against. The layout is
//! Lean's `requestPieces` and `layoutBlocks`, compiled ([`crate::layout`]); this module fills its
//! runs and compares a notarized request with it.

use core::ops::Range;
use std::collections::BTreeMap;

use zeroize::Zeroizing;

use crate::capability::{Capability, HeaderValue, HoleView, Piece};
use crate::layout::{self, RPiece, Template};

pub use crate::layout::esc;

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

/// The lengths of a request's runs (`bodyLens`, `credLens`): of each hidden or committed hole's
/// escaped value and of each credential. With the template and the slot views they fix the
/// request's layout.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RunLengths {
    pub holes: BTreeMap<u64, u64>,
    pub credentials: BTreeMap<u64, u64>,
}

/// An assembled request: its bytes, the ranges kept from the notary's seats in order, and its run
/// lengths.
pub struct Filled {
    pub text: Zeroizing<Vec<u8>>,
    pub private: Vec<Range<usize>>,
    pub lengths: RunLengths,
}

fn template(cap: &Capability) -> Template<'_> {
    Template { method: &cap.method, target: &cap.target, host: &cap.server, headers: &cap.headers, skel: &cap.skel }
}

/// The pieces of the request of a call on `cap` with slot views `args` and run lengths `lengths`
/// (`requestPieces`), as the compiled layout writes them.
fn pieces_words(cap: &Capability, args: &[(Vec<u8>, HoleView)], lengths: &RunLengths) -> Zeroizing<Vec<u64>> {
    layout::piece_words(
        &template(cap),
        &|i| cap.view(args, i),
        &|i| lengths.holes.get(&i).copied().unwrap_or(0),
        &|i| lengths.credentials.get(&i).copied().unwrap_or(0),
    )
}

/// **The layout blocks of a call's request** (`layoutBlocks views (requestPieces …)`): what the
/// witnessed-call proof's request check hashes and a receiver recomputes, four words a block.
pub fn layout_blocks(cap: &Capability, args: &[(Vec<u8>, HoleView)], lengths: &RunLengths) -> Vec<[u64; 4]> {
    layout::layout_blocks(&pieces_words(cap, args, lengths))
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
    // The escaped values of the holes not shown, and the credentials, with their lengths.
    let mut runs: BTreeMap<u64, Zeroizing<Vec<u8>>> = BTreeMap::new();
    let mut lengths = RunLengths::default();
    for piece in &cap.skel {
        let Piece::Hole(i) = piece else { continue };
        if matches!(cap.view(&args, *i), HoleView::Shown(_)) || runs.contains_key(i) {
            continue;
        }
        let value = match cap.slots.iter().find(|(_, h)| h == i) {
            Some((name, _)) => slots
                .iter()
                .find(|s| &s.name == name)
                .map(|s| s.value.clone())
                .ok_or_else(|| RenderError::Slot(name.clone()))?,
            None => pinned(*i).ok_or(RenderError::Pinned(*i))?,
        };
        let escaped = esc(&value);
        lengths.holes.insert(*i, escaped.len() as u64);
        runs.insert(*i, escaped);
    }
    let mut creds: BTreeMap<u64, Zeroizing<Vec<u8>>> = BTreeMap::new();
    for (_, value) in &cap.headers {
        let HeaderValue::Credential(i) = value else { continue };
        let cred = credential(*i).ok_or(RenderError::Credential(*i))?;
        if cred.iter().any(|b| !(0x20..=0x7e).contains(b)) {
            return Err(RenderError::CredentialNotPrintable(*i));
        }
        lengths.credentials.insert(*i, cred.len() as u64);
        creds.insert(*i, cred);
    }
    let mut text = Zeroizing::new(Vec::new());
    let mut private = Vec::new();
    for piece in layout::read_pieces(&pieces_words(cap, &args, &lengths)) {
        let start = text.len();
        let run = match piece {
            RPiece::Lit(b) => {
                text.extend_from_slice(&b);
                false
            }
            RPiece::Body { hole, .. } => {
                text.extend_from_slice(&runs[&hole]);
                true
            }
            RPiece::Cred { index, .. } => {
                text.extend_from_slice(&creds[&index]);
                true
            }
        };
        if run && text.len() > start {
            private.push(start..text.len());
        }
    }
    Ok(Filled { text, private, lengths })
}

/// Why a notarized request template is not a call's request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplateMismatch {
    /// The public bytes differ from the layout's at this position.
    Public(usize),
    /// The private ranges are not the layout's non-empty runs; the first that differs starts here.
    Range(usize),
    /// A private byte of the template is not zero.
    NotRedacted(usize),
}

/// The run lengths a notarized request shows: the credentials' from the start of the request
/// (they precede the body), the body runs' from its end, each the private range that starts (or
/// ends) where the run would, else zero. [`check_template`] then compares the whole request with
/// the layout these lengths give, so a wrong reading is a mismatch, never an acceptance.
fn read_lengths(pieces: &[RPiece], body: usize, text_len: usize, private: &[Range<usize>]) -> RunLengths {
    let mut lengths = RunLengths::default();
    let (head, tail) = pieces.split_at(pieces.len() - body);
    let mut pos = 0usize;
    let mut ranges = private.iter().peekable();
    for piece in head {
        match piece {
            RPiece::Cred { index, .. } => {
                if let Some(r) = ranges.next_if(|r| r.start == pos) {
                    lengths.credentials.insert(*index, r.len() as u64);
                    pos = r.end;
                }
            }
            p => pos += p.len(),
        }
    }
    let rest: Vec<&Range<usize>> = ranges.collect();
    let mut ranges = rest.into_iter().rev().peekable();
    let mut pos = text_len;
    for piece in tail.iter().rev() {
        match piece {
            RPiece::Body { hole, .. } => {
                if let Some(r) = ranges.next_if(|r| r.end == pos) {
                    lengths.holes.insert(*hole, r.len() as u64);
                    pos = r.start;
                }
            }
            p => pos = pos.saturating_sub(p.len()),
        }
    }
    lengths
}

/// **Is this the request of the call?** `text` and `private` are a request as every notary seat
/// checked it (`panzk_zktls::pqtlsn_receipt::VerifiedReceipt::requests`: the plaintext with every
/// private byte zero, and the private ranges). They are the capability's request for slot views
/// `args` when, for the run lengths they show, `text` is the layout's pieces (`requestPieces`,
/// whose filling is `requestBytes`, `requestPieces_fill`) with every run zero and every literal
/// byte in place (shown slot values, pinned shown holes, `Content-Length` included), and the
/// private ranges are exactly the layout's non-empty runs: the credential header values and the
/// hidden and committed hole values. Returns those run lengths, which fix the call's layout
/// blocks ([`layout_blocks`]).
pub fn check_template(
    cap: &Capability,
    args: &[(Vec<u8>, HoleView)],
    text: &[u8],
    private: &[Range<usize>],
) -> Result<RunLengths, TemplateMismatch> {
    let zero_runs = layout::read_pieces(&pieces_words(cap, args, &RunLengths::default()));
    let lengths = read_lengths(&zero_runs, cap.skel.len(), text.len(), private);
    let mut expected = Vec::with_capacity(text.len());
    let mut runs = Vec::new();
    for piece in layout::read_pieces(&pieces_words(cap, args, &lengths)) {
        let start = expected.len();
        match piece {
            RPiece::Lit(b) => expected.extend_from_slice(&b),
            p => {
                expected.resize(start + p.len(), 0);
                if p.len() > 0 {
                    runs.push(start..expected.len());
                }
            }
        }
    }
    if let Some(k) = (0..runs.len().max(private.len())).find(|&k| runs.get(k) != private.get(k)) {
        return Err(TemplateMismatch::Range(private.get(k).or(runs.get(k)).map_or(0, |r| r.start)));
    }
    if let Some(p) = (0..text.len().max(expected.len())).find(|&p| text.get(p) != expected.get(p)) {
        return Err(if runs.iter().any(|r| r.contains(&p)) { TemplateMismatch::NotRedacted(p) } else { TemplateMismatch::Public(p) });
    }
    Ok(lengths)
}
