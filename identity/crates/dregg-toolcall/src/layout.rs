//! A call template's escaping, request pieces and layout blocks, computed by the Lean definitions
//! compiled to C (`panzk/lean/PanZk/WitnessedCall/LayoutC.lean`, linked by `build.rs`;
//! `PanZk.WitnessedCall.LayoutCSound` proves its exports equal to `esc`, `requestPieces` and
//! `Text.layoutBlocks`).
//!
//! The compiled code reads the words of an input and appends words to an output. This module
//! supplies those two operations (`tl_word`, `tl_push`) over a [`Cx`] whose address every call
//! passes, so the code keeps no global state, and writes the inputs in the encodings the Lean
//! module's docstring fixes.

use zeroize::Zeroizing;

use crate::capability::{HeaderValue, HoleView, Piece};

unsafe extern "C" {
    fn tl_esc(cx: u64, t: u64) -> u64;
    fn tl_pieces(cx: u64, t: u64) -> u64;
    fn tl_layout(cx: u64, t: u64) -> u64;
}

/// One evaluation: the input's words and the output so far.
struct Cx<'a> {
    input: &'a [u64],
    out: Zeroizing<Vec<u64>>,
    in_order: bool,
}

/// Word `i` of the input, zero past its end.
///
/// # Safety
/// `cx` is the address [`run`] passed for the duration of its call into the compiled code.
#[unsafe(no_mangle)]
unsafe extern "C" fn tl_word(cx: u64, i: u64) -> u64 {
    let c = unsafe { &*(cx as usize as *const Cx<'_>) };
    usize::try_from(i).ok().and_then(|i| c.input.get(i)).copied().unwrap_or(0)
}

/// Append `w` to the output, whose length the token `t` is; the new length.
///
/// # Safety
/// As [`tl_word`].
#[unsafe(no_mangle)]
unsafe extern "C" fn tl_push(cx: u64, t: u64, w: u64) -> u64 {
    let c = unsafe { &mut *(cx as usize as *mut Cx<'_>) };
    c.in_order &= t == c.out.len() as u64;
    c.out.push(w);
    c.out.len() as u64
}

/// The words an export pushes for `input`.
fn run(export: unsafe extern "C" fn(u64, u64) -> u64, input: &[u64]) -> Zeroizing<Vec<u64>> {
    let mut c = Cx { input, out: Zeroizing::new(Vec::new()), in_order: true };
    let t = unsafe { export(&mut c as *mut Cx<'_> as usize as u64, 0) };
    assert!(c.in_order && t == c.out.len() as u64, "the compiled layout pushes in token order");
    c.out
}

/// A byte of the template, as the layout copies it.
fn byte(w: u64) -> u8 {
    u8::try_from(w).expect("the layout's literal bytes are the template's bytes")
}

/// `[len, b0, …]`.
fn string(out: &mut Vec<u64>, s: &[u8]) {
    out.push(s.len() as u64);
    out.extend(s.iter().map(|&b| u64::from(b)));
}

/// `esc` of a string value: how it is written inside the quotes.
pub fn esc(s: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut input = Zeroizing::new(Vec::with_capacity(s.len() + 1));
    string(&mut input, s);
    Zeroizing::new(run(tl_esc, &input).iter().map(|&w| byte(w)).collect())
}

/// `leWords4`: bytes `0 .. 32` as four little-endian words.
fn le_words4(c: &[u8]) -> [u64; 4] {
    core::array::from_fn(|k| {
        c.iter().skip(8 * k).take(8).rev().fold(0u64, |acc, &b| (acc << 8) | u64::from(b))
    })
}

/// The public parts of a call template the request is laid out from.
pub(crate) struct Template<'a> {
    pub method: &'a [u8],
    pub target: &'a [u8],
    pub host: &'a [u8],
    pub headers: &'a [(Vec<u8>, HeaderValue)],
    pub skel: &'a [Piece],
}

/// A piece of a request layout (`RPiece`), with the escaped value or credential a run holds left
/// to the caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RPiece {
    Lit(Vec<u8>),
    Body { hole: u64, len: u64 },
    Cred { index: u64, len: u64 },
}

impl RPiece {
    pub fn len(&self) -> usize {
        match self {
            RPiece::Lit(s) => s.len(),
            RPiece::Body { len, .. } | RPiece::Cred { len, .. } => *len as usize,
        }
    }
}

/// The encoded template (`LayoutC`'s docstring): `view i` is what a verifier is told of hole `i`,
/// `hole_len i` the length of a hidden or committed hole's escaped value, `cred_len i` of
/// credential `i`.
fn template_words(
    t: &Template<'_>,
    view: &dyn Fn(u64) -> HoleView,
    hole_len: &dyn Fn(u64) -> u64,
    cred_len: &dyn Fn(u64) -> u64,
) -> Vec<u64> {
    let mut w = Vec::new();
    string(&mut w, t.method);
    string(&mut w, t.target);
    string(&mut w, t.host);
    w.push(t.headers.len() as u64);
    for (name, value) in t.headers {
        string(&mut w, name);
        match value {
            HeaderValue::Shown(v) => {
                w.push(0);
                string(&mut w, v);
            }
            HeaderValue::Credential(i) => w.extend([1, *i, cred_len(*i)]),
        }
    }
    w.push(t.skel.len() as u64);
    for piece in t.skel {
        match piece {
            Piece::Lit(s) => {
                w.push(0);
                string(&mut w, s);
            }
            Piece::Hole(i) => {
                w.extend([1, *i]);
                match view(*i) {
                    HoleView::Shown(v) => {
                        w.push(0);
                        string(&mut w, &v);
                    }
                    HoleView::Hidden => w.extend([1, hole_len(*i)]),
                    HoleView::Committed(c) => {
                        w.extend([2, hole_len(*i)]);
                        w.extend(le_words4(&c));
                    }
                }
            }
        }
    }
    w
}

/// The encoded pieces of `requestPieces` of the template (`tl_pieces`).
pub(crate) fn piece_words(
    t: &Template<'_>,
    view: &dyn Fn(u64) -> HoleView,
    hole_len: &dyn Fn(u64) -> u64,
    cred_len: &dyn Fn(u64) -> u64,
) -> Zeroizing<Vec<u64>> {
    run(tl_pieces, &template_words(t, view, hole_len, cred_len))
}

/// The pieces `tl_pieces` wrote.
pub(crate) fn read_pieces(words: &[u64]) -> Vec<RPiece> {
    let n = words[0] as usize;
    let mut out = Vec::with_capacity(n);
    let mut p = 1;
    for _ in 0..n {
        match words[p] {
            0 => {
                let len = words[p + 1] as usize;
                out.push(RPiece::Lit(words[p + 2..p + 2 + len].iter().map(|&w| byte(w)).collect()));
                p += 2 + len;
            }
            1 => {
                out.push(RPiece::Body { hole: words[p + 1], len: words[p + 2] });
                p += 8;
            }
            _ => {
                out.push(RPiece::Cred { index: words[p + 1], len: words[p + 2] });
                p += 3;
            }
        }
    }
    out
}

/// `layoutBlocks` of encoded pieces (`tl_layout`): the header, the literal rows, two blocks a
/// run.
pub(crate) fn layout_blocks(pieces: &[u64]) -> Vec<[u64; 4]> {
    run(tl_layout, pieces)
        .chunks_exact(4)
        .map(|b| b.try_into().expect("four words"))
        .collect()
}
