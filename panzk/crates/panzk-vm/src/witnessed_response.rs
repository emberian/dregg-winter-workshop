//! The witness of a witnessed call's response check: the arena the response regions of the call
//! book read (`resp_check` and its callees, Lean `PanZk.WitnessedCall.Resp.StreamIds.srcs`, ids
//! 14 .. 42 of `RecordBook.callBook`; for a body that is one JSON document `resp_check_json` or,
//! framed by `Content-Length`, `resp_check_json_cl`, and `resp_body_json`,
//! [`append_response_json`]).
//!
//! The book checks; this module only lays out what it checks, from the response's bytes. Nothing
//! here decides whether a response is acceptable: a layout the bytes do not support makes the
//! run trap, and Lean `Resp.entry_satisfies` / `Call.callBook_sound` say what a run with outcome
//! `Ok` establishes on any heap.
//!
//! **The arena** (Lean `ResponseBody`, `ResponseJson`, `ResponseTree`, `ResponseReveal`).
//!
//! * Cells `0 .. 4096`: the string automaton's table (`str_table`, Lean `TextScan.strScanStep`);
//!   cells `4096 .. 8192`: the second automaton's (Lean `ResponseTree.respStep`). Each row's first
//!   word is the next state, taken from the public table the book's table region carries.
//! * The response advice `ra` (the entry's `arg0`): `(plaintext cell, plaintext length)`,
//!   `(reason length, header list cell)`, `(chunk list cell, body advice cell)`. A header cell is
//!   `(name length, next)` then `(value length, 0)`, two zero cells ending the list; a chunk cell is
//!   `(size line length, data length)` then `(next, body offset)`, the last chunk's data length
//!   `0` and its offset the body's length (Lean `ResponseHttp`). A response framed by
//!   `Content-Length` has no chunk cells: its third advice cell is `(body length, body advice
//!   cell)` and the book copies the body out of the plaintext (Lean `ResponseJsonLength`).
//! * The body advice `adv`: `(body stream cell, body length)`; `adv + 1`: `(event list cell,
//!   canonical stream cell)`; `adv + 2 + i` for the text reveal `i`: `(text stream cell, salt cell)`.
//! * The public cells `pub + i`: for a shown reveal `(value stream cell, value length)`, the
//!   value's canonical serialization; for the committed text `(commitment cell, 0)`, the cell
//!   holding the commitment's four little-endian words in two cells.
//! * The body stream (`witnessed_text::stream_words`), the canonical stream (each event's data value
//!   rewritten by the lexer, Lean `JsonRead.jsonLex`, one after another: what `json_lex` lays and the
//!   trees are checked against), the event list (two cells an event: `(node, next)` and `(length of
//!   the lines before its data, length of its data value)`, then two zero cells), and each event's
//!   parse tree: a value node is two cells `(start, end)` and `(kind, child)` with positions in the
//!   canonical stream; an array's child a list of cells `(node, next)` ended by a zero cell; an
//!   object's child a list of member cells `(node, next)`, `(key start, key length)` ended by two
//!   zero cells. Kinds: `0` null, `1` true, `2` false, `3` number, `4` string, `5` array, `6`
//!   object.
//! * The text stream holds the escaped bytes of the committed text and the salt stream its 32
//!   bytes.

use crate::sem_vm::{SemEffect, SemVmError, SemVmProgram};
use crate::witnessed_text::{TABLE_ROWS, stream_words};

fn bad<T>(msg: impl Into<String>) -> Result<T, SemVmError> {
    Err(SemVmError::InvalidProgram(msg.into()))
}

/// The rows of the public table that the table region with id `region` carries (first word of
/// each row: the next state).
pub fn table_rows(prog: &SemVmProgram, region: u64) -> Result<Vec<u64>, SemVmError> {
    let r = prog.regions().iter().find(|r| r.region_id == region).ok_or_else(|| SemVmError::InvalidProgram(format!("no region {region}")))?;
    let port = r
        .effects
        .iter()
        .find_map(|e| match e {
            SemEffect::TableRead(p) => Some(p),
            _ => None,
        })
        .ok_or_else(|| SemVmError::InvalidProgram(format!("region {region} reads no public table")))?;
    let rows: Vec<u64> = port.rows().map(|r| r[0]).collect();
    if rows.len() != TABLE_ROWS {
        return bad(format!("table of region {region} has {} rows", rows.len()));
    }
    Ok(rows)
}

/// One step of a path into a document: an object's key.
pub type Key<'a> = &'a [u8];

/// A reveal of the book, as the advice and public cells carry it.
#[derive(Clone, Debug)]
pub enum ResponseReveal<'a> {
    /// The first event where the path leads to a value: that value, shown.
    First(Vec<Key<'a>>),
    /// The strings the path leads to in the events, concatenated: committed under a salt.
    Text(Vec<Key<'a>>, [u8; 32]),
}

/// One step of a path into a JSON document (Lean `PathSeg`): a member's key (its raw bytes; the
/// book compares the canonical escaped form, [`json_escape`]) or an element's index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathSeg {
    Key(Vec<u8>),
    Idx(u64),
}

/// A reveal a JSON-document call's template declares (Lean `Reveal.shown` / `Reveal.committed`):
/// the value at the path, shown, or committed under the 32-byte salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonRevealSpec {
    Shown(Vec<PathSeg>),
    Committed(Vec<PathSeg>, [u8; 32]),
}

/// What a verifier is told of a reveal of a JSON document (Lean `Reveal`): the path and the shown
/// value's canonical serialization, or the path and the commitment of the value's canonical
/// serialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonReveal {
    Shown { path: Vec<PathSeg>, value: Vec<u8> },
    Committed { path: Vec<PathSeg>, commitment: [u8; 32] },
}

/// A string's bytes as a canonical JSON string writes them inside its quotes (Lean `Json.esc`).
pub fn json_escape(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for &b in s {
        match b {
            0x22 => out.extend_from_slice(b"\\\""),
            0x5C => out.extend_from_slice(b"\\\\"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x09 => out.extend_from_slice(b"\\t"),
            0x0A => out.extend_from_slice(b"\\n"),
            0x0C => out.extend_from_slice(b"\\f"),
            0x0D => out.extend_from_slice(b"\\r"),
            c if c < 0x20 => out.extend_from_slice(format!("\\u00{c:02x}").as_bytes()),
            c => out.push(c),
        }
    }
    out
}

/// What a reveal shows or commits, as laid out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Revealed {
    /// The shown value's canonical serialization.
    Shown(Vec<u8>),
    /// The committed text's escaped bytes and its commitment
    /// (`TurboSHAKE256(salt ‖ escaped text, 0x2A)[0..32]`).
    Committed { escaped: Vec<u8>, commitment: [u8; 32] },
}

/// A response check's part of the call arena and where `resp_check`'s arguments point.
pub struct ResponsePart {
    /// The response advice cell (the entry's `arg0`).
    pub ra: u64,
    /// The body advice cell.
    pub adv: u64,
    /// The dechunked body.
    pub body: Vec<u8>,
    /// Whether the body is framed by `Content-Length` (else by chunks): the call's form word
    /// picks `shape_json_cl` for it.
    pub length_framed: bool,
    /// The first public cell (the entry's `arg1`).
    pub pub_cell: u64,
    /// What each reveal shows or commits, in order.
    pub revealed: Vec<Revealed>,
}

/// A parsed value with its byte span in the body.
struct Val {
    kind: u64,
    start: usize,
    end: usize,
    /// Array elements (no key) or object members (`(key start, key length)` of the escaped key).
    items: Vec<(Option<(usize, usize)>, Val)>,
}

struct Parser<'a> {
    b: &'a [u8],
}

impl Parser<'_> {
    fn at(&self, p: usize) -> Result<u8, SemVmError> {
        self.b.get(p).copied().ok_or_else(|| SemVmError::InvalidProgram(format!("the body ends at {p} inside a value")))
    }

    /// The end of the string whose opening quote is at `p`.
    fn string_end(&self, mut p: usize) -> Result<usize, SemVmError> {
        p += 1;
        loop {
            match self.at(p)? {
                b'"' => return Ok(p + 1),
                b'\\' => p += 2,
                _ => p += 1,
            }
        }
    }

    fn value(&self, p: usize) -> Result<Val, SemVmError> {
        let leaf = |kind, end| Ok(Val { kind, start: p, end, items: vec![] });
        match self.at(p)? {
            b'n' => leaf(0, p + 4),
            b't' => leaf(1, p + 4),
            b'f' => leaf(2, p + 5),
            b'"' => leaf(4, self.string_end(p)?),
            b'[' => {
                let mut items = vec![];
                let mut q = p + 1;
                if self.at(q)? != b']' {
                    loop {
                        let v = self.value(q)?;
                        q = v.end;
                        items.push((None, v));
                        match self.at(q)? {
                            b',' => q += 1,
                            b']' => break,
                            c => return bad(format!("byte {c} at {q} in an array")),
                        }
                    }
                }
                Ok(Val { kind: 5, start: p, end: q + 1, items })
            }
            b'{' => {
                let mut items = vec![];
                let mut q = p + 1;
                if self.at(q)? != b'}' {
                    loop {
                        if self.at(q)? != b'"' {
                            return bad(format!("no key at {q}"));
                        }
                        let ke = self.string_end(q)?;
                        if self.at(ke)? != b':' {
                            return bad(format!("no colon at {ke}"));
                        }
                        let v = self.value(ke + 1)?;
                        let key = (q + 1, ke - q - 2);
                        q = v.end;
                        items.push((Some(key), v));
                        match self.at(q)? {
                            b',' => q += 1,
                            b'}' => break,
                            c => return bad(format!("byte {c} at {q} in an object")),
                        }
                    }
                }
                Ok(Val { kind: 6, start: p, end: q + 1, items })
            }
            _ => {
                let mut q = p;
                while q < self.b.len() && matches!(self.b[q], b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E') {
                    q += 1;
                }
                if q == p {
                    return bad(format!("no value at {p}"));
                }
                leaf(3, q)
            }
        }
    }
}

impl Val {
    /// The member with the escaped key `k`, first one first.
    fn get<'v>(&'v self, body: &[u8], k: &[u8]) -> Option<&'v Val> {
        if self.kind != 6 {
            return None;
        }
        self.items.iter().find(|(key, _)| key.is_some_and(|(s, l)| &body[s..s + l] == k)).map(|(_, v)| v)
    }

    fn at<'v>(&'v self, body: &[u8], path: &[Key<'_>]) -> Option<&'v Val> {
        path.iter().try_fold(self, |v, k| v.get(body, k))
    }
}

/// The arena words, cell by cell.
struct Cells<'a>(&'a mut Vec<u64>);

impl Cells<'_> {
    fn alloc(&mut self, n: usize) -> u64 {
        let c = (self.0.len() / 2) as u64;
        self.0.resize(self.0.len() + 2 * n, 0);
        c
    }

    fn set(&mut self, c: u64, a: u64, b: u64) {
        self.0[2 * c as usize] = a;
        self.0[2 * c as usize + 1] = b;
    }

    /// A byte stream at a fresh cell, with two zero cells after it (the book reads a few bytes
    /// past a stream's end where a list ends).
    fn stream(&mut self, bytes: &[u8]) -> u64 {
        let c = self.alloc(0);
        self.0.extend(stream_words(bytes));
        self.alloc(2);
        c
    }

    /// Lay out the tree of `v`; its node cell.
    fn tree(&mut self, v: &Val) -> u64 {
        let t = self.alloc(2);
        let child = match v.kind {
            5 => {
                let cells: Vec<u64> = (0..=v.items.len()).map(|_| self.alloc(1)).collect();
                for (i, (_, x)) in v.items.iter().enumerate() {
                    let node = self.tree(x);
                    self.set(cells[i], node, cells[i + 1]);
                }
                cells[0]
            }
            6 => {
                let cells: Vec<u64> = (0..=v.items.len()).map(|_| self.alloc(2)).collect();
                for (i, (key, x)) in v.items.iter().enumerate() {
                    let node = self.tree(x);
                    let (ks, kl) = key.expect("a member has a key");
                    self.set(cells[i], node, cells[i + 1]);
                    self.set(cells[i] + 1, ks as u64, kl as u64);
                }
                cells[0]
            }
            _ => 0,
        };
        self.set(t, v.start as u64, v.end as u64);
        self.set(t + 1, v.kind, child);
        t
    }
}

/// `TurboSHAKE256(salt ‖ value, 0x2A)[0..32]` (Lean `valueCommitBytes`).
pub fn value_commitment(salt: &[u8; 32], value: &[u8]) -> [u8; 32] {
    let mut msg = salt.to_vec();
    msg.extend_from_slice(value);
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&msg, 0x2A, &mut out);
    out
}

/// A code point as a canonical string writes it (Lean `JsonRead.cpCanon`): its escape or byte below
/// `0x80`, else its UTF-8 bytes.
fn cp_canon(cp: u32, out: &mut Vec<u8>) {
    match cp {
        0x22 => out.extend_from_slice(b"\\\""),
        0x5C => out.extend_from_slice(b"\\\\"),
        0x08 => out.extend_from_slice(b"\\b"),
        0x09 => out.extend_from_slice(b"\\t"),
        0x0A => out.extend_from_slice(b"\\n"),
        0x0C => out.extend_from_slice(b"\\f"),
        0x0D => out.extend_from_slice(b"\\r"),
        c if c < 0x20 => out.extend_from_slice(format!("\\u00{c:02x}").as_bytes()),
        c if c < 0x80 => out.push(c as u8),
        c if c < 0x800 => out.extend_from_slice(&[0xC0 | (c >> 6) as u8, 0x80 | (c & 63) as u8]),
        c if c < 0x10000 => out.extend_from_slice(&[0xE0 | (c >> 12) as u8, 0x80 | (c >> 6 & 63) as u8, 0x80 | (c & 63) as u8]),
        c => out.extend_from_slice(&[0xF0 | (c >> 18) as u8, 0x80 | (c >> 12 & 63) as u8, 0x80 | (c >> 6 & 63) as u8, 0x80 | (c & 63) as u8]),
    }
}

/// An RFC 8259 text rewritten into canonical form token by token (Lean `JsonRead.jsonLex`): the
/// canonical text `json_lex` lays. A witness helper: the book's lexer is what a proof establishes,
/// and a text this refuses has no witnessed call.
pub fn json_lex(raw: &[u8]) -> Result<Vec<u8>, SemVmError> {
    let ws = |c: u8| matches!(c, b' ' | b'\t' | b'\n' | b'\r');
    let st = |c: u8| matches!(c, b'[' | b']' | b'{' | b'}' | b':' | b',');
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    let (mut word, mut gap) = (false, false);
    while i < raw.len() {
        let c = raw[i];
        if ws(c) {
            gap = true;
            i += 1;
        } else if st(c) {
            out.push(c);
            (word, gap) = (false, false);
            i += 1;
        } else if c == b'"' {
            out.push(b'"');
            i += 1;
            loop {
                let c = *raw.get(i).ok_or_else(|| SemVmError::InvalidProgram("a string runs past the text".into()))?;
                i += 1;
                match c {
                    b'"' => break,
                    b'\\' => {
                        let e = *raw.get(i).ok_or_else(|| SemVmError::InvalidProgram("an escape runs past the text".into()))?;
                        i += 1;
                        match e {
                            b'u' => {
                                let hex = |at: usize| -> Result<u32, SemVmError> {
                                    let h = raw
                                        .get(at..at + 4)
                                        .filter(|h| h.iter().all(u8::is_ascii_hexdigit))
                                        .and_then(|h| std::str::from_utf8(h).ok())
                                        .and_then(|h| u32::from_str_radix(h, 16).ok());
                                    h.ok_or_else(|| SemVmError::InvalidProgram(format!("no four hexadecimal digits at {at}")))
                                };
                                let cu = hex(i)?;
                                i += 4;
                                let cp = match cu {
                                    0xD800..=0xDBFF => {
                                        if raw.get(i..i + 2) != Some(b"\\u") {
                                            return bad(format!("a high surrogate without its low half at {i}"));
                                        }
                                        let lo = hex(i + 2)?;
                                        if !(0xDC00..0xE000).contains(&lo) {
                                            return bad(format!("no low surrogate at {i}"));
                                        }
                                        i += 6;
                                        0x10000 + (cu - 0xD800) * 1024 + (lo - 0xDC00)
                                    }
                                    0xDC00..=0xDFFF => return bad(format!("a lone low surrogate before {i}")),
                                    c => c,
                                };
                                cp_canon(cp, &mut out);
                            }
                            b'/' => out.push(b'/'),
                            b'"' | b'\\' | b'b' | b'f' | b'n' | b'r' | b't' => out.extend_from_slice(&[b'\\', e]),
                            _ => return bad(format!("escape \\{} at {}", e as char, i - 1)),
                        }
                    }
                    c if c < 0x20 => return bad(format!("a control byte in a string at {}", i - 1)),
                    c => out.push(c),
                }
            }
            out.push(b'"');
            (word, gap) = (false, false);
        } else {
            if word && gap {
                return bad(format!("whitespace inside a token at {i}"));
            }
            out.push(c);
            (word, gap) = (true, false);
            i += 1;
        }
    }
    Ok(out)
}

/// An event of an event-stream body as the book reads it: the length of its lines before the data
/// (each ended by its line feed), where its data value starts in the body and its length.
struct Event {
    pre: usize,
    data: usize,
    len: usize,
}

/// The events of an event-stream body in the form the book reads: lines before the data that are no
/// `data` field (`event:`, `id:`, comments), `data: ` and a value on one line, and an empty line.
fn events(body: &[u8]) -> Result<Vec<Event>, SemVmError> {
    let mut out = vec![];
    let mut q = 0;
    while q < body.len() {
        let mut d = q;
        while !body[d..].starts_with(b"data: ") {
            let e = body[d..].iter().position(|&c| c == b'\n').ok_or_else(|| SemVmError::InvalidProgram(format!("no line end after {d}")))?;
            d += e + 1;
        }
        let v = d + 6;
        let len = body[v..].iter().position(|&c| c == b'\n').ok_or_else(|| SemVmError::InvalidProgram(format!("no line end after the data at {v}")))?;
        if !body[v + len..].starts_with(b"\n\n") {
            return bad(format!("no empty line after the event's data at {}", v + len));
        }
        out.push(Event { pre: d - q, data: v, len });
        q = v + len + 2;
    }
    Ok(out)
}

/// The head and body of an HTTP/1.1 response: the reason phrase's length, each header line's name
/// and value lengths, and either each chunk's size line and data lengths (the last chunk's data
/// length `0`) or, when a header line is a `Content-Length`, no chunks and the rest of the
/// plaintext as the body. A witness helper: the book's own reading is what a proof establishes.
struct Framing {
    reason: usize,
    headers: Vec<(usize, usize)>,
    chunks: Vec<(usize, usize)>,
    length_framed: bool,
    body: Vec<u8>,
}

fn crlf_at(b: &[u8], from: usize) -> Result<usize, SemVmError> {
    b[from..].windows(2).position(|w| w == b"\r\n").map(|i| from + i).ok_or_else(|| SemVmError::InvalidProgram(format!("no CRLF after {from}")))
}

fn framing(http: &[u8]) -> Result<Framing, SemVmError> {
    if !http.starts_with(b"HTTP/1.1 200 ") {
        return bad("not an HTTP/1.1 200 status line");
    }
    let reason = crlf_at(http, 13)? - 13;
    let mut q = 15 + reason;
    let mut headers = vec![];
    let mut length_framed = false;
    loop {
        let e = crlf_at(http, q)?;
        if e == q {
            q += 2;
            break;
        }
        let nl = http[q..e].windows(2).position(|w| w == b": ").ok_or_else(|| SemVmError::InvalidProgram(format!("no colon in the header at {q}")))?;
        length_framed |= http[q..q + nl].eq_ignore_ascii_case(b"content-length");
        headers.push((nl, e - q - nl - 2));
        q = e + 2;
    }
    if length_framed {
        return Ok(Framing { reason, headers, chunks: vec![], length_framed, body: http[q..].to_vec() });
    }
    let mut chunks = vec![];
    let mut body = vec![];
    loop {
        let e = crlf_at(http, q)?;
        let n = usize::from_str_radix(std::str::from_utf8(&http[q..e]).unwrap_or("?"), 16)
            .map_err(|_| SemVmError::InvalidProgram(format!("chunk size at {q}")))?;
        chunks.push((e - q, n));
        q = e + 2;
        if n == 0 {
            return Ok(Framing { reason, headers, chunks, length_framed, body });
        }
        body.extend_from_slice(&http[q..q + n]);
        q += n + 2;
    }
}

/// The head and chunk cells of `fr` and the body stream, with the response advice `ra` (the
/// plaintext at cell `pt`, `len` bytes) and the body advice's first cell `adv` set (Lean
/// `ResponseStream.entryProg`, `ResponseHttp`; for a body framed by `Content-Length`,
/// `ResponseJsonLength.entryClProg`: the third advice cell is `(body length, adv)`).
fn head(cells: &mut Cells<'_>, fr: &Framing, ra: u64, adv: u64, pt: u64, len: usize) {
    let hcells: Vec<u64> = (0..=fr.headers.len()).map(|_| cells.alloc(2)).collect();
    for (i, &(nl, vl)) in fr.headers.iter().enumerate() {
        cells.set(hcells[i], nl as u64, hcells[i + 1]);
        cells.set(hcells[i] + 1, vl as u64, 0);
    }
    let ccells: Vec<u64> = fr.chunks.iter().map(|_| cells.alloc(2)).collect();
    let mut boff = 0u64;
    for (i, &(sl, dl)) in fr.chunks.iter().enumerate() {
        cells.set(ccells[i], sl as u64, dl as u64);
        cells.set(ccells[i] + 1, ccells.get(i + 1).copied().unwrap_or(0), boff);
        boff += dl as u64;
    }
    let bb = cells.stream(&fr.body);
    cells.set(ra, pt, len as u64);
    cells.set(ra + 1, fr.reason as u64, hcells[0]);
    if fr.length_framed {
        cells.set(ra + 2, fr.body.len() as u64, adv);
    } else {
        cells.set(ra + 2, ccells[0], adv);
    }
    cells.set(adv, bb, fr.body.len() as u64);
}

/// The reveals of a JSON document at declared paths (Lean `ResponsePath`, `ResponseJsonReveal`),
/// laid out over the document `v` and its canonical text `canon`: a path stream holding every key's
/// escaped bytes; per reveal a path (three cells a step and three at its end: `(tag, next)`,
/// `(a, b)`, `(advice list, 0)`; tag `1` a key, the `b` bytes of the path stream from `a`; tag `2`
/// the element `a`; tag `0` the end), for a key the advice list `json_key` reads (one cell
/// `(d, next)` a member it passes: `0` at the member whose key is the path's, else one more than a
/// position where the two keys' bytes differ, or `1` when their lengths differ), the salt's 32
/// bytes, and the reveal cells `(path, next)`, `(salt, path stream)`. Returns the first reveal
/// cell (`0` for none) and what each reveal tells a verifier.
fn json_reveals(cells: &mut Cells<'_>, v: &Val, canon: &[u8], reveals: &[JsonRevealSpec]) -> Result<(u64, Vec<JsonReveal>), SemVmError> {
    let mut pstream = vec![];
    let mut keys = vec![];
    for r in reveals {
        let path = match r {
            JsonRevealSpec::Shown(p) | JsonRevealSpec::Committed(p, _) => p,
        };
        for s in path {
            if let PathSeg::Key(k) = s {
                let e = json_escape(k);
                keys.push((pstream.len(), e.len()));
                pstream.extend_from_slice(&e);
            }
        }
    }
    let ps = cells.stream(&pstream);
    let rcells: Vec<u64> = reveals.iter().map(|_| cells.alloc(2)).collect();
    let mut told = Vec::with_capacity(reveals.len());
    let mut key_at = keys.into_iter();
    for (i, r) in reveals.iter().enumerate() {
        let (path, salt) = match r {
            JsonRevealSpec::Shown(p) => (p, [0u8; 32]),
            JsonRevealSpec::Committed(p, s) => (p, *s),
        };
        let pcells: Vec<u64> = (0..=path.len()).map(|_| cells.alloc(3)).collect();
        let mut at = v;
        for (j, s) in path.iter().enumerate() {
            cells.set(pcells[j], 0, pcells[j + 1]);
            match s {
                PathSeg::Key(_) => {
                    let (a, b) = key_at.next().expect("a key's bytes");
                    let ek = &pstream[a..a + b];
                    if at.kind != 6 {
                        return bad(format!("reveal {i}: step {j} is a key of a value that is no object"));
                    }
                    let m = at
                        .items
                        .iter()
                        .position(|(key, _)| key.is_some_and(|(s, l)| &canon[s..s + l] == ek))
                        .ok_or_else(|| SemVmError::InvalidProgram(format!("reveal {i}: no member at step {j}")))?;
                    let adv: Vec<u64> = (0..=m).map(|_| cells.alloc(1)).collect();
                    for (n, (key, _)) in at.items[..=m].iter().enumerate() {
                        let (ks, kl) = key.expect("a member has a key");
                        let d = if n == m {
                            0
                        } else if kl != b {
                            1
                        } else {
                            1 + (0..kl).find(|&q| canon[ks + q] != ek[q]).expect("two different keys of one length") as u64
                        };
                        cells.set(adv[n], d, adv.get(n + 1).copied().unwrap_or(0));
                    }
                    cells.set(pcells[j], 1, pcells[j + 1]);
                    cells.set(pcells[j] + 1, a as u64, b as u64);
                    cells.set(pcells[j] + 2, adv[0], 0);
                    at = &at.items[m].1;
                }
                PathSeg::Idx(k) => {
                    if at.kind != 5 {
                        return bad(format!("reveal {i}: step {j} is an index of a value that is no array"));
                    }
                    let x = at.items.get(*k as usize).ok_or_else(|| SemVmError::InvalidProgram(format!("reveal {i}: no element {k}")))?;
                    cells.set(pcells[j], 2, pcells[j + 1]);
                    cells.set(pcells[j] + 1, *k, 0);
                    at = &x.1;
                }
            }
        }
        let value = canon[at.start..at.end].to_vec();
        let sc = cells.stream(&salt);
        cells.set(rcells[i], pcells[0], rcells.get(i + 1).copied().unwrap_or(0));
        cells.set(rcells[i] + 1, sc, ps);
        told.push(match r {
            JsonRevealSpec::Shown(p) => JsonReveal::Shown { path: p.clone(), value },
            JsonRevealSpec::Committed(p, s) => JsonReveal::Committed { path: p.clone(), commitment: value_commitment(s, &value) },
        });
    }
    Ok((rcells.first().copied().unwrap_or(0), told))
}

/// Append to the call arena `arena` the cells of `resp_check_json` (Lean
/// `ResponseJsonBody`) for the response direction's plaintext `http`, laid out as a stream at cell
/// `pt`: an HTTP/1.1 response whose body, framed by chunks or by `Content-Length`
/// ([`ResponsePart::length_framed`]), is one JSON document. The advice and the head and chunk cells
/// are [`append_response`]'s; the body advice `adv` is `(body stream, length)` and
/// `adv + 1` `(node, canonical stream)`: the body rewritten by the lexer ([`json_lex`], body mode:
/// line feeds and carriage returns between tokens are whitespace) and the document's tree over it
/// from position `0`; the public cell is the first reveal cell ([`json_reveals`], `0` for none) and
/// the second return what each reveal tells a verifier.
pub fn append_response_json(
    arena: &mut Vec<u64>,
    pt: u64,
    http: &[u8],
    reveals: &[JsonRevealSpec],
) -> Result<(ResponsePart, Vec<JsonReveal>), SemVmError> {
    let mut cells = Cells(arena);
    let fr = framing(http)?;
    let ra = cells.alloc(3);
    let adv = cells.alloc(2);
    head(&mut cells, &fr, ra, adv, pt, http.len());
    let canon = json_lex(&fr.body)?;
    let v = Parser { b: &canon }.value(0)?;
    if v.end != canon.len() {
        return bad(format!("the body's document ends at {} of {} canonical bytes", v.end, canon.len()));
    }
    let cb = cells.stream(&canon);
    let node = cells.tree(&v);
    cells.set(adv + 1, node, cb);
    let (pub_cell, told) = json_reveals(&mut cells, &v, &canon, reveals)?;
    Ok((ResponsePart { ra, adv, body: fr.body, length_framed: fr.length_framed, pub_cell, revealed: vec![] }, told))
}

/// Append to the call arena `arena` (two words a cell) the response check's cells for the
/// response direction's plaintext `http`, already laid out as a stream at cell `pt` (the
/// direction's stream base, which `call_body` requires `resp_check`'s plaintext cell to be), with
/// the reveals `reveals` in the book's order: the advice, the public cells, the head and chunk
/// cells, the body and its trees. The two automata's tables are the caller's (cells `0` and
/// `4096`, [`table_rows`]).
pub fn append_response(arena: &mut Vec<u64>, pt: u64, http: &[u8], reveals: &[ResponseReveal<'_>]) -> Result<ResponsePart, SemVmError> {
    let mut cells = Cells(arena);
    let fr = framing(http)?;
    if fr.length_framed {
        return bad("the event-stream check reads a chunked body; this response is framed by Content-Length");
    }
    let body = &fr.body[..];
    let ra = cells.alloc(3);
    let adv = cells.alloc(2 + reveals.len());
    let pub_cell = cells.alloc(reveals.len());
    head(&mut cells, &fr, ra, adv, pt, http.len());

    let evs = events(body)?;
    let mut canon = vec![];
    let mut starts = vec![];
    for e in &evs {
        starts.push(canon.len());
        canon.extend(json_lex(&body[e.data..e.data + e.len])?);
    }
    let parser = Parser { b: &canon };
    let vals: Vec<Val> = starts.iter().map(|&p| parser.value(p)).collect::<Result<_, _>>()?;
    let cb = cells.stream(&canon);
    let list: Vec<u64> = (0..=evs.len()).map(|_| cells.alloc(2)).collect();
    for (i, (e, v)) in evs.iter().zip(&vals).enumerate() {
        let node = cells.tree(v);
        cells.set(list[i], node, list[i + 1]);
        cells.set(list[i] + 1, e.pre as u64, e.len as u64);
    }
    cells.set(adv + 1, list[0], cb);

    let mut revealed = vec![];
    for (i, r) in reveals.iter().enumerate() {
        let i = i as u64;
        match r {
            ResponseReveal::First(path) => {
                let v = vals
                    .iter()
                    .find_map(|e| e.at(&canon, path))
                    .ok_or_else(|| SemVmError::InvalidProgram(format!("reveal {i}: no event has the path")))?;
                let ser = canon[v.start..v.end].to_vec();
                let pv = cells.stream(&ser);
                cells.set(pub_cell + i, pv, ser.len() as u64);
                revealed.push(Revealed::Shown(ser));
            }
            ResponseReveal::Text(path, salt) => {
                let mut escaped = vec![];
                for e in &vals {
                    if let Some(v) = e.at(&canon, path).filter(|v| v.kind == 4) {
                        escaped.extend_from_slice(&canon[v.start + 1..v.end - 1]);
                    }
                }
                let commitment = value_commitment(salt, &escaped);
                let ts = cells.stream(&escaped);
                let sp = cells.stream(salt);
                cells.set(adv + 2 + i, ts, sp);
                let cw = cells.alloc(2);
                let w: [u64; 4] = core::array::from_fn(|k| u64::from_le_bytes(commitment[8 * k..8 * k + 8].try_into().unwrap()));
                cells.set(cw, w[0], w[1]);
                cells.set(cw + 1, w[2], w[3]);
                cells.set(pub_cell + i, cw, 0);
                revealed.push(Revealed::Committed { escaped, commitment });
            }
        }
    }
    Ok(ResponsePart { ra, adv, body: fr.body.clone(), length_framed: false, pub_cell, revealed })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tree_lays_out_nodes_with_spans_and_kinds() {
        let body = br#"{"a":[1,"x"],"b":null}"#;
        let v = Parser { b: body }.value(0).unwrap();
        assert_eq!((v.kind, v.start, v.end), (6, 0, body.len()));
        let a = v.get(body, b"a").unwrap();
        assert_eq!((a.kind, a.items.len()), (5, 2));
        assert_eq!(&body[a.items[1].1.start..a.items[1].1.end], b"\"x\"");
        assert_eq!(v.at(body, &[b"b"]).unwrap().kind, 0);
        assert!(v.at(body, &[b"c"]).is_none());
    }

    #[test]
    fn the_lexer_writes_a_providers_text_canonically() {
        let raw = "{\"type\": \"ping\", \"t\":\"\\u00E9\\/\\ud83d\\ude00\\u0001\"} ".as_bytes();
        assert_eq!(json_lex(raw).unwrap(), "{\"type\":\"ping\",\"t\":\"é/😀\\u0001\"}".as_bytes());
        assert_eq!(json_lex(b" [ 1 , true ]\n").unwrap(), b"[1,true]");
        assert!(json_lex(b"[1 2]").is_err());
        assert!(json_lex(b"[tr ue]").is_err());
        assert!(json_lex(b"\"\\ud83d\"").is_err());
        assert!(json_lex(b"\"a\nb\"").is_err());
    }

    #[test]
    fn events_have_lines_before_their_data() {
        let body = b"event: a\nid: 7\ndata: {\"x\": 1}\n\ndata: 2\n\n";
        let evs = events(body).unwrap();
        assert_eq!(evs.iter().map(|e| (e.pre, e.data, e.len)).collect::<Vec<_>>(), vec![(15, 21, 8), (0, 37, 1)]);
    }
}
