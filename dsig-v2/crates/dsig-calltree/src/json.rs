//! Hop 1: the JSON API response, parsed by the `calltree_json` `DetVpa` with in-circuit
//! `TurboSHAKE256` binding for every redacted span.
//!
//! The response is a byte string of at most [`TOK_ROWS`] bytes. Some byte ranges are redacted
//! (PII, untrusted free text); the receipt reveals every other byte and commits to each redacted
//! span with a hiding 32-byte `TurboSHAKE256` [`crate::commit::WordCommitment`]. The proof shows that
//! one run of the Lean-specified automaton accepts the whole response with the redacted bytes
//! confined to string bodies, that every redacted byte's character class matches `bclass`, and
//! that the committed raw bytes in `tok.byte` hash to the signed public commitments
//! (`callTreeJson_sound`, `callTreeJson_commit_sound`). The verifier then [`replay`]s the clear
//! transitions on the revealed bytes alone and [`top_level_fields`] reads only keys and values
//! sitting outside every string at depth 1.

use core::ops::Range;

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError};

use crate::commit::{CommitPublicCols, CommitSpan, CommitWitnessCols, WordSalt, segment_commit};
use crate::fixed;

pub const LOG_TOK: usize = 8;
/// Maximum response length in bytes (rows of the `tok` table).
pub const TOK_ROWS: usize = 1 << LOG_TOK;
pub const DELTA_ROWS: usize = 64;
pub const RANGE_ROWS: usize = 256;
pub const BCLASS_ROWS: usize = 256;

/// Byte to character class (mirrors `callTreeByteClass`; checked against the Lean KAT).
pub fn byte_class(b: u8) -> u64 {
    match b {
        b'{' => 1,
        b'}' => 2,
        b'[' => 3,
        b']' => 4,
        b'"' => 5,
        b'\\' => 6,
        b',' => 8,
        b':' => 9,
        b'0'..=b'9' => 10,
        b'A'..=b'Z' | b'a'..=b'z' => 7,
        b' ' | b'\t' | b'\n' | b'\r' => 12,
        0x21..=0x7e => 11,
        _ => 13,
    }
}

const STRING_BODY: u64 = 1;
const CLASS_QUOTE: u64 = 5;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hop1Error {
    TooLong { len: usize },
    /// Redaction ranges that overlap, are empty, disagree with the view, or fall outside the response.
    BadRedaction,
    /// Redacted spans require more `TurboSHAKE256` blocks than `kblk` has live permutation slots.
    TooManyCommitBlocks,
    /// No transition of the automaton reads this byte in this state (malformed JSON, a redacted
    /// byte outside a string body, a redacted closing quote, an escape crossing a redaction edge).
    NoTransition { at: usize },
    /// Close bracket with no open frame.
    StackUnderflow { at: usize },
    /// The response ends inside a string or with open frames (a truncated body).
    Unterminated { state: u64, depth: u64 },
    /// A redacted run is not entered in the string-body state (verifier replay).
    RedactionOutsideString { at: usize },
    /// The object grammar of [`top_level_fields`] is violated.
    Grammar { at: usize },
    /// A top-level key appears twice: which one a consumer reads is ambiguous.
    DuplicateKey(Vec<u8>),
    /// A top-level key is redacted.
    RedactedKey { at: usize },
    Witness(WitnessError),
}

/// The transition table of the descriptor's `delta` table (rows `[st, ch, red, nxt, call, ret, ssym]`).
pub struct DeltaRows {
    rows: Vec<[u64; 7]>,
}

impl DeltaRows {
    pub fn of(desc: &PiopDescriptor) -> Self {
        let cols: Vec<Vec<u64>> =
            ["st", "ch", "red", "nxt", "call", "ret", "ssym"].iter().map(|c| fixed(desc, "delta", c)).collect();
        let rows = (0..cols[0].len()).map(|k| core::array::from_fn(|c| cols[c][k])).collect();
        Self { rows }
    }

    /// The first row reading `(st, ch, red)`.
    pub fn find(&self, st: u64, ch: u64, red: u64) -> Option<(usize, [u64; 7])> {
        self.rows.iter().enumerate().find(|(_, r)| r[0] == st && r[1] == ch && r[2] == red).map(|(k, r)| (k, *r))
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

/// Redaction mask of a response: `true` at redacted bytes.
pub fn redaction_mask(len: usize, spans: &[Range<usize>]) -> Result<Vec<bool>, Hop1Error> {
    let mut red = vec![false; len];
    for s in spans {
        if s.start >= s.end || s.end > len || red[s.clone()].iter().any(|&r| r) {
            return Err(Hop1Error::BadRedaction);
        }
        red[s.clone()].iter_mut().for_each(|r| *r = true);
    }
    Ok(red)
}

/// Build [`CommitSpan`] entries for `spans` of `bytes` under blinding `salts`.
pub fn commit_spans(bytes: &[u8], spans: &[Range<usize>], salts: &[WordSalt]) -> Result<Vec<CommitSpan>, Hop1Error> {
    if spans.len() != salts.len() {
        return Err(Hop1Error::BadRedaction);
    }
    let _ = redaction_mask(bytes.len(), spans)?;
    Ok(spans
        .iter()
        .zip(salts)
        .map(|(r, salt)| CommitSpan {
            start: r.start,
            len: r.end - r.start,
            commitment: segment_commit(&bytes[r.clone()], salt),
        })
        .collect())
}

/// Every committed column of the `tok`, `delta`, `range`, `bclass`, `kblk`, and `kf` tables,
/// plus the public redaction/commitment layout, as computed by the prover. Fields are public so
/// refutation tests can forge runs; [`JsonRun::honest`] is the only constructor that guarantees a
/// satisfying run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonRun {
    pub ch: Vec<u64>,
    pub byte: Vec<u64>,
    pub red: Vec<u64>,
    pub st: Vec<u64>,
    pub nxt: Vec<u64>,
    pub depth: Vec<u64>,
    pub call: Vec<u64>,
    pub ret: Vec<u64>,
    pub ssym: Vec<u64>,
    pub mate: Vec<u64>,
    pub m_delta: Vec<u64>,
    pub m_range: Vec<u64>,
    pub m_bclass: Vec<u64>,
    pub commit_pub: CommitPublicCols,
    pub commit_wit: CommitWitnessCols,
}

impl JsonRun {
    /// The unique satisfying run on `bytes` (padded with class-`0` rows) with redacted `spans`
    /// committed under blinding `salts`.
    pub fn honest(delta: &DeltaRows, bytes: &[u8], spans: &[Range<usize>], salts: &[WordSalt]) -> Result<Self, Hop1Error> {
        if bytes.len() > TOK_ROWS {
            return Err(Hop1Error::TooLong { len: bytes.len() });
        }
        if spans.len() != salts.len() {
            return Err(Hop1Error::BadRedaction);
        }
        let red_mask = redaction_mask(bytes.len(), spans)?;
        let cspans = commit_spans(bytes, spans, salts)?;
        let mut ch = vec![0u64; TOK_ROWS];
        let mut byte = vec![0u64; TOK_ROWS];
        let mut red = vec![0u64; TOK_ROWS];
        let mut m_bclass = vec![0u64; BCLASS_ROWS];
        for (i, &b) in bytes.iter().enumerate() {
            ch[i] = byte_class(b);
            byte[i] = b as u64;
            red[i] = red_mask[i] as u64;
            if red_mask[i] {
                m_bclass[b as usize] += 1;
            }
        }
        let (commit_pub, commit_wit) =
            CommitWitnessCols::build(TOK_ROWS, &byte, &red, &cspans, salts).ok_or(Hop1Error::TooManyCommitBlocks)?;

        let mut run = Self {
            ch,
            byte,
            red,
            st: vec![0; TOK_ROWS],
            nxt: vec![0; TOK_ROWS],
            depth: vec![0; TOK_ROWS],
            call: vec![0; TOK_ROWS],
            ret: vec![0; TOK_ROWS],
            ssym: vec![0; TOK_ROWS],
            mate: vec![0; TOK_ROWS],
            m_delta: vec![0; delta.len()],
            m_range: vec![0; RANGE_ROWS],
            m_bclass,
            commit_pub,
            commit_wit,
        };
        let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
        for i in 0..TOK_ROWS {
            let (k, row) = delta.find(st, run.ch[i], run.red[i]).ok_or(Hop1Error::NoTransition { at: i })?;
            run.m_delta[k] += 1;
            let [_, _, _, nxt, call, ret, ssym] = row;
            run.st[i] = st;
            run.depth[i] = depth;
            run.nxt[i] = nxt;
            run.call[i] = call;
            run.ret[i] = ret;
            run.ssym[i] = ssym;
            if call == 1 {
                stack.push((i as u64, ssym));
            }
            if ret == 1 {
                let (mate, sort) = stack.pop().ok_or(Hop1Error::StackUnderflow { at: i })?;
                if sort != ssym {
                    return Err(Hop1Error::NoTransition { at: i });
                }
                run.mate[i] = mate;
                run.m_range[i - mate as usize - 1] += 1;
            }
            depth = depth + call - ret;
            st = nxt;
        }
        if (st, depth) != (0, 0) {
            return Err(Hop1Error::Unterminated { state: st, depth });
        }
        Ok(run)
    }

    /// The prover's witness: committed columns plus the public columns of `tok` and `kblk`.
    pub fn witness<'d>(&self, desc: &'d PiopDescriptor) -> Result<Witness<'d>, WitnessError> {
        let mut w = Witness::new(desc);
        let pub_ch: Vec<u64> = (0..TOK_ROWS).map(|i| if self.red[i] == 1 { 0 } else { self.ch[i] }).collect();
        let cols: [(&str, &str, &[u64]); 14] = [
            ("tok", "ch", &self.ch),
            ("tok", "byte", &self.byte),
            ("tok", "red", &self.red),
            ("tok", "pub_ch", &pub_ch),
            ("tok", "st", &self.st),
            ("tok", "nxt", &self.nxt),
            ("tok", "depth", &self.depth),
            ("tok", "call", &self.call),
            ("tok", "ret", &self.ret),
            ("tok", "ssym", &self.ssym),
            ("tok", "mate", &self.mate),
            ("delta", "m", &self.m_delta),
            ("range", "m", &self.m_range),
            ("bclass", "m", &self.m_bclass),
        ];
        for (t, c, v) in cols {
            w.set(t, c, v.iter().map(|&x| Fp::new(x)).collect())?;
        }
        self.commit_pub.write_to("tok", |t, c, v| w.set(t, c, v))?;
        self.commit_wit.write_witness("tok", &mut w)?;
        Ok(w)
    }
}

/// What a stranger sees of a response: its length, which bytes are redacted, and every other byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RedactedView {
    pub bytes: Vec<Option<u8>>,
}

impl RedactedView {
    pub fn new(bytes: &[u8], red: &[bool]) -> Self {
        Self { bytes: bytes.iter().zip(red).map(|(&b, &r)| if r { None } else { Some(b) }).collect() }
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The verifier's public columns, binding every redacted byte span in `self` to its signed
    /// `TurboSHAKE256` [`CommitSpan`].
    pub fn public_inputs<'d>(&self, desc: &'d PiopDescriptor, spans: &[CommitSpan]) -> Result<PublicInputs<'d>, Hop1Error> {
        if self.len() > TOK_ROWS {
            return Err(Hop1Error::TooLong { len: self.len() });
        }
        let mut covered = vec![false; self.len()];
        for sp in spans {
            if sp.len == 0 || sp.start.checked_add(sp.len).is_none_or(|e| e > self.len()) {
                return Err(Hop1Error::BadRedaction);
            }
            for r in sp.start..sp.start + sp.len {
                if covered[r] || self.bytes[r].is_some() {
                    return Err(Hop1Error::BadRedaction);
                }
                covered[r] = true;
            }
        }
        if self.bytes.iter().enumerate().any(|(i, b)| b.is_none() && !covered[i]) {
            return Err(Hop1Error::BadRedaction);
        }
        let commit_pub = CommitPublicCols::build(TOK_ROWS, spans).ok_or(Hop1Error::TooManyCommitBlocks)?;

        let mut red = vec![Fp::ZERO; TOK_ROWS];
        let mut pub_ch = vec![Fp::ZERO; TOK_ROWS];
        for (i, b) in self.bytes.iter().enumerate() {
            match b {
                Some(b) => pub_ch[i] = Fp::new(byte_class(*b)),
                None => red[i] = Fp::ONE,
            }
        }
        let mut p = PublicInputs::new(desc);
        p.set("tok", "red", red).map_err(Hop1Error::Witness)?;
        p.set("tok", "pub_ch", pub_ch).map_err(Hop1Error::Witness)?;
        commit_pub.write_public("tok", &mut p).map_err(Hop1Error::Witness)?;
        Ok(p)
    }
}

/// State and depth before each byte of the view (`None` inside redacted runs), by replaying the
/// clear transitions of `delta`. Fails exactly where no accepting run can exist.
pub fn replay(delta: &DeltaRows, view: &RedactedView) -> Result<Vec<Option<(u64, u64)>>, Hop1Error> {
    let mut out = Vec::with_capacity(view.len());
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for (i, b) in view.bytes.iter().enumerate() {
        let Some(b) = b else {
            if st != STRING_BODY {
                return Err(Hop1Error::RedactionOutsideString { at: i });
            }
            out.push(None);
            continue;
        };
        out.push(Some((st, depth)));
        let (_, [_, _, _, nxt, call, ret, ssym]) =
            delta.find(st, byte_class(*b), 0).ok_or(Hop1Error::NoTransition { at: i })?;
        if call == 1 {
            stack.push(ssym);
        }
        if ret == 1 && stack.pop() != Some(ssym) {
            return Err(Hop1Error::StackUnderflow { at: i });
        }
        depth = depth + call - ret;
        st = nxt;
    }
    if (st, depth) != (0, 0) {
        return Err(Hop1Error::Unterminated { state: st, depth });
    }
    Ok(out)
}

/// A top-level value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldValue {
    /// A string with no redacted byte: its raw body (escapes not decoded).
    Text(Vec<u8>),
    /// A string with at least one redacted byte; `span` is its body.
    Redacted { span: Range<usize> },
    /// A run of decimal digits that fits a `u64`.
    Uint(u64),
    /// Anything else (nested values, signed or fractional numbers, literals).
    Other,
}

/// One top-level member: its key, its value and the byte span of the value (the string body for
/// string values).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub key: Vec<u8>,
    pub value: FieldValue,
    pub value_span: Range<usize>,
}

fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

/// Top-level fields of a JSON object, read using only the replayed state and depth at revealed
/// bytes. Never guesses inside a redacted run and never reads keys or values inside strings.
pub fn top_level_fields(delta: &DeltaRows, view: &RedactedView) -> Result<Vec<Field>, Hop1Error> {
    let trace = replay(delta, view)?;
    let n = view.len();
    let skip_ws = |mut i: usize| {
        while i < n && view.bytes[i].is_some_and(is_ws) {
            i += 1;
        }
        i
    };
    let read_string = |i: usize| -> Result<(Range<usize>, usize, bool), Hop1Error> {
        if i >= n || view.bytes[i] != Some(b'"') {
            return Err(Hop1Error::Grammar { at: i });
        }
        let body_start = i + 1;
        let mut j = body_start;
        let mut redacted = false;
        while j < n {
            match view.bytes[j] {
                None => {
                    redacted = true;
                    j += 1;
                }
                Some(b) => {
                    // Only a quote in state `STRING_BODY` closes the string; an escaped `\"` sits
                    // in state `2` and stays inside it.
                    if byte_class(b) == CLASS_QUOTE && trace[j].is_some_and(|(st, _)| st == STRING_BODY) {
                        return Ok((body_start..j, j + 1, redacted));
                    }
                    j += 1;
                }
            }
        }
        Err(Hop1Error::Grammar { at: i })
    };
    let mut i = skip_ws(0);
    if i >= n || view.bytes[i] != Some(b'{') {
        return Err(Hop1Error::Grammar { at: i });
    }
    i = skip_ws(i + 1);
    let mut fields: Vec<Field> = Vec::new();
    if i < n && view.bytes[i] == Some(b'}') {
        return if skip_ws(i + 1) == n { Ok(fields) } else { Err(Hop1Error::Grammar { at: i + 1 }) };
    }
    loop {
        let (kspan, after_k, k_red) = read_string(i)?;
        if k_red {
            return Err(Hop1Error::RedactedKey { at: kspan.start });
        }
        let key: Vec<u8> = view.bytes[kspan.clone()].iter().map(|b| b.unwrap()).collect();
        if fields.iter().any(|f| f.key == key) {
            return Err(Hop1Error::DuplicateKey(key));
        }
        i = skip_ws(after_k);
        if i >= n || view.bytes[i] != Some(b':') {
            return Err(Hop1Error::Grammar { at: i });
        }
        i = skip_ws(i + 1);
        let (value, value_span, next) = match view.bytes.get(i).copied().flatten() {
            Some(b'"') => {
                let (span, after, red) = read_string(i)?;
                let v = if red {
                    FieldValue::Redacted { span: span.clone() }
                } else {
                    FieldValue::Text(view.bytes[span.clone()].iter().map(|b| b.unwrap()).collect())
                };
                (v, span, after)
            }
            Some(b) if b.is_ascii_digit() => {
                let start = i;
                let mut j = i;
                while j < n && view.bytes[j].is_some_and(|c| c.is_ascii_digit()) {
                    j += 1;
                }
                let stop = j == n || view.bytes[j].is_some_and(|c| matches!(c, b',' | b'}') || is_ws(c));
                if stop {
                    let s: Vec<u8> = view.bytes[start..j].iter().map(|b| b.unwrap()).collect();
                    let val = core::str::from_utf8(&s).ok().and_then(|s| s.parse::<u64>().ok()).map_or(FieldValue::Other, FieldValue::Uint);
                    (val, start..j, j)
                } else {
                    let end = scan_value_end(view, &trace, start)?;
                    (FieldValue::Other, start..end, end)
                }
            }
            Some(_) => {
                let end = scan_value_end(view, &trace, i)?;
                (FieldValue::Other, i..end, end)
            }
            None => return Err(Hop1Error::Grammar { at: i }),
        };
        fields.push(Field { key, value, value_span });
        i = skip_ws(next);
        match view.bytes.get(i).copied().flatten() {
            Some(b',') => i = skip_ws(i + 1),
            Some(b'}') => {
                return if skip_ws(i + 1) == n { Ok(fields) } else { Err(Hop1Error::Grammar { at: i + 1 }) };
            }
            _ => return Err(Hop1Error::Grammar { at: i }),
        }
    }
}

/// End of a non-string top-level value starting at `start`: the first `,` or `}` at depth `1`
/// outside every string.
fn scan_value_end(view: &RedactedView, trace: &[Option<(u64, u64)>], start: usize) -> Result<usize, Hop1Error> {
    let mut j = start;
    while j < view.len() {
        if let (Some(b), Some((0, 1))) = (view.bytes[j], trace[j])
            && matches!(b, b',' | b'}')
        {
            return Ok(j);
        }
        j += 1;
    }
    Err(Hop1Error::Grammar { at: start })
}

/// Value-body byte spans of the named string keys in a clear response (used to choose redaction
/// spans before committing to the transcript).
pub fn value_spans(delta: &DeltaRows, body: &[u8], redact_keys: &[&[u8]]) -> Result<Vec<Range<usize>>, Hop1Error> {
    let view = RedactedView::new(body, &vec![false; body.len()]);
    let fields = top_level_fields(delta, &view)?;
    Ok(fields
        .into_iter()
        .filter(|f| redact_keys.iter().any(|k| *k == f.key.as_slice()) && matches!(f.value, FieldValue::Text(_)))
        .map(|f| f.value_span)
        .filter(|r| !r.is_empty())
        .collect())
}
