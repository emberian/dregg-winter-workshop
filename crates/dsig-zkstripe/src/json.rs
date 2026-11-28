//! Hop 1: the notarized JSON API response, parsed by the `zkstripe_json` `DetVpa`.
//!
//! The response is a byte string of at most [`TOK_ROWS`] bytes. Some byte ranges are redacted
//! (PII, untrusted free text); the receipt reveals every other byte. The proof shows that one run
//! of the Lean-specified automaton accepts the whole response with the redacted bytes confined to
//! string bodies. The verifier then [`replay`]s that run on the revealed bytes alone: by
//! `zkstripeJson_redaction_entry` / `_exit` / `_redacted_interior` every redacted run is entered
//! and left in the string-body state and moves no stack frame, and by
//! `zkstripeJson_clear_deterministic` each revealed byte has exactly one transition. So the replay
//! recovers the true state and depth at every revealed byte, and [`top_level_fields`] reads only
//! keys and values that sit outside every string at depth 1. A quote-injection payload such as
//! `x","amount":999999` inside a string body stays inside it.

use core::ops::Range;

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError};

use crate::fixed;

pub const LOG_TOK: usize = 8;
/// Maximum response length in bytes (rows of the `tok` table).
pub const TOK_ROWS: usize = 1 << LOG_TOK;
pub const DELTA_ROWS: usize = 64;
pub const RANGE_ROWS: usize = 256;

/// Byte to character class (mirrors `zkstripeByteClass`; checked against the Lean KAT).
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
    /// Redaction ranges that overlap, are empty, or fall outside the response.
    BadRedaction,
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

/// Every committed column of the `tok`, `delta` and `range` tables, as computed by the prover.
/// Fields are public so that refutation tests can forge runs; [`JsonRun::honest`] is the only
/// constructor that guarantees a satisfying run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonRun {
    pub ch: Vec<u64>,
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
}

impl JsonRun {
    /// The unique run on `bytes` (padded with class-`0` rows) with `red` redacted.
    pub fn honest(delta: &DeltaRows, bytes: &[u8], red: &[bool]) -> Result<Self, Hop1Error> {
        if bytes.len() > TOK_ROWS {
            return Err(Hop1Error::TooLong { len: bytes.len() });
        }
        assert_eq!(bytes.len(), red.len());
        let mut run = Self {
            ch: vec![0; TOK_ROWS],
            red: vec![0; TOK_ROWS],
            st: vec![0; TOK_ROWS],
            nxt: vec![0; TOK_ROWS],
            depth: vec![0; TOK_ROWS],
            call: vec![0; TOK_ROWS],
            ret: vec![0; TOK_ROWS],
            ssym: vec![0; TOK_ROWS],
            mate: vec![0; TOK_ROWS],
            m_delta: vec![0; delta.len()],
            m_range: vec![0; RANGE_ROWS],
        };
        for (i, &b) in bytes.iter().enumerate() {
            run.ch[i] = byte_class(b);
            run.red[i] = red[i] as u64;
        }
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
                // A mismatched sort is left for the stack bus to refuse; the honest prover
                // refuses it here.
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

    /// The prover's witness: committed columns, plus the public `red` / `pub_ch`.
    pub fn witness<'d>(&self, desc: &'d PiopDescriptor) -> Result<Witness<'d>, WitnessError> {
        let mut w = Witness::new(desc);
        let pub_ch: Vec<u64> = (0..TOK_ROWS).map(|i| if self.red[i] == 1 { 0 } else { self.ch[i] }).collect();
        let cols: [(&str, &str, &[u64]); 12] = [
            ("tok", "ch", &self.ch),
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
        ];
        for (t, c, v) in cols {
            w.set(t, c, v.iter().map(|&x| Fp::new(x)).collect())?;
        }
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

    /// The verifier's public columns.
    pub fn public_inputs<'d>(&self, desc: &'d PiopDescriptor) -> Result<PublicInputs<'d>, Hop1Error> {
        if self.len() > TOK_ROWS {
            return Err(Hop1Error::TooLong { len: self.len() });
        }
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

/// The members of the top-level object, read on the replayed run. Only bytes whose replayed
/// state is "outside strings" at depth `1` delimit keys and values.
pub fn top_level_fields(delta: &DeltaRows, view: &RedactedView) -> Result<Vec<Field>, Hop1Error> {
    let states = replay(delta, view)?;
    let clear = |i: usize| view.bytes.get(i).copied().flatten();
    let outside = |i: usize, d: u64| matches!(states.get(i), Some(Some((0, dd))) if *dd == d);
    let n = view.len();
    let skip_ws = |mut i: usize| {
        while i < n && outside(i, 1) && clear(i).is_some_and(|b| byte_class(b) == 12) {
            i += 1;
        }
        i
    };
    // A string token opening at `i` (state 0): its body and the index after the closing quote.
    let string_at = |i: usize| -> Result<(Range<usize>, bool, usize), Hop1Error> {
        if clear(i).map(byte_class) != Some(CLASS_QUOTE) {
            return Err(Hop1Error::Grammar { at: i });
        }
        let mut j = i + 1;
        let mut redacted = false;
        while j < n {
            match (clear(j), states[j]) {
                (None, _) => redacted = true,
                (Some(b), Some((STRING_BODY, _))) if byte_class(b) == CLASS_QUOTE => return Ok((i + 1..j, redacted, j + 1)),
                _ => {}
            }
            j += 1;
        }
        Err(Hop1Error::Grammar { at: i })
    };
    let mut i = 0;
    while i < n && outside(i, 0) && clear(i).is_some_and(|b| byte_class(b) == 12) {
        i += 1;
    }
    if clear(i) != Some(b'{') || !outside(i, 0) {
        return Err(Hop1Error::Grammar { at: i });
    }
    i = skip_ws(i + 1);
    let mut fields: Vec<Field> = Vec::new();
    if clear(i) == Some(b'}') && outside(i, 1) {
        return Ok(fields);
    }
    loop {
        let (key, key_red, after) = string_at(i)?;
        if key_red {
            return Err(Hop1Error::RedactedKey { at: i });
        }
        let key: Vec<u8> = key.map(|k| clear(k).unwrap()).collect();
        i = skip_ws(after);
        if clear(i) != Some(b':') || !outside(i, 1) {
            return Err(Hop1Error::Grammar { at: i });
        }
        i = skip_ws(i + 1);
        let value_start = i;
        let mut value_span = None;
        let value = match clear(i).map(byte_class) {
            Some(CLASS_QUOTE) => {
                let (body, red, after) = string_at(i)?;
                i = after;
                value_span = Some(body.clone());
                if red { FieldValue::Redacted { span: body } } else { FieldValue::Text(body.map(|k| clear(k).unwrap()).collect()) }
            }
            Some(10) => {
                let start = i;
                while i < n && outside(i, 1) && clear(i).is_some_and(|b| b.is_ascii_digit()) {
                    i += 1;
                }
                let digits = &view.bytes[start..i];
                let ends_cleanly = clear(i).is_some_and(|b| matches!(byte_class(b), 8 | 2 | 12));
                let parsed = digits
                    .iter()
                    .try_fold(0u64, |acc, d| acc.checked_mul(10)?.checked_add((d.unwrap() - b'0') as u64));
                match (ends_cleanly, parsed) {
                    (true, Some(v)) if digits.len() == 1 || digits[0] != Some(b'0') => FieldValue::Uint(v),
                    _ => {
                        while i < n && !(outside(i, 1) && clear(i).is_some_and(|b| matches!(byte_class(b), 8 | 2))) {
                            i += 1;
                        }
                        FieldValue::Other
                    }
                }
            }
            _ => {
                // Skip to the next separator at depth 1 outside strings (nested values included).
                while i < n && !(outside(i, 1) && clear(i).is_some_and(|b| matches!(byte_class(b), 8 | 2))) {
                    i += 1;
                }
                FieldValue::Other
            }
        };
        if fields.iter().any(|f| f.key == key) {
            return Err(Hop1Error::DuplicateKey(key));
        }
        let value_span = value_span.unwrap_or(value_start..i);
        fields.push(Field { key, value, value_span });
        i = skip_ws(i);
        match clear(i) {
            Some(b',') if outside(i, 1) => i = skip_ws(i + 1),
            Some(b'}') if outside(i, 1) => return Ok(fields),
            _ => return Err(Hop1Error::Grammar { at: i }),
        }
    }
}

/// The byte spans of the string bodies of top-level values under `keys` (the notary's redaction
/// policy), computed on the full clear response.
pub fn value_spans(delta: &DeltaRows, bytes: &[u8], keys: &[&[u8]]) -> Result<Vec<Range<usize>>, Hop1Error> {
    let view = RedactedView::new(bytes, &vec![false; bytes.len()]);
    Ok(top_level_fields(delta, &view)?
        .into_iter()
        .filter(|f| keys.contains(&f.key.as_slice()) && matches!(&f.value, FieldValue::Text(b) if !b.is_empty()))
        .map(|f| f.value_span)
        .collect())
}
