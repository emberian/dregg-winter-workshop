//! AND constraints with XOR operands over `GF(2)`, checked on the `dsig-slab` bit table.
//!
//! A circuit is the text `panzk-xorand-emit` prints from Lean (`PanZk.Zkvm.XorAnd`): `inputs`
//! input wires, then rows, row `k` defining wire `out_k = inputs + k` by
//!
//! ```text
//! w(out_k) = A_k(w) B_k(w) + C_k(w)
//! ```
//!
//! for XOR forms `A_k, B_k, C_k` (a constant bit plus wires). `Sat` in Lean is "every row holds";
//! `sha256_xorand_sound` says what it means for the SHA-256 circuit. Every committed value is a
//! bit and every XOR, rotation, shift and copy is a form, so no range check, no bridge and no
//! copy constraint is needed: this is R1CS over `GF(2)` in the shape of BinarySpartan (ePrint
//! 2026/1656) and of Binius64's AND constraints.
//!
//! **The coprocessor** [`XorAndCo`], on one segment holding wire `i` at segment index `i`:
//!
//! 1. *Outer zero-check.* With `a_k = A_k(w)`, `b_k = B_k(w)`, `c_k = C_k(w) + w(out_k)` (bits)
//!    and `tau` drawn after the commitment, `sum_k eq(tau, k) (a_k b_k + c_k) = 0`. A failing row
//!    survives `tau` with probability at most `mu / |E|` (`mu` row variables); the degree-3
//!    sumcheck adds `3 mu / |E|`. It ends at a point `rho` with claimed values `a~(rho)`,
//!    `b~(rho)`, `c~(rho)`.
//! 2. *Inner sumcheck.* The three are linear in the committed bits `m`:
//!    `a~(rho) = sum_k eq(rho, k) a^0_k + sum_x [sum_k eq(rho, k) [x in A_k]] m(x)`, and so on.
//!    With `gamma` drawn after the three values, one degree-2 sumcheck over the segment proves
//!    `a~(rho) + gamma b~(rho) + gamma^2 c~(rho) + K = sum_x W(x) m(x)`, with
//!    `W(x) = sum_k eq(rho, k) ([x in A_k] + gamma [x in B_k] + gamma^2 ([x in C_k] + [x = out_k]))`
//!    and `K` the constants' part. A false value survives `gamma` with probability at most
//!    `2 / |E|`; the sumcheck adds `2 s / |E|` (`s` segment variables). The verifier evaluates
//!    `W~(rho')` from the public rows: one table lookup per wire occurrence and three
//!    multiplications per row. The result is one claim `m~(rho') = v` on the segment.
//!
//! A wire listed twice in one form cancels, in the bit (`x + x = 0`) and in `W` alike.
//!
//! Not proved in Lean: the two sumchecks and the rearrangement of step 2 (argued here); the same
//! gap as the spine's gate and wiring coprocessors. Zero knowledge: none (a plain spine run).

pub mod blake3;
pub mod simd;
pub mod zk;

pub use simd::*;
pub use zk::{XorAndHiddenPayload, XorAndHiddenProof};

use std::sync::OnceLock;

use dsig_binfield::poly::{eq_eval, eq_table};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::hidden::{Algebra, Coprocessor, FieldPayload, HiddenShape, Plain, PublicHeader, Tx};
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

const LABEL: &[u8] = b"panzk-xorand";
const LABEL_OUTER: &[u8] = b"panzk-xorand/outer";
const LABEL_FINALS: &[u8] = b"panzk-xorand/finals";
const LABEL_INNER: &[u8] = b"panzk-xorand/inner";
const LABEL_VALUE: &[u8] = b"panzk-xorand/value";

/// The SHA-256 compression, `PanZk.Zkvm.Sha256XorAnd.shaCircuit` as printed by
/// `panzk-xorand-emit sha256`.
pub const SHA256: &str = include_str!("../artifacts/sha256.xorand");

/// [`SHA256`], parsed once.
pub fn sha256() -> &'static Circuit {
    static C: std::sync::OnceLock<Circuit> = std::sync::OnceLock::new();
    C.get_or_init(|| Circuit::parse(SHA256).expect("the embedded SHA-256 circuit parses"))
}

/// An XOR form: a constant bit plus wires (a wire listed twice cancels).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lin {
    pub c: bool,
    pub ws: Vec<u32>,
}

impl Lin {
    pub const fn zero() -> Self {
        Self { c: false, ws: Vec::new() }
    }

    pub const fn one() -> Self {
        Self { c: true, ws: Vec::new() }
    }

    pub const fn constant(c: bool) -> Self {
        Self { c, ws: Vec::new() }
    }

    pub fn wire(w: u32) -> Self {
        Self { c: false, ws: vec![w] }
    }

    /// XOR of two linear forms over `GF(2)`, cancelling duplicate wire indices so form widths
    /// stay compact across deep ARX rounds.
    pub fn xor(&self, other: &Self) -> Self {
        let mut ws = Vec::with_capacity(self.ws.len() + other.ws.len());
        ws.extend_from_slice(&self.ws);
        ws.extend_from_slice(&other.ws);
        ws.sort_unstable();
        let mut dedup = Vec::with_capacity(ws.len());
        let mut i = 0;
        while i < ws.len() {
            if i + 1 < ws.len() && ws[i] == ws[i + 1] {
                i += 2;
            } else {
                dedup.push(ws[i]);
                i += 1;
            }
        }
        Self { c: self.c ^ other.c, ws: dedup }
    }

    pub fn eval(&self, w: &[bool]) -> bool {
        self.ws.iter().fold(self.c, |acc, &i| acc ^ w[i as usize])
    }
}

/// Append-only builder of ordered XOR-AND circuits (`PanZk.Zkvm.XorAnd.B` over arbitrary bit widths),
/// using the same row checks as [`Circuit::parse`] so every circuit is ordered and
/// receives its canonical `DOMAIN_GATE_TABLE` digest.
pub(crate) struct CircuitBuilder {
    inputs: usize,
    rows: Vec<Row>,
}

impl CircuitBuilder {
    pub(crate) fn new(inputs: usize) -> Self {
        Self { inputs, rows: Vec::new() }
    }

    #[cfg(test)]
    pub(crate) fn input_bits(&self, offset: usize, len: usize) -> Vec<Lin> {
        assert!(offset + len <= self.inputs);
        (0..len).map(|i| Lin::wire((offset + i) as u32)).collect()
    }

    pub(crate) fn input_word32(&self, word_idx: usize) -> [Lin; 32] {
        assert!((word_idx + 1) * 32 <= self.inputs);
        core::array::from_fn(|j| Lin::wire((32 * word_idx + j) as u32))
    }

    /// Emit `w(out) = A(w) * B(w) + C(w)` for the next wire `out = inputs + rows.len()`.
    pub(crate) fn emit(&mut self, a: Lin, b: Lin, c: Lin) -> Lin {
        let out = (self.inputs + self.rows.len()) as u32;
        self.rows.push(Row { out, a, b, c });
        Lin::wire(out)
    }

    /// Materialize an XOR form `x` into a single committed wire (`out = 0 * 0 + x`).
    pub(crate) fn pin_form(&mut self, x: Lin) -> Lin {
        self.emit(Lin::zero(), Lin::zero(), x)
    }

    /// `n`-bit wrapping addition `z = (x + y) mod 2^n` in `n` rows with uncommitted carries
    /// (`PanZk.Zkvm.XorAnd.addW` generalized to `n` bits):
    /// * `z_0 = 0 * 0 + x_0 + y_0` (`cin_0 = 0`),
    /// * `z_{i+1} = (y_i + z_i)(x_i + z_i) + x_{i+1} + y_{i+1} + x_i + y_i + z_i`
    ///   since `cin_{i+1} = maj(x_i, y_i, cin_i) = cin_i + (x_i + cin_i)(y_i + cin_i)` with
    ///   `cin_i = x_i + y_i + z_i`.
    pub(crate) fn add_bits(&mut self, x: &[Lin], y: &[Lin]) -> Vec<Lin> {
        assert_eq!(x.len(), y.len());
        let n = x.len();
        if n == 0 {
            return Vec::new();
        }
        let mut z = Vec::with_capacity(n);
        let z0 = self.emit(Lin::zero(), Lin::zero(), x[0].xor(&y[0]));
        z.push(z0);
        for i in 0..n - 1 {
            let cin_i = x[i].xor(&y[i]).xor(&z[i]);
            let a = y[i].xor(&z[i]);
            let b = x[i].xor(&z[i]);
            let c = x[i + 1].xor(&y[i + 1]).xor(&cin_i);
            z.push(self.emit(a, b, c));
        }
        z
    }

    pub(crate) fn add32(&mut self, x: &[Lin; 32], y: &[Lin; 32]) -> [Lin; 32] {
        self.add_bits(x, y).try_into().expect("32 sum bits")
    }

    /// Finish an ordered circuit under the builder's original newline-terminated encoding.
    pub(crate) fn finish(self, outputs: Vec<Lin>) -> Circuit {
        Circuit::from_rows_with_terminator(self.inputs, self.rows, outputs, true).expect("ordered XOR-AND circuit")
    }
}

pub(crate) fn const_word32(v: u32) -> [Lin; 32] {
    core::array::from_fn(|j| Lin::constant(((v >> j) & 1) == 1))
}

pub(crate) fn xor_word32(a: &[Lin; 32], b: &[Lin; 32]) -> [Lin; 32] {
    core::array::from_fn(|j| a[j].xor(&b[j]))
}

pub(crate) fn rotr_word32(x: &[Lin; 32], r: usize) -> [Lin; 32] {
    assert!(r < 32);
    core::array::from_fn(|j| x[(j + r) % 32].clone())
}

#[cfg(test)]
pub(crate) fn rotl_word32(x: &[Lin; 32], r: usize) -> [Lin; 32] {
    assert!(r > 0 && r < 32);
    rotr_word32(x, 32 - r)
}

/// Lines of gate text formatted per piece in [`Circuit::canonical_digest`].
const GATE_TEXT_PIECE_LINES: usize = 2048;

/// `"00" "01" .. "99"`.
const DECIMAL_PAIRS: [u8; 200] = {
    let mut t = [0u8; 200];
    let mut i = 0;
    while i < 100 {
        t[2 * i] = b'0' + (i / 10) as u8;
        t[2 * i + 1] = b'0' + (i % 10) as u8;
        i += 1;
    }
    t
};

/// Append the decimal digits of `v`.
#[inline]
fn push_decimal(buf: &mut Vec<u8>, mut v: u32) {
    let mut tmp = [0u8; 10];
    let mut i = tmp.len();
    while v >= 100 {
        let d = 2 * (v % 100) as usize;
        v /= 100;
        i -= 2;
        tmp[i..i + 2].copy_from_slice(&DECIMAL_PAIRS[d..d + 2]);
    }
    if v >= 10 {
        let d = 2 * v as usize;
        i -= 2;
        tmp[i..i + 2].copy_from_slice(&DECIMAL_PAIRS[d..d + 2]);
    } else {
        i -= 1;
        tmp[i] = b'0' + v as u8;
    }
    buf.extend_from_slice(&tmp[i..]);
}

/// Append a form's text: its constant bit, then ` w` per wire.
fn push_lin_text(buf: &mut Vec<u8>, l: &Lin) {
    buf.push(if l.c { b'1' } else { b'0' });
    for &w in &l.ws {
        buf.push(b' ');
        push_decimal(buf, w);
    }
}

/// `w(out) = A(w) B(w) + C(w)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub out: u32,
    pub a: Lin,
    pub b: Lin,
    pub c: Lin,
}

impl Row {
    fn check(&self, inputs: usize, k: usize) -> Result<(), XorAndError> {
        let me = inputs + k;
        let below = |f: &Lin| f.ws.iter().all(|&i| (i as usize) < me);
        if self.out as usize != me || !below(&self.a) || !below(&self.b) || !below(&self.c) {
            return Err(XorAndError::Shape { row: k });
        }
        Ok(())
    }

    pub fn holds(&self, w: &[bool]) -> bool {
        w[self.out as usize] == ((self.a.eval(w) & self.b.eval(w)) ^ self.c.eval(w))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum XorAndError {
    /// The circuit text is malformed at line `line`.
    Parse { line: usize, what: &'static str },
    /// Row `row` does not define wire `inputs + row`, or reads a wire at or above it.
    Shape { row: usize },
    /// The segment is missing or has the wrong number of variables.
    Segment,
    /// The proof has the wrong number of rounds or round values.
    ProofShape,
    /// The outer sumcheck's final value is not `eq(tau, rho) (a b + c)` at the claimed values.
    Outer,
    /// The inner sumcheck's final value is not `W~(rho') m~(rho')`.
    Inner,
}

/// A parsed circuit.
#[derive(Clone, Debug)]
pub struct Circuit {
    inputs: usize,
    rows: Vec<Row>,
    outputs: Vec<Lin>,
    digest: OnceLock<[u8; 32]>,
    trailing_newline: bool,
}

impl PartialEq for Circuit {
    fn eq(&self, other: &Self) -> bool {
        self.inputs == other.inputs && self.rows == other.rows && self.outputs == other.outputs
            && self.digest() == other.digest()
    }
}
impl Eq for Circuit {}

fn parse_lin(s: &str, line: usize) -> Result<Lin, XorAndError> {
    let err = |what| XorAndError::Parse { line, what };
    let mut it = s.split_whitespace();
    let c = match it.next() {
        Some("0") => false,
        Some("1") => true,
        _ => return Err(err("form constant")),
    };
    let ws = it.map(|t| t.parse::<u32>().map_err(|_| err("wire"))).collect::<Result<_, _>>()?;
    Ok(Lin { c, ws })
}

impl Circuit {
    /// Construct an ordered circuit directly from rows, hashing the canonical text without a
    /// trailing newline. This produces the same circuit as parsing that text.
    pub fn from_rows(inputs: usize, rows: Vec<Row>, outputs: Vec<Lin>) -> Result<Self, XorAndError> {
        Self::from_rows_with_terminator(inputs, rows, outputs, false)
    }

    fn from_rows_with_terminator(inputs: usize, rows: Vec<Row>, outputs: Vec<Lin>, newline: bool) -> Result<Self, XorAndError> {
        let wires = inputs.checked_add(rows.len()).filter(|&n| n <= 1 << 30)
            .ok_or(XorAndError::Parse { line: 0, what: "counts" })?;
        let bad_row = dsig_field::par::fold_range(
            rows.len(),
            1 << 14,
            || None,
            |bad: Option<usize>, k| bad.or_else(|| rows[k].check(inputs, k).err().map(|_| k)),
            |x, y| x.or(y),
        );
        if let Some(row) = bad_row {
            return Err(XorAndError::Shape { row });
        }
        for (j, out) in outputs.iter().enumerate() {
            if out.ws.iter().any(|&w| w as usize >= wires) {
                return Err(XorAndError::Parse { line: rows.len() + 1 + j, what: "output wire" });
            }
        }
        Ok(Self { inputs, rows, outputs, digest: OnceLock::new(), trailing_newline: newline })
    }

    /// The circuit's identity in every transcript: the TurboSHAKE digest of its gate text, computed
    /// once. Backends consuming typed rows directly need never serialize those rows merely to
    /// construct a temporary circuit; a caller about to prove or verify may warm it on another
    /// thread.
    pub fn digest(&self) -> &[u8; 32] {
        self.digest.get_or_init(|| self.canonical_digest())
    }

    /// The TurboSHAKE digest of the circuit's text encoding (the bytes [`Circuit::parse`] reads),
    /// streamed into the sponge without materializing the text: pieces of lines are formatted in
    /// parallel while the previous batch is absorbed in order.
    fn canonical_digest(&self) -> [u8; 32] {
        let mut sponge = dsig_field::keccak::Sponge::new(12);
        sponge.absorb(
            format!("xorand inputs {} rows {} outputs {}", self.inputs, self.rows.len(), self.outputs.len()).as_bytes(),
        );
        let lines = self.rows.len() + self.outputs.len();
        let pieces = lines.div_ceil(GATE_TEXT_PIECE_LINES);
        let batch = 2 * dsig_field::par::threads();
        let format_batch = |first: usize| -> Vec<Vec<u8>> {
            let n = batch.min(pieces - first);
            dsig_field::par::map_range(n, 1, |k| self.gate_text_piece(first + k))
        };
        let mut pending = if pieces == 0 { Vec::new() } else { format_batch(0) };
        let mut next = pending.len();
        while !pending.is_empty() {
            let (_, formatted) = dsig_field::par::join(
                || pending.iter().for_each(|piece| {
                    sponge.absorb(piece);
                }),
                || if next < pieces { format_batch(next) } else { Vec::new() },
            );
            next += formatted.len();
            pending = formatted;
        }
        if self.trailing_newline {
            sponge.absorb(b"\n");
        }
        let mut digest = [0u8; 32];
        sponge.finalize_into(dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        digest
    }

    /// Text of lines `GATE_TEXT_PIECE_LINES * piece ..` (rows, then outputs), each preceded by `\n`.
    fn gate_text_piece(&self, piece: usize) -> Vec<u8> {
        let lo = piece * GATE_TEXT_PIECE_LINES;
        let hi = (lo + GATE_TEXT_PIECE_LINES).min(self.rows.len() + self.outputs.len());
        let mut buf = Vec::with_capacity(64 * (hi - lo));
        for line in lo..hi {
            buf.push(b'\n');
            match self.rows.get(line) {
                Some(r) => {
                    push_decimal(&mut buf, r.out);
                    buf.extend_from_slice(b" | ");
                    push_lin_text(&mut buf, &r.a);
                    buf.extend_from_slice(b" | ");
                    push_lin_text(&mut buf, &r.b);
                    buf.extend_from_slice(b" | ");
                    push_lin_text(&mut buf, &r.c);
                }
                None => push_lin_text(&mut buf, &self.outputs[line - self.rows.len()]),
            }
        }
        buf
    }

    fn digest_text(text: &str) -> [u8; 32] {
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(text.as_bytes(), dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        digest
    }

    /// Parse `xorand inputs I rows R outputs O`, `R` lines `OUT | A | B | C`, `O` lines of forms.
    /// Row `k` must define wire `I + k` and read only wires below it; an output form may read
    /// any wire.
    pub fn parse(text: &str) -> Result<Self, XorAndError> {
        let err = |line, what| XorAndError::Parse { line, what };
        let mut lines = text.lines();
        let header: Vec<&str> = lines.next().ok_or(err(0, "empty"))?.split_whitespace().collect();
        let num = |s: &str| s.parse::<usize>().map_err(|_| err(0, "number"));
        let (inputs, n, o) = match header.as_slice() {
            ["xorand", "inputs", i, "rows", r, "outputs", o] => (num(i)?, num(r)?, num(o)?),
            _ => return Err(err(0, "header")),
        };
        // Every row and output is a line of the text, so a count above the number of lines is
        // refused before anything is allocated for it.
        let lines_left = text.bytes().filter(|&b| b == b'\n').count() + 1;
        if inputs.checked_add(n).is_none_or(|w| w > 1 << 30) || n.checked_add(o).is_none_or(|l| l > lines_left) {
            return Err(err(0, "counts"));
        }
        let mut rows = Vec::with_capacity(n);
        for k in 0..n {
            let l = k + 1;
            let parts: Vec<&str> = lines.next().ok_or(err(l, "missing row"))?.split('|').collect();
            let [out, a, b, c] = parts.as_slice() else { return Err(err(l, "four fields")) };
            let out = out.trim().parse::<u32>().map_err(|_| err(l, "out"))?;
            let row = Row { out, a: parse_lin(a, l)?, b: parse_lin(b, l)?, c: parse_lin(c, l)? };
            row.check(inputs, k)?;
            rows.push(row);
        }
        let mut outputs = Vec::with_capacity(o);
        for j in 0..o {
            let l = n + 1 + j;
            let f = parse_lin(lines.next().ok_or(err(l, "missing output"))?, l)?;
            if f.ws.iter().any(|&i| i as usize >= inputs + n) {
                return Err(err(l, "output wire"));
            }
            outputs.push(f);
        }
        if lines.any(|l| !l.trim().is_empty()) {
            return Err(err(n + o + 1, "trailing lines"));
        }
        let digest = Self::digest_text(text);
        Ok(Self { inputs, rows, outputs, digest: OnceLock::from(digest), trailing_newline: text.ends_with('\n') })
    }

    pub fn inputs(&self) -> usize {
        self.inputs
    }

    /// The input count, rows and output forms, for a pass that rewrites the circuit in place.
    pub fn into_parts(self) -> (usize, Vec<Row>, Vec<Lin>) {
        (self.inputs, self.rows, self.outputs)
    }

    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    pub fn outputs(&self) -> &[Lin] {
        &self.outputs
    }

    /// Committed wires: the inputs and one per row.
    pub fn wires(&self) -> usize {
        self.inputs + self.rows.len()
    }

    /// Row variables of the outer zero-check.
    pub fn row_vars(&self) -> usize {
        self.rows.len().max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// Variables of the segment that holds the wires.
    pub fn segment_vars(&self) -> usize {
        self.wires().next_power_of_two().trailing_zeros() as usize
    }

    /// The wire an output form names, if it is a single wire with constant `0`.
    pub fn output_wire(&self, j: usize) -> Option<usize> {
        match self.outputs[j] {
            Lin { c: false, ref ws } if ws.len() == 1 => Some(ws[0] as usize),
            _ => None,
        }
    }

    /// Every wire on the inputs `pin`, each row evaluated from the wires below it. This is the
    /// honest assignment, and `Row::holds` on every row.
    pub fn eval(&self, pin: &[bool]) -> Vec<bool> {
        assert_eq!(pin.len(), self.inputs, "one bit per input wire");
        let mut w = pin.to_vec();
        w.reserve(self.rows.len());
        for r in &self.rows {
            let v = (r.a.eval(&w) & r.b.eval(&w)) ^ r.c.eval(&w);
            w.push(v);
        }
        w
    }

    /// Whether `w`, one bit per wire, satisfies every row (Lean `Sat`). An assignment of
    /// another length is not one of this circuit and does not.
    pub fn sat(&self, w: &[bool]) -> bool {
        w.len() == self.wires() && self.rows.iter().all(|r| r.holds(w))
    }

    /// The output forms on `w`, one bit per wire.
    pub fn output_bits(&self, w: &[bool]) -> Vec<bool> {
        assert_eq!(w.len(), self.wires(), "one value per wire");
        self.outputs.iter().map(|f| f.eval(w)).collect()
    }
}

/// The input wires of [`SHA256`]: `H_in` word `i` bit `j` at `32 i + j`, then block word `i`
/// (big-endian, FIPS 180-4 §5.2.1) bit `j` at `256 + 32 i + j`; bit `j` is the coefficient of
/// `2^j`.
pub fn sha256_inputs(h_in: &[u32; 8], block: &[u8; 64]) -> Vec<bool> {
    sha256_inputs_words(h_in, &core::array::from_fn(|t| u32::from_be_bytes(block[4 * t..4 * t + 4].try_into().unwrap())))
}

/// [`sha256_inputs`] from the block's message words `W_0 .. W_15`.
pub fn sha256_inputs_words(h_in: &[u32; 8], m: &[u32; 16]) -> Vec<bool> {
    h_in.iter().chain(m).flat_map(|&x| (0..32).map(move |j| (x >> j) & 1 == 1)).collect()
}

/// The input wire of bit `j` of `H_in` word `i` in [`SHA256`].
pub fn sha256_hin_wire(i: usize, j: usize) -> usize {
    assert!(i < 8 && j < 32);
    32 * i + j
}

/// The input wire of bit `j` of message word `W_t` (`t < 16`) in [`SHA256`].
pub fn sha256_block_wire(t: usize, j: usize) -> usize {
    assert!(t < 16 && j < 32);
    256 + 32 * t + j
}

/// The eight words of `H_out` from the 256 output bits of [`SHA256`].
pub fn sha256_output_words(bits: &[bool]) -> [u32; 8] {
    assert_eq!(bits.len(), 256, "256 output bits");
    core::array::from_fn(|i| (0..32).fold(0u32, |acc, j| acc | ((bits[32 * i + j] as u32) << j)))
}

/// Which of the verifier's two final checks to skip. Only teeth use anything but `None`: each
/// variant is a verifier with exactly one check removed, to show that check is what rejects.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Skip {
    None,
    Outer,
    Inner,
}

/// The circuit on one segment of the spine: wire `i` at segment index `i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorAndCo<'a> {
    pub circuit: &'a Circuit,
    pub seg: SegId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorAndProof {
    pub outer: Vec<Vec<BinExt>>,
    /// `a~(rho), b~(rho), c~(rho)`.
    pub finals: [BinExt; 3],
    pub inner: Vec<Vec<BinExt>>,
    /// `m~(rho')` on the segment.
    pub value: BinExt,
}

impl XorAndProof {
    pub fn byte_len(&self) -> usize {
        let n: usize = self.outer.iter().chain(&self.inner).map(Vec::len).sum();
        dsig_binfield::BIN_EXT_BYTES * (n + 4)
    }
}

impl<'a> XorAndCo<'a> {
    /// The coprocessor on the segment `name`, which must have [`Circuit::segment_vars`] variables.
    pub fn new(layout: &Layout, name: &str, circuit: &'a Circuit) -> Result<Self, XorAndError> {
        match layout.id(name) {
            Some(seg) if layout.segment(seg).vars == circuit.segment_vars() => Ok(Self { circuit, seg }),
            _ => Err(XorAndError::Segment),
        }
    }

    /// Table position of wire `i`.
    pub fn position(&self, layout: &Layout, i: usize) -> usize {
        assert!(i < self.circuit.wires(), "a wire of the circuit");
        layout.position(self.seg, i)
    }

    /// Write the wires `w` into `words` (the whole table); the segment past the wires is zero.
    pub fn fill(&self, layout: &Layout, w: &[bool], words: &mut [u64]) {
        assert_eq!(w.len(), self.circuit.wires(), "one value per wire");
        for i in 0..1usize << self.circuit.segment_vars() {
            let p = layout.position(self.seg, i);
            let b = w.get(i).copied().unwrap_or(false);
            words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((b as u64) << (p % 64));
        }
    }

    fn bind_header(&self, layout: &Layout, h: &mut PublicHeader<'_>) -> Result<Vec<BinExt>, XorAndError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.circuit.segment_vars()) {
            return Err(XorAndError::Segment);
        }
        h.absorb_digest32(LABEL, self.circuit.digest());
        h.absorb_word(LABEL, self.seg.0 as u64);
        Ok(h.draw_challenges(self.circuit.row_vars()))
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, XorAndError> {
        self.bind_header(layout, &mut PublicHeader::new(t))
    }

    /// The constants' part `K = sum_k eq(rho, k) (a^0_k + gamma b^0_k + gamma^2 c^0_k)`.
    fn constants(&self, e: &[BinExt], gamma: BinExt) -> BinExt {
        let g2 = gamma * gamma;
        self.circuit.rows.iter().zip(e).fold(BinExt::ZERO, |acc, (r, &ek)| {
            let mut s = BinExt::ZERO;
            if r.a.c {
                s += BinExt::ONE;
            }
            if r.b.c {
                s += gamma;
            }
            if r.c.c {
                s += g2;
            }
            acc + ek * s
        })
    }

    /// `K = sum_k eq(rho, k) (a^0_k + gamma b^0_k + gamma^2 c^0_k)` and the weights `W` on the
    /// segment, from `e = eq(rho, .)`, partitioned over disjoint wire ranges so workers scatter
    /// without shared writes and skip rows whose output lies below their range.
    fn weights(&self, e: &[BinExt], gamma: BinExt) -> (BinExt, Vec<BinExt>) {
        const WEIGHT_RANGES: usize = 8;
        let k = self.constants(e, gamma);
        let used = self.circuit.wires();
        let inputs = self.circuit.inputs;
        let ranges = dsig_field::par::threads().clamp(1, WEIGHT_RANGES);
        let span = used.div_ceil(ranges).max(1);
        let parts: Vec<Vec<BinExt>> = dsig_field::par::map_range(ranges, 1, |p| {
            let lo = (p * span).min(used);
            let hi = ((p + 1) * span).min(used);
            if lo >= hi {
                return Vec::new();
            }
            let mut acc = vec![[BinExt::ZERO; 3]; hi - lo];
            let first = lo.saturating_sub(inputs).min(self.circuit.rows.len());
            for (r, &ek) in self.circuit.rows[first..].iter().zip(&e[first..]) {
                for (slot, l) in [&r.a, &r.b, &r.c].into_iter().enumerate() {
                    for &i in &l.ws {
                        let i = i as usize;
                        if (lo..hi).contains(&i) {
                            acc[i - lo][slot] += ek;
                        }
                    }
                }
                let out = r.out as usize;
                if (lo..hi).contains(&out) {
                    acc[out - lo][2] += ek;
                }
            }
            acc.into_iter().map(|[wa, wb, wc]| wa + gamma * (wb + gamma * wc)).collect()
        });
        let mut w = Vec::with_capacity(1 << self.circuit.segment_vars());
        for part in parts {
            w.extend(part);
        }
        w.resize(1 << self.circuit.segment_vars(), BinExt::ZERO);
        (k, w)
    }

    /// Extract the segment's packed `u64` words directly when aligned.
    fn segment_words(&self, table: &Bits<'_>) -> Vec<u64> {
        let len = 1usize << self.circuit.segment_vars();
        let p0 = table.layout.position(self.seg, 0);
        if p0.is_multiple_of(64) && len.is_multiple_of(64) && p0 + len <= 1 << table.layout.bit_vars() {
            return table.words[p0 / 64..(p0 + len) / 64].to_vec();
        }
        let mut words = vec![0u64; len.div_ceil(64)];
        for i in 0..len {
            words[i / 64] |= (table.bit(table.layout.position(self.seg, i)) as u64) << (i % 64);
        }
        words
    }

    /// `W~(rho')`, from `e = eq(rho, .)` and `f = eq(rho', .)`: per row, the sums of `f` over
    /// each form, weighted by `e_k`, `gamma e_k`, `gamma^2 e_k`.
    fn weight_eval(&self, e: &[BinExt], f: &[BinExt], gamma: BinExt) -> BinExt {
        const CHUNK: usize = 64;
        let rows = &self.circuit.rows;
        let blocks = rows.len().div_ceil(CHUNK);
        let (sa, sb, sc) = dsig_field::par::fold_range(
            blocks,
            16,
            || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
            |(a, b, c), blk| {
                let lo = blk * CHUNK;
                let hi = (lo + CHUNK).min(rows.len());
                let len = hi - lo;
                let mut sa_buf = [BinExt::ZERO; CHUNK];
                let mut sb_buf = [BinExt::ZERO; CHUNK];
                let mut sc_buf = [BinExt::ZERO; CHUNK];
                for (idx, r) in rows[lo..hi].iter().enumerate() {
                    sa_buf[idx] = r.a.ws.iter().fold(BinExt::ZERO, |acc, &i| acc ^ f[i as usize]);
                    sb_buf[idx] = r.b.ws.iter().fold(BinExt::ZERO, |acc, &i| acc ^ f[i as usize]);
                    sc_buf[idx] = r.c.ws.iter().fold(f[r.out as usize], |acc, &i| acc ^ f[i as usize]);
                }
                let es = &e[lo..hi];
                (
                    a ^ dsig_binfield::ext::dot(es, &sa_buf[..len]),
                    b ^ dsig_binfield::ext::dot(es, &sb_buf[..len]),
                    c ^ dsig_binfield::ext::dot(es, &sc_buf[..len]),
                )
            },
            |(a0, b0, c0), (a1, b1, c1)| (a0 ^ a1, b0 ^ b1, c0 ^ c1),
        );
        sa + gamma * (sb + gamma * sc)
    }
}

/// Evaluate degree-3 round `sum_j e(X) * (a(X) * b(X) ^ c(X))` at nodes `[0, 2, 3]` (`0, X, X+1`)
/// with zero heap allocations and zero field multiplications for line extrapolation.
pub(crate) fn outer_deg3_round(e: &[BinExt], a: &[BinExt], b: &[BinExt], c: &[BinExt]) -> [BinExt; 3] {
    const PAIRS: usize = 1 << 9;
    let pairs = e.len() / 2;
    let blocks = pairs.div_ceil(PAIRS);
    dsig_field::par::fold_range(
        blocks,
        2,
        || [BinExt::ZERO; 3],
        |[mut s0, mut s2, mut s3], blk| {
            let lo = blk * PAIRS;
            let hi = (lo + PAIRS).min(pairs);
            let mut ea0 = [BinExt::ZERO; PAIRS];
            let mut pb0 = [BinExt::ZERO; PAIRS];
            let mut ea2 = [BinExt::ZERO; PAIRS];
            let mut pb2 = [BinExt::ZERO; PAIRS];
            let mut ea3 = [BinExt::ZERO; PAIRS];
            let mut pb3 = [BinExt::ZERO; PAIRS];
            let len = hi - lo;
            for (k, j) in (lo..hi).enumerate() {
                let (e0, e1) = (e[2 * j], e[2 * j + 1]);
                let (a0, a1) = (a[2 * j], a[2 * j + 1]);
                let (b0, b1) = (b[2 * j], b[2 * j + 1]);
                let (c0, c1) = (c[2 * j], c[2 * j + 1]);
                let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);

                // x = 0
                ea0[k] = e0;
                pb0[k] = (a0 * b0) ^ c0;

                // x = 2 (X)
                let e_2 = e0 ^ de.mul_x();
                let a_2 = a0 ^ da.mul_x();
                let b_2 = b0 ^ db.mul_x();
                let c_2 = c0 ^ dc.mul_x();
                ea2[k] = e_2;
                pb2[k] = (a_2 * b_2) ^ c_2;

                // x = 3 (X + 1) = val(X) ^ diff
                let e_3 = e_2 ^ de;
                let a_3 = a_2 ^ da;
                let b_3 = b_2 ^ db;
                let c_3 = c_2 ^ dc;
                ea3[k] = e_3;
                pb3[k] = (a_3 * b_3) ^ c_3;
            }
            s0 ^= dsig_binfield::ext::dot(&ea0[..len], &pb0[..len]);
            s2 ^= dsig_binfield::ext::dot(&ea2[..len], &pb2[..len]);
            s3 ^= dsig_binfield::ext::dot(&ea3[..len], &pb3[..len]);
            [s0, s2, s3]
        },
        |[a0, a2, a3], [b0, b2, b3]| [a0 ^ b0, a2 ^ b2, a3 ^ b3],
    )
}

/// Evaluate `g(X) = s0 + s1 X + s2 X^2 + s3 X^3` at `[0, 2, 3]` (`0, X, X + 1`).
#[inline]
pub(crate) fn eval_deg3_nodes(s0: BinExt, s1: BinExt, s2: BinExt, s3: BinExt) -> Vec<BinExt> {
    // At X (node 2): `s0 ^ X*(s1 ^ X*(s2 ^ X*s3))`
    let g2 = s0 ^ (s1 ^ (s2 ^ s3.mul_x()).mul_x()).mul_x();
    // At X + 1 (node 3): Horner with `v * (X + 1) = v.mul_x() ^ v`
    let mul_x1 = |v: BinExt| v.mul_x() ^ v;
    let g3 = s0 ^ mul_x1(s1 ^ mul_x1(s2 ^ mul_x1(s3)));
    vec![s0, g2, g3]
}

/// Outer degree-3 sumcheck over `eq(tau, .) * (a * b ^ c)` with bit-packed round 0 on `bool`
/// slices, sending every round message through `tx` (transparent or padded).
fn prove_outer_bitpacked_bools_in(
    tau: &[BinExt],
    a: &[bool],
    b: &[bool],
    cc: &[bool],
    label: &[u8],
    tx: &mut Tx<'_>,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, [BinExt; 3]) {
    let vars = tau.len();
    let mut rounds = Vec::with_capacity(vars);
    let mut rho = Vec::with_capacity(vars);
    if vars == 0 {
        return (rounds, rho, [BinExt::from_bit(a[0]), BinExt::from_bit(b[0]), BinExt::from_bit(cc[0])]);
    }
    // Round 0: `e(0, y) = (1 ^ tau[0]) * eq_hi[y]`, `de(y) = eq_hi[y]` — zero field muls in the loop!
    let t0 = BinExt::ONE ^ tau[0];
    let eq_hi = eq_table(&tau[1..]);
    let pairs = eq_hi.len();
    let (u0, u1, u2) = dsig_field::par::fold_range(
        pairs,
        1 << 12,
        || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
        |(mut x0, mut x1, mut x2), j| {
            let (a0, a1) = (a[2 * j], a[2 * j + 1]);
            let (b0, b1) = (b[2 * j], b[2 * j + 1]);
            let (c0, c1) = (cc[2 * j], cc[2 * j + 1]);
            let da = a0 ^ a1;
            let db = b0 ^ b1;
            let p0 = (a0 & b0) ^ c0;
            let p1 = (a0 & db) ^ (da & b0) ^ (c0 ^ c1);
            let p2 = da & db;
            let eh = eq_hi[j];
            if p0 {
                x0 ^= eh;
            }
            if p1 {
                x1 ^= eh;
            }
            if p2 {
                x2 ^= eh;
            }
            (x0, x1, x2)
        },
        |(a0, a1, a2), (b0, b1, b2)| (a0 ^ b0, a1 ^ b1, a2 ^ b2),
    );
    let msg0 = eval_deg3_nodes(t0 * u0, (t0 * u1) ^ u0, (t0 * u2) ^ u1, u2);
    let sent0 = tx.send(label, &msg0);
    let r0 = tx.draw_challenge();
    rounds.push(sent0);
    rho.push(r0);

    let scale0 = t0 ^ r0;
    let mut te = vec![BinExt::ZERO; pairs];
    dsig_field::par::for_each_chunk_mut(&mut te, 1 << 12, |off, chunk| {
        dsig_binfield::ext::scale_slice(scale0, &eq_hi[off..off + chunk.len()], chunk);
    });
    let folded = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let fold_bools = |src: &[bool]| -> Vec<BinExt> {
        dsig_field::par::map_range(pairs, 1 << 12, |j| folded[(src[2 * j] as usize) | ((src[2 * j + 1] as usize) << 1)])
    };
    let (mut ta, mut tb, mut tc) = (fold_bools(a), fold_bools(b), fold_bools(cc));

    for _ in 1..vars {
        let msg = outer_deg3_round(&te, &ta, &tb, &tc);
        let sent = tx.send(label, &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        rho.push(r);
        te = dsig_binfield::poly::fold(&te, r);
        ta = dsig_binfield::poly::fold(&ta, r);
        tb = dsig_binfield::poly::fold(&tb, r);
        tc = dsig_binfield::poly::fold(&tc, r);
    }
    (rounds, rho, [ta[0], tb[0], tc[0]])
}

/// Inner degree-2 sumcheck `sum w(x) * m(x) = target` with bit-packed round 0 on `bool` `m`,
/// sending `[g(0), g(2)]` per round through `tx` (transparent or padded).
fn prove_inner_bitpacked_bools_in(
    mut w: Vec<BinExt>,
    m: &[bool],
    mut claim: BinExt,
    label: &[u8],
    tx: &mut Tx<'_>,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, BinExt) {
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut rho = Vec::with_capacity(vars);
    if vars == 0 {
        return (rounds, rho, BinExt::from_bit(m[0]));
    }
    let pairs = w.len() / 2;
    let (c0, c2) = dsig_field::par::fold_range(
        pairs,
        1 << 12,
        || (BinExt::ZERO, BinExt::ZERO),
        |(mut s0, mut s2), j| {
            let (b0, b1) = (m[2 * j], m[2 * j + 1]);
            if b0 {
                s0 ^= w[2 * j];
            }
            if b0 ^ b1 {
                s2 ^= w[2 * j] ^ w[2 * j + 1];
            }
            (s0, s2)
        },
        |(a0, a2), (b0, b2)| (a0 ^ b0, a2 ^ b2),
    );
    let c1 = claim ^ c2;
    let msg0 = [c0, c0 ^ (c1 ^ c2.mul_x()).mul_x()];
    let sent0 = tx.send(label, &msg0);
    let r0 = tx.draw_challenge();
    claim = c0 ^ (r0 * (c1 ^ (r0 * c2)));
    rounds.push(sent0);
    rho.push(r0);

    let folded = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let tm = dsig_field::par::map_range(pairs, 1 << 12, |j| {
        folded[(m[2 * j] as usize) | ((m[2 * j + 1] as usize) << 1)]
    });
    w = dsig_binfield::poly::fold(&w, r0);
    let val = prove_inner_dense_tail_in(w, tm, claim, vars - 1, label, tx, &mut rounds, &mut rho);
    (rounds, rho, val)
}

/// Dense degree-2 sumcheck tail sending `[g(0), g(2)]` per round through `tx` using SIMD
/// `pair_products_c02`.
#[allow(clippy::too_many_arguments)]
fn prove_inner_dense_tail_in(
    mut w: Vec<BinExt>,
    mut m: Vec<BinExt>,
    mut claim: BinExt,
    remaining: usize,
    label: &[u8],
    tx: &mut Tx<'_>,
    rounds: &mut Vec<Vec<BinExt>>,
    rho: &mut Vec<BinExt>,
) -> BinExt {
    for _ in 0..remaining {
        let [c0, c2] = if w.len() >= 1 << 12 {
            dsig_field::sumcheck::quadratic_message(&w, &m)
        } else {
            dsig_binfield::ext::pair_products_c02(&w, &m)
        };
        let c1 = claim ^ c2;
        let msg = [c0, c0 ^ (c1 ^ c2.mul_x()).mul_x()];
        let sent = tx.send(label, &msg);
        let r = tx.draw_challenge();
        claim = c0 ^ (r * (c1 ^ (r * c2)));
        rounds.push(sent);
        rho.push(r);
        w = dsig_binfield::poly::fold(&w, r);
        m = dsig_binfield::poly::fold(&m, r);
    }
    m[0]
}

/// Dense degree-2 sumcheck tail on a plain transcript (used by [`SimdXorAndCo`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_inner_dense_tail(
    w: Vec<BinExt>,
    m: Vec<BinExt>,
    claim: BinExt,
    remaining: usize,
    label: &[u8],
    t: &mut BinTranscript,
    rounds: &mut Vec<Vec<BinExt>>,
    rho: &mut Vec<BinExt>,
) -> BinExt {
    prove_inner_dense_tail_in(w, m, claim, remaining, label, &mut Tx::plain(t), rounds, rho)
}

impl XorAndProof {
    fn into_payload(self, row_vars: usize, seg_vars: usize) -> Option<XorAndHiddenPayload> {
        if self.outer.len() != row_vars
            || self.inner.len() != seg_vars
            || !self.outer.iter().all(|r| r.len() == 3)
            || !self.inner.iter().all(|r| r.len() == 2)
        {
            return None;
        }
        let mut elems = Vec::with_capacity(3 * row_vars + 3 + 2 * seg_vars + 1);
        for r in self.outer {
            elems.extend_from_slice(&r);
        }
        elems.extend_from_slice(&self.finals);
        for r in self.inner {
            elems.extend_from_slice(&r);
        }
        elems.push(self.value);
        Some(FieldPayload::new(elems))
    }

    fn from_payload(payload: &XorAndHiddenPayload, row_vars: usize, seg_vars: usize) -> Option<Self> {
        let elems = payload.as_slice();
        if elems.len() != 3 * row_vars + 3 + 2 * seg_vars + 1 {
            return None;
        }
        let (outer_flat, rest) = elems.split_at(3 * row_vars);
        let (finals_sl, rest) = rest.split_at(3);
        let (inner_flat, val_sl) = rest.split_at(2 * seg_vars);
        let outer = outer_flat.chunks_exact(3).map(<[BinExt]>::to_vec).collect();
        let finals: [BinExt; 3] = finals_sl.try_into().ok()?;
        let inner = inner_flat.chunks_exact(2).map(<[BinExt]>::to_vec).collect();
        Some(Self { outer, finals, inner, value: val_sl[0] })
    }
}

/// One implementation for the transparent and the hiding mode ([`dsig_slab::hidden::Coprocessor`]).
/// In hiding mode (`ZkSlabProver::run_hidden` / `ZkSlabVerifier::run_hidden`), every round message,
/// the three outer finals, and the segment claim value are padded by mask-bank slots, with zero
/// `b = 1` blinding rows and the single product `a * b` in the outer final check discharged by
/// the hidden product check.
impl Coprocessor for XorAndCo<'_> {
    type Proof = XorAndHiddenPayload;
    type Error = XorAndError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let sends = 3 * self.circuit.row_vars() + 3 + 2 * self.circuit.segment_vars() + 1;
        HiddenShape { sends, products: 1 }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(XorAndHiddenPayload, Vec<Claim>), XorAndError> {
        let tau = tx.bind_public_header(|h| self.bind_header(table.layout, h))?;
        let c = self.circuit;
        let seg = 1usize << c.segment_vars();
        let m_words = self.segment_words(table);
        let m: Vec<bool> = (0..seg).map(|i| ((m_words[i >> 6] >> (i & 63)) & 1) == 1).collect();
        let size = 1usize << c.row_vars();
        let rows = &c.rows;
        const CHUNK: usize = 1 << 12;
        let n_chunks = rows.len().div_ceil(CHUNK);
        let parts: Vec<(Vec<bool>, Vec<bool>, Vec<bool>)> = dsig_field::par::map_range(n_chunks, 1, |ci| {
            let lo = ci * CHUNK;
            let hi = (lo + CHUNK).min(rows.len());
            let n = hi - lo;
            let (mut la, mut lb, mut lc) = (vec![false; n], vec![false; n], vec![false; n]);
            for (idx, r) in rows[lo..hi].iter().enumerate() {
                la[idx] = r.a.eval(&m);
                lb[idx] = r.b.eval(&m);
                lc[idx] = r.c.eval(&m) ^ m[r.out as usize];
            }
            (la, lb, lc)
        });
        let (mut a, mut b, mut cc) = (vec![false; size], vec![false; size], vec![false; size]);
        for (ci, (la, lb, lc)) in parts.into_iter().enumerate() {
            let lo = ci * CHUNK;
            let len = la.len();
            a[lo..lo + len].copy_from_slice(&la);
            b[lo..lo + len].copy_from_slice(&lb);
            cc[lo..lo + len].copy_from_slice(&lc);
        }
        let (proof, claims) = self.prove_vectors_in(table, &m, [a, b, cc], tau, tx)?;
        let payload = proof
            .into_payload(c.row_vars(), c.segment_vars())
            .ok_or(XorAndError::ProofShape)?;
        Ok((payload, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &XorAndHiddenPayload,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, XorAndError> {
        self.verify_in_skipping(layout, proof, a, t, Skip::None)
    }
}

impl CoProver for XorAndCo<'_> {
    type Proof = XorAndProof;
    type Error = XorAndError;

    /// Proves the rows for the wires the table holds; on wires that violate a row the result is
    /// a proof the verifier rejects.
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(XorAndProof, Vec<Claim>), XorAndError> {
        let (payload, claims) = self.prove_in(table, rng, &mut Tx::plain(t))?;
        let proof = XorAndProof::from_payload(&payload, self.circuit.row_vars(), self.circuit.segment_vars())
            .ok_or(XorAndError::ProofShape)?;
        Ok((proof, claims))
    }
}

impl XorAndCo<'_> {
    fn prove_vectors_in(
        &self,
        table: &Bits<'_>,
        m: &[bool],
        [a, b, cc]: [Vec<bool>; 3],
        tau: Vec<BinExt>,
        tx: &mut Tx<'_>,
    ) -> Result<(XorAndProof, Vec<Claim>), XorAndError> {
        let (outer, rho, finals) = prove_outer_bitpacked_bools_in(&tau, &a, &b, &cc, LABEL_OUTER, tx);
        let sent_finals: [BinExt; 3] = tx.send(LABEL_FINALS, &finals).try_into().expect("three finals sent");
        let gamma = tx.draw_challenge();
        let (k_const, w) = self.weights(&eq_table(&rho), gamma);
        let target = finals[0] + gamma * (finals[1] + gamma * finals[2]) + k_const;
        let (inner, rho2, value) = prove_inner_bitpacked_bools_in(w, m, target, LABEL_INNER, tx);
        let sent_value = tx.send(LABEL_VALUE, &[value])[0];
        let claim = (table.layout.lift(self.seg, &rho2), value);
        Ok((XorAndProof { outer, finals: sent_finals, inner, value: sent_value }, vec![claim]))
    }

    /// The prover from the row vectors `a, b, c` it claims, on the table bits `m` of the segment.
    /// The honest prover passes the vectors the table determines. A teeth-only entry point:
    /// passing other vectors is a prover that lies in the outer zero-check.
    #[doc(hidden)]
    pub fn prove_vectors(
        &self,
        table: &Bits<'_>,
        m: &[bool],
        vectors: [Vec<bool>; 3],
        tau: Vec<BinExt>,
        t: &mut BinTranscript,
    ) -> Result<(XorAndProof, Vec<Claim>), XorAndError> {
        self.prove_vectors_in(table, m, vectors, tau, &mut Tx::plain(t))
    }

    /// Draw `tau` as [`CoProver::prove`] does; for teeth that call [`Self::prove_vectors`].
    #[doc(hidden)]
    pub fn bind_prover(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, XorAndError> {
        self.bind(layout, t)
    }

    fn verify_in_skipping<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &XorAndHiddenPayload,
        a: &mut A,
        t: &mut BinTranscript,
        skip: Skip,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, XorAndError> {
        let tau = self.bind_header(layout, &mut PublicHeader::new(t))?;
        let c = self.circuit;
        let rv = c.row_vars();
        let sv = c.segment_vars();
        let elems = proof.as_slice();
        if elems.len() != 3 * rv + 3 + 2 * sv + 1 {
            return Err(XorAndError::ProofShape);
        }
        let (outer_flat, rest) = elems.split_at(3 * rv);
        let (finals_sl, rest) = rest.split_at(3);
        let (inner_flat, val_sl) = rest.split_at(2 * sv);

        let mut rho = Vec::with_capacity(rv);
        let mut reduced = A::V::from(BinExt::ZERO);
        for msg in outer_flat.chunks_exact(3) {
            let m = a.recv(t, LABEL_OUTER, msg);
            let r = t.challenge_ext();
            reduced = a.reduce_round(reduced, &m, 3, r).ok_or(XorAndError::ProofShape)?;
            rho.push(r);
        }

        let fin = a.recv(t, LABEL_FINALS, finals_sl);
        let (va, vb, vc) = (fin[0].clone(), fin[1].clone(), fin[2].clone());
        let ab = a.mul(va.clone(), vb.clone());
        let gate = ab + vc.clone();
        if skip != Skip::Outer && !a.zero(reduced + gate * eq_eval(&tau, &rho)) {
            return Err(XorAndError::Outer);
        }
        let gamma = t.challenge_ext();
        let e = eq_table(&rho);
        let k = self.constants(&e, gamma);
        let g2 = gamma * gamma;
        let target = va + vb * gamma + vc * g2 + A::V::from(k);

        let mut rho2 = Vec::with_capacity(sv);
        let mut reduced2 = target;
        for msg in inner_flat.chunks_exact(2) {
            let m = a.recv(t, LABEL_INNER, msg);
            let r = t.challenge_ext();
            reduced2 = a.reduce_round(reduced2, &m, 2, r).ok_or(XorAndError::ProofShape)?;
            rho2.push(r);
        }

        let value = a.recv(t, LABEL_VALUE, val_sl)[0].clone();
        let w_eval = self.weight_eval(&e, &eq_table(&rho2), gamma);
        if skip != Skip::Inner && !a.zero(reduced2 + value.clone() * w_eval) {
            return Err(XorAndError::Inner);
        }
        Ok(vec![(layout.lift(self.seg, &rho2), value)])
    }

    /// [`CoVerifier::verify`] with the checks of `skip` removed (teeth only).
    #[doc(hidden)]
    pub fn verify_skipping(&self, layout: &Layout, proof: &XorAndProof, t: &mut BinTranscript, skip: Skip) -> Result<Vec<Claim>, XorAndError> {
        let payload = proof
            .clone()
            .into_payload(self.circuit.row_vars(), self.circuit.segment_vars())
            .ok_or(XorAndError::ProofShape)?;
        self.verify_in_skipping(layout, &payload, &mut Plain, t, skip)
    }
}

impl CoVerifier for XorAndCo<'_> {
    type Proof = XorAndProof;
    type Error = XorAndError;

    fn verify(&self, layout: &Layout, proof: &XorAndProof, t: &mut BinTranscript) -> Result<Vec<Claim>, XorAndError> {
        self.verify_skipping(layout, proof, t, Skip::None)
    }
}

#[cfg(test)]
mod digest_tests {
    use super::*;

    /// The gate text exactly as [`Circuit::parse`] reads it, built with `core::fmt`.
    fn reference_text(c: &Circuit) -> String {
        use std::fmt::Write as _;
        let lin = |l: &Lin| {
            let mut s = String::from(if l.c { "1" } else { "0" });
            for &w in &l.ws {
                let _ = write!(s, " {w}");
            }
            s
        };
        let mut text = format!("xorand inputs {} rows {} outputs {}\n", c.inputs, c.rows.len(), c.outputs.len());
        for r in &c.rows {
            let _ = writeln!(text, "{} | {} | {} | {}", r.out, lin(&r.a), lin(&r.b), lin(&r.c));
        }
        for o in &c.outputs {
            let _ = writeln!(text, "{}", lin(o));
        }
        if !c.trailing_newline {
            text.pop();
        }
        text
    }

    #[test]
    fn streamed_digest_equals_text_digest() {
        let sha = sha256();
        let rebuilt = Circuit::from_rows_with_terminator(
            sha.inputs(),
            sha.rows().to_vec(),
            sha.outputs().to_vec(),
            SHA256.ends_with('\n'),
        )
        .unwrap();
        assert_eq!(rebuilt.canonical_digest(), Circuit::digest_text(SHA256));
        assert_eq!(rebuilt.canonical_digest(), *sha.digest());

        for c in [blake3::blake3_compress(), sha] {
            for newline in [false, true] {
                let c = Circuit::from_rows_with_terminator(c.inputs(), c.rows().to_vec(), c.outputs().to_vec(), newline).unwrap();
                assert_eq!(c.canonical_digest(), Circuit::digest_text(&reference_text(&c)));
            }
        }
        let empty = Circuit::from_rows(3, Vec::new(), Vec::new()).unwrap();
        assert_eq!(empty.canonical_digest(), Circuit::digest_text("xorand inputs 3 rows 0 outputs 0"));
        let big = Circuit::from_rows(
            4_000_000_000,
            Vec::new(),
            vec![Lin { c: true, ws: vec![0, 9, 10, 99, 100, 4_294_967_295] }],
        );
        assert!(big.is_err(), "wire count above 2^30 is refused");
        let wide = Circuit::from_rows(
            1 << 30,
            Vec::new(),
            vec![Lin { c: true, ws: vec![0, 9, 10, 99, 100, 1_000_000_000, (1 << 30) - 1] }],
        )
        .unwrap();
        assert_eq!(wide.canonical_digest(), Circuit::digest_text(&reference_text(&wide)));
    }
}
