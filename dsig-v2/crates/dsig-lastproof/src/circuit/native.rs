// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar LPROWS04 lowering for SSQBWIR1. The same traversal sizes the circuit,
//! checks a stream witness in bounded space, and emits B1 rows when they fit.
//! Only the 32-word custody layout (or a zero-padded shorter statement) fits
//! the public frame. The full custody schedule exceeds the B1 domain.
//! Inputs follow the Lean emitter: row zero is zero, exports follow the
//! hash region, and reads name earlier values, public words, stream words,
//! transposed columns or permutation outputs. Arbitrary intermediate
//! scratch cells and forward references are outside this input language.
//!
//! Source words are polynomials. B1 encodes the same elements in a tower, but
//! interprets public *bytes* as raw tower words. Bind the two linear forms of
//! each public word to the very same bits. Do not reinterpret a polynomial
//! coefficient, or multiply packed words to implement a bitwise AND.

use super::{Circuit, Gate, PUBLIC, STATEMENT};
use crate::hashing::{Kind, RATE};
use dsig_field::keccak::{PI_SRC, RC12, RHO};
use dsig_solana_wire::field::Ext3 as E;
use dsig_solana_wire::semvm::machine::{from_tower, to_tower};
use dsig_solana_wire::ssqbdec2::{Frame, MAX_K, MIN_K, WiredCircuit, WiredCircuitBuilder as Builder, WiredConfig};
use std::collections::{HashMap, HashSet};

const O: E = E::ZERO;
const I: E = E::ONE;
const ZERO: u32 = Builder::ZERO_WIRE;
const ONE: u32 = Builder::ONE_WIRE;
const Z: E = E([0, 1, 0]);
const Z2: E = E([0, 0, 1]);

fn polynomial(w: u64) -> E {
    E([to_tower(w), 0, 0])
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Size {
    pub permutations: usize,
    pub chi: usize,
    pub xor: usize,
    pub advice: usize,
    pub boolean: usize,
    pub packing: usize,
    pub copies: usize,
    pub compares: usize,
    pub program_rows: usize,
    pub rows: usize,
}

impl Size {
    pub fn k(&self) -> u32 {
        self.rows.next_power_of_two().ilog2().max(MIN_K)
    }

    pub fn config(&self) -> Result<WiredConfig, String> {
        if self.k() > MAX_K {
            return Err(format!("{} native rows require k={}, SSQBWIR1 supports k <= {MAX_K}", self.rows, self.k()));
        }
        Ok(WiredConfig::for_k(self.k()))
    }
}

#[derive(Clone, Copy)]
struct Wire(u32, E);
const NIL: Wire = Wire(ZERO, O);

#[derive(Clone, Copy)]
struct Bit(u32, bool);
type Word = [Bit; 64];
const OFF: Bit = Bit(ZERO, false);
const ON: Bit = Bit(ONE, true);

/// An unpadded row after the 32 public and two constant wires. Each read
/// joins the copy cycle of the named W cell. The selectors are [K,S,qa,qc].
/// `value` supplies W, including advice on input rows. Assertion rows use zero.
pub struct NativeRow {
    pub index: u32,
    pub reads: [u32; 3],
    pub selectors: [E; 4],
    pub value: E,
}

struct Emit<'a> {
    visit: Option<&'a mut dyn FnMut(NativeRow)>,
    size: Size,
    // No storage proportional to the expanded hash trace in size/audit mode.
    builder: Option<Builder>,
    advice: Vec<(u32, E)>,
    check: bool,
    bad: Option<usize>,
}

impl Emit<'_> {
    fn new(cfg: Option<WiredConfig>, check: bool) -> Self {
        Self {
            visit: None,
            size: Size { rows: ONE as usize + 1, ..Size::default() },
            builder: cfg.map(|c| Builder::new(c.k)),
            advice: Vec::new(),
            check,
            bad: None,
        }
    }

    // A B + qa A + qc C + s W + k = 0. Wire numbers depend only on the shape.
    #[inline]
    fn row(&mut self, [a, b, c]: [u32; 3], [k, s, qa, qc]: [E; 4], value: E) -> u32 {
        let r = self.size.rows;
        self.size.rows += 1;
        if let Some(visit) = &mut self.visit {
            visit(NativeRow { index: r as u32, reads: [a, b, c], selectors: [k, s, qa, qc], value });
        }
        if let Some(builder) = &mut self.builder {
            assert_eq!(builder.add_row(a, b, c, k, s, qa, qc) as usize, r);
        }
        r as u32
    }

    fn input(&mut self, x: E) -> Wire {
        let id = self.row([ZERO; 3], [O; 4], x);
        if self.builder.is_some() {
            self.advice.push((id, x));
        }
        self.size.advice += 1;
        Wire(id, x)
    }

    fn bits(&mut self, x: u64) -> Word {
        self.size.boolean += 64;
        std::array::from_fn(|i| {
            let b = x >> i & 1 != 0;
            let w = self.input(E::from_bit(b)).0;
            self.row([w, w, ZERO], [O, O, I, O], O);
            Bit(w, b)
        })
    }

    fn xor(&mut self, a: Bit, c: Bit) -> Bit {
        self.size.xor += 1;
        let v = a.1 ^ c.1;
        Bit(self.row([a.0, ZERO, c.0], [O, I, I, I], E::from_bit(v)), v)
    }

    fn chi(&mut self, x: Bit, y: Bit, z: Bit, rc: bool) -> Bit {
        self.size.chi += 1;
        let v = x.1 ^ (!y.1 & z.1) ^ rc;
        Bit(self.row([z.0, y.0, x.0], [E::from_bit(rc), I, I, I], E::from_bit(v)), v)
    }

    fn permute(&mut self, state: &mut [Word; 25]) {
        self.size.permutations += 1;
        for rc in RC12 {
            let parity: [Word; 5] =
                std::array::from_fn(|x| std::array::from_fn(|u| (1..5).fold(state[x][u], |p, y| self.xor(p, state[x + 5 * y][u]))));
            let d: [Word; 5] = std::array::from_fn(|x| std::array::from_fn(|u| self.xor(parity[(x + 4) % 5][u], parity[(x + 1) % 5][(u + 63) % 64])));
            let rotated: [Word; 25] = std::array::from_fn(|l| {
                let src = PI_SRC[l];
                std::array::from_fn(|u| {
                    let i = (u + 64 - RHO[src] as usize) % 64;
                    self.xor(state[src][i], d[src % 5][i])
                })
            });
            for (l, lane) in state.iter_mut().enumerate() {
                for (u, bit) in lane.iter_mut().enumerate() {
                    let at = |j: usize| rotated[(l + j) % 5 + 5 * (l / 5)][u];
                    *bit = self.chi(at(0), at(1), at(2), l == 0 && rc >> u & 1 != 0);
                }
            }
        }
    }

    fn lin(&mut self, a: Wire, c: Wire, qa: E, qc: E, k: E) -> Wire {
        let v = qa * a.1 ^ qc * c.1 ^ k;
        Wire(self.row([a.0, ZERO, c.0], [k, I, qa, qc], v), v)
    }

    fn equal(&mut self, a: Wire, c: Wire) {
        let r = self.row([a.0, ZERO, c.0], [O, O, I, I], O);
        if self.check && a.1 != c.1 {
            self.bad.get_or_insert(r as usize);
        }
    }

    fn pack(&mut self, bits: &Word, raw: bool) -> Wire {
        // Bit zero has weight one in both bases.
        let mut acc = Wire(bits[0].0, E::from_bit(bits[0].1));
        for (i, &Bit(w, b)) in bits.iter().enumerate().skip(1) {
            let weight = if raw { E([1 << i, 0, 0]) } else { polynomial(1 << i) };
            let v = if b { acc.1 ^ weight } else { acc.1 };
            acc = Wire(self.row([acc.0, ZERO, w], [O, I, I, weight], v), v);
        }
        self.size.packing += 63;
        acc
    }

    fn triple(&mut self, [a, b, c]: [Wire; 3], k: E) -> Wire {
        let lo = self.lin(a, b, I, Z, k);
        self.lin(lo, c, I, Z2, O)
    }

    // A zero-product row needs only a linear combination. With a product
    // there is one C slot, so only a second live addend needs an extra row.
    fn gate(&mut self, [a, b, c, d]: [Wire; 4], k: E, save: bool) -> Wire {
        let (a, b, c, qa) = if a.0 == ZERO || b.0 == ZERO {
            (c, NIL, d, I)
        } else {
            let sum = if d.0 == ZERO {
                c
            } else if c.0 == ZERO {
                d
            } else {
                self.lin(c, d, I, I, O)
            };
            (a, b, sum, O)
        };
        let v = a.1 * b.1 ^ qa * a.1 ^ c.1 ^ k;
        let r = self.row([a.0, b.0, c.0], [k, E::from_bit(save), qa, I], if save { v } else { O });
        if self.check && !save && v != O {
            self.bad.get_or_insert(r as usize);
        }
        if save { Wire(r, v) } else { NIL }
    }
}

// The digit table is absent. Keep the stream endpoints and shared words,
// including unaligned/overlapping triples, by *source address*.
struct Memory<'a> {
    source: &'a Circuit,
    words: &'a [u64],
    bits: HashMap<u32, Word>,
    limbs: HashMap<u32, Wire>,
    values: HashMap<u32, Wire>,
    exports: HashSet<u32>,
}

impl Memory<'_> {
    fn raw(&self, a: u32) -> u64 {
        self.words.get(a as usize).copied().unwrap_or(0)
    }

    fn hashes(&mut self, e: &mut Emit) -> Result<(), String> {
        let h = &self.source.hashing;
        let mut state = [[OFF; 64]; 25];
        for (r, row) in (h.base..).zip(h.schedule()) {
            let first = match row.kind {
                Kind::First => true,
                Kind::Absorb => false,
                _ => continue,
            };
            let taken = 32 * (r - u32::from(!first));
            for (l, lane) in state.iter_mut().enumerate() {
                let block = if l < row.len as usize {
                    let addr = taken + l as u32;
                    let bits = e.bits(self.raw(addr));
                    self.bits.insert(addr, bits);
                    bits
                } else {
                    let tail = if l == row.len as usize { row.kappa } else { 0 } ^ if row.fin && l == RATE - 1 { 1 << 63 } else { 0 };
                    std::array::from_fn(|i| if tail >> i & 1 == 1 { ON } else { OFF })
                };
                if first {
                    *lane = block;
                } else {
                    for (x, y) in lane.iter_mut().zip(block) {
                        if y.0 != ZERO {
                            *x = e.xor(*x, y);
                        }
                    }
                }
            }
            e.permute(&mut state);
            for (l, lane) in state.iter().enumerate() {
                let addr = 32 * (r + 25) + l as u32;
                if e.check && lane.iter().enumerate().any(|(i, b)| b.1 != (self.raw(addr) >> i & 1 != 0)) {
                    return Err(format!("permutation output at word {addr}"));
                }
                self.bits.insert(addr, *lane);
            }
        }
        if let Some((first, _)) = self.source.lanes {
            for j in 0..192 {
                let mut col = [OFF; 64];
                for (u, bit) in col.iter_mut().enumerate() {
                    let a = self.source.streams[0].at[first as usize + 3 * u + j / 64];
                    *bit = self.bits.get(&a).ok_or("lane is not absorbed")?[j % 64];
                }
                self.bits.insert(self.source.streams[4].at[3 * j], col);
            }
        }
        Ok(())
    }

    fn word(&mut self, e: &mut Emit, a: u32) -> Result<Wire, String> {
        if let Some(&v) = self.limbs.get(&a) {
            return Ok(v);
        }
        if let Some(bits) = self.bits.get(&a) {
            let v = e.pack(bits, false);
            self.limbs.insert(a, v);
            return Ok(v);
        }
        if self.exports.contains(&a) {
            let bits = e.bits(self.raw(a));
            let v = e.pack(&bits, false);
            self.limbs.insert(a, v);
            return Ok(v);
        }
        // A word view of a saved K192 value. All three limbs must be
        // range-checked, even if the source only projects one of them.
        let base = a / 32 * 32;
        if a % 32 < 3
            && let Some(&v) = self.values.get(&base)
        {
            let parts = std::array::from_fn(|i| {
                let bits = e.bits(from_tower(v.1.0[i]));
                let w = e.pack(&bits, false);
                self.limbs.insert(base + i as u32, w);
                w
            });
            let packed = e.triple(parts, O);
            e.equal(packed, v);
            return Ok(parts[(a % 32) as usize]);
        }
        Err(format!("undefined word {a}"))
    }

    fn value(&mut self, e: &mut Emit, a: u32) -> Result<Wire, String> {
        if let Some(&w) = self.values.get(&a) {
            return Ok(w);
        }
        let parts = [self.word(e, a)?, self.word(e, a + 1)?, self.word(e, a + 2)?];
        let v = e.triple(parts, O);
        self.values.insert(a, v);
        Ok(v)
    }
}

impl Circuit {
    fn lower(&self, e: &mut Emit, frame: &Frame, words: &[u64]) -> Result<(), String> {
        let h = &self.hashing;
        if self.statement.len() > 32 || h.base < 32 {
            return Err("expected the 32-word public layout".into());
        }
        if self.streams[..4].iter().flat_map(|s| &s.at).any(|a| *a < 3) {
            return Err("stream overlaps the zero value".into());
        }
        // Raw exports must not alias hash state, public constants or gate outputs.
        let exports = &self.streams[2].at;
        if exports.iter().any(|a| *a < 32 * (h.base + h.rows)) {
            return Err("export overlaps the program or hashing".into());
        }
        let mut mem = Memory {
            source: self,
            words,
            bits: HashMap::new(),
            limbs: HashMap::new(),
            values: HashMap::new(),
            exports: exports.iter().copied().collect(),
        };
        mem.hashes(e)?;
        // Zero and the three public basis values. Row zero must agree with zero.
        mem.values.insert(0, NIL);
        for i in 0..3 {
            mem.limbs.insert(i, NIL);
        }
        let z = e.lin(NIL, NIL, O, O, Z);
        let z2 = e.lin(NIL, NIL, O, O, Z2);
        for (i, w) in [Wire(ONE, I), z, z2].into_iter().enumerate() {
            mem.values.insert(32 * (PUBLIC + i) as u32, w);
        }
        let mut statement = [NIL; super::WORDS];
        for (i, bytes) in frame.chunks_exact(8).enumerate() {
            let raw = if let Some(&off) = self.statement.get(i) {
                let a = self.streams[0].at[off as usize];
                let bits = mem.bits.get(&a).ok_or("statement is not absorbed")?;
                let raw = e.pack(bits, true);
                statement[i] = mem.word(e, a)?;
                raw
            } else {
                NIL
            };
            e.equal(raw, Wire(i as u32, E([u64::from_le_bytes(bytes.try_into().unwrap()), 0, 0])));
        }
        for (i, chunk) in statement.chunks_exact(3).enumerate() {
            let base = (32 * (STATEMENT + i)) as u32;
            for (j, &part) in chunk.iter().enumerate() {
                mem.limbs.insert(base + j as u32, part);
            }
            mem.values.insert(base, e.triple(chunk.try_into().unwrap(), O));
        }

        let before = e.size.rows;
        let aux = |s: &Size| s.advice + s.boolean + s.packing;
        let before_aux = aux(&e.size);
        for (r, g) in self.gates.iter().enumerate() {
            if g == &Gate::default() {
                continue;
            }
            let [a, b, c, d] = g.addr;
            let (left, right) = if a == 0 || b == 0 { (NIL, NIL) } else { (mem.value(e, a)?, mem.value(e, b)?) };
            let k = polynomial(g.kappa);
            let w = if g.cp {
                e.size.copies += 1;
                let parts = [mem.word(e, b)?, mem.word(e, c)?, mem.word(e, d)?];
                let t = e.triple(parts, k);
                if left.0 == ZERO && g.sv { t } else { e.gate([left, right, t, NIL], O, g.sv) }
            } else {
                let (u, v) = if g.cm {
                    e.size.compares += 1;
                    (mem.word(e, c)?, mem.word(e, d)?)
                } else {
                    (mem.value(e, c)?, mem.value(e, d)?)
                };
                e.gate([left, right, u, v], k, g.sv)
            };
            if g.sv {
                let addr = (32 * r) as u32;
                if e.check && w.1.0.map(from_tower) != words[32 * r..32 * r + 3] {
                    return Err(format!("native value differs from source row {r}"));
                }
                if let Some(&pinned) = mem.values.get(&addr) {
                    e.equal(w, pinned);
                } else {
                    mem.values.insert(addr, w);
                }
            }
        }
        // Includes the native assembly of triples and projections, excludes
        // advice, Boolean checks and bit-to-word packs. Not a proof size.
        e.size.program_rows = e.size.rows - before - (aux(&e.size) - before_aux);
        if let Some((first, row)) = self.lanes {
            for u in 0..64 {
                let lane = mem.value(e, 32 * (row + u))?;
                let mut parts = [NIL; 3];
                for (i, part) in parts.iter_mut().enumerate() {
                    *part = mem.word(e, self.streams[0].at[(first + 3 * u) as usize + i])?;
                }
                let expected = e.triple(parts, O);
                e.equal(lane, expected);
            }
        }
        match e.bad {
            Some(r) => Err(format!("native constraint {r} failed")),
            None => Ok(()),
        }
    }

    /// Same control flow as materialization. No witness or 4N allocations.
    pub fn native_size(&self) -> Result<Size, String> {
        self.check()?;
        let mut e = Emit::new(None, false);
        self.lower(&mut e, &[0; 256], &[])?;
        Ok(e.size)
    }

    /// Check the translator on the actual streams even when the decider is too
    /// small. Compare every permutation against Hashing::run. This is a host
    /// check only and never yields a proof or a receipt.
    pub fn native_audit(&self, frame: &Frame, streams: &[Vec<u64>]) -> Result<Size, String> {
        self.check()?;
        let mut e = Emit::new(None, true);
        self.lower(&mut e, frame, &self.evaluated_words(streams)?.0)?;
        Ok(e.size)
    }

    /// Stream the full native shape and witness, including above the B1
    /// limit. Consume the result only after success. No padding, sigma table
    /// or proof is allocated. See native_circuit for deployable shapes.
    pub fn native_trace(&self, frame: &Frame, streams: &[Vec<u64>], mut visit: impl FnMut(NativeRow)) -> Result<Size, String> {
        self.check()?;
        let mut e = Emit::new(None, true);
        e.visit = Some(&mut visit);
        self.lower(&mut e, frame, &self.evaluated_words(streams)?.0)?;
        Ok(e.size)
    }

    /// Compile the fixed circuit independently of the private inputs.
    pub fn native_circuit(&self) -> Result<WiredCircuit, String> {
        let cfg = self.native_size()?.config()?;
        let mut e = Emit::new(Some(cfg), false);
        self.lower(&mut e, &[0; 256], &[])?;
        e.builder.unwrap().finish(cfg).map_err(|err| format!("{err:?}"))
    }

    /// Translate private stream words into the four columns, with B1 checking
    /// the full assignment including every sigma edge before returning it.
    pub fn native_instance(&self, frame: &Frame, streams: &[Vec<u64>]) -> Result<(WiredCircuit, Vec<E>), String> {
        let cfg = self.native_size()?.config()?;
        let mut e = Emit::new(Some(cfg), true);
        self.lower(&mut e, frame, &self.evaluated_words(streams)?.0)?;
        let builder = e.builder.unwrap();
        let v = builder.eval_witness(frame, &e.advice);
        let c = builder.finish(cfg).map_err(|err| format!("{err:?}"))?;
        c.check_witness(frame, &v).map_err(|err| format!("{err:?}"))?;
        Ok((c, v))
    }

    /// Keccak-p[1600,12] boundaries, in physical order, after absorb/padding
    /// and before the next block, computed by Hashing::run. This returns witness data, never an attestation.
    pub fn native_boundaries(&self, streams: &[Vec<u64>]) -> Result<Vec<[[u64; 25]; 2]>, String> {
        self.check()?;
        let words = self.placed(streams)?;
        let state = |r: usize| words[32 * r..][..25].try_into().unwrap();
        Ok(self
            .hashing
            .schedule()
            .into_iter()
            .enumerate()
            .filter_map(|(i, row)| {
                let r = self.hashing.base as usize + i;
                matches!(row.kind, Kind::First | Kind::Absorb).then(|| [state(r), state(r + 25)])
            })
            .collect())
    }
}
