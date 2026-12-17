//! Circuits authored and proved in Lean (`dsig-v2/lean/Dsig/Sidecar/QuadCircuit.lean`), read from
//! their `QCR1` encoding and compiled onto the prover's [`Template`] layout.
//!
//! The Lean circuit is one copy; [`QCircuit::compile`] lays out `n` copies side by side exactly as
//! the Lean `replicate` does (`replicate_holds`: the batch holds iff every copy holds on its own
//! block), so a batch costs one template. Index maps:
//!
//! * input slot `s` of copy `c` (Lean `shiftIdx`: `s + c (inSize - 1)`, slot 0 shared) goes to
//!   `one_wire + shiftIdx(s)`, where `one_wire` is the commitment's pad boundary;
//! * wire `w >= 1` of an intermediate height in copy `c` goes to `2 + shiftIdx(w)`: the prover keeps
//!   wire 0 for the one (which Lean's wire 0 also is) and wires 1, 2 for the zero-check
//!   accumulators;
//! * the output layer's own wires are not read by anything and `Holds` leaves them free, so only
//!   its zero checks are kept (the prover's output layer is its two accumulators).

use crate::field::PrimeField;
use crate::template::{Template, TemplateBuilder};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QcirError {
    Truncated,
    Magic,
    Modulus,
    Coefficient,
    Shape(&'static str),
}

/// A term `coeff * V[left] * V[right]` (Lean `Term`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term<B: PrimeField> {
    pub left: u32,
    pub right: u32,
    pub coeff: B,
}

/// One GKR layer `j` (Lean height `D - j`): `(out, term)` entries and zero checks over layer `j + 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QLayer<B: PrimeField> {
    pub entries: Vec<(u32, Term<B>)>,
    pub checks: Vec<Vec<Term<B>>>,
}

/// One copy of a Lean-emitted circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QCircuit<B: PrimeField> {
    pub in_size: usize,
    /// Wire counts of GKR layers `0 .. D - 1`.
    pub sizes: Vec<usize>,
    pub layers: Vec<QLayer<B>>,
    pub link_start: usize,
    pub link_count: usize,
    pub pub_bits: Vec<usize>,
}

struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], QcirError> {
        if self.bytes.len() < n {
            return Err(QcirError::Truncated);
        }
        let (a, b) = self.bytes.split_at(n);
        self.bytes = b;
        Ok(a)
    }
    fn u32(&mut self) -> Result<u32, QcirError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn usize(&mut self) -> Result<usize, QcirError> {
        Ok(self.u32()? as usize)
    }
    fn coeff<B: PrimeField>(&mut self, fb: usize) -> Result<B, QcirError> {
        B::read_le(self.take(fb)?).ok_or(QcirError::Coefficient)
    }
    fn term<B: PrimeField>(&mut self, fb: usize) -> Result<Term<B>, QcirError> {
        let left = self.u32()?;
        let right = self.u32()?;
        let coeff = self.coeff(fb)?;
        Ok(Term { left, right, coeff })
    }
}

impl<B: PrimeField> QCircuit<B> {
    /// Parse a `QCR1` circuit over `B`'s prime.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, QcirError> {
        let mut r = Reader { bytes };
        if r.take(4)? != b"QCR1" {
            return Err(QcirError::Magic);
        }
        let fb = r.usize()?;
        if fb != B::BYTES {
            return Err(QcirError::Modulus);
        }
        // The modulus: `q - 1` must be `B`'s `-1`.
        let q = r.take(fb)?;
        let mut neg_one = vec![0u8; fb];
        B::NEG_ONE.write_le(&mut neg_one);
        let mut q_minus_one = q.to_vec();
        for b in q_minus_one.iter_mut() {
            let (v, borrow) = b.overflowing_sub(1);
            *b = v;
            if !borrow {
                break;
            }
        }
        if q_minus_one != neg_one {
            return Err(QcirError::Modulus);
        }
        let depth = r.usize()?;
        let in_size = r.usize()?;
        if depth == 0 || in_size == 0 {
            return Err(QcirError::Shape("empty circuit"));
        }
        let sizes = (0..depth).map(|_| r.usize()).collect::<Result<Vec<_>, _>>()?;
        let mut layers = Vec::with_capacity(depth);
        for j in 0..depth {
            let below = if j + 1 == depth { in_size } else { sizes[j + 1] };
            let in_range = |t: &Term<B>| (t.left as usize) < below && (t.right as usize) < below;
            let n_entries = r.usize()?;
            let mut entries = Vec::with_capacity(n_entries);
            for _ in 0..n_entries {
                let out = r.u32()?;
                let t = r.term::<B>(fb)?;
                if out as usize >= sizes[j] || !in_range(&t) {
                    return Err(QcirError::Shape("entry index out of range"));
                }
                entries.push((out, t));
            }
            let n_checks = r.usize()?;
            let mut checks = Vec::with_capacity(n_checks);
            for _ in 0..n_checks {
                let n_terms = r.usize()?;
                let terms = (0..n_terms).map(|_| r.term::<B>(fb)).collect::<Result<Vec<_>, _>>()?;
                if !terms.iter().all(in_range) {
                    return Err(QcirError::Shape("check index out of range"));
                }
                checks.push(terms);
            }
            layers.push(QLayer { entries, checks });
        }
        let link_start = r.usize()?;
        let link_count = r.usize()?;
        let n_pub = r.usize()?;
        let pub_bits = (0..n_pub).map(|_| r.usize()).collect::<Result<Vec<_>, _>>()?;
        if link_start + link_count > in_size || pub_bits.iter().any(|&s| s >= in_size) {
            return Err(QcirError::Shape("link or public slots out of range"));
        }
        // Wire 0 of every height is the one: exactly the entry `(0, 0, 0, 1)`.
        for (j, l) in layers.iter().enumerate() {
            let ones: Vec<_> = l.entries.iter().filter(|(o, _)| *o == 0).collect();
            let want = Term { left: 0, right: 0, coeff: B::ONE };
            if ones.len() != 1 || ones[0].1 != want {
                return Err(QcirError::Shape(if j == 0 { "output one wire" } else { "one wire" }));
            }
        }
        Ok(Self { in_size, sizes, layers, link_start, link_count, pub_bits })
    }

    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    /// Committed input slots `n` copies use, the shared one included.
    pub fn batch_input_slots(&self, n: usize) -> usize {
        1 + n * (self.in_size - 1)
    }

    /// Input slot of copy `c`'s slot `s` (Lean `shiftIdx`).
    #[inline]
    pub fn shift(&self, stride: usize, c: usize, w: usize) -> usize {
        if w == 0 { 0 } else { w + c * (stride - 1) }
    }

    /// The template of `n` copies, with the input's one at `one_wire` in a `2^log_input` vector.
    /// `standalone` pins every copy's `pubBits` to public values.
    pub fn compile(&self, n: usize, one_wire: usize, log_input: usize, standalone: bool) -> Template<B> {
        assert!(n >= 1);
        assert!(one_wire + self.batch_input_slots(n) <= 1usize << log_input, "input does not fit");
        let d = self.depth();
        let mut tb = TemplateBuilder::<B>::init(d, one_wire, log_input);
        // Height below GKR layer j: input for j = d - 1, else layer j + 1's wires.
        let map_below = |j: usize, c: usize, w: u32| -> u32 {
            if j + 1 == d {
                (one_wire + self.shift(self.in_size, c, w as usize)) as u32
            } else if w == 0 {
                0
            } else {
                (2 + self.shift(self.sizes[j + 1], c, w as usize)) as u32
            }
        };
        for (j, layer) in self.layers.iter().enumerate() {
            for c in 0..n {
                if j > 0 {
                    for &(out, t) in &layer.entries {
                        if out == 0 {
                            continue;
                        }
                        let o = (2 + self.shift(self.sizes[j], c, out as usize)) as u32;
                        tb.raw_entry(j, o, map_below(j, c, t.left), map_below(j, c, t.right), t.coeff);
                    }
                }
                for chk in &layer.checks {
                    tb.raw_check(
                        j,
                        chk.iter().map(|t| (map_below(j, c, t.left), map_below(j, c, t.right), t.coeff)).collect(),
                    );
                }
            }
        }
        if standalone {
            for c in 0..n {
                for &s in &self.pub_bits {
                    tb.record_pub_bit_check((one_wire + self.shift(self.in_size, c, s)) as u32);
                }
            }
        }
        tb.finish()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::fields::Fp25519;
    use crate::template::{build_z_powers, eval_all, make_layer_views};

    fn le32(x: u32) -> [u8; 4] {
        x.to_le_bytes()
    }

    /// A two-layer circuit over 2^255 - 19: input slots 1, 2 are `x`, `y`; height 1 wire 1 is
    /// `x * y`; the output layer checks `wire1 - 6 = 0` and `x * x - 4 = 0`... encoded by hand in
    /// the documented format.
    fn toy() -> Vec<u8> {
        let fb = 32usize;
        let mut q = [0u8; 32];
        q[0] = 0xed;
        for b in q.iter_mut().take(31).skip(1) {
            *b = 0xff;
        }
        q[31] = 0x7f;
        let coeff = |v: Fp25519| {
            let mut b = vec![0u8; fb];
            v.write_le(&mut b);
            b
        };
        let one = coeff(Fp25519::ONE);
        let mut out = b"QCR1".to_vec();
        out.extend(le32(fb as u32));
        out.extend(q);
        out.extend(le32(2)); // depth
        out.extend(le32(3)); // inSize
        out.extend(le32(1)); // layer 0 wires (the one)
        out.extend(le32(2)); // layer 1 wires
        // Layer 0 (output): the one; check over layer 1: wire1 * one - 6 * one * one.
        out.extend(le32(1));
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(&one);
        out.extend(le32(1));
        out.extend(le32(2));
        out.extend(le32(1));
        out.extend(le32(0));
        out.extend(&one);
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(coeff(-Fp25519::from_u64(6)));
        // Layer 1 (reads input): the one, wire 1 = x * y; check over input: x * x - 4.
        out.extend(le32(2));
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(&one);
        out.extend(le32(1));
        out.extend(le32(1));
        out.extend(le32(2));
        out.extend(&one);
        out.extend(le32(1));
        out.extend(le32(2));
        out.extend(le32(1));
        out.extend(le32(1));
        out.extend(&one);
        out.extend(le32(0));
        out.extend(le32(0));
        out.extend(coeff(-Fp25519::from_u64(4)));
        out.extend(le32(1)); // linkStart
        out.extend(le32(2)); // linkCount
        out.extend(le32(0)); // no public bits
        out
    }

    pub(crate) fn toy_bytes() -> Vec<u8> {
        toy()
    }

    #[test]
    fn qcr1_toy_circuit_loads_replicates_and_evaluates() {
        let c = QCircuit::<Fp25519>::from_bytes(&toy()).expect("parse");
        assert_eq!((c.depth(), c.in_size, c.link_start, c.link_count), (2, 3, 1, 2));
        let n = 3;
        let one_wire = 16;
        let tmpl = c.compile(n, one_wire, 6, false);
        let (z1, z2) = build_z_powers(tmpl.num_checks(), Fp25519::from_u64(7), Fp25519::from_u64(11));
        let views = make_layer_views(&tmpl, &z1, &z2, None);
        let mut input = vec![Fp25519::ZERO; 64];
        input[one_wire] = Fp25519::ONE;
        for i in 0..n {
            input[one_wire + c.shift(3, i, 1)] = Fp25519::from_u64(2);
            input[one_wire + c.shift(3, i, 2)] = Fp25519::from_u64(3);
        }
        let vals = eval_all(&views, input.clone());
        assert!(vals[0].iter().all(|v| PrimeField::is_zero(*v)), "every copy holds");
        let mut bad = input;
        bad[one_wire + c.shift(3, 2, 2)] = Fp25519::from_u64(4);
        let vals = eval_all(&views, bad);
        assert!(vals[0].iter().any(|v| !PrimeField::is_zero(*v)), "copy 2 changed");
    }
}
