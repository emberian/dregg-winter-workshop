//! Circuits authored and proved in Lean (`dsig-v2/lean/Dsig/Sidecar/QuadCircuit.lean`), read from
//! their `QCR1` encoding and compiled onto the prover's [`Template`] layout.
//!
//! The Lean circuit is one copy; [`QCircuit::compile`] compiles that copy, and
//! [`Template::stacked`] runs `n` of them in power-of-two blocks as the Lean `stack` lays them out
//! (`stack_holds`: the batch, with every block's slot 0 pinned to one, holds iff every copy holds
//! on its own block). Index maps within a copy:
//!
//! * input slot `s` is input index `s` of the copy's block of `2^clog2(inSize)`; slot 0 is the
//!   copy's one;
//! * wire `w >= 1` of an intermediate height goes to `2 + w`: the prover keeps wire 0 for the one
//!   (which Lean's wire 0 also is) and wires 1, 2 for the zero-check accumulators;
//! * the output layer's own wires are not read by anything and `Holds` leaves them free, so only
//!   its zero checks are kept (the prover's output layer is its two accumulators).

use crate::field::PrimeField;
use crate::template::{Template, TemplateBuilder, clog2};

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
        if !r.bytes.is_empty() {
            return Err(QcirError::Shape("trailing bytes"));
        }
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

    /// Input bits of one copy's block (Lean `lgStride 0` for a circuit satisfying `WF`).
    pub fn log_block(&self) -> usize {
        clog2(self.in_size)
    }

    /// Whether every public slot (`self.pub_bits`) lies in `1 .. self.in_size`, appears at most
    /// once, and has an explicit input-layer boolean zero check `c * (V[s]^2 - V[s] * V[0]) = 0`
    /// (`c != 0`, Lean `Gadget.bool s`). Both `SidecarInput::add_pins` (which packs 128 public
    /// slots per chunk via `Bits.bitsVal_of_packField`) and the MAC links rely on this invariant.
    pub fn pub_bits_are_constrained_bool(&self) -> bool {
        let mut seen = vec![false; self.in_size];
        for &s in &self.pub_bits {
            if s == 0 || s >= self.in_size || seen[s] {
                return false;
            }
            seen[s] = true;
        }
        if self.pub_bits.is_empty() {
            return true;
        }
        let Some(input_layer) = self.layers.last() else {
            return false;
        };
        let mut bool_checked = vec![false; self.in_size];
        for chk in &input_layer.checks {
            let mut slot: Option<usize> = None;
            let mut c_00 = B::ZERO;
            let mut c_0s = B::ZERO;
            let mut c_ss = B::ZERO;
            let mut ok = true;
            for t in chk {
                let (l, r) = (t.left as usize, t.right as usize);
                match (l, r) {
                    (0, 0) => c_00 += t.coeff,
                    (0, s) | (s, 0) if s < self.in_size => {
                        if slot.is_some_and(|prev| prev != s) {
                            ok = false;
                            break;
                        }
                        slot = Some(s);
                        c_0s += t.coeff;
                    }
                    (s, u) if s == u && s > 0 && s < self.in_size => {
                        if slot.is_some_and(|prev| prev != s) {
                            ok = false;
                            break;
                        }
                        slot = Some(s);
                        c_ss += t.coeff;
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok
                && let Some(s) = slot
                && c_00.is_zero()
                && !c_ss.is_zero()
                && (c_ss + c_0s).is_zero()
            {
                bool_checked[s] = true;
            }
        }
        self.pub_bits.iter().all(|&s| bool_checked[s])
    }

    /// The template of one copy, reading its input block (slot 0 the one); stack it with
    /// [`Template::stacked`].
    pub fn compile(&self) -> Template<B> {
        let d = self.depth();
        let mut tb = TemplateBuilder::<B>::init(d, 0, self.log_block());
        // Height below GKR layer j: input for j = d - 1, else layer j + 1's wires.
        let map_below = |j: usize, w: u32| -> u32 {
            if j + 1 == d || w == 0 { w } else { 2 + w }
        };
        for (j, layer) in self.layers.iter().enumerate() {
            if j > 0 {
                for &(out, t) in &layer.entries {
                    if out != 0 {
                        tb.raw_entry(j, 2 + out, map_below(j, t.left), map_below(j, t.right), t.coeff);
                    }
                }
            }
            for chk in &layer.checks {
                tb.raw_check(j, chk.iter().map(|t| (map_below(j, t.left), map_below(j, t.right), t.coeff)).collect());
            }
        }
        tb.finish()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::fields::Fp25519;
    use crate::quad_gkr::eval_layers as eval_all;
    use crate::template::{build_z_powers, make_layer_views};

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

    /// A depth-1 circuit over 2^255 - 19 (the shape of the BLS circuits: one layer, its only
    /// wire the one, every check over the input): slots 1, 2, 3 are `x`, `y`, `w`; the checks are
    /// `x * y - w` and `x * x - 4`.
    pub(crate) fn flat_toy_bytes() -> Vec<u8> {
        let coeff = |v: Fp25519| {
            let mut b = vec![0u8; 32];
            v.write_le(&mut b);
            b
        };
        let mut out = b"QCR1".to_vec();
        let term = |out: &mut Vec<u8>, l: u32, r: u32, c: Fp25519| {
            out.extend(le32(l));
            out.extend(le32(r));
            out.extend(coeff(c));
        };
        out.extend(le32(32));
        out.push(0xed);
        out.extend([0xff; 30]);
        out.push(0x7f);
        for w in [1, 4, 1, 1] {
            out.extend(le32(w)); // depth, inSize, layer 0 wires, layer 0 entries
        }
        out.extend(le32(0));
        term(&mut out, 0, 0, Fp25519::ONE);
        out.extend(le32(2)); // checks
        out.extend(le32(2));
        term(&mut out, 1, 2, Fp25519::ONE);
        term(&mut out, 3, 0, -Fp25519::ONE);
        out.extend(le32(2));
        term(&mut out, 1, 1, Fp25519::ONE);
        term(&mut out, 0, 0, -Fp25519::from_u64(4));
        for w in [1, 3, 0] {
            out.extend(le32(w)); // linkStart, linkCount, no public bits
        }
        out
    }

    /// The depth-1 toy, whose checks read nonzero input slots 1 and 2, compiles to a template
    /// whose output vanishes exactly when every copy holds, as the loaded checks say.
    #[test]
    fn qcr1_depth_one_circuit_checks_the_input_directly() {
        let c = QCircuit::<Fp25519>::from_bytes(&flat_toy_bytes()).expect("parse");
        assert_eq!((c.depth(), c.sizes.clone(), c.layers[0].checks.len()), (1, vec![1], 2));
        let n = 3;
        let tmpl = c.compile().stacked(n);
        let (z1, z2) = build_z_powers(tmpl.num_checks(), Fp25519::from_u64(7), Fp25519::from_u64(11));
        let views = make_layer_views(&tmpl, &z1, &z2);
        let mut input = vec![Fp25519::ZERO; 16];
        for i in 0..n {
            input[4 * i..4 * i + 4].copy_from_slice(&[1, 2, 3, 6].map(Fp25519::from_u64));
            assert!(failing_checks(&c, &input[4 * i..4 * i + 4]).is_empty());
        }
        let vals = eval_all(&views, input.clone());
        assert!(vals[0].iter().all(|v| PrimeField::is_zero(*v)), "every copy holds");
        let mut bad = input;
        bad[4 + 3] = Fp25519::from_u64(7);
        assert_eq!(failing_checks(&c, &bad[4..8]), vec![(0, 0)]);
        let vals = eval_all(&views, bad);
        assert!(vals[0][..2].iter().chain(&vals[0][4..]).all(|v| PrimeField::is_zero(*v)), "copies 0 and 2 hold");
        assert!(vals[0][2..4].iter().all(|v| !PrimeField::is_zero(*v)), "copy 1 changed");
    }

    /// The `(layer, check)` pairs whose zero check does not vanish when `c` runs on one copy's
    /// input (slot 0 the one), computed from the loaded layers themselves, before
    /// [`QCircuit::compile`] (Lean `Holds`).
    pub(crate) fn failing_checks<B: PrimeField>(c: &QCircuit<B>, input: &[B]) -> Vec<(usize, usize)> {
        let d = c.depth();
        let mut below = input.to_vec();
        let mut failing = Vec::new();
        for j in (0..d).rev() {
            let l = &c.layers[j];
            let term = |t: &Term<B>| t.coeff * below[t.left as usize] * below[t.right as usize];
            for (k, chk) in l.checks.iter().enumerate() {
                if !chk.iter().map(term).fold(B::ZERO, |a, b| a + b).is_zero() {
                    failing.push((j, k));
                }
            }
            let mut here = vec![B::ZERO; c.sizes[j]];
            for (out, t) in &l.entries {
                here[*out as usize] += term(t);
            }
            below = here;
        }
        failing
    }

    #[test]
    fn qcr1_toy_circuit_loads_stacks_and_evaluates() {
        let c = QCircuit::<Fp25519>::from_bytes(&toy()).expect("parse");
        assert_eq!((c.depth(), c.in_size, c.link_start, c.link_count), (2, 3, 1, 2));
        let n = 3;
        assert_eq!(c.log_block(), 2);
        let tmpl = c.compile().stacked(n);
        assert_eq!(tmpl.log_copies(), 2);
        let (z1, z2) = build_z_powers(tmpl.num_checks(), Fp25519::from_u64(7), Fp25519::from_u64(11));
        let views = make_layer_views(&tmpl, &z1, &z2);
        let mut input = vec![Fp25519::ZERO; 16];
        for i in 0..n {
            input[4 * i] = Fp25519::ONE;
            input[4 * i + 1] = Fp25519::from_u64(2);
            input[4 * i + 2] = Fp25519::from_u64(3);
        }
        let vals = eval_all(&views, input.clone());
        assert!(vals[0].iter().all(|v| PrimeField::is_zero(*v)), "every copy holds");
        let mut bad = input;
        bad[4 * 2 + 2] = Fp25519::from_u64(4);
        let vals = eval_all(&views, bad);
        assert!(vals[0][..4].iter().all(|v| PrimeField::is_zero(*v)), "copies 0 and 1 hold");
        assert!(vals[0][4..6].iter().any(|v| !PrimeField::is_zero(*v)), "copy 2 changed");
    }
}
