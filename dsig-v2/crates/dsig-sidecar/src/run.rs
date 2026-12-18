//! Run orders (`QRN1`): how a copy's whole input vector is computed from its public slots, emitted
//! by Lean beside the circuit (`dsig-v2/lean/Dsig/Sidecar/Run.lean`).
//!
//! A circuit compiled from gadgets carries the account of its input: a program gadget's asserted
//! registers are functions of its input slots, a linear gadget determines a slot whose
//! coefficient squares to one, and a few hint kinds (an inverse, the bits of a value, an Edwards
//! `x` from `y` and a sign) fix what no gadget computes by field operations alone. Lean proves,
//! per circuit, that running the order from the public slots of any input on which the circuit
//! holds gives that input on every slot (`Dsig.Sidecar.Ed25519Run.run_eq` for Ed25519). The
//! prover runs it here; it trusts nothing it computes, since the proof only goes through on a
//! vector the circuit holds on.
//!
//! [`RunOrder::run_into`] is the semantics of Lean's `Run.runSteps` step for step: a program's
//! registers start as its inputs' values and grow by one per op (an operand past the end reads
//! zero, as `List.getD` does), a selection reads its bit as "the slot is one", a linear step
//! writes `-(c * Σ coeff * slot)`, and a hint writes its outputs in order, as many as both lists
//! have.

use crate::field::PrimeField;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    Truncated,
    Magic,
    Modulus,
    Element,
    Kind(u32),
    Slot(u32),
    StartValues,
}

/// A program op (Lean `FieldProg.FOp`, the selection's bit resolved to its input slot).
#[derive(Clone, Copy, Debug)]
pub enum Op<B: PrimeField> {
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    Const(B),
    /// Register `i` if input slot `slot` is one, else register `j`.
    Sel(u32, u32, u32),
}

/// What the prover computes from the values it reads (Lean `Run.Hint`).
#[derive(Clone, Debug)]
pub enum Hint<B: PrimeField> {
    /// `[x] -> [x^(q-2)]`.
    Inv,
    /// `[v] -> ` bits `0 .. n` of `v`.
    Bits(u32),
    /// `[y, s] -> [x]`: RFC 8032's square root of `(y² - 1) / (d y² + 1)` (`r = a^e`, then `r i`
    /// when `r² ≠ a`), negated unless its parity is `s`. `e` little-endian bytes.
    EdX { d: B, i: B, e: Vec<u8> },
}

#[derive(Clone, Debug)]
pub enum Step<B: PrimeField> {
    Prog { ins: Vec<u32>, ops: Vec<Op<B>>, outs: Vec<(u32, u32)> },
    Lin { dst: u32, c: B, terms: Vec<(u32, B)> },
    Hint { hint: Hint<B>, ins: Vec<u32>, outs: Vec<u32> },
}

/// A circuit's run order: the slots the caller supplies and the steps.
#[derive(Clone, Debug)]
pub struct RunOrder<B: PrimeField> {
    pub in_size: usize,
    pub start: Vec<u32>,
    pub steps: Vec<Step<B>>,
}

struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], RunError> {
        if self.bytes.len() < n {
            return Err(RunError::Truncated);
        }
        let (a, b) = self.bytes.split_at(n);
        self.bytes = b;
        Ok(a)
    }
    fn u32(&mut self) -> Result<u32, RunError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn fe<B: PrimeField>(&mut self) -> Result<B, RunError> {
        B::read_le(self.take(B::BYTES)?).ok_or(RunError::Element)
    }
    fn slot(&mut self, in_size: usize) -> Result<u32, RunError> {
        let s = self.u32()?;
        if s as usize >= in_size {
            return Err(RunError::Slot(s));
        }
        Ok(s)
    }
    fn slots(&mut self, in_size: usize) -> Result<Vec<u32>, RunError> {
        let n = self.u32()? as usize;
        (0..n).map(|_| self.slot(in_size)).collect()
    }
}

/// `base^e` for a little-endian exponent, square-and-multiply from the top bit.
fn pow_le<B: PrimeField>(base: B, e: &[u8]) -> B {
    let mut acc = B::ONE;
    for &byte in e.iter().rev() {
        for t in (0..8).rev() {
            acc = acc.square();
            if (byte >> t) & 1 == 1 {
                acc *= base;
            }
        }
    }
    acc
}

fn canonical<B: PrimeField>(x: B) -> Vec<u8> {
    let mut out = vec![0u8; B::BYTES];
    x.write_le(&mut out);
    out
}

impl<B: PrimeField> Hint<B> {
    /// Lean `Hint.run`: the outputs from the values read (none on another arity).
    fn run(&self, vals: &[B], out: &mut Vec<B>) {
        out.clear();
        match (self, vals) {
            (Hint::Inv, [x]) => out.push(x.inverse()),
            (Hint::Bits(n), [v]) => {
                let b = canonical(*v);
                out.extend((0..*n as usize).map(|t| {
                    if t / 8 < b.len() && (b[t / 8] >> (t % 8)) & 1 == 1 { B::ONE } else { B::ZERO }
                }));
            }
            (Hint::EdX { d, i, e }, [y, s]) => {
                let yy = *y * *y;
                let a = (yy - B::ONE) * (*d * yy + B::ONE).inverse();
                let r = pow_le(a, e);
                let r = if r * r == a { r } else { r * *i };
                let parity = B::from_u64(u64::from(canonical(r)[0] & 1));
                out.push(if parity == *s { r } else { -r });
            }
            _ => {}
        }
    }
}

impl<B: PrimeField> RunOrder<B> {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, RunError> {
        let mut r = Reader { bytes };
        if r.take(4)? != b"QRN1" {
            return Err(RunError::Magic);
        }
        let fb = r.u32()? as usize;
        if fb != B::BYTES {
            return Err(RunError::Modulus);
        }
        // The modulus: `-1 + 1 = 0` and `-1` is the largest element below it.
        let q = r.take(fb)?.to_vec();
        let mut qm1 = q.clone();
        for byte in qm1.iter_mut() {
            let (v, borrow) = byte.overflowing_sub(1);
            *byte = v;
            if !borrow {
                break;
            }
        }
        if canonical(B::NEG_ONE) != qm1 {
            return Err(RunError::Modulus);
        }
        let in_size = r.u32()? as usize;
        let start = r.slots(in_size)?;
        let nsteps = r.u32()? as usize;
        let mut steps = Vec::with_capacity(nsteps);
        for _ in 0..nsteps {
            steps.push(match r.u32()? {
                0 => {
                    let ins = r.slots(in_size)?;
                    let nops = r.u32()? as usize;
                    let mut ops = Vec::with_capacity(nops);
                    for _ in 0..nops {
                        ops.push(match r.u32()? {
                            0 => Op::Add(r.u32()?, r.u32()?),
                            1 => Op::Sub(r.u32()?, r.u32()?),
                            2 => Op::Mul(r.u32()?, r.u32()?),
                            3 => Op::Const(r.fe()?),
                            4 => Op::Sel(r.slot(in_size)?, r.u32()?, r.u32()?),
                            k => return Err(RunError::Kind(k)),
                        });
                    }
                    let nouts = r.u32()? as usize;
                    let outs = (0..nouts).map(|_| Ok((r.u32()?, r.slot(in_size)?))).collect::<Result<_, RunError>>()?;
                    Step::Prog { ins, ops, outs }
                }
                1 => {
                    let dst = r.slot(in_size)?;
                    let c = r.fe()?;
                    let n = r.u32()? as usize;
                    let terms = (0..n).map(|_| Ok((r.slot(in_size)?, r.fe()?))).collect::<Result<_, RunError>>()?;
                    Step::Lin { dst, c, terms }
                }
                2 => {
                    let hint = match r.u32()? {
                        0 => Hint::Inv,
                        1 => Hint::Bits(r.u32()?),
                        2 => {
                            let d = r.fe()?;
                            let i = r.fe()?;
                            Hint::EdX { d, i, e: r.take(fb)?.to_vec() }
                        }
                        k => return Err(RunError::Kind(k)),
                    };
                    let ins = r.slots(in_size)?;
                    let outs = r.slots(in_size)?;
                    Step::Hint { hint, ins, outs }
                }
                k => return Err(RunError::Kind(k)),
            });
        }
        if !r.bytes.is_empty() {
            return Err(RunError::Truncated);
        }
        Ok(Self { in_size, start, steps })
    }

    /// Run the order into `v` (`in_size` slots, the start slots set from `start`, the rest zero).
    pub fn run_into(&self, start: &[B], v: &mut Vec<B>) -> Result<(), RunError> {
        if start.len() != self.start.len() {
            return Err(RunError::StartValues);
        }
        v.clear();
        v.resize(self.in_size, B::ZERO);
        for (&s, &x) in self.start.iter().zip(start) {
            v[s as usize] = x;
        }
        let mut regs: Vec<B> = Vec::new();
        let mut buf: Vec<B> = Vec::new();
        let mut out: Vec<B> = Vec::new();
        for step in &self.steps {
            match step {
                Step::Prog { ins, ops, outs } => {
                    regs.clear();
                    regs.extend(ins.iter().map(|&s| v[s as usize]));
                    for op in ops {
                        let g = |i: u32| regs.get(i as usize).copied().unwrap_or(B::ZERO);
                        let x = match *op {
                            Op::Add(i, j) => g(i) + g(j),
                            Op::Sub(i, j) => g(i) - g(j),
                            Op::Mul(i, j) => g(i) * g(j),
                            Op::Const(c) => c,
                            Op::Sel(s, i, j) => {
                                if v[s as usize] == B::ONE { g(i) } else { g(j) }
                            }
                        };
                        regs.push(x);
                    }
                    for &(r, s) in outs {
                        v[s as usize] = regs.get(r as usize).copied().unwrap_or(B::ZERO);
                    }
                }
                Step::Lin { dst, c, terms } => {
                    let sum = terms.iter().fold(B::ZERO, |acc, &(s, k)| acc + k * v[s as usize]);
                    v[*dst as usize] = -(*c * sum);
                }
                Step::Hint { hint, ins, outs } => {
                    buf.clear();
                    buf.extend(ins.iter().map(|&s| v[s as usize]));
                    hint.run(&buf, &mut out);
                    for (&s, &x) in outs.iter().zip(&out) {
                        v[s as usize] = x;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn run(&self, start: &[B]) -> Result<Vec<B>, RunError> {
        let mut v = Vec::new();
        self.run_into(start, &mut v)?;
        Ok(v)
    }
}
