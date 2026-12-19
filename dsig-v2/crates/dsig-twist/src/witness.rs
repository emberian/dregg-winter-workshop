//! Traces and the per-cycle witness columns.

use crate::params::{Init, TwistError, TwistParams};

/// One cycle: read cell `ra`, then write `wv` to cell `wa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cycle {
    pub ra: u32,
    pub wa: u32,
    pub wv: u64,
}

/// A single memory operation, one per cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Read(u32),
    Write(u32, u64),
}

/// One port access: the `n` words from `base`, stored with `writes` (`n` words) or only loaded
/// (`writes` empty).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortOp {
    pub base: u32,
    pub writes: Vec<u64>,
}

/// The witness columns as integers, one entry per cycle. The one-hot bit columns the verifier's
/// claims refer to are derived from `ra` and `wa` (see [`crate::layout`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistWitness {
    pub ra: Vec<u32>,
    pub rv: Vec<u64>,
    pub wa: Vec<u32>,
    pub wv: Vec<u64>,
    /// `inc[j] = wv[j] ^ (value of cell wa[j] before cycle j)`.
    pub inc: Vec<u64>,
}

impl TwistWitness {
    /// Run `cycles` on `init`; returns the witness and the final memory.
    pub fn execute(params: &TwistParams, init: &Init, cycles: &[Cycle]) -> Result<(Self, Vec<u64>), TwistError> {
        init.require_public(params)?;
        let (k, t) = (1usize << params.log_k, 1usize << params.log_t);
        if cycles.len() != t {
            return Err(TwistError::Shape);
        }
        let mut mem: Vec<u64> = (0..k).map(|i| init.cell(i)).collect();
        let mut w = Self {
            ra: Vec::with_capacity(t),
            rv: Vec::with_capacity(t),
            wa: Vec::with_capacity(t),
            wv: Vec::with_capacity(t),
            inc: Vec::with_capacity(t),
        };
        for c in cycles {
            if c.ra as usize >= k || c.wa as usize >= k || (params.shared && c.wa != c.ra) {
                return Err(TwistError::Address);
            }
            w.ra.push(c.ra);
            w.rv.push(mem[c.ra as usize]);
            w.wa.push(c.wa);
            w.wv.push(c.wv);
            w.inc.push(c.wv ^ mem[c.wa as usize]);
            mem[c.wa as usize] = c.wv;
        }
        Ok((w, mem))
    }

    /// Run one operation per cycle. A read of cell `a` is the cycle that reads `a` and writes
    /// the value back; a write to `a` is the cycle that reads `a` and writes the new value.
    pub fn execute_ops(params: &TwistParams, init: &Init, ops: &[Op]) -> Result<(Self, Vec<u64>), TwistError> {
        init.require_public(params)?;
        let k = 1usize << params.log_k;
        let mut mem: Vec<u64> = (0..k).map(|i| init.cell(i)).collect();
        let mut cycles = Vec::with_capacity(ops.len());
        for op in ops {
            let (a, v) = match *op {
                Op::Read(a) if (a as usize) < k => (a, mem[a as usize]),
                Op::Write(a, v) if (a as usize) < k => (a, v),
                _ => return Err(TwistError::Address),
            };
            mem[a as usize] = v;
            cycles.push(Cycle { ra: a, wa: a, wv: v });
        }
        Self::execute(params, init, &cycles)
    }

    /// Run one port per cycle ([`TwistParams::port_vars`]): cycle `j` reads the `n` words from
    /// `ports[j].base` and, if `ports[j].writes` is not empty, writes those `n` words there.
    pub fn execute_ports(params: &TwistParams, init: &Init, ports: &[PortOp]) -> Result<(Self, Vec<u64>), TwistError> {
        init.require_public(params)?;
        let (k, t, n) = (1usize << params.log_k, 1usize << params.log_t, params.port_words());
        if ports.len() != t || !params.shared {
            return Err(TwistError::Shape);
        }
        let mut mem: Vec<u64> = (0..k).map(|i| init.cell(i)).collect();
        let mut w = Self { ra: Vec::with_capacity(t), rv: Vec::new(), wa: Vec::with_capacity(t), wv: Vec::new(), inc: Vec::new() };
        for p in ports {
            let base = p.base as usize;
            if base + n > k || !(p.writes.is_empty() || p.writes.len() == n) {
                return Err(TwistError::Address);
            }
            w.ra.push(p.base);
            w.wa.push(p.base);
            for l in 0..n {
                let old = mem[base + l];
                let new = p.writes.get(l).copied().unwrap_or(old);
                w.rv.push(old);
                w.wv.push(new);
                w.inc.push(old ^ new);
            }
            for l in 0..n {
                mem[base + l] = w.wv[w.wv.len() - n + l];
            }
        }
        Ok((w, mem))
    }

    pub(crate) fn check(&self, params: &TwistParams) -> Result<(), TwistError> {
        let (k, t) = (1usize << params.log_k, 1usize << params.log_t);
        // With ports the words are `j n + l`; addresses are the bases, and a port stays below `K`.
        let (n, words) = (params.port_words(), t << params.port_vars);
        if [self.ra.len(), self.wa.len()] != [t; 2] || [self.rv.len(), self.wv.len(), self.inc.len()] != [words; 3] {
            return Err(TwistError::Shape);
        }
        if self.ra.iter().chain(&self.wa).any(|&a| a as usize + n - 1 >= k) {
            return Err(TwistError::Address);
        }
        // One address per cycle: the written value `wv = rv + inc` is not a column.
        if params.shared && self.wa != self.ra {
            return Err(TwistError::Address);
        }
        Ok(())
    }
}
