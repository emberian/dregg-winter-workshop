//! Native Rust witness generator for compiled `PiopDescriptor` circuits (`< 1 ms`).
//!
//! A `PiopDescriptor` emitted by `compileRegion` (`Dsig.Compiler.RegionDescriptor.WordDescriptor`)
//! already embeds the entire word-gate circuit in the preprocessed columns of table `w`:
//! `xi`, `yi`, `zi`, `ip`, `klo`, `khi`, and the ten one-hot gate selectors `qadd..qconst`.
//!
//! [`NativeCircuit`] extracts that gate table once from any [`PiopDescriptor`], and
//! [`NativeCircuit::execute`] evaluates the circuit forward on arbitrary runtime 64-bit input
//! words `&[u64]` to build the complete [`Witness`] and [`PublicInputs`] directly in memory —
//! with zero Python, zero interpreted Lean, and zero decimal ASCII `.wit` files.

use std::sync::OnceLock;

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError};

use crate::{FIXED_COLUMNS, RANGE_ROWS, RANGE_TABLE, fixed_value};

/// Why a [`PiopDescriptor`] cannot be run by [`NativeCircuit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeWitnessError {
    MissingTable(&'static str),
    MissingPreprocessed(&'static str),
    InvalidSelector { row: usize },
    InvalidRangeRows(usize),
    InputCount { expected: usize, got: usize },
    Witness(WitnessError),
}

impl From<WitnessError> for NativeWitnessError {
    fn from(e: WitnessError) -> Self {
        Self::Witness(e)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Gate {
    Inp,
    Pad,
    Const(u64),
    Add(usize, usize),
    Sub(usize, usize),
    Ltu(usize, usize),
    Mul(usize, usize),
    Mulh(usize, usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
    Mux(usize, usize, usize),
}

/// A compiled word-gate circuit extracted directly from a `PiopDescriptor`'s preprocessed columns.
#[derive(Clone, Debug)]
pub struct NativeCircuit {
    rows: usize,
    gates: Vec<Gate>,
    xi: Vec<usize>,
    yi: Vec<usize>,
    zi: Vec<usize>,
    ip: Vec<bool>,
    input_rows: Vec<usize>,
    output_rows: Vec<usize>,
    /// Operand multiplicity columns `w.mx`, `w.my`, `w.mz` (fixed by circuit wiring).
    mx: Vec<Fp>,
    my: Vec<Fp>,
    mz: Vec<Fp>,
    legacy_lookup: bool,
}

/// Output of running [`NativeCircuit::execute`] on concrete runtime input words.
pub struct NativeRun<'d> {
    /// Evaluated 64-bit output port words (in port order).
    pub outputs: Vec<u64>,
    /// Complete prover witness (all committed + public + fixed/multiplicity range columns).
    pub witness: Witness<'d>,
    /// Complete verifier public inputs (`w.plo`, `w.phi`).
    pub public_inputs: PublicInputs<'d>,
}

fn fixed_range_columns() -> &'static [Vec<Fp>] {
    static CACHE: OnceLock<Vec<Vec<Fp>>> = OnceLock::new();
    CACHE.get_or_init(|| {
        FIXED_COLUMNS
            .iter()
            .map(|&col| {
                (0..RANGE_ROWS)
                    .map(|j| fp_small(fixed_value(col, j).expect("fixed range column")))
                    .collect()
            })
            .collect()
    })
}

fn read_preproc(table: &dsig_piop::ir::Table, name: &'static str) -> Result<Vec<u64>, NativeWitnessError> {
    let (idx, _) = table
        .column(name)
        .ok_or(NativeWitnessError::MissingPreprocessed(name))?;
    let vals = table
        .preprocessed_values(idx)
        .ok_or(NativeWitnessError::MissingPreprocessed(name))?;
    Ok(vals.into_iter().map(|v| v.value()).collect())
}

#[inline]
fn carry0(a: u64, b: u64) -> u64 {
    ((a & 0xFFFF_FFFF) + (b & 0xFFFF_FFFF)) >> 32
}

#[inline]
fn carry1(a: u64, b: u64) -> u64 {
    ((a >> 32) + (b >> 32) + carry0(a, b)) >> 32
}

#[inline]
fn mul_carries(x: u64, y: u64) -> (u64, u64, u64) {
    let x0 = (x & 0xFFFF) as u128;
    let x1 = ((x >> 16) & 0xFFFF) as u128;
    let x2 = ((x >> 32) & 0xFFFF) as u128;
    let x3 = ((x >> 48) & 0xFFFF) as u128;
    let y0 = (y & 0xFFFF) as u128;
    let y1 = ((y >> 16) & 0xFFFF) as u128;
    let y2 = ((y >> 32) & 0xFFFF) as u128;
    let y3 = ((y >> 48) & 0xFFFF) as u128;

    let p0 = x0 * y0 + ((x0 * y1 + x1 * y0) << 16);
    let p1 = (x0 * y2 + x1 * y1 + x2 * y0) + ((x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) << 16);
    let p2 = (x1 * y3 + x2 * y2 + x3 * y1) + ((x2 * y3 + x3 * y2) << 16);

    let k1 = (p0 >> 32) as u64;
    let k2 = ((p1 + k1 as u128) >> 32) as u64;
    let k3 = ((p2 + k2 as u128) >> 32) as u64;
    (k1, k2, k3)
}

#[inline(always)]
fn fp_small(x: u64) -> Fp {
    Fp::from_canonical(x).expect("circuit cell < P")
}

#[inline]
fn u64_to_fps(v: Vec<u64>) -> Vec<Fp> {
    v.into_iter().map(fp_small).collect()
}

/// Expand the word limbs according to the compiler's 256-row byte and nibble tables.
fn fill_byte_lookups(w: &mut Witness<'_>) -> Result<(), WitnessError> {
    fn counts(keys: impl Iterator<Item = u64>) -> Vec<Fp> {
        let mut tally = vec![Fp::ZERO; 256];
        for key in keys {
            tally[key as usize] += Fp::ONE;
        }
        tally
    }

    for limb in ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3", "v0", "v1"] {
        for (suffix, shift) in [("l", 0), ("h", 8)] {
            let bytes: Vec<_> = w.get("w", limb).expect("word limb").iter()
                .map(|f| fp_small((f.value() >> shift) & 255)).collect();
            let name = format!("{limb}{suffix}");
            w.set("r", &format!("m{name}"), counts(bytes.iter().map(|v| v.value())))?;
            if shift == 8 && matches!(limb, "u1" | "u3" | "v1") {
                w.set("r", &format!("s{limb}"), counts(bytes.iter().map(|v| v.value() * 16)))?;
            }
            w.set("w", &name, bytes)?;
        }
    }
    for limb in 0..4 {
        for nibble in 0..4 {
            let extract = |axis| w.get("w", &format!("{axis}{limb}")).expect("operand limb").iter()
                .map(|f| fp_small((f.value() >> (4 * nibble)) & 15)).collect::<Vec<_>>();
            let (x,y) = (extract('x'), extract('y'));
            let pairs = || x.iter().zip(&y).map(|(x,y)| (x.value(), y.value()));
            let suffix = format!("{limb}{nibble}");
            w.set("n", &format!("mn{suffix}"), counts(pairs().map(|(x,y)| x + 16*y)))?;
            w.set("w", &format!("an{suffix}"), pairs().map(|(x,y)| fp_small(x & y)).collect())?;
            w.set("w", &format!("xn{suffix}"), x)?;
            w.set("w", &format!("yn{suffix}"), y)?;
        }
    }
    Ok(())
}

impl NativeCircuit {
    /// Extract the executable word-gate circuit from a compiled [`PiopDescriptor`].
    pub fn from_descriptor(desc: &PiopDescriptor) -> Result<Self, NativeWitnessError> {
        let (_, w) = desc
            .table("w")
            .ok_or(NativeWitnessError::MissingTable("w"))?;
        let rows = w.rows();

        let legacy_lookup = match desc.table(RANGE_TABLE).map(|(_, t)| t.rows()) {
            Some(RANGE_ROWS) => true,
            Some(256) if desc.table("n").is_some_and(|(_, t)| t.rows() == 256) => false,
            Some(rows) => return Err(NativeWitnessError::InvalidRangeRows(rows)),
            None => false,
        };

        let xi_u = read_preproc(w, "xi")?;
        let yi_u = read_preproc(w, "yi")?;
        let zi_u = read_preproc(w, "zi")?;
        let ip_u = read_preproc(w, "ip")?;
        let klo = read_preproc(w, "klo")?;
        let khi = read_preproc(w, "khi")?;
        let qadd = read_preproc(w, "qadd")?;
        let qsub = read_preproc(w, "qsub")?;
        let qltu = read_preproc(w, "qltu")?;
        let qmul = read_preproc(w, "qmul")?;
        let qmulh = read_preproc(w, "qmulh")?;
        let qand = read_preproc(w, "qand")?;
        let qor = read_preproc(w, "qor")?;
        let qxor = read_preproc(w, "qxor")?;
        let qmux = read_preproc(w, "qmux")?;
        let qconst = read_preproc(w, "qconst")?;

        let mut gates = Vec::with_capacity(rows);
        let mut xi = Vec::with_capacity(rows);
        let mut yi = Vec::with_capacity(rows);
        let mut zi = Vec::with_capacity(rows);
        let mut ip = Vec::with_capacity(rows);
        let mut input_rows = Vec::new();
        let mut last_live = 0usize;

        let mut mx_u = vec![0u64; rows];
        let mut my_u = vec![0u64; rows];
        let mut mz_u = vec![0u64; rows];

        for r in 0..rows {
            let xr = xi_u[r] as usize;
            let yr = yi_u[r] as usize;
            let zr = zi_u[r] as usize;
            xi.push(xr);
            yi.push(yr);
            zi.push(zr);
            if xr < rows {
                mx_u[xr] += 1;
            }
            if yr < rows {
                my_u[yr] += 1;
            }
            if zr < rows {
                mz_u[zr] += 1;
            }

            let is_pub = ip_u[r] != 0;
            ip.push(is_pub);

            let sel_sum = qadd[r]
                + qsub[r]
                + qltu[r]
                + qmul[r]
                + qmulh[r]
                + qand[r]
                + qor[r]
                + qxor[r]
                + qmux[r]
                + qconst[r];
            if sel_sum > 1 {
                return Err(NativeWitnessError::InvalidSelector { row: r });
            }

            let gate = if qadd[r] == 1 {
                Gate::Add(xr, yr)
            } else if qsub[r] == 1 {
                Gate::Sub(xr, yr)
            } else if qltu[r] == 1 {
                Gate::Ltu(xr, yr)
            } else if qmul[r] == 1 {
                Gate::Mul(xr, yr)
            } else if qmulh[r] == 1 {
                Gate::Mulh(xr, yr)
            } else if qand[r] == 1 {
                Gate::And(xr, yr)
            } else if qor[r] == 1 {
                Gate::Or(xr, yr)
            } else if qxor[r] == 1 {
                Gate::Xor(xr, yr)
            } else if qmux[r] == 1 {
                Gate::Mux(zr, xr, yr)
            } else if qconst[r] == 1 {
                Gate::Const(klo[r] | (khi[r] << 32))
            } else if is_pub {
                input_rows.push(r);
                Gate::Inp
            } else {
                Gate::Pad
            };

            if gate != Gate::Pad {
                last_live = r + 1;
            }
            gates.push(gate);
        }

        // Output rows are the last `n_out` live rows with `ip = 1` (for a region `n -> n`,
        // `n_out = input_rows.len()`). For an identity region (`last_live == input_rows.len()`),
        // the input rows themselves are also the output rows.
        let n_in = input_rows.len();
        let output_rows = if last_live >= n_in {
            (last_live - n_in..last_live).collect()
        } else {
            Vec::new()
        };

        Ok(Self {
            rows,
            gates,
            xi,
            yi,
            zi,
            ip,
            input_rows,
            output_rows,
            mx: u64_to_fps(mx_u),
            my: u64_to_fps(my_u),
            mz: u64_to_fps(mz_u),
            legacy_lookup,
        })
    }

    /// Number of rows in table `w` (a power of two).
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Number of 64-bit input port words expected by [`Self::execute`].
    pub fn num_inputs(&self) -> usize {
        self.input_rows.len()
    }

    /// Number of 64-bit output port words produced by [`Self::execute`].
    pub fn num_outputs(&self) -> usize {
        self.output_rows.len()
    }

    /// Evaluate the circuit forward on `inputs`, returning only the 64-bit output port words.
    pub fn eval_outputs(&self, inputs: &[u64]) -> Result<Vec<u64>, NativeWitnessError> {
        if inputs.len() != self.input_rows.len() {
            return Err(NativeWitnessError::InputCount {
                expected: self.input_rows.len(),
                got: inputs.len(),
            });
        }
        let vals = self.eval_wires(inputs);
        Ok(self.output_rows.iter().map(|&r| vals[r]).collect())
    }

    fn eval_wires(&self, inputs: &[u64]) -> Vec<u64> {
        let mut vals = vec![0u64; self.rows];
        let mut inp_cursor = 0usize;
        for r in 0..self.rows {
            vals[r] = match self.gates[r] {
                Gate::Inp => {
                    let v = inputs[inp_cursor];
                    inp_cursor += 1;
                    v
                }
                Gate::Pad => 0,
                Gate::Const(c) => c,
                Gate::Add(x, y) => vals[x].wrapping_add(vals[y]),
                Gate::Sub(x, y) => vals[x].wrapping_sub(vals[y]),
                Gate::Ltu(x, y) => u64::from(vals[x] < vals[y]),
                Gate::Mul(x, y) => vals[x].wrapping_mul(vals[y]),
                Gate::Mulh(x, y) => (((vals[x] as u128) * (vals[y] as u128)) >> 64) as u64,
                Gate::And(x, y) => vals[x] & vals[y],
                Gate::Or(x, y) => vals[x] | vals[y],
                Gate::Xor(x, y) => vals[x] ^ vals[y],
                Gate::Mux(z, x, y) => {
                    if vals[z] != 0 {
                        vals[x]
                    } else {
                        vals[y]
                    }
                }
            };
        }
        vals
    }

    /// Evaluate the circuit on arbitrary runtime 64-bit `inputs` and build the complete
    /// [`Witness`] and [`PublicInputs`] directly in memory.
    pub fn execute<'d>(
        &self,
        desc: &'d PiopDescriptor,
        inputs: &[u64],
    ) -> Result<NativeRun<'d>, NativeWitnessError> {
        if inputs.len() != self.input_rows.len() {
            return Err(NativeWitnessError::InputCount {
                expected: self.input_rows.len(),
                got: inputs.len(),
            });
        }
        let (_, w_table) = desc
            .table("w")
            .ok_or(NativeWitnessError::MissingTable("w"))?;
        if w_table.rows() != self.rows {
            return Err(WitnessError::WrongLength {
                table: "w".into(),
                column: "plo".into(),
                expected: w_table.rows(),
                got: self.rows,
            }
            .into());
        }

        let rows = self.rows;
        let vals = self.eval_wires(inputs);
        let outputs: Vec<u64> = self.output_rows.iter().map(|&r| vals[r]).collect();

        // 46 data columns of table `w` + 2 public columns (`plo`, `phi`).
        let mut o0 = Vec::with_capacity(rows);
        let mut o1 = Vec::with_capacity(rows);
        let mut o2 = Vec::with_capacity(rows);
        let mut o3 = Vec::with_capacity(rows);
        let mut t0 = Vec::with_capacity(rows);
        let mut t1 = Vec::with_capacity(rows);
        let mut t2 = Vec::with_capacity(rows);
        let mut t3 = Vec::with_capacity(rows);
        let mut u0 = Vec::with_capacity(rows);
        let mut u1 = Vec::with_capacity(rows);
        let mut u2 = Vec::with_capacity(rows);
        let mut u3 = Vec::with_capacity(rows);
        let mut v0 = Vec::with_capacity(rows);
        let mut v1 = Vec::with_capacity(rows);
        let mut x0 = Vec::with_capacity(rows);
        let mut x1 = Vec::with_capacity(rows);
        let mut x2 = Vec::with_capacity(rows);
        let mut x3 = Vec::with_capacity(rows);
        let mut y0 = Vec::with_capacity(rows);
        let mut y1 = Vec::with_capacity(rows);
        let mut y2 = Vec::with_capacity(rows);
        let mut y3 = Vec::with_capacity(rows);
        let mut z0 = Vec::with_capacity(rows);
        let mut z1 = Vec::with_capacity(rows);
        let mut z2 = Vec::with_capacity(rows);
        let mut z3 = Vec::with_capacity(rows);
        let mut c0 = Vec::with_capacity(rows);
        let mut c1 = Vec::with_capacity(rows);
        let mut e = Vec::with_capacity(rows);
        let mut xb0 = Vec::with_capacity(rows);
        let mut xb1 = Vec::with_capacity(rows);
        let mut xb2 = Vec::with_capacity(rows);
        let mut xb3 = Vec::with_capacity(rows);
        let mut yb0 = Vec::with_capacity(rows);
        let mut yb1 = Vec::with_capacity(rows);
        let mut yb2 = Vec::with_capacity(rows);
        let mut yb3 = Vec::with_capacity(rows);
        let mut a0 = Vec::with_capacity(rows);
        let mut a1 = Vec::with_capacity(rows);
        let mut a2 = Vec::with_capacity(rows);
        let mut a3 = Vec::with_capacity(rows);
        let mut a4 = Vec::with_capacity(rows);
        let mut a5 = Vec::with_capacity(rows);
        let mut a6 = Vec::with_capacity(rows);
        let mut a7 = Vec::with_capacity(rows);
        let mut plo = Vec::with_capacity(rows);
        let mut phi = Vec::with_capacity(rows);

        // 25 multiplicity columns of table `r`, incremented directly in `Fp` (zero double-alloc,
        // zero `reduce122` across the 1.64M mostly-zero cells).
        let r_len = if self.legacy_lookup { RANGE_ROWS } else { 0 };
        let mut mo0 = vec![Fp::ZERO; r_len];
        let mut mo1 = vec![Fp::ZERO; r_len];
        let mut mo2 = vec![Fp::ZERO; r_len];
        let mut mo3 = vec![Fp::ZERO; r_len];
        let mut mt0 = vec![Fp::ZERO; r_len];
        let mut mt1 = vec![Fp::ZERO; r_len];
        let mut mt2 = vec![Fp::ZERO; r_len];
        let mut mt3 = vec![Fp::ZERO; r_len];
        let mut mu0 = vec![Fp::ZERO; r_len];
        let mut mu1 = vec![Fp::ZERO; r_len];
        let mut mu2 = vec![Fp::ZERO; r_len];
        let mut mu3 = vec![Fp::ZERO; r_len];
        let mut mv0 = vec![Fp::ZERO; r_len];
        let mut mv1 = vec![Fp::ZERO; r_len];
        let mut su1 = vec![Fp::ZERO; r_len];
        let mut su3 = vec![Fp::ZERO; r_len];
        let mut sv1 = vec![Fp::ZERO; r_len];
        let mut ml0 = vec![Fp::ZERO; r_len];
        let mut ml1 = vec![Fp::ZERO; r_len];
        let mut ml2 = vec![Fp::ZERO; r_len];
        let mut ml3 = vec![Fp::ZERO; r_len];
        let mut mh0 = vec![Fp::ZERO; r_len];
        let mut mh1 = vec![Fp::ZERO; r_len];
        let mut mh2 = vec![Fp::ZERO; r_len];
        let mut mh3 = vec![Fp::ZERO; r_len];

        for r in 0..rows {
            let ov = vals[r];
            let xv = vals[self.xi[r]];
            let yv = vals[self.yi[r]];
            let zv = vals[self.zi[r]];

            let (tv, uv, vv, c0v, c1v, ev) = match self.gates[r] {
                Gate::Add(_, _) => (0, 0, 0, carry0(xv, yv), carry1(xv, yv), 0),
                Gate::Sub(_, _) => (0, 0, 0, carry0(ov, yv), carry1(ov, yv), 0),
                Gate::Ltu(_, _) => {
                    let t = xv.wrapping_sub(yv);
                    (t, 0, 0, carry0(t, yv), carry1(t, yv), 0)
                }
                Gate::Mul(_, _) => {
                    let (k1, k2, _) = mul_carries(xv, yv);
                    (0, k1 | (k2 << 32), 0, 0, 0, 0)
                }
                Gate::Mulh(_, _) => {
                    let (k1, k2, k3) = mul_carries(xv, yv);
                    (xv.wrapping_mul(yv), k1 | (k2 << 32), k3, 0, 0, 0)
                }
                Gate::Mux(_, _, _) => {
                    let t = zv.saturating_sub(1);
                    let c = ((t & 0xFFFF_FFFF) + 1) >> 32;
                    (t, 0, 0, c, 0, u64::from(zv == 0))
                }
                _ => (0, 0, 0, 0, 0, 0),
            };

            let lo0 = ov & 0xFFFF;
            let lo1 = (ov >> 16) & 0xFFFF;
            let lo2 = (ov >> 32) & 0xFFFF;
            let lo3 = (ov >> 48) & 0xFFFF;
            let lt0 = tv & 0xFFFF;
            let lt1 = (tv >> 16) & 0xFFFF;
            let lt2 = (tv >> 32) & 0xFFFF;
            let lt3 = (tv >> 48) & 0xFFFF;
            let lu0 = uv & 0xFFFF;
            let lu1 = (uv >> 16) & 0xFFFF;
            let lu2 = (uv >> 32) & 0xFFFF;
            let lu3 = (uv >> 48) & 0xFFFF;
            let lv0 = vv & 0xFFFF;
            let lv1 = (vv >> 16) & 0xFFFF;

            let lx0 = xv & 0xFFFF;
            let lx1 = (xv >> 16) & 0xFFFF;
            let lx2 = (xv >> 32) & 0xFFFF;
            let lx3 = (xv >> 48) & 0xFFFF;
            let ly0 = yv & 0xFFFF;
            let ly1 = (yv >> 16) & 0xFFFF;
            let ly2 = (yv >> 32) & 0xFFFF;
            let ly3 = (yv >> 48) & 0xFFFF;
            let lz0 = zv & 0xFFFF;
            let lz1 = (zv >> 16) & 0xFFFF;
            let lz2 = (zv >> 32) & 0xFFFF;
            let lz3 = (zv >> 48) & 0xFFFF;

            let lxb0 = lx0 & 0xFF;
            let lxb1 = lx1 & 0xFF;
            let lxb2 = lx2 & 0xFF;
            let lxb3 = lx3 & 0xFF;
            let lyb0 = ly0 & 0xFF;
            let lyb1 = ly1 & 0xFF;
            let lyb2 = ly2 & 0xFF;
            let lyb3 = ly3 & 0xFF;
            let lxh0 = lx0 >> 8;
            let lxh1 = lx1 >> 8;
            let lxh2 = lx2 >> 8;
            let lxh3 = lx3 >> 8;
            let lyh0 = ly0 >> 8;
            let lyh1 = ly1 >> 8;
            let lyh2 = ly2 >> 8;
            let lyh3 = ly3 >> 8;

            o0.push(fp_small(lo0));
            o1.push(fp_small(lo1));
            o2.push(fp_small(lo2));
            o3.push(fp_small(lo3));
            t0.push(fp_small(lt0));
            t1.push(fp_small(lt1));
            t2.push(fp_small(lt2));
            t3.push(fp_small(lt3));
            u0.push(fp_small(lu0));
            u1.push(fp_small(lu1));
            u2.push(fp_small(lu2));
            u3.push(fp_small(lu3));
            v0.push(fp_small(lv0));
            v1.push(fp_small(lv1));
            x0.push(fp_small(lx0));
            x1.push(fp_small(lx1));
            x2.push(fp_small(lx2));
            x3.push(fp_small(lx3));
            y0.push(fp_small(ly0));
            y1.push(fp_small(ly1));
            y2.push(fp_small(ly2));
            y3.push(fp_small(ly3));
            z0.push(fp_small(lz0));
            z1.push(fp_small(lz1));
            z2.push(fp_small(lz2));
            z3.push(fp_small(lz3));
            c0.push(fp_small(c0v));
            c1.push(fp_small(c1v));
            e.push(fp_small(ev));
            xb0.push(fp_small(lxb0));
            xb1.push(fp_small(lxb1));
            xb2.push(fp_small(lxb2));
            xb3.push(fp_small(lxb3));
            yb0.push(fp_small(lyb0));
            yb1.push(fp_small(lyb1));
            yb2.push(fp_small(lyb2));
            yb3.push(fp_small(lyb3));
            a0.push(fp_small(lxb0 & lyb0));
            a1.push(fp_small(lxh0 & lyh0));
            a2.push(fp_small(lxb1 & lyb1));
            a3.push(fp_small(lxh1 & lyh1));
            a4.push(fp_small(lxb2 & lyb2));
            a5.push(fp_small(lxh2 & lyh2));
            a6.push(fp_small(lxb3 & lyb3));
            a7.push(fp_small(lxh3 & lyh3));

            if self.ip[r] {
                plo.push(fp_small(ov & 0xFFFF_FFFF));
                phi.push(fp_small(ov >> 32));
            } else {
                plo.push(Fp::ZERO);
                phi.push(Fp::ZERO);
            }

            if self.legacy_lookup {
                #[inline(always)]
                fn inc(col: &mut [Fp], idx: usize) {
                    col[idx] = col[idx].add_c(Fp::ONE);
                }
                inc(&mut mo0, lo0 as usize);
                inc(&mut mo1, lo1 as usize);
                inc(&mut mo2, lo2 as usize);
                inc(&mut mo3, lo3 as usize);
                inc(&mut mt0, lt0 as usize);
                inc(&mut mt1, lt1 as usize);
                inc(&mut mt2, lt2 as usize);
                inc(&mut mt3, lt3 as usize);
                inc(&mut mu0, lu0 as usize);
                inc(&mut mu1, lu1 as usize);
                inc(&mut mu2, lu2 as usize);
                inc(&mut mu3, lu3 as usize);
                inc(&mut mv0, lv0 as usize);
                inc(&mut mv1, lv1 as usize);
                inc(&mut su1, (16 * lu1) as usize);
                inc(&mut su3, (16 * lu3) as usize);
                inc(&mut sv1, (16 * lv1) as usize);
                inc(&mut ml0, (lxb0 + 256 * lyb0) as usize);
                inc(&mut ml1, (lxb1 + 256 * lyb1) as usize);
                inc(&mut ml2, (lxb2 + 256 * lyb2) as usize);
                inc(&mut ml3, (lxb3 + 256 * lyb3) as usize);
                inc(&mut mh0, (lxh0 + 256 * lyh0) as usize);
                inc(&mut mh1, (lxh1 + 256 * lyh1) as usize);
                inc(&mut mh2, (lxh2 + 256 * lyh2) as usize);
                inc(&mut mh3, (lxh3 + 256 * lyh3) as usize);
            }
        }

        let mut public_inputs = PublicInputs::new(desc);
        public_inputs.set("w", "plo", plo.clone())?;
        public_inputs.set("w", "phi", phi.clone())?;

        let mut witness = Witness::new(desc);
        witness.set("w", "plo", plo)?;
        witness.set("w", "phi", phi)?;
        witness.set("w", "o0", o0)?;
        witness.set("w", "o1", o1)?;
        witness.set("w", "o2", o2)?;
        witness.set("w", "o3", o3)?;
        witness.set("w", "t0", t0)?;
        witness.set("w", "t1", t1)?;
        witness.set("w", "t2", t2)?;
        witness.set("w", "t3", t3)?;
        witness.set("w", "u0", u0)?;
        witness.set("w", "u1", u1)?;
        witness.set("w", "u2", u2)?;
        witness.set("w", "u3", u3)?;
        witness.set("w", "v0", v0)?;
        witness.set("w", "v1", v1)?;
        witness.set("w", "x0", x0)?;
        witness.set("w", "x1", x1)?;
        witness.set("w", "x2", x2)?;
        witness.set("w", "x3", x3)?;
        witness.set("w", "y0", y0)?;
        witness.set("w", "y1", y1)?;
        witness.set("w", "y2", y2)?;
        witness.set("w", "y3", y3)?;
        witness.set("w", "z0", z0)?;
        witness.set("w", "z1", z1)?;
        witness.set("w", "z2", z2)?;
        witness.set("w", "z3", z3)?;
        witness.set("w", "c0", c0)?;
        witness.set("w", "c1", c1)?;
        witness.set("w", "e", e)?;
        if self.legacy_lookup || desc.table("n").is_none() {
            witness.set("w", "xb0", xb0)?;
            witness.set("w", "xb1", xb1)?;
            witness.set("w", "xb2", xb2)?;
            witness.set("w", "xb3", xb3)?;
            witness.set("w", "yb0", yb0)?;
            witness.set("w", "yb1", yb1)?;
            witness.set("w", "yb2", yb2)?;
            witness.set("w", "yb3", yb3)?;
        } else {
            fill_byte_lookups(&mut witness)?;
        }
        witness.set("w", "a0", a0)?;
        witness.set("w", "a1", a1)?;
        witness.set("w", "a2", a2)?;
        witness.set("w", "a3", a3)?;
        witness.set("w", "a4", a4)?;
        witness.set("w", "a5", a5)?;
        witness.set("w", "a6", a6)?;
        witness.set("w", "a7", a7)?;
        witness.set("w", "mx", self.mx.clone())?;
        witness.set("w", "my", self.my.clone())?;
        witness.set("w", "mz", self.mz.clone())?;

        if self.legacy_lookup {
            let fixed = fixed_range_columns();
            for (&col, vals) in FIXED_COLUMNS.iter().zip(fixed.iter()) {
                witness.set(RANGE_TABLE, col, vals.clone())?;
            }
            witness.set(RANGE_TABLE, "mo0", mo0)?;
            witness.set(RANGE_TABLE, "mo1", mo1)?;
            witness.set(RANGE_TABLE, "mo2", mo2)?;
            witness.set(RANGE_TABLE, "mo3", mo3)?;
            witness.set(RANGE_TABLE, "mt0", mt0)?;
            witness.set(RANGE_TABLE, "mt1", mt1)?;
            witness.set(RANGE_TABLE, "mt2", mt2)?;
            witness.set(RANGE_TABLE, "mt3", mt3)?;
            witness.set(RANGE_TABLE, "mu0", mu0)?;
            witness.set(RANGE_TABLE, "mu1", mu1)?;
            witness.set(RANGE_TABLE, "mu2", mu2)?;
            witness.set(RANGE_TABLE, "mu3", mu3)?;
            witness.set(RANGE_TABLE, "mv0", mv0)?;
            witness.set(RANGE_TABLE, "mv1", mv1)?;
            witness.set(RANGE_TABLE, "su1", su1)?;
            witness.set(RANGE_TABLE, "su3", su3)?;
            witness.set(RANGE_TABLE, "sv1", sv1)?;
            witness.set(RANGE_TABLE, "ml0", ml0)?;
            witness.set(RANGE_TABLE, "ml1", ml1)?;
            witness.set(RANGE_TABLE, "ml2", ml2)?;
            witness.set(RANGE_TABLE, "ml3", ml3)?;
            witness.set(RANGE_TABLE, "mh0", mh0)?;
            witness.set(RANGE_TABLE, "mh1", mh1)?;
            witness.set(RANGE_TABLE, "mh2", mh2)?;
            witness.set(RANGE_TABLE, "mh3", mh3)?;
        }

        Ok(NativeRun {
            outputs,
            witness,
            public_inputs,
        })
    }
}

/// One-shot native witness generation directly from a compiled [`PiopDescriptor`] and runtime
/// 64-bit input words, with zero `.wit` files.
pub fn native_witness<'d>(
    desc: &'d PiopDescriptor,
    inputs: &[u64],
) -> Result<NativeRun<'d>, NativeWitnessError> {
    let circuit = NativeCircuit::from_descriptor(desc)?;
    circuit.execute(desc, inputs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{load, parse_columns, parse_pin, parse_ports, prove, verify, witness};
    use dsig_piop::ir::ColumnKind;
    use std::time::Instant;

    struct ArtifactVec {
        name: &'static str,
        cbor: &'static [u8],
        pin: &'static str,
        wit: &'static str,
        ports: &'static str,
    }

    macro_rules! artifact {
        ($name:literal) => {
            ArtifactVec {
                name: $name,
                cbor: include_bytes!(concat!("../artifacts/", $name, ".dsig.cbor")),
                pin: include_str!(concat!("../artifacts/", $name, ".pin")),
                wit: include_str!(concat!("../artifacts/", $name, ".wit")),
                ports: include_str!(concat!("../artifacts/", $name, ".ports")),
            }
        };
    }

    fn all_artifacts() -> Vec<ArtifactVec> {
        vec![
            artifact!("while"),
            artifact!("sum_to_n"),
            artifact!("mem_swap"),
            artifact!("max_shift"),
            artifact!("mul"),
            artifact!("pan_sum"),
            artifact!("pan_break"),
            artifact!("pan_swap"),
        ]
    }

    /// Extract the 64-bit input words of a checked-in `.wit` / `.ports` artifact so we can compare
    /// our native witness runner bit-for-bit against the Lean-emitted witness on the exact same
    /// inputs.
    fn extract_inputs(wit: &crate::Columns, ports: &crate::Ports) -> Vec<u64> {
        let plo = &wit.public.iter().find(|c| c.column == "plo").unwrap().values;
        let phi = &wit.public.iter().find(|c| c.column == "phi").unwrap().values;
        ports
            .inputs
            .iter()
            .map(|p| {
                let r = p.cells[0].row;
                plo[r] | (phi[r] << 32)
            })
            .collect()
    }

    fn extract_outputs(wit: &crate::Columns, ports: &crate::Ports) -> Vec<u64> {
        let plo = &wit.public.iter().find(|c| c.column == "plo").unwrap().values;
        let phi = &wit.public.iter().find(|c| c.column == "phi").unwrap().values;
        ports
            .outputs
            .iter()
            .map(|p| {
                let r = p.cells[0].row;
                plo[r] | (phi[r] << 32)
            })
            .collect()
    }

    /// Bit-exact agreement between native Rust witness generation and all 8 checked-in Lean `.wit`
    /// artifacts on EVERY table, EVERY column, and EVERY row.
    #[test]
    fn native_witness_matches_all_checked_in_artifacts_bit_for_bit() {
        for a in all_artifacts() {
            let pin = parse_pin(a.pin).expect("pin");
            let desc = load(a.cbor, &pin).expect("descriptor");
            let cols = parse_columns(a.wit).expect("wit");
            let ports = parse_ports(a.ports).expect("ports");
            let expected_w = witness(&desc, &cols).expect("reference witness");
            let inputs = extract_inputs(&cols, &ports);
            let expected_outputs = extract_outputs(&cols, &ports);

            let run = native_witness(&desc, &inputs)
                .unwrap_or_else(|e| panic!("{}: native witness failed: {e:?}", a.name));

            assert_eq!(run.outputs, expected_outputs, "{}: outputs differ", a.name);

            for t in desc.tables() {
                for c in t.columns() {
                    if c.kind() == ColumnKind::Preprocessed {
                        continue;
                    }
                    let got = run
                        .witness
                        .get(t.name(), c.name())
                        .unwrap_or_else(|| panic!("{}: missing {}.{}", a.name, t.name(), c.name()));
                    let want = expected_w
                        .get(t.name(), c.name())
                        .unwrap_or_else(|| panic!("{}: ref missing {}.{}", a.name, t.name(), c.name()));
                    assert_eq!(
                        got, want,
                        "{}: column {}.{} differs from Lean-emitted witness",
                        a.name,
                        t.name(),
                        c.name()
                    );
                }
            }

            // Prove and verify directly from the native witness (zero `.wit` text).
            let proof = prove(&run.witness, [42; 32]);
            verify(&run.public_inputs, &proof)
                .unwrap_or_else(|e| panic!("{}: native proof rejected: {e:?}", a.name));
        }
    }

    /// Arbitrary runtime inputs (never seen by Lean or stored in any `.wit` file):
    /// `mul` on arbitrary 64-bit words and `sum_to_n` on multiple runtime values of `n`,
    /// proved + verified end-to-end, plus tampering rejection.
    #[test]
    fn native_witness_arbitrary_runtime_inputs_and_rejection() {
        // 1. `mul` artifact: compute fresh 64-bit wrapping products on arbitrary inputs.
        let mul = artifact!("mul");
        let mul_pin = parse_pin(mul.pin).unwrap();
        let mul_desc = load(mul.cbor, &mul_pin).unwrap();
        let mul_ports = parse_ports(mul.ports).unwrap();
        let mul_circuit = NativeCircuit::from_descriptor(&mul_desc).unwrap();

        let ref_cols = parse_columns(mul.wit).unwrap();
        let mut fresh_inputs = extract_inputs(&ref_cols, &mul_ports);
        // Replace var 0 and var 1 with brand-new 64-bit inputs (keep clock/ok at the end).
        fresh_inputs[0] = 0xDEAD_BEEF_CAFE_BABEu64;
        fresh_inputs[1] = 0x1234_5678_9ABC_DEF0u64;

        let run = mul_circuit.execute(&mul_desc, &fresh_inputs).unwrap();
        // Verify wrapping 64-bit product appeared in outputs (var 2 = var 0 * var 1 or var 0).
        let prod = fresh_inputs[0].wrapping_mul(fresh_inputs[1]);
        assert!(
            run.outputs.contains(&prod),
            "expected wrapping product {prod:#x} in outputs {:?}",
            run.outputs
        );
        let proof = prove(&run.witness, [99; 32]);
        verify(&run.public_inputs, &proof).expect("fresh runtime mul proof must verify");

        // Tamper one public output bit and confirm verifier rejects.
        let mut forged_pub = PublicInputs::new(&mul_desc);
        let mut plo = run.witness.get("w", "plo").unwrap().to_vec();
        let phi = run.witness.get("w", "phi").unwrap().to_vec();
        let out_row = mul_ports.outputs[0].cells[0].row;
        plo[out_row] = Fp::new(plo[out_row].value() ^ 1);
        forged_pub.set("w", "plo", plo).unwrap();
        forged_pub.set("w", "phi", phi).unwrap();
        assert!(
            verify(&forged_pub, &proof).is_err(),
            "tampered public output must be rejected"
        );

        // 2. `sum_to_n` artifact: run on a brand-new `n` different from the checked-in vector.
        let sum = artifact!("sum_to_n");
        let sum_pin = parse_pin(sum.pin).unwrap();
        let sum_desc = load(sum.cbor, &sum_pin).unwrap();
        let sum_ports = parse_ports(sum.ports).unwrap();
        let sum_circuit = NativeCircuit::from_descriptor(&sum_desc).unwrap();
        let sum_cols = parse_columns(sum.wit).unwrap();
        let base_in = extract_inputs(&sum_cols, &sum_ports);
        for n in [1u64, 2, 3, 4] {
            let mut inp = base_in.clone();
            inp[0] = n;
            inp[1] = 0;
            let r = sum_circuit.execute(&sum_desc, &inp).unwrap();
            let want_sum = n * (n + 1) / 2;
            assert!(
                r.outputs.contains(&want_sum),
                "sum_to_n({n}): expected {want_sum} in outputs {:?}",
                r.outputs
            );
            let p = prove(&r.witness, [n as u8; 32]);
            verify(&r.public_inputs, &p).expect("fresh sum_to_n proof must verify");
        }
    }

    /// Measure native circuit evaluation (`< 1 ms` everywhere) and full dense `Witness`
    /// materialization (44 × 65,536 `Fp` range-table columns ≈ 22 MiB: ~0.55 ms on idle unified
    /// memory, ~3–6 ms on DDR4 Linux).
    #[test]
    fn native_witness_sub_millisecond_timing() {
        let a = artifact!("pan_sum");
        let pin = parse_pin(a.pin).unwrap();
        let desc = load(a.cbor, &pin).unwrap();
        let cols = parse_columns(a.wit).unwrap();
        let ports = parse_ports(a.ports).unwrap();
        let inputs = extract_inputs(&cols, &ports);
        let circuit = NativeCircuit::from_descriptor(&desc).unwrap();

        // Warm up fixed range table cache once.
        let _ = circuit.execute(&desc, &inputs).unwrap();

        let eval_iters = 200u32;
        let t_eval = Instant::now();
        for _ in 0..eval_iters {
            let out = circuit.eval_outputs(&inputs).unwrap();
            std::hint::black_box(&out);
        }
        let eval_per_call = t_eval.elapsed() / eval_iters;

        let iters = 20u32;
        let t0 = Instant::now();
        for _ in 0..iters {
            let run = circuit.execute(&desc, &inputs).unwrap();
            std::hint::black_box(&run.outputs);
        }
        let per_call = t0.elapsed() / iters;
        eprintln!(
            "[native_witness timing] pan_sum ({} rows): eval {:.4} ms/run, full 22 MiB witness {:.3} ms/witness (avg over {} runs)",
            circuit.rows(),
            eval_per_call.as_secs_f64() * 1e3,
            per_call.as_secs_f64() * 1e3,
            iters
        );
        #[cfg(not(debug_assertions))]
        {
            assert!(
                eval_per_call.as_micros() < 1000,
                "expected < 1 ms native circuit eval in release mode, got {:?}",
                eval_per_call
            );
            assert!(
                per_call.as_millis() < 50,
                "expected < 50 ms full dense native witness in release mode, got {:?}",
                per_call
            );
        }
    }

    /// Strict length and schema validation in `NativeCircuit` and `panzk_prove::witness` /
    /// `panzk_prove::public_inputs`: short or overlong input slices, short or overlong column
    /// vectors, unknown table/column names, swapped column kinds, and duplicate columns all fail.
    #[test]
    fn strict_length_and_unknown_column_validation() {
        use crate::{Column, ColumnsError, SparseColumn, public_inputs};

        let a = artifact!("mul");
        let pin = parse_pin(a.pin).unwrap();
        let desc = load(a.cbor, &pin).unwrap();
        let base_cols = parse_columns(a.wit).unwrap();
        let ports = parse_ports(a.ports).unwrap();
        let inputs = extract_inputs(&base_cols, &ports);
        let circuit = NativeCircuit::from_descriptor(&desc).unwrap();
        let n_in = circuit.num_inputs();

        // 1. `NativeCircuit::eval_outputs` and `NativeCircuit::execute` reject short and long inputs.
        assert_eq!(
            circuit.eval_outputs(&inputs[..n_in - 1]),
            Err(NativeWitnessError::InputCount { expected: n_in, got: n_in - 1 })
        );
        let mut long_in = inputs.clone();
        long_in.push(0);
        assert_eq!(
            circuit.eval_outputs(&long_in),
            Err(NativeWitnessError::InputCount { expected: n_in, got: n_in + 1 })
        );
        assert!(matches!(
            circuit.execute(&desc, &inputs[..n_in - 1]),
            Err(NativeWitnessError::InputCount { expected, got })
                if expected == n_in && got == n_in - 1
        ));
        assert!(matches!(
            circuit.execute(&desc, &long_in),
            Err(NativeWitnessError::InputCount { expected, got })
                if expected == n_in && got == n_in + 1
        ));

        // 2. `witness` and `public_inputs` reject short and overlong columns (no silent zero-padding).
        let mut short_pub = base_cols.clone();
        short_pub.public[0].values.pop();
        assert!(matches!(
            witness(&desc, &short_pub),
            Err(ColumnsError::Witness(WitnessError::WrongLength { .. }))
        ));
        assert!(matches!(
            public_inputs(&desc, &short_pub.public),
            Err(ColumnsError::Witness(WitnessError::WrongLength { .. }))
        ));

        let mut long_comm = base_cols.clone();
        long_comm.committed[0].values.push(0);
        assert!(matches!(
            witness(&desc, &long_comm),
            Err(ColumnsError::Witness(WitnessError::WrongLength { .. }))
        ));

        // 3. Unknown column names and unknown table names in `public`, `committed`, and `sparse` reject.
        let mut unk_comm = base_cols.clone();
        unk_comm.committed.push(Column {
            table: "w".into(),
            column: "nonexistent_col".into(),
            values: vec![0; base_cols.rows],
        });
        assert!(matches!(
            witness(&desc, &unk_comm),
            Err(ColumnsError::Witness(WitnessError::UnknownColumn { table, column }))
                if table == "w" && column == "nonexistent_col"
        ));

        let mut unk_sparse = base_cols.clone();
        unk_sparse.sparse.push(SparseColumn {
            table: "r".into(),
            column: "nonexistent_sparse".into(),
            entries: vec![(0, 1)],
        });
        assert!(matches!(
            witness(&desc, &unk_sparse),
            Err(ColumnsError::Witness(WitnessError::UnknownColumn { table, column }))
                if table == "r" && column == "nonexistent_sparse"
        ));

        let mut unk_table = base_cols.clone();
        unk_table.committed.push(Column {
            table: "unknown_table".into(),
            column: "o0".into(),
            values: vec![0; base_cols.rows],
        });
        assert!(matches!(
            witness(&desc, &unk_table),
            Err(ColumnsError::Witness(WitnessError::UnknownTable(t))) if t == "unknown_table"
        ));

        // 4. Swapped column kind (`committed` column supplied inside `public`) and missing `public_inputs` reject.
        let mut swapped = base_cols.clone();
        let comm_col = swapped.committed.remove(0);
        swapped.public.push(comm_col);
        assert!(matches!(
            witness(&desc, &swapped),
            Err(ColumnsError::Witness(WitnessError::NotAssignable { .. }))
        ));
        assert!(matches!(
            public_inputs(&desc, &base_cols.public[..1]),
            Err(ColumnsError::Witness(WitnessError::Missing { .. }))
        ));
    }
}
