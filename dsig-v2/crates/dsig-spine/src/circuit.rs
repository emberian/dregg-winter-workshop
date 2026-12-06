//! A boolean gate circuit checked over `GF(2)`: the binary gate table emitted by Lean
//! (`panzk-zkvm-emit gates`, the rows of `PanZk.Zkvm.BinaryCircuit.rows`) as a coprocessor.
//!
//! Row `r` has selector bits `(live, c0, c1x, c1y, c2)` and operand wires `(opx, opy)`. The
//! committed wires `o, x, y` satisfy the table when, for every row,
//!
//! ```text
//! x(r) = o(opx), y(r) = o(opy), and, if live, o(r) = c0 + c1x x(r) + c1y y(r) + c2 x(r) y(r)
//! ```
//!
//! and the input rows (not live) hold the circuit's inputs. `binary_region_sound` is the theorem
//! that this makes every wire the circuit's value. Here:
//!
//! * the row equations are one zero-check over `GF(2^320)`: with `tau` drawn after the
//!   commitment, `sum_r eq(tau, r) (L o + A + B x + C y + D x y)(r) = 0`, where
//!   `L, A, B, C, D` are the public selector columns `live, live c0, live c1x, live c1y,
//!   live c2`. A failing row survives the random `tau` with probability at most `n / |E|`; the
//!   degree-4 sumcheck adds at most `4 n / |E|`. It ends in one claim on each of `o, x, y`;
//! * the operand copies are [`crate::wiring`] pairs ([`CircuitCo::copies`]);
//! * the inputs are whatever the caller wires to the input rows.
//!
//! Every committed value is a bit, so there is no range or Booleanity argument, and nothing is
//! proved over a prime field or bridged.
//!
//! Segment layout: `vars + 2` variables, bit `row + (col << vars)`, columns `0 = o`, `1 = x`,
//! `2 = y`; column `3` is not read.

use dsig_binfield::poly::{eq_eval, eq_table, mle_eval_bits};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::spine::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::Wiring;

const LABEL: &[u8] = b"dsig-spine/gates";
const LABEL_ROUND: &[u8] = b"dsig-spine/gates/round";
const LABEL_FINAL: &[u8] = b"dsig-spine/gates/final";
const DEGREE: usize = 4;

/// The wire columns of the segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wire {
    O = 0,
    X = 1,
    Y = 2,
}

/// One row of the binary gate table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircuitRow {
    pub live: bool,
    pub c0: bool,
    pub c1x: bool,
    pub c1y: bool,
    pub c2: bool,
    pub opx: u32,
    pub opy: u32,
}

impl CircuitRow {
    /// `c0 + c1x x + c1y y + c2 x y` over `GF(2)`.
    fn rhs(&self, x: bool, y: bool) -> bool {
        self.c0 ^ (self.c1x & x) ^ (self.c1y & y) ^ (self.c2 & x & y)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircuitError {
    /// The table text is malformed, or line `line` is.
    Parse { line: usize, what: &'static str },
    /// A live row reads a wire at or above itself, or an input row is live, or an input row
    /// follows a live one.
    Shape { row: usize },
    /// The segment is missing or has the wrong size.
    Segment,
    /// The proof has the wrong number of rounds or round values.
    ProofShape,
    /// The sumcheck's final value is not the row polynomial at the claimed wire values.
    Final,
}

/// A parsed binary gate table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitTable {
    rows: Vec<CircuitRow>,
    inputs: usize,
    outputs: usize,
    vars: usize,
    digest: Vec<u8>,
}

impl CircuitTable {
    /// Parse `gates N inputs I outputs O` followed by `N` lines `live c0 c1x c1y c2 opx opy`.
    /// The first `I` rows must be the input rows and every other row live, with its operands
    /// below it; the last `O` rows are the outputs.
    pub fn parse(text: &str) -> Result<Self, CircuitError> {
        let mut lines = text.lines();
        let err = |line: usize, what: &'static str| CircuitError::Parse { line, what };
        let header: Vec<&str> = lines.next().ok_or(err(0, "empty"))?.split_whitespace().collect();
        let num = |s: &str, line: usize| s.parse::<usize>().map_err(|_| err(line, "number"));
        let (n, inputs, outputs) = match header.as_slice() {
            ["gates", n, "inputs", i, "outputs", o] => (num(n, 0)?, num(i, 0)?, num(o, 0)?),
            _ => return Err(err(0, "header")),
        };
        if inputs.checked_add(outputs).is_none_or(|io| io > n) || n == 0 || n > 1 << 30 {
            return Err(err(0, "counts"));
        }
        let mut rows = Vec::with_capacity(n);
        for r in 0..n {
            let line = lines.next().ok_or(err(r + 1, "missing row"))?;
            let f: Vec<&str> = line.split_whitespace().collect();
            if f.len() != 7 {
                return Err(err(r + 1, "seven fields"));
            }
            let bit = |s: &str| match s {
                "0" => Ok(false),
                "1" => Ok(true),
                _ => Err(err(r + 1, "bit")),
            };
            let op = |s: &str| s.parse::<u32>().map_err(|_| err(r + 1, "operand"));
            let row = CircuitRow {
                live: bit(f[0])?,
                c0: bit(f[1])?,
                c1x: bit(f[2])?,
                c1y: bit(f[3])?,
                c2: bit(f[4])?,
                opx: op(f[5])?,
                opy: op(f[6])?,
            };
            // Every operand names a wire of the table (the copies read it); a row whose equation
            // reads an operand must name wires below it.
            let reads = row.c1x || row.c1y || row.c2;
            let ops_in = (row.opx as usize) < n && (row.opy as usize) < n;
            let ops_below = (row.opx as usize) < r && (row.opy as usize) < r;
            if row.live == (r < inputs) || !ops_in || (row.live && reads && !ops_below) {
                return Err(CircuitError::Shape { row: r });
            }
            rows.push(row);
        }
        if lines.any(|l| !l.trim().is_empty()) {
            return Err(err(n + 1, "trailing lines"));
        }
        let vars = n.next_power_of_two().trailing_zeros() as usize;
        let mut digest = vec![0u8; 32];
        dsig_field::keccak::turboshake256(text.as_bytes(), dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { rows, inputs, outputs, vars, digest })
    }

    pub fn rows(&self) -> &[CircuitRow] {
        &self.rows
    }

    pub fn inputs(&self) -> usize {
        self.inputs
    }

    pub fn outputs(&self) -> usize {
        self.outputs
    }

    /// Row variables.
    pub fn vars(&self) -> usize {
        self.vars
    }

    /// Variables of the segment.
    pub fn segment_vars(&self) -> usize {
        self.vars + 2
    }

    /// The circuit's wire values on the input bits `inputs` (one per input row): each live row
    /// evaluated from the wires below it. This is the honest `o` column.
    pub fn eval(&self, inputs: &[bool]) -> Vec<bool> {
        assert_eq!(inputs.len(), self.inputs, "one bit per input row");
        let mut o = Vec::with_capacity(self.rows.len());
        for (r, g) in self.rows.iter().enumerate() {
            // A row that reads no operand may name one at or above itself; read nothing then.
            let wire = |i: u32| o.get(i as usize).copied().unwrap_or(false);
            let v = if g.live { g.rhs(wire(g.opx), wire(g.opy)) } else { inputs[r] };
            o.push(v);
        }
        o
    }

    /// The public selector columns `L, A, B, C, D`, padded with zero rows.
    fn selectors(&self) -> [Vec<bool>; 5] {
        let pad = |f: &dyn Fn(&CircuitRow) -> bool| {
            let mut v: Vec<bool> = self.rows.iter().map(f).collect();
            v.resize(1 << self.vars, false);
            v
        };
        [
            pad(&|g| g.live),
            pad(&|g| g.live && g.c0),
            pad(&|g| g.live && g.c1x),
            pad(&|g| g.live && g.c1y),
            pad(&|g| g.live && g.c2),
        ]
    }
}

fn pack(bits: &[bool]) -> Vec<u64> {
    let mut words = vec![0u64; bits.len().div_ceil(64).max(1)];
    for (i, &b) in bits.iter().enumerate() {
        words[i / 64] |= (b as u64) << (i % 64);
    }
    words
}

fn ext(b: bool) -> BinExt {
    BinExt::from_bit(b)
}

/// The gate table on one segment of the spine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitCo<'a> {
    pub table: &'a CircuitTable,
    pub seg: SegId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitProof {
    pub rounds: Vec<Vec<BinExt>>,
    /// `o~(rho), x~(rho), y~(rho)`.
    pub finals: [BinExt; 3],
}

impl CircuitProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (self.rounds.iter().map(Vec::len).sum::<usize>() + 3)
    }
}

impl<'a> CircuitCo<'a> {
    /// The coprocessor on the segment named `name`, which must have
    /// [`CircuitTable::segment_vars`] variables.
    pub fn new(layout: &Layout, name: &str, table: &'a CircuitTable) -> Result<Self, CircuitError> {
        match layout.id(name) {
            Some(seg) if layout.segment(seg).vars == table.segment_vars() => Ok(Self { table, seg }),
            _ => Err(CircuitError::Segment),
        }
    }

    /// Table position of wire column `w` at row `row`.
    pub fn position(&self, layout: &Layout, w: Wire, row: usize) -> usize {
        assert!(row < self.table.rows.len(), "row inside the table");
        layout.position(self.seg, row + ((w as usize) << self.table.vars))
    }

    /// Write the wires `o` and the operand copies they induce into `words` (the whole table).
    pub fn fill(&self, layout: &Layout, o: &[bool], words: &mut [u64]) {
        assert_eq!(o.len(), self.table.rows.len(), "one value per wire");
        let mut set = |p: usize, b: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((b as u64) << (p % 64));
        for (r, g) in self.table.rows.iter().enumerate() {
            set(self.position(layout, Wire::O, r), o[r]);
            set(self.position(layout, Wire::X, r), o[g.opx as usize]);
            set(self.position(layout, Wire::Y, r), o[g.opy as usize]);
        }
        // The rows past the table are zero: the prover's zero-check reads them as zero.
        for w in [Wire::O, Wire::X, Wire::Y] {
            for r in self.table.rows.len()..1 << self.table.vars {
                set(layout.position(self.seg, r + ((w as usize) << self.table.vars)), false);
            }
        }
    }

    /// Add the operand copies `x(r) = o(opx)`, `y(r) = o(opy)` of every row to `w`.
    pub fn copies(&self, layout: &Layout, w: &mut Wiring) {
        for (r, g) in self.table.rows.iter().enumerate() {
            w.equal(self.position(layout, Wire::X, r), self.position(layout, Wire::O, g.opx as usize));
            w.equal(self.position(layout, Wire::Y, r), self.position(layout, Wire::O, g.opy as usize));
        }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, CircuitError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.table.segment_vars()) {
            return Err(CircuitError::Segment);
        }
        t.absorb(LABEL, &self.table.digest);
        t.absorb(LABEL, &(self.seg.0 as u64).to_le_bytes());
        Ok(t.challenge_exts(self.table.vars))
    }

    fn claims(&self, layout: &Layout, rho: &[BinExt], finals: [BinExt; 3]) -> Vec<Claim> {
        [Wire::O, Wire::X, Wire::Y]
            .iter()
            .zip(finals)
            .map(|(&w, v)| (layout.lift_sub(self.seg, rho, w as usize), v))
            .collect()
    }
}

/// `L o + A + B x + C y + D x y` at the values `s = [L, A, B, C, D, o, x, y]`: the row
/// polynomial of `PanZk.Zkvm.BinaryCircuit.GateRow.rhs`, weighted by `live`.
fn row_poly(s: &[BinExt]) -> BinExt {
    s[0] * s[5] + s[1] + s[2] * s[6] + s[3] * s[7] + s[4] * s[6] * s[7]
}

impl CoProver for CircuitCo<'_> {
    type Proof = CircuitProof;
    type Error = CircuitError;

    /// Proves the rows for the wires the table holds; on wires that violate a row the result is
    /// a proof the verifier rejects.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(CircuitProof, Vec<Claim>), CircuitError> {
        let tau = self.bind(table.layout, t)?;
        let size = 1usize << self.table.vars;
        let wire = |w: Wire| -> Vec<BinExt> {
            (0..size)
                .map(|r| if r < self.table.rows.len() { ext(table.bit(self.position(table.layout, w, r))) } else { BinExt::ZERO })
                .collect()
        };
        let mut tables = vec![eq_table(&tau)];
        tables.extend(self.table.selectors().iter().map(|s| s.iter().map(|&b| ext(b)).collect::<Vec<_>>()));
        tables.extend([wire(Wire::O), wire(Wire::X), wire(Wire::Y)]);
        let mut rounds = Vec::with_capacity(self.table.vars);
        let (rho, finals) = prove_multivariate_with(
            tables,
            DEGREE,
            |v: &[BinExt]| v[0] * row_poly(&v[1..]),
            transcript_channel(t.inner_mut(), LABEL_ROUND, &mut rounds),
        );
        let finals = [finals[6], finals[7], finals[8]];
        t.absorb_ext(LABEL_FINAL, &finals);
        Ok((CircuitProof { rounds, finals }, self.claims(table.layout, &rho, finals)))
    }
}

impl CoVerifier for CircuitCo<'_> {
    type Proof = CircuitProof;
    type Error = CircuitError;

    fn verify(&self, layout: &Layout, proof: &CircuitProof, t: &mut BinTranscript) -> Result<Vec<Claim>, CircuitError> {
        let tau = self.bind(layout, t)?;
        let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_ROUND, BinExt::ZERO, &proof.rounds, self.table.vars, DEGREE)
            .ok_or(CircuitError::ProofShape)?;
        t.absorb_ext(LABEL_FINAL, &proof.finals);
        let mut s: Vec<BinExt> = self.table.selectors().iter().map(|col| mle_eval_bits(&pack(col), &rho)).collect();
        s.extend(proof.finals);
        if reduced != eq_eval(&tau, &rho) * row_poly(&s) {
            return Err(CircuitError::Final);
        }
        Ok(self.claims(layout, &rho, proof.finals))
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------

/// The witness of a masked degree-`d` sumcheck of `f` over tables, for
/// [`dsig_binfield::zk_sumcheck::prove`]: every node evaluation of the round polynomial.
pub(crate) struct TableOracle<'f> {
    pub(crate) tables: Vec<Vec<BinExt>>,
    pub(crate) claim: BinExt,
    pub(crate) f: &'f (dyn Fn(&[BinExt]) -> BinExt + Sync),
    last: Vec<BinExt>,
}

impl<'f> TableOracle<'f> {
    pub(crate) fn new(tables: Vec<Vec<BinExt>>, claim: BinExt, f: &'f (dyn Fn(&[BinExt]) -> BinExt + Sync)) -> Self {
        Self { tables, claim, f, last: Vec::new() }
    }
}

impl dsig_binfield::zk_sumcheck::RoundOracle for TableOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let msg = dsig_field::sumcheck::multivariate_message(&self.tables, degree, &|v: &[BinExt]| (self.f)(v));
        let mut full = vec![msg[0], self.claim + msg[0]];
        full.extend_from_slice(&msg[1..]);
        self.last = full.clone();
        full
    }

    fn bind(&mut self, r: BinExt) {
        self.claim = dsig_field::poly::interpolate_at(&self.last, r);
        dsig_field::sumcheck::bind(&mut self.tables, r);
    }
}

/// The gate table on a segment with one extra row variable whose upper half is blinding rows:
/// uniform wires, zero selectors. The zero-check runs masked over all `2^(vars + 1)` rows, so its
/// point has a uniform top row coordinate and each wire claim is hidden by its column's blinding
/// rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitZkCo<'a> {
    pub table: &'a CircuitTable,
    pub seg: SegId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitZkProof {
    pub sumcheck: dsig_binfield::zk_sumcheck::ZkSumcheckProof,
    pub finals: [BinExt; 3],
}

impl CircuitZkProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.byte_len() + 3 * dsig_binfield::BIN_EXT_BYTES
    }
}

impl<'a> CircuitZkCo<'a> {
    /// Variables of the segment: rows with the blinding variable, then two column variables.
    pub fn segment_vars(table: &CircuitTable) -> usize {
        table.vars + 3
    }

    fn row_vars(&self) -> usize {
        self.table.vars + 1
    }

    pub fn new(layout: &Layout, name: &str, table: &'a CircuitTable) -> Result<Self, CircuitError> {
        match layout.id(name) {
            Some(seg) if layout.segment(seg).vars == Self::segment_vars(table) => Ok(Self { table, seg }),
            _ => Err(CircuitError::Segment),
        }
    }

    pub fn position(&self, layout: &Layout, w: Wire, row: usize) -> usize {
        assert!(row < 1 << self.row_vars(), "row inside the segment");
        layout.position(self.seg, row + ((w as usize) << self.row_vars()))
    }

    /// Write the wires `o`, their copies, zero padding rows, and uniform blinding rows.
    pub fn fill(&self, layout: &Layout, o: &[bool], words: &mut [u64], rng: &mut XofRng) {
        assert_eq!(o.len(), self.table.rows.len(), "one value per wire");
        let mut set = |p: usize, b: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((b as u64) << (p % 64));
        let half = 1usize << self.table.vars;
        for w in [Wire::O, Wire::X, Wire::Y] {
            for r in 0..1usize << self.row_vars() {
                let v = if r < self.table.rows.len() {
                    let g = self.table.rows[r];
                    match w {
                        Wire::O => o[r],
                        Wire::X => o[g.opx as usize],
                        Wire::Y => o[g.opy as usize],
                    }
                } else if r < half {
                    false
                } else {
                    rng.next_u64() & 1 == 1
                };
                set(self.position(layout, w, r), v);
            }
        }
    }

    pub fn copies(&self, layout: &Layout, w: &mut Wiring) {
        for (r, g) in self.table.rows.iter().enumerate() {
            w.equal(self.position(layout, Wire::X, r), self.position(layout, Wire::O, g.opx as usize));
            w.equal(self.position(layout, Wire::Y, r), self.position(layout, Wire::O, g.opy as usize));
        }
    }

    fn selectors(&self) -> [Vec<bool>; 5] {
        let mut s = self.table.selectors();
        for col in s.iter_mut() {
            col.resize(1 << self.row_vars(), false);
        }
        s
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, CircuitError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::segment_vars(self.table)) {
            return Err(CircuitError::Segment);
        }
        t.absorb(LABEL, b"zk");
        t.absorb(LABEL, &self.table.digest);
        t.absorb(LABEL, &(self.seg.0 as u64).to_le_bytes());
        Ok(t.challenge_exts(self.row_vars()))
    }

    fn claims(&self, layout: &Layout, rho: &[BinExt], finals: [BinExt; 3]) -> Vec<crate::zk::ZkClaim> {
        [Wire::O, Wire::X, Wire::Y]
            .iter()
            .zip(finals)
            .map(|(&w, v)| {
                let mut point = layout.lift_sub(self.seg, rho, w as usize);
                point.push(BinExt::ZERO);
                crate::zk::ZkClaim {
                    point,
                    value: v,
                    blind: crate::zk::Blinding::Segment { coord: self.table.vars, span: 0..self.table.vars },
                }
            })
            .collect()
    }

    fn degrees(&self) -> Vec<usize> {
        vec![DEGREE; self.row_vars()]
    }
}

impl crate::zk::ZkCoProver for CircuitZkCo<'_> {
    type Proof = CircuitZkProof;
    type Error = CircuitError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![self.degrees()]
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<CircuitZkProof>, CircuitError> {
        let tau = self.bind(table.layout, t)?;
        let [mask] = masks else { return Err(CircuitError::ProofShape) };
        let rows = 1usize << self.row_vars();
        let wire = |w: Wire| -> Vec<BinExt> { (0..rows).map(|r| ext(table.bit(self.position(table.layout, w, r)))).collect() };
        let mut tables = vec![eq_table(&tau)];
        tables.extend(self.selectors().iter().map(|s| s.iter().map(|&b| ext(b)).collect::<Vec<_>>()));
        tables.extend([wire(Wire::O), wire(Wire::X), wire(Wire::Y)]);
        let f = |v: &[BinExt]| v[0] * row_poly(&v[1..]);
        let mut oracle = TableOracle::new(tables, BinExt::ZERO, &f);
        let (sumcheck, rho) = dsig_binfield::zk_sumcheck::prove(BinExt::ZERO, &mut oracle, &self.degrees(), mask, LABEL_ROUND, t);
        let finals = [oracle.tables[6][0], oracle.tables[7][0], oracle.tables[8][0]];
        t.absorb_ext(LABEL_FINAL, &finals);
        let queries = vec![dsig_binfield::zk_sumcheck::MaskQueries { point: rho.clone(), evals: sumcheck.mask_evals.clone() }];
        Ok((CircuitZkProof { sumcheck, finals }, self.claims(table.layout, &rho, finals), queries))
    }
}

impl crate::zk::ZkCoVerifier for CircuitZkCo<'_> {
    type Proof = CircuitZkProof;
    type Error = CircuitError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        vec![self.degrees()]
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &CircuitZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), CircuitError> {
        let tau = self.bind(layout, t)?;
        let (rho, f_final, q) = dsig_binfield::zk_sumcheck::verify(BinExt::ZERO, &proof.sumcheck, &self.degrees(), LABEL_ROUND, t)
            .ok_or(CircuitError::ProofShape)?;
        t.absorb_ext(LABEL_FINAL, &proof.finals);
        let mut s: Vec<BinExt> = self.selectors().iter().map(|col| mle_eval_bits(&pack(col), &rho)).collect();
        s.extend(proof.finals);
        if f_final != eq_eval(&tau, &rho) * row_poly(&s) {
            return Err(CircuitError::Final);
        }
        Ok((self.claims(layout, &rho, proof.finals), vec![q]))
    }
}
