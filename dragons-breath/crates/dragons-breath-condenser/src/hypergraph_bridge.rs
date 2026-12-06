//! Runs `dsig-hypergraph` open hypergraphs on Dragon's Breath.
//!
//! A hypergraph is evaluated layer by layer over a batch of `B` input rows. `MatVec` stages (a public
//! matrix against a private vector) go through the sprayed fleet: the batch `X` (`B x cols`) becomes masked
//! droplets, workers answer `q * M^T` strips, and the client decodes and checks. Every other operation
//! (`Const`, `Add`, `Scale`, `Mul`, `Lookup`, `GateIndex`, and the private-by-private `VarMatVec`, `Outer`,
//! `RankOneUpdate`) runs at the Condenser with the library's own `Op::eval`.
//!
//! The graph is over `F_p`, `p = 2^61 - 2^54 + 1`; the fleet computes over `M31`. A `MatVec` is therefore
//! lifted to centered integers and is exact when every output row's integer bound
//! `sum_j |m_ij| * max_b |x_bj|` stays below `2^30`; otherwise the stage is refused with
//! [`BridgeError::Range`] and never returns a wrapped value.

use std::fmt;

use dragons_breath_core::engine::{SprayConfig, SprayEngine};
use dragons_breath_core::grid::FleetProvider;
use dragons_breath_core::field::{centered, lift, Mat};
use dsig_field::fp::P as FP;
use dsig_field::Fp;
use dsig_hypergraph::{HgError, Op, OpenHypergraph, OpticHypergraph};
use sha2::{Digest, Sha256};

/// Exclusive bound on the integer magnitude of a sprayed output.
const RANGE: i128 = 1 << 30;

#[derive(Debug)]
pub enum BridgeError {
    Graph(HgError),
    Shape(&'static str),
    /// A `MatVec` edge whose integer outputs could reach `bound >= 2^30`.
    Range { edge: usize, bound: u128 },
    Spray(String),
}

impl fmt::Display for BridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BridgeError::Graph(e) => write!(f, "hypergraph: {e:?}"),
            BridgeError::Shape(s) => write!(f, "shape: {s}"),
            BridgeError::Range { edge, bound } => write!(f, "edge {edge}: integer bound {bound} is not below 2^30"),
            BridgeError::Spray(s) => write!(f, "spray: {s}"),
        }
    }
}

impl std::error::Error for BridgeError {}

impl From<HgError> for BridgeError {
    fn from(e: HgError) -> Self {
        BridgeError::Graph(e)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BridgeStats {
    /// `MatVec` stages outsourced through the fleet.
    pub sprayed_matvecs: usize,
    /// Edges evaluated at the Condenser.
    pub condenser_edges: usize,
}

pub struct HypergraphBridge {
    pub engine: SprayEngine,
    pub stats: BridgeStats,
}

fn to_int(x: Fp) -> i64 {
    let v = x.value();
    if v > FP / 2 {
        -((FP - v) as i64)
    } else {
        v as i64
    }
}

fn from_int(v: i64) -> Fp {
    if v >= 0 {
        Fp::new(v as u64)
    } else {
        Fp::new(FP - v.unsigned_abs())
    }
}

/// Stable key of a public matrix: the same weight reuses its projection across stages and graphs.
fn weight_key(rows: u32, cols: u32, m: &[Fp]) -> u64 {
    let mut h = Sha256::new();
    h.update(b"dragons-breath/hg-matvec");
    h.update(rows.to_le_bytes());
    h.update(cols.to_le_bytes());
    for v in m {
        h.update(v.value().to_le_bytes());
    }
    u64::from_le_bytes(h.finalize()[..8].try_into().unwrap())
}

impl HypergraphBridge {
    /// Run sprayed `MatVec` edges on an external [`FleetProvider`].
    pub fn with_provider(cfg: SprayConfig, provider: Box<dyn FleetProvider>) -> Self {
        HypergraphBridge { engine: SprayEngine::with_provider(cfg, provider), stats: BridgeStats::default() }
    }

    /// Run sprayed `MatVec` edges on an in-process **simulated** fleet (tests/benchmarks only).
    pub fn new_simulated(cfg: SprayConfig) -> Self {
        HypergraphBridge { engine: SprayEngine::new_simulated(cfg), stats: BridgeStats::default() }
    }

    fn matvec(&mut self, edge: usize, rows: u32, cols: u32, m: &[Fp], xs: &[&Vec<Fp>]) -> Result<Vec<Vec<Fp>>, BridgeError> {
        let (r, c) = (rows as usize, cols as usize);
        let b = xs.first().map_or(0, |x| x.len());
        let ints: Vec<Vec<i64>> = xs.iter().map(|col| col.iter().map(|&v| to_int(v)).collect()).collect();
        let xmax: Vec<i128> = ints.iter().map(|col| col.iter().map(|&v| (v as i128).abs()).max().unwrap_or(0)).collect();
        let mi: Vec<i64> = m.iter().map(|&v| to_int(v)).collect();
        for i in 0..r {
            let bound: i128 = (0..c).map(|j| (mi[i * c + j] as i128).abs() * xmax[j]).sum();
            if bound >= RANGE {
                return Err(BridgeError::Range { edge, bound: bound as u128 });
            }
        }
        let mut x = Mat::zeros(b, c);
        for (j, col) in ints.iter().enumerate() {
            for (row, &v) in col.iter().enumerate() {
                x.d[row * c + j] = lift(v);
            }
        }
        let key = weight_key(rows, cols, m);
        let weight = || {
            let mut w = Mat::zeros(c, r);
            for i in 0..r {
                for j in 0..c {
                    w.d[j * r + i] = lift(mi[i * c + j]);
                }
            }
            w
        };
        let y = self.engine.product(key, weight, &x).map_err(BridgeError::Spray)?;
        self.stats.sprayed_matvecs += 1;
        Ok((0..r).map(|i| (0..b).map(|row| from_int(centered(y.d[row * r + i]))).collect()).collect())
    }

    /// Evaluate `hg` on every row of `inputs` (one input vector per batch row), outsourcing `MatVec`.
    pub fn eval_sprayed(&mut self, hg: &OpenHypergraph, inputs: &[Vec<Fp>]) -> Result<Vec<Vec<Fp>>, BridgeError> {
        let b = inputs.len();
        if b == 0 {
            return Err(BridgeError::Shape("empty batch"));
        }
        if inputs.iter().any(|row| row.len() != hg.inputs().len()) {
            return Err(HgError::InputLen.into());
        }
        let layers = hg.stratify_parallel_layers()?;
        // vals[wire][row]
        let mut vals: Vec<Vec<Fp>> = vec![Vec::new(); hg.num_wires()];
        for (k, &w) in hg.inputs().iter().enumerate() {
            vals[w as usize] = inputs.iter().map(|row| row[k]).collect();
        }
        for l in 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                let (op, src, tgt) = (hg.ops()[e], hg.sources(e), hg.targets(e));
                let outs: Vec<Vec<Fp>> = match op {
                    Op::MatVec { rows, cols, .. } => {
                        let xs: Vec<&Vec<Fp>> = src.iter().map(|&w| &vals[w as usize]).collect();
                        self.matvec(e, rows, cols, hg.payload(e), &xs)?
                    }
                    _ => {
                        let mut outs = vec![Vec::with_capacity(b); tgt.len()];
                        let mut o = vec![Fp::new(0); tgt.len()];
                        for row in 0..b {
                            let ins: Vec<Fp> = src.iter().map(|&w| vals[w as usize][row]).collect();
                            op.eval(hg.payload(e), &ins, &mut o, e)?;
                            for (col, &v) in outs.iter_mut().zip(&o) {
                                col.push(v);
                            }
                        }
                        self.stats.condenser_edges += 1;
                        outs
                    }
                };
                for (&w, v) in tgt.iter().zip(outs) {
                    vals[w as usize] = v;
                }
            }
        }
        Ok((0..b).map(|row| hg.outputs().iter().map(|&w| vals[w as usize][row]).collect()).collect())
    }

    /// `rev(fwd(x), q) = J_f(x)^T q` with both legs of the optic run through the fleet, per batch row:
    /// returns `(f(x_b), J^T q_b)` for every row.
    #[allow(clippy::type_complexity)]
    pub fn vjp_sprayed(
        &mut self,
        optic: &OpticHypergraph,
        xs: &[Vec<Fp>],
        qs: &[Vec<Fp>],
    ) -> Result<(Vec<Vec<Fp>>, Vec<Vec<Fp>>), BridgeError> {
        if xs.len() != qs.len() {
            return Err(BridgeError::Shape("x and q batches differ"));
        }
        let fwd = self.eval_sprayed(&optic.fwd, xs)?;
        let n_out = optic.fwd.outputs().len().checked_sub(optic.residual_wires.len()).ok_or(BridgeError::Shape("residuals"))?;
        let mut ys = Vec::with_capacity(xs.len());
        let mut rev_in = Vec::with_capacity(xs.len());
        for (out, q) in fwd.iter().zip(qs) {
            if q.len() != n_out {
                return Err(HgError::InputLen.into());
            }
            let (y, m) = out.split_at(n_out);
            ys.push(y.to_vec());
            rev_in.push([m, q].concat());
        }
        let dx = self.eval_sprayed(&optic.rev, &rev_in)?;
        Ok((ys, dx))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dragons_breath_core::security::SecurityTier;
    use dsig_hypergraph::{test_circuit, test_optic, Sort};

    fn cfg() -> SprayConfig {
        // 25% stragglers, 10% poisoners; TestFast because the toy matrices are far below any real tier's
        // minimum inner dimension.
        let mut c = SprayConfig::default();
        c.tier = SecurityTier::TestFast;
        c.loss = 0.25;
        c.byzantine = 0.10;
        c
    }

    fn fp(v: i64) -> Fp {
        from_int(v)
    }

    fn batch(rows: usize, width: usize, seed: i64) -> Vec<Vec<Fp>> {
        (0..rows).map(|b| (0..width).map(|j| fp(((b * 31 + j * 17) as i64 * seed) % 61 - 30)).collect()).collect()
    }

    #[test]
    fn weightless_ramp_runs_graphs_of_any_width() {
        let g = test_circuit("optic_linear").unwrap();
        let xs = batch(4, 4, 13);
        let mut cfg = SprayConfig::default();
        cfg.weightless_ramp = true;
        cfg.loss = 0.25;
        cfg.byzantine = 0.10;
        let mut br = HypergraphBridge::new_simulated(cfg);
        let got = br.eval_sprayed(&g, &xs).unwrap();
        let want: Vec<_> = xs.iter().map(|x| g.eval::<Fp>(x).unwrap()).collect();
        assert_eq!(got, want);
    }

    #[test]
    fn int_roundtrip() {
        for v in [0i64, 1, -1, 123456, -123456, 1 << 40, -(1 << 40)] {
            assert_eq!(to_int(from_int(v)), v);
        }
    }

    /// A graph with every Condenser-side operation plus three `MatVec`s: tensor/compose of singletons.
    fn mixed_graph() -> OpenHypergraph {
        let mat = |r: usize, c: usize, s: i64| -> Vec<Fp> { (0..r * c).map(|i| fp((i as i64 * s) % 7 - 3)).collect() };
        let mv = |r: u32, c: u32, s: i64| OpenHypergraph::singleton(Op::MatVec { rows: r, cols: c, at: 0 }, &mat(r as usize, c as usize, s));
        // inputs: x1 (6), x2 (6), act (Field), idx (Index)
        let a = mv(4, 6, 3).tensor(&mv(4, 6, 5));
        let muls = (0..4).map(|_| OpenHypergraph::singleton(Op::Mul, &[])).reduce(|p, q| p.tensor(&q)).unwrap();
        let head = a.compose(&muls).unwrap().compose(&mv(3, 4, 2)).unwrap();
        // tail on [act, idx]: Lookup(GateIndex(act, idx))
        let table: Vec<Fp> = (0..8).map(|i| fp(i * i - 9)).collect();
        let gate = OpenHypergraph::singleton(Op::GateIndex, &[]).compose(&OpenHypergraph::singleton(Op::Lookup { len: 8, at: 0 }, &table)).unwrap();
        // outputs [y0, y1, y2, g, c] -> [5 y0, y1 + y2, g, 11]
        let y = head.tensor(&gate).tensor(&OpenHypergraph::singleton(Op::Const(fp(11)), &[]));
        let post = OpenHypergraph::singleton(Op::Scale(fp(5)), &[])
            .tensor(&OpenHypergraph::singleton(Op::Add, &[]))
            .tensor(&OpenHypergraph::identity(&[Sort::Field, Sort::Field]));
        y.compose(&post).unwrap()
    }

    #[test]
    fn forward_matches_cleartext_under_stragglers_and_poisoners() {
        let g = mixed_graph();
        g.validate().unwrap();
        assert_eq!(g.input_sorts(), vec![Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Field, Sort::Index]);
        let rows = 7;
        let mut xs = batch(rows, 13, 7);
        for (b, row) in xs.iter_mut().enumerate() {
            row[12] = fp((b % 2) as i64); // act in {0,1}
            row.push(fp((b % 8) as i64)); // idx
        }
        let mut br = HypergraphBridge::new_simulated(cfg());
        let got = br.eval_sprayed(&g, &xs).unwrap();
        let want: Vec<Vec<Fp>> = xs.iter().map(|x| g.eval::<Fp>(x).unwrap()).collect();
        assert_eq!(got, want);
        assert_eq!(br.stats.sprayed_matvecs, 3);
        assert!(br.engine.stats.slash_certs > 0, "poisoners should have been caught");
        assert_eq!(br.engine.stats.honest_blamed, 0);
    }

    #[test]
    fn vjp_matches_cleartext_optic() {
        for name in ["optic_linear", "optic_index"] {
            let optic = test_optic(name).unwrap();
            let n_in = optic.fwd.inputs().len();
            let n_out = optic.fwd.outputs().len() - optic.residual_wires.len();
            let rows = 6;
            let mut xs = batch(rows, n_in, 5);
            if name == "optic_index" {
                for (b, x) in xs.iter_mut().enumerate() {
                    x[0] = fp((b % 8) as i64);
                }
            }
            let qs = batch(rows, n_out, 3);
            let mut br = HypergraphBridge::new_simulated(cfg());
            let (ys, dxs) = br.vjp_sprayed(&optic, &xs, &qs).unwrap();
            for b in 0..rows {
                let (y, dx) = optic.vjp::<Fp>(&xs[b], &qs[b]).unwrap();
                assert_eq!(ys[b], y, "{name} y row {b}");
                assert_eq!(dxs[b], dx, "{name} dx row {b}");
            }
            if name == "optic_linear" {
                assert_eq!(br.stats.sprayed_matvecs, 2);
            }
        }
    }

    #[test]
    fn full_field_payloads_are_refused_not_wrapped() {
        let big = test_circuits_with_matvec();
        let mut br = HypergraphBridge::new_simulated(cfg());
        let g = &big;
        let xs = batch(3, g.inputs().len(), 11);
        match br.eval_sprayed(g, &xs) {
            Err(BridgeError::Range { .. }) => {}
            other => panic!("expected a range refusal, got {other:?}"),
        }
    }

    fn test_circuits_with_matvec() -> OpenHypergraph {
        dsig_hypergraph::test_circuits()
            .iter()
            .map(|(_, g)| g)
            .find(|g| g.ops().iter().any(|o| matches!(o, Op::MatVec { .. })) && g.params().iter().any(|f| to_int(*f).unsigned_abs() > 1 << 40))
            .expect("a pinned circuit with a full-field matrix")
            .clone()
    }

    #[test]
    fn pinned_linear_circuit_forward() {
        let g = test_circuit("optic_linear").unwrap();
        let xs = batch(5, 4, 9);
        let mut br = HypergraphBridge::new_simulated(cfg());
        let got = br.eval_sprayed(&g, &xs).unwrap();
        let want: Vec<_> = xs.iter().map(|x| g.eval::<Fp>(x).unwrap()).collect();
        assert_eq!(got, want);
    }
}
