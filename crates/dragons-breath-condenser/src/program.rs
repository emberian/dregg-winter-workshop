//! Tensor programs: a DAG of outsourced contractions and condenser barriers over `M31` fixed point.
//!
//! A program mixes two kinds of stage.
//! * **Contractions** `Y = A W` with `A` private and `W` public ([`Op::Contract`]). These are the only
//!   stages handed to an [`Outsourcer`] (in production: spray, catalyze, ignite on the untrusted miner
//!   pool). The weights are public and referenced by [`WeightRef`].
//! * **Condenser stages**: everything else. Products of two private operands ([`Op::MatMulPriv`],
//!   [`Op::BatchedEinsum`]), elementwise sums, the nonlinear barriers (`RmsNorm`, `SiLU`, `GeLU`, `Softmax`,
//!   `RoPE`, `Clip`), their VJPs and the `SgdUpdate`. They run inside the attested condenser, in the clear
//!   from the condenser's point of view.
//!
//! [`TensorProgram::backward`] appends the reverse-mode VJP of a forward program as more nodes of the same
//! IR, so a training step is one DAG.
//!
//! ## Fixed point and the range invariant
//! Values are signed integers with `FRAC = 8` fractional bits (`ONE = 256`). An `M31` element represents
//! an integer through its centered representative, which is unique exactly for `|x| <= RANGE = 2^30 - 1`.
//! Every node therefore carries a static bound `B` with `|value| <= B <= RANGE`:
//!
//! * a leaf (`Input`, `Param`, `Public`) declares its bound, and it is enforced when values are supplied;
//! * a contraction `A W` with inner dimension `k` produces an accumulator at scale `2^(2*FRAC)` bounded by
//!   `k * B_A * B_W`. The program refuses to be built unless `k * B_A * B_W <= RANGE`, i.e. each product
//!   must satisfy `B_A * B_W <= RANGE / k` (about `2^30 / fan_in`). Under that condition the field value of
//!   the accumulator is its exact integer value, so it cannot wrap mod `M31`;
//! * the condenser then **requantizes** ([`requantize`]): a rounded shift right by `FRAC`, which takes the
//!   accumulator back to scale `2^FRAC` with bound `(k * B_A * B_W + 2^(FRAC-1)) >> FRAC`;
//! * every nonlinear barrier maps into a bounded range that is a function of its input bound
//!   (`Softmax` into `[0, ONE]`, `RmsNorm` into `sqrt(cols) * ONE`, `Clip` into `[lo, hi]`, ...), so chains
//!   of layers re-enter the range after each barrier instead of accumulating scale.
//!
//! The analysis is a worst-case interval bound on max-abs values, so it is conservative: a chain that is
//! safe on real data may still be rejected when the declared leaf bounds are loose. [`run_clear`] and
//! [`run_private`] additionally check that every computed value is within its static bound.
//!
//! The nonlinear barriers are evaluated in `f64` on the fixed-point values and re-quantized. Clear and
//! private execution share this code, so they agree bit for bit on any one platform; results are not
//! promised to match across platforms with different `libm` implementations.

use dragons_breath_core::field::{centered, lift, matmul, Mat, Xof};
use std::collections::HashMap;

pub const FRAC: u32 = 8;
pub const ONE: i64 = 1 << FRAC;
/// Largest magnitude whose `M31` representative is unambiguous: `(P - 1) / 2`.
pub const RANGE: i64 = (1 << 30) - 1;
/// Variance floor of `RmsNorm`, on the real scale.
const RMS_EPS: f64 = 1e-3;

pub type NodeId = usize;

/// A public weight, named by the id of its `Public` node in the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WeightRef(pub NodeId);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProgramError {
    Shape(String),
    /// A node's worst-case value (or a contraction's worst-case accumulator, `bound`) would leave
    /// `[-RANGE, RANGE]` and could wrap mod `M31`.
    Range { node: NodeId, bound: i128 },
    /// A supplied leaf exceeds the bound it declared.
    LeafOutOfBound { node: NodeId, declared: i64, actual: i64 },
    /// A computed value exceeded its static bound. Indicates a bug in the bound analysis.
    BoundViolated { node: NodeId, bound: i64, actual: i64 },
    MissingLeaf(NodeId),
    Unsupported(&'static str),
    Backend(String),
}

impl std::fmt::Display for ProgramError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ProgramError {}

// ---------------------------------------------------------------------------------------------
// Signed fixed-point matrices
// ---------------------------------------------------------------------------------------------

/// Signed fixed-point matrix, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IMat {
    pub r: usize,
    pub c: usize,
    pub d: Vec<i64>,
}

impl IMat {
    pub fn zeros(r: usize, c: usize) -> IMat {
        IMat { r, c, d: vec![0; r * c] }
    }
    pub fn from_f64(r: usize, c: usize, mut f: impl FnMut(usize, usize) -> f64) -> IMat {
        let mut m = IMat::zeros(r, c);
        for i in 0..r {
            for j in 0..c {
                m.d[i * c + j] = quant(f(i, j));
            }
        }
        m
    }
    pub fn to_f64(&self) -> Vec<f64> {
        self.d.iter().map(|&x| unquant(x)).collect()
    }
    pub fn t(&self) -> IMat {
        let mut o = IMat::zeros(self.c, self.r);
        for i in 0..self.r {
            for j in 0..self.c {
                o.d[j * self.r + i] = self.d[i * self.c + j];
            }
        }
        o
    }
    pub fn max_abs(&self) -> i64 {
        self.d.iter().map(|x| x.abs()).max().unwrap_or(0)
    }
    /// Lift into `M31` (two's-complement style: negatives become `P - |x|`).
    pub fn to_field(&self) -> Mat {
        Mat::from_vec(self.r, self.c, self.d.iter().map(|&x| lift(x)).collect())
    }
    /// Centered representatives of a field matrix.
    pub fn from_field(m: &Mat) -> IMat {
        IMat { r: m.r, c: m.c, d: m.d.iter().map(|&x| centered(x)).collect() }
    }
}

fn quant(x: f64) -> i64 {
    (x * ONE as f64).round() as i64
}
fn unquant(x: i64) -> f64 {
    x as f64 / ONE as f64
}

/// Exact integer product; fails if any entry leaves `[-RANGE, RANGE]` (where the field path would wrap).
pub fn imatmul(a: &IMat, b: &IMat) -> Result<IMat, ProgramError> {
    if a.c != b.r {
        return Err(ProgramError::Shape(format!("imatmul {}x{} by {}x{}", a.r, a.c, b.r, b.c)));
    }
    let mut o = IMat::zeros(a.r, b.c);
    for i in 0..a.r {
        for k in 0..a.c {
            let av = a.d[i * a.c + k];
            if av == 0 {
                continue;
            }
            for j in 0..b.c {
                o.d[i * b.c + j] += av * b.d[k * b.c + j];
            }
        }
    }
    let m = o.max_abs();
    if m > RANGE {
        return Err(ProgramError::Range { node: usize::MAX, bound: m as i128 });
    }
    Ok(o)
}

/// The condenser's rescaling between stages: a rounded arithmetic shift right by `FRAC`, taking a
/// contraction accumulator (scale `2^(2 FRAC)`) back to scale `2^FRAC`.
pub fn requantize(acc: &IMat) -> IMat {
    IMat { r: acc.r, c: acc.c, d: acc.d.iter().map(|&x| requant_scalar(x)).collect() }
}

fn requant_scalar(x: i64) -> i64 {
    (x + (1 << (FRAC - 1))) >> FRAC
}

// ---------------------------------------------------------------------------------------------
// The IR
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    /// Private client data; every entry satisfies `|x| <= bound`.
    Input { r: usize, c: usize, bound: i64 },
    /// Private trainable parameter held inside the condenser.
    Param { r: usize, c: usize, bound: i64 },
    /// Public weight held by every miner.
    Public { r: usize, c: usize, bound: i64 },
    /// Outsourced contraction `A W` (`A W^T` when `trans_w`), `A` private, `W` public.
    Contract { a: NodeId, w: NodeId, trans_w: bool },
    /// In-condenser contraction with both operands private: `op(A) op(B)`, `op` = optional transpose.
    MatMulPriv { a: NodeId, b: NodeId, ta: bool, tb: bool },
    /// `batch` independent products; operands stack the batch on rows (`batch * rows` by `cols`).
    BatchedEinsum { a: NodeId, b: NodeId, batch: usize, ta: bool, tb: bool },
    Add { a: NodeId, b: NodeId },
    Sub { a: NodeId, b: NodeId },
    Neg { a: NodeId },
    // Condenser barriers
    RmsNorm { a: NodeId },
    Silu { a: NodeId },
    Gelu { a: NodeId },
    Softmax { a: NodeId },
    /// Rotary embedding: row `i` is position `pos0 + i`; columns are split into heads of `head_dim`
    /// (even), and each pair `(2p, 2p+1)` within a head is rotated by `pos * 10000^(-2p / head_dim)`.
    /// `inverse` rotates the other way (this is the VJP of the forward rotation).
    Rope { a: NodeId, head_dim: usize, pos0: usize, inverse: bool },
    Clip { a: NodeId, lo: i64, hi: i64 },
    SiluVjp { x: NodeId, dy: NodeId },
    GeluVjp { x: NodeId, dy: NodeId },
    RmsNormVjp { x: NodeId, dy: NodeId },
    /// `y` is the softmax output.
    SoftmaxVjp { y: NodeId, dy: NodeId },
    ClipVjp { x: NodeId, dy: NodeId, lo: i64, hi: i64 },
    /// `param - round(grad / 2^lr_shift)`, `lr_shift >= 1`.
    SgdUpdate { param: NodeId, grad: NodeId, lr_shift: u32 },
}

impl Op {
    pub fn is_outsourced(&self) -> bool {
        matches!(self, Op::Contract { .. })
    }
    pub fn is_barrier(&self) -> bool {
        matches!(
            self,
            Op::RmsNorm { .. }
                | Op::Silu { .. }
                | Op::Gelu { .. }
                | Op::Softmax { .. }
                | Op::Rope { .. }
                | Op::Clip { .. }
                | Op::SiluVjp { .. }
                | Op::GeluVjp { .. }
                | Op::RmsNormVjp { .. }
                | Op::SoftmaxVjp { .. }
                | Op::ClipVjp { .. }
                | Op::SgdUpdate { .. }
        )
    }
    pub fn is_leaf(&self) -> bool {
        matches!(self, Op::Input { .. } | Op::Param { .. } | Op::Public { .. })
    }
    /// Operand nodes.
    pub fn deps(&self) -> Vec<NodeId> {
        match self {
            Op::Input { .. } | Op::Param { .. } | Op::Public { .. } => vec![],
            Op::Contract { a, w, .. } => vec![*a, *w],
            Op::MatMulPriv { a, b, .. } | Op::BatchedEinsum { a, b, .. } | Op::Add { a, b } | Op::Sub { a, b } => vec![*a, *b],
            Op::Neg { a }
            | Op::RmsNorm { a }
            | Op::Silu { a }
            | Op::Gelu { a }
            | Op::Softmax { a }
            | Op::Rope { a, .. }
            | Op::Clip { a, .. } => vec![*a],
            Op::SiluVjp { x, dy } | Op::GeluVjp { x, dy } | Op::RmsNormVjp { x, dy } | Op::ClipVjp { x, dy, .. } => vec![*x, *dy],
            Op::SoftmaxVjp { y, dy } => vec![*y, *dy],
            Op::SgdUpdate { param, grad, .. } => vec![*param, *grad],
        }
    }
}

fn shape_err(m: &str) -> ProgramError {
    ProgramError::Shape(m.to_string())
}

fn sat(x: i128) -> i64 {
    x.clamp(0, i64::MAX as i128 / 4) as i64
}

fn ceil_f(x: f64) -> i64 {
    sat(x.ceil() as i128)
}

#[derive(Clone, Debug, Default)]
pub struct TensorProgram {
    pub ops: Vec<Op>,
    pub shapes: Vec<(usize, usize)>,
    /// Static max-abs bound of each node, at scale `2^FRAC`.
    pub bounds: Vec<i64>,
}

impl TensorProgram {
    pub fn new() -> Self {
        Self::default()
    }

    /// Append a node. Checks shapes, that public weights only feed contractions, and the range invariant
    /// (see the module docs): a contraction whose worst-case accumulator could leave `[-RANGE, RANGE]`
    /// is an error.
    pub fn add(&mut self, op: Op) -> Result<NodeId, ProgramError> {
        let id = self.ops.len();
        for dep in op.deps() {
            if dep >= id {
                return Err(shape_err("forward reference"));
            }
        }
        // Public weights are visible to miners; they may only be the `w` of a contraction.
        let private_deps: Vec<NodeId> = match &op {
            Op::Contract { a, .. } => vec![*a],
            o => o.deps(),
        };
        if private_deps.iter().any(|&d| matches!(self.ops[d], Op::Public { .. })) {
            return Err(shape_err("a public weight may only be the weight of a contraction"));
        }
        let (shape, bound) = self.shape_and_bound(id, &op)?;
        if bound > RANGE {
            return Err(ProgramError::Range { node: id, bound: bound as i128 });
        }
        self.ops.push(op);
        self.shapes.push(shape);
        self.bounds.push(bound);
        Ok(id)
    }

    fn sh(&self, n: NodeId) -> (usize, usize) {
        self.shapes[n]
    }

    fn shape_and_bound(&self, id: NodeId, op: &Op) -> Result<((usize, usize), i64), ProgramError> {
        let mm = |ar: (usize, usize), ta: bool, br: (usize, usize), tb: bool| -> Result<((usize, usize), usize), ProgramError> {
            let a = if ta { (ar.1, ar.0) } else { ar };
            let b = if tb { (br.1, br.0) } else { br };
            if a.1 != b.0 {
                Err(shape_err("inner dimensions differ"))
            } else {
                Ok(((a.0, b.1), a.1))
            }
        };
        // accumulator `fan_in * ba * bw` must be representable; returns the requantized bound
        let contraction_bound = |fan_in: usize, ba: i64, bw: i64| -> Result<i64, ProgramError> {
            let acc = fan_in as i128 * ba as i128 * bw as i128;
            if acc > RANGE as i128 {
                return Err(ProgramError::Range { node: id, bound: acc });
            }
            Ok(requant_scalar(acc as i64))
        };
        let b = |n: NodeId| self.bounds[n];
        Ok(match op {
            Op::Input { r, c, bound } | Op::Param { r, c, bound } | Op::Public { r, c, bound } => {
                if *bound < 0 || *bound > RANGE {
                    return Err(ProgramError::Range { node: id, bound: *bound as i128 });
                }
                ((*r, *c), *bound)
            }
            Op::Contract { a, w, trans_w } => {
                if !matches!(self.ops[*w], Op::Public { .. }) {
                    return Err(shape_err("Contract needs a public weight"));
                }
                let (s, k) = mm(self.sh(*a), false, self.sh(*w), *trans_w)?;
                (s, contraction_bound(k, b(*a), b(*w))?)
            }
            Op::MatMulPriv { a, b: bb, ta, tb } => {
                let (s, k) = mm(self.sh(*a), *ta, self.sh(*bb), *tb)?;
                (s, contraction_bound(k, b(*a), b(*bb))?)
            }
            Op::BatchedEinsum { a, b: bb, batch, ta, tb } => {
                let (ar, br) = (self.sh(*a), self.sh(*bb));
                if *batch == 0 || ar.0 % batch != 0 || br.0 % batch != 0 {
                    return Err(shape_err("batch does not divide rows"));
                }
                let (o, k) = mm((ar.0 / batch, ar.1), *ta, (br.0 / batch, br.1), *tb)?;
                ((o.0 * batch, o.1), contraction_bound(k, b(*a), b(*bb))?)
            }
            Op::Add { a, b: bb } | Op::Sub { a, b: bb } => {
                if self.sh(*a) != self.sh(*bb) {
                    return Err(shape_err("elementwise shapes differ"));
                }
                (self.sh(*a), b(*a).saturating_add(b(*bb)))
            }
            Op::Neg { a } => (self.sh(*a), b(*a)),
            Op::Clip { a, lo, hi } => {
                if lo > hi {
                    return Err(shape_err("clip range is empty"));
                }
                (self.sh(*a), b(*a).min(lo.abs().max(hi.abs())))
            }
            Op::Silu { a } | Op::Gelu { a } => (self.sh(*a), b(*a).saturating_add(1)),
            Op::Softmax { a } => (self.sh(*a), ONE),
            Op::RmsNorm { a } => {
                let s = self.sh(*a);
                // |x_j| / sqrt(mean(x^2) + eps) <= sqrt(cols); also at most |x| / sqrt(eps)
                let by_cols = ceil_f((s.1 as f64).sqrt() * ONE as f64) + 1;
                let by_eps = ceil_f(b(*a) as f64 / RMS_EPS.sqrt()) + 1;
                (s, by_cols.min(by_eps))
            }
            Op::Rope { a, head_dim, .. } => {
                let s = self.sh(*a);
                if *head_dim == 0 || head_dim % 2 != 0 || s.1 % head_dim != 0 {
                    return Err(shape_err("rope head_dim must be even and divide the columns"));
                }
                (s, ceil_f(b(*a) as f64 * std::f64::consts::SQRT_2) + 2)
            }
            Op::SiluVjp { x, dy } | Op::GeluVjp { x, dy } => {
                if self.sh(*x) != self.sh(*dy) {
                    return Err(shape_err("vjp shapes differ"));
                }
                // derivatives of SiLU and the tanh-GeLU lie in [-0.13, 1.13]
                (self.sh(*x), ceil_f(b(*dy) as f64 * 1.2) + 2)
            }
            Op::ClipVjp { x, dy, .. } => {
                if self.sh(*x) != self.sh(*dy) {
                    return Err(shape_err("vjp shapes differ"));
                }
                (self.sh(*x), b(*dy))
            }
            Op::SoftmaxVjp { y, dy } => {
                if self.sh(*y) != self.sh(*dy) {
                    return Err(shape_err("vjp shapes differ"));
                }
                (self.sh(*y), b(*dy).saturating_mul(2).saturating_add(2))
            }
            Op::RmsNormVjp { x, dy } => {
                if self.sh(*x) != self.sh(*dy) {
                    return Err(shape_err("vjp shapes differ"));
                }
                // out_j = r dy_j - r^3 x_j <x, dy> / n with r <= 1/sqrt(eps): |out| <= r (1 + sqrt(n)) |dy|
                let s = self.sh(*x);
                let f = (1.0 + (s.1 as f64).sqrt()) / RMS_EPS.sqrt();
                (s, ceil_f(b(*dy) as f64 * f * 1.001) + 2)
            }
            Op::SgdUpdate { param, grad, lr_shift } => {
                if !matches!(self.ops[*param], Op::Param { .. }) || self.sh(*param) != self.sh(*grad) {
                    return Err(shape_err("SgdUpdate needs a Param and an equal-shape grad"));
                }
                if *lr_shift == 0 || *lr_shift > 40 {
                    return Err(shape_err("lr_shift must be in 1..=40"));
                }
                let step = (b(*grad) >> lr_shift) + 1;
                (self.sh(*param), b(*param).saturating_add(step))
            }
        })
    }

    /// `(outsourced contractions, condenser barriers)`.
    pub fn counts(&self) -> (usize, usize) {
        (
            self.ops.iter().filter(|o| o.is_outsourced()).count(),
            self.ops.iter().filter(|o| o.is_barrier()).count(),
        )
    }

    /// Reverse-mode VJP. `seed` is the node holding the cotangent of `out`. New nodes are appended to the
    /// program. Returns the gradient node of every `Param` reachable from `out`, plus any node in `wrt`.
    pub fn backward(&mut self, out: NodeId, seed: NodeId, wrt: &[NodeId]) -> Result<HashMap<NodeId, NodeId>, ProgramError> {
        if out >= self.ops.len() || seed >= self.ops.len() || self.sh(out) != self.sh(seed) {
            return Err(shape_err("seed must have the shape of the output"));
        }
        let mut grads: HashMap<NodeId, NodeId> = HashMap::new();
        grads.insert(out, seed);
        for n in (0..=out).rev() {
            let Some(&g) = grads.get(&n) else { continue };
            let op = self.ops[n].clone();
            let mut contributions: Vec<(NodeId, NodeId)> = Vec::new();
            match op {
                Op::Contract { a, w, trans_w } => {
                    let da = self.add(Op::Contract { a: g, w, trans_w: !trans_w })?;
                    contributions.push((a, da));
                }
                Op::MatMulPriv { a, b, ta, tb } => {
                    // C = op(A) op(B); both cotangents are again products of {g, A, B} with flags
                    let (da, db) = match (ta, tb) {
                        (false, false) => ((g, b, false, true), (a, g, true, false)),
                        (true, false) => ((b, g, false, true), (a, g, false, false)),
                        (false, true) => ((g, b, false, false), (g, a, true, false)),
                        (true, true) => ((b, g, true, true), (g, a, true, true)),
                    };
                    let da = self.add(Op::MatMulPriv { a: da.0, b: da.1, ta: da.2, tb: da.3 })?;
                    let db = self.add(Op::MatMulPriv { a: db.0, b: db.1, ta: db.2, tb: db.3 })?;
                    contributions.push((a, da));
                    contributions.push((b, db));
                }
                Op::BatchedEinsum { a, b, batch, ta, tb } => {
                    let (da, db) = match (ta, tb) {
                        (false, false) => ((g, b, false, true), (a, g, true, false)),
                        (true, false) => ((b, g, false, true), (a, g, false, false)),
                        (false, true) => ((g, b, false, false), (g, a, true, false)),
                        (true, true) => ((b, g, true, true), (g, a, true, true)),
                    };
                    let da = self.add(Op::BatchedEinsum { a: da.0, b: da.1, batch, ta: da.2, tb: da.3 })?;
                    let db = self.add(Op::BatchedEinsum { a: db.0, b: db.1, batch, ta: db.2, tb: db.3 })?;
                    contributions.push((a, da));
                    contributions.push((b, db));
                }
                Op::Add { a, b } => {
                    contributions.push((a, g));
                    contributions.push((b, g));
                }
                Op::Sub { a, b } => {
                    let ng = self.add(Op::Neg { a: g })?;
                    contributions.push((a, g));
                    contributions.push((b, ng));
                }
                Op::Neg { a } => {
                    let ng = self.add(Op::Neg { a: g })?;
                    contributions.push((a, ng));
                }
                Op::Silu { a } => contributions.push((a, self.add(Op::SiluVjp { x: a, dy: g })?)),
                Op::Gelu { a } => contributions.push((a, self.add(Op::GeluVjp { x: a, dy: g })?)),
                Op::RmsNorm { a } => contributions.push((a, self.add(Op::RmsNormVjp { x: a, dy: g })?)),
                Op::Softmax { a } => contributions.push((a, self.add(Op::SoftmaxVjp { y: n, dy: g })?)),
                Op::Clip { a, lo, hi } => contributions.push((a, self.add(Op::ClipVjp { x: a, dy: g, lo, hi })?)),
                Op::Rope { a, head_dim, pos0, inverse } => {
                    contributions.push((a, self.add(Op::Rope { a: g, head_dim, pos0, inverse: !inverse })?))
                }
                Op::Input { .. } | Op::Param { .. } | Op::Public { .. } => {}
                _ => return Err(ProgramError::Unsupported("vjp of a backward or update node")),
            }
            for (node, contrib) in contributions {
                let merged = match grads.get(&node) {
                    Some(&old) => self.add(Op::Add { a: old, b: contrib })?,
                    None => contrib,
                };
                grads.insert(node, merged);
            }
        }
        Ok(grads.into_iter().filter(|(k, _)| matches!(self.ops[*k], Op::Param { .. }) || wrt.contains(k)).collect())
    }
}

// ---------------------------------------------------------------------------------------------
// Condenser barriers: fixed-point nonlinearities shared by the clear and private paths
// ---------------------------------------------------------------------------------------------

fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

const GELU_K: f64 = 0.797_884_560_802_865_4; // sqrt(2 / pi)
const GELU_A: f64 = 0.044_715;

fn gelu(x: f64) -> f64 {
    0.5 * x * (1.0 + (GELU_K * (x + GELU_A * x * x * x)).tanh())
}

fn gelu_grad(x: f64) -> f64 {
    let t = (GELU_K * (x + GELU_A * x * x * x)).tanh();
    0.5 * (1.0 + t) + 0.5 * x * (1.0 - t * t) * GELU_K * (1.0 + 3.0 * GELU_A * x * x)
}

/// Unary barriers: `RmsNorm`, `Silu`, `Gelu`, `Softmax`, `Rope`, `Clip`.
pub fn apply_unary(op: &Op, x: &IMat) -> IMat {
    let mut o = IMat::zeros(x.r, x.c);
    match op {
        Op::Silu { .. } => {
            for (d, &v) in o.d.iter_mut().zip(&x.d) {
                let f = unquant(v);
                *d = quant(f * sigmoid(f));
            }
        }
        Op::Gelu { .. } => {
            for (d, &v) in o.d.iter_mut().zip(&x.d) {
                *d = quant(gelu(unquant(v)));
            }
        }
        Op::Clip { lo, hi, .. } => {
            for (d, &v) in o.d.iter_mut().zip(&x.d) {
                *d = v.clamp(*lo, *hi);
            }
        }
        Op::RmsNorm { .. } => {
            for i in 0..x.r {
                let row = &x.d[i * x.c..(i + 1) * x.c];
                let ms = row.iter().map(|&v| unquant(v) * unquant(v)).sum::<f64>() / x.c as f64;
                let r = 1.0 / (ms + RMS_EPS).sqrt();
                for j in 0..x.c {
                    o.d[i * x.c + j] = quant(unquant(row[j]) * r);
                }
            }
        }
        Op::Softmax { .. } => {
            for i in 0..x.r {
                let row = &x.d[i * x.c..(i + 1) * x.c];
                let mx = row.iter().map(|&v| unquant(v)).fold(f64::NEG_INFINITY, f64::max);
                let e: Vec<f64> = row.iter().map(|&v| (unquant(v) - mx).exp()).collect();
                let s: f64 = e.iter().sum();
                for j in 0..x.c {
                    o.d[i * x.c + j] = quant(e[j] / s);
                }
            }
        }
        Op::Rope { head_dim, pos0, inverse, .. } => {
            let sign = if *inverse { -1.0 } else { 1.0 };
            for i in 0..x.r {
                let pos = (pos0 + i) as f64;
                for h in 0..x.c / head_dim {
                    for p in 0..head_dim / 2 {
                        let theta = pos * 10000f64.powf(-2.0 * p as f64 / *head_dim as f64);
                        let (s, c) = (sign * theta.sin(), theta.cos());
                        let j = i * x.c + h * head_dim + 2 * p;
                        let (a, b) = (unquant(x.d[j]), unquant(x.d[j + 1]));
                        o.d[j] = quant(a * c - b * s);
                        o.d[j + 1] = quant(a * s + b * c);
                    }
                }
            }
        }
        _ => unreachable!("not a unary barrier"),
    }
    o
}

/// VJP barriers. For `SoftmaxVjp`, `x` is the softmax output.
pub fn apply_vjp(op: &Op, x: &IMat, dy: &IMat) -> IMat {
    let mut o = IMat::zeros(x.r, x.c);
    match op {
        Op::SiluVjp { .. } => {
            for k in 0..x.d.len() {
                let f = unquant(x.d[k]);
                let s = sigmoid(f);
                o.d[k] = quant(unquant(dy.d[k]) * s * (1.0 + f * (1.0 - s)));
            }
        }
        Op::GeluVjp { .. } => {
            for k in 0..x.d.len() {
                o.d[k] = quant(unquant(dy.d[k]) * gelu_grad(unquant(x.d[k])));
            }
        }
        Op::ClipVjp { lo, hi, .. } => {
            for k in 0..x.d.len() {
                o.d[k] = if x.d[k] > *lo && x.d[k] < *hi { dy.d[k] } else { 0 };
            }
        }
        Op::RmsNormVjp { .. } => {
            for i in 0..x.r {
                let (xr, dr) = (&x.d[i * x.c..(i + 1) * x.c], &dy.d[i * x.c..(i + 1) * x.c]);
                let ms = xr.iter().map(|&v| unquant(v) * unquant(v)).sum::<f64>() / x.c as f64;
                let r = 1.0 / (ms + RMS_EPS).sqrt();
                let dot: f64 = xr.iter().zip(dr).map(|(&a, &b)| unquant(a) * unquant(b)).sum();
                for j in 0..x.c {
                    o.d[i * x.c + j] = quant(r * unquant(dr[j]) - r * r * r * unquant(xr[j]) * dot / x.c as f64);
                }
            }
        }
        Op::SoftmaxVjp { .. } => {
            for i in 0..x.r {
                let (yr, dr) = (&x.d[i * x.c..(i + 1) * x.c], &dy.d[i * x.c..(i + 1) * x.c]);
                let dot: f64 = yr.iter().zip(dr).map(|(&a, &b)| unquant(a) * unquant(b)).sum();
                for j in 0..x.c {
                    o.d[i * x.c + j] = quant(unquant(yr[j]) * (unquant(dr[j]) - dot));
                }
            }
        }
        _ => unreachable!("not a vjp barrier"),
    }
    o
}

fn batched_mm(a: &IMat, b: &IMat, batch: usize, ta: bool, tb: bool) -> Result<IMat, ProgramError> {
    let (ar, br) = (a.r / batch, b.r / batch);
    let mut d = Vec::new();
    let (mut rows, mut cols) = (0, 0);
    for i in 0..batch {
        let sl = |m: &IMat, rr: usize| IMat { r: rr, c: m.c, d: m.d[i * rr * m.c..(i + 1) * rr * m.c].to_vec() };
        let (x, y) = (sl(a, ar), sl(b, br));
        let p = imatmul(&if ta { x.t() } else { x }, &if tb { y.t() } else { y })?;
        rows += p.r;
        cols = p.c;
        d.extend(p.d);
    }
    Ok(IMat { r: rows, c: cols, d })
}

/// Everything that runs in the condenser, i.e. every non-leaf, non-outsourced node.
fn eval_condenser(op: &Op, v: &[IMat]) -> Result<IMat, ProgramError> {
    Ok(match op {
        Op::MatMulPriv { a, b, ta, tb } => {
            let (x, y) = (&v[*a], &v[*b]);
            requantize(&imatmul(&if *ta { x.t() } else { x.clone() }, &if *tb { y.t() } else { y.clone() })?)
        }
        Op::BatchedEinsum { a, b, batch, ta, tb } => requantize(&batched_mm(&v[*a], &v[*b], *batch, *ta, *tb)?),
        Op::Add { a, b } => IMat { r: v[*a].r, c: v[*a].c, d: v[*a].d.iter().zip(&v[*b].d).map(|(x, y)| x + y).collect() },
        Op::Sub { a, b } => IMat { r: v[*a].r, c: v[*a].c, d: v[*a].d.iter().zip(&v[*b].d).map(|(x, y)| x - y).collect() },
        Op::Neg { a } => IMat { r: v[*a].r, c: v[*a].c, d: v[*a].d.iter().map(|x| -x).collect() },
        Op::Silu { a } | Op::Gelu { a } | Op::Clip { a, .. } | Op::RmsNorm { a } | Op::Softmax { a } | Op::Rope { a, .. } => {
            apply_unary(op, &v[*a])
        }
        Op::SiluVjp { x, dy } | Op::GeluVjp { x, dy } | Op::RmsNormVjp { x, dy } | Op::ClipVjp { x, dy, .. } => {
            apply_vjp(op, &v[*x], &v[*dy])
        }
        Op::SoftmaxVjp { y, dy } => apply_vjp(op, &v[*y], &v[*dy]),
        Op::SgdUpdate { param, grad, lr_shift } => IMat {
            r: v[*param].r,
            c: v[*param].c,
            d: v[*param].d.iter().zip(&v[*grad].d).map(|(p, g)| p - ((g + (1i64 << (lr_shift - 1))) >> lr_shift)).collect(),
        },
        Op::Input { .. } | Op::Param { .. } | Op::Public { .. } | Op::Contract { .. } => {
            unreachable!("handled by the executor")
        }
    })
}

// ---------------------------------------------------------------------------------------------
// Execution
// ---------------------------------------------------------------------------------------------

/// Backend for the outsourced `X W` (or `X W^T`) contractions. `x` is the private operand lifted into
/// `M31`; the result is `x * w` over `M31` for the public weight named by `w`. The condenser reads the
/// result as centered integers and requantizes it; the static range check guarantees no wrap.
pub trait Outsourcer {
    fn contract(&mut self, x: &Mat, w: WeightRef, transpose_w: bool) -> Result<Mat, ProgramError>;
}

/// Exact in-process `M31` matmul against weights held in memory: the reference backend.
#[derive(Clone, Debug, Default)]
pub struct ClearOutsourcer {
    weights: HashMap<NodeId, Mat>,
    /// Number of `contract` calls served.
    pub calls: usize,
}

impl ClearOutsourcer {
    pub fn new() -> Self {
        Self::default()
    }
    /// Consume the backend and return its weights by node id.
    pub fn into_weights(self) -> HashMap<NodeId, Mat> {
        self.weights
    }
    pub fn insert(&mut self, w: WeightRef, m: Mat) {
        self.weights.insert(w.0, m);
    }
    /// Takes every `Public` leaf of `prog` from `leaves`.
    pub fn from_leaves(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>) -> Result<Self, ProgramError> {
        let mut o = Self::new();
        for (i, op) in prog.ops.iter().enumerate() {
            if matches!(op, Op::Public { .. }) {
                o.insert(WeightRef(i), leaves.get(&i).ok_or(ProgramError::MissingLeaf(i))?.to_field());
            }
        }
        Ok(o)
    }
}

impl Outsourcer for ClearOutsourcer {
    fn contract(&mut self, x: &Mat, w: WeightRef, transpose_w: bool) -> Result<Mat, ProgramError> {
        self.calls += 1;
        let wm = self.weights.get(&w.0).ok_or_else(|| ProgramError::Backend(format!("unknown weight {}", w.0)))?;
        let inner = if transpose_w { wm.c } else { wm.r };
        if x.c != inner {
            return Err(ProgramError::Shape(format!("contract {}x{} against weight {}x{} (transpose {transpose_w})", x.r, x.c, wm.r, wm.c)));
        }
        Ok(if transpose_w { matmul(x, &wm.transpose()) } else { matmul(x, wm) })
    }
}

fn check_leaf(prog: &TensorProgram, node: NodeId, m: &IMat) -> Result<(), ProgramError> {
    if (m.r, m.c) != prog.shapes[node] {
        return Err(ProgramError::Shape(format!("leaf {node} is {}x{}, program expects {:?}", m.r, m.c, prog.shapes[node])));
    }
    let actual = m.max_abs();
    if actual > prog.bounds[node] {
        return Err(ProgramError::LeafOutOfBound { node, declared: prog.bounds[node], actual });
    }
    Ok(())
}

type RawContract<'a> = dyn FnMut(&IMat, NodeId, bool) -> Result<IMat, ProgramError> + 'a;

fn execute(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>, public_values: bool, contract: &mut RawContract) -> Result<Vec<IMat>, ProgramError> {
    let mut v: Vec<IMat> = Vec::with_capacity(prog.ops.len());
    for (i, op) in prog.ops.iter().enumerate() {
        let val = match op {
            Op::Public { r, c, .. } if !public_values => {
                // never read by the condenser: only a contraction's weight reference uses it
                match leaves.get(&i) {
                    Some(m) => {
                        check_leaf(prog, i, m)?;
                        m.clone()
                    }
                    None => IMat::zeros(*r, *c),
                }
            }
            Op::Input { .. } | Op::Param { .. } | Op::Public { .. } => {
                let m = leaves.get(&i).ok_or(ProgramError::MissingLeaf(i))?;
                check_leaf(prog, i, m)?;
                m.clone()
            }
            Op::Contract { a, w, trans_w } => {
                let acc = contract(&v[*a], *w, *trans_w)?;
                if (acc.r, acc.c) != prog.shapes[i] {
                    return Err(ProgramError::Shape(format!("contraction {i} returned {}x{}", acc.r, acc.c)));
                }
                requantize(&acc)
            }
            o => eval_condenser(o, &v)?,
        };
        let actual = val.max_abs();
        if actual > prog.bounds[i] {
            return Err(ProgramError::BoundViolated { node: i, bound: prog.bounds[i], actual });
        }
        v.push(val);
    }
    Ok(v)
}

/// Integer reference execution: values of every node. `leaves` covers `Input`, `Param` and `Public`.
pub fn run_clear(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>) -> Result<Vec<IMat>, ProgramError> {
    let mut contract = |x: &IMat, w: NodeId, trans: bool| -> Result<IMat, ProgramError> {
        let wm = leaves.get(&w).ok_or(ProgramError::MissingLeaf(w))?;
        imatmul(x, &if trans { wm.t() } else { wm.clone() })
    };
    execute(prog, leaves, true, &mut contract)
}

/// Execution with every contraction handed to `out`, every other node evaluated in the condenser.
/// `leaves` covers `Input` and `Param`; `Public` weights are never read here (the backend holds them).
pub fn run_private(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>, out: &mut dyn Outsourcer) -> Result<Vec<IMat>, ProgramError> {
    let mut contract = |x: &IMat, w: NodeId, trans: bool| -> Result<IMat, ProgramError> {
        let y = out.contract(&x.to_field(), WeightRef(w), trans)?;
        Ok(IMat::from_field(&y))
    };
    execute(prog, leaves, false, &mut contract)
}

// ---------------------------------------------------------------------------------------------
// Demonstration programs (used by tests and the benchmark)
// ---------------------------------------------------------------------------------------------

/// A built program with deterministic synthetic leaves.
pub struct Demo {
    pub prog: TensorProgram,
    pub leaves: HashMap<NodeId, IMat>,
    pub publics: Vec<NodeId>,
    pub outputs: Vec<NodeId>,
    /// `(prediction, target)` nodes of a training demo.
    pub loss: Option<(NodeId, NodeId)>,
    /// `(param leaf, updated value node)` pairs: after a step the second becomes the first.
    pub updates: Vec<(NodeId, NodeId)>,
}

impl Demo {
    /// Reference backend holding this demo's public weights.
    pub fn outsourcer(&self) -> ClearOutsourcer {
        ClearOutsourcer::from_leaves(&self.prog, &self.leaves).expect("demo leaves include every public weight")
    }
    /// Copy the updated parameters from a run's node values back into `leaves`.
    pub fn advance(&self, leaves: &mut HashMap<NodeId, IMat>, values: &[IMat]) {
        for &(param, updated) in &self.updates {
            leaves.insert(param, values[updated].clone());
        }
    }
    /// Sum of squared errors of the loss pair, on the real scale.
    pub fn loss_value(&self, values: &[IMat]) -> Option<f64> {
        let (y, t) = self.loss?;
        Some(values[y].d.iter().zip(&values[t].d).map(|(a, b)| unquant(a - b).powi(2)).sum())
    }
}

fn synth(seed: &str, r: usize, c: usize, amp: f64) -> IMat {
    let mut x = Xof::new(&[b"DRAGONSBREATH/PROGRAM/DEMO", seed.as_bytes()]);
    IMat::from_f64(r, c, |_, _| (x.unit_f64() * 2.0 - 1.0) * amp)
}

fn bound_of(amp: f64) -> i64 {
    quant(amp)
}

/// One step of private LoRA fine-tuning. The base weight `W0 (d x d)` is public; the adapters
/// `A (d x r)`, `B (r x d)` are private parameters, each entry bounded by 1.0.
/// `H = X W0`, `Y = H + (X A) B`, cotangent `dY = clip(Y - target, +-8)`, VJPs through both paths by
/// [`TensorProgram::backward`], then `SgdUpdate` on the adapters. Outputs: `[A', B', dX]`.
pub fn lora_step(b: usize, d: usize, r: usize, lr_shift: u32) -> Result<Demo, ProgramError> {
    let mut p = TensorProgram::new();
    let x = p.add(Op::Input { r: b, c: d, bound: bound_of(1.0) })?;
    let tgt = p.add(Op::Input { r: b, c: d, bound: bound_of(8.0) })?;
    let w0 = p.add(Op::Public { r: d, c: d, bound: bound_of(0.25) })?;
    let a = p.add(Op::Param { r: d, c: r, bound: bound_of(1.0) })?;
    let bb = p.add(Op::Param { r, c: d, bound: bound_of(1.0) })?;
    let h = p.add(Op::Contract { a: x, w: w0, trans_w: false })?;
    let u = p.add(Op::MatMulPriv { a: x, b: a, ta: false, tb: false })?;
    let v = p.add(Op::MatMulPriv { a: u, b: bb, ta: false, tb: false })?;
    let y = p.add(Op::Add { a: h, b: v })?;
    let err = p.add(Op::Sub { a: y, b: tgt })?;
    let dy = p.add(Op::Clip { a: err, lo: -8 * ONE, hi: 8 * ONE })?;
    let g = p.backward(y, dy, &[x])?;
    let (ga, gb, gx) = (g[&a], g[&bb], g[&x]);
    let a2 = p.add(Op::SgdUpdate { param: a, grad: ga, lr_shift })?;
    let b2 = p.add(Op::SgdUpdate { param: bb, grad: gb, lr_shift })?;

    let mut leaves = HashMap::new();
    leaves.insert(x, synth("lora-x", b, d, 1.0));
    leaves.insert(w0, synth("lora-w0", d, d, 0.25));
    leaves.insert(a, synth("lora-a", d, r, 0.25));
    leaves.insert(bb, synth("lora-b", r, d, 0.1));
    // a learnable target: the base output plus a rank-r perturbation
    let x0 = leaves[&x].clone();
    let t1 = requantize(&imatmul(&x0, &synth("lora-t1", d, r, 0.3))?);
    let t_extra = requantize(&imatmul(&t1, &synth("lora-t2", r, d, 0.3))?);
    let base = requantize(&imatmul(&x0, &leaves[&w0])?);
    leaves.insert(tgt, IMat { r: b, c: d, d: base.d.iter().zip(&t_extra.d).map(|(a, b)| a + b).collect() });
    Ok(Demo { prog: p, leaves, publics: vec![w0], outputs: vec![a2, b2, gx], loss: Some((y, tgt)), updates: vec![(a, a2), (bb, b2)] })
}

/// Multi-layer private classifier: `X -> W1 -> RmsNorm -> SiLU -> W2 -> Softmax` with two public layers.
pub fn classifier(b: usize, d: usize, h: usize, c: usize) -> Result<Demo, ProgramError> {
    let mut p = TensorProgram::new();
    let x = p.add(Op::Input { r: b, c: d, bound: bound_of(1.0) })?;
    let w1 = p.add(Op::Public { r: d, c: h, bound: bound_of(0.3) })?;
    let w2 = p.add(Op::Public { r: h, c, bound: bound_of(0.5) })?;
    let z1 = p.add(Op::Contract { a: x, w: w1, trans_w: false })?;
    let n1 = p.add(Op::RmsNorm { a: z1 })?;
    let s1 = p.add(Op::Silu { a: n1 })?;
    let z2 = p.add(Op::Contract { a: s1, w: w2, trans_w: false })?;
    let pr = p.add(Op::Softmax { a: z2 })?;
    let mut leaves = HashMap::new();
    leaves.insert(x, synth("clf-x", b, d, 1.0));
    leaves.insert(w1, synth("clf-w1", d, h, 0.3));
    leaves.insert(w2, synth("clf-w2", h, c, 0.5));
    Ok(Demo { prog: p, leaves, publics: vec![w1, w2], outputs: vec![pr], loss: None, updates: vec![] })
}

/// Explicit heat diffusion on `b` independent `h x w` periodic fields, `steps` steps `u <- clip(S u)`.
/// Each field is flattened to a row of length `n = h * w`; `S = I + alpha * Laplacian` (5-point stencil, a
/// dimension of size 1 contributes no neighbours) is one public `n x n` banded matrix, and a `Clip` barrier
/// sits between steps. One contraction per step.
pub fn stencil(b: usize, h: usize, w: usize, steps: usize) -> Result<Demo, ProgramError> {
    let n = h * w;
    let alpha = 0.2;
    let axes = usize::from(h > 1) + usize::from(w > 1);
    let mut sm = IMat::zeros(n, n);
    let mut put = |i: usize, j: usize, v: f64| sm.d[i * n + j] += quant(v);
    for y in 0..h {
        for x in 0..w {
            let i = y * w + x;
            put(i, i, 1.0 - 2.0 * axes as f64 * alpha);
            if h > 1 {
                put(i, ((y + 1) % h) * w + x, alpha);
                put(i, ((y + h - 1) % h) * w + x, alpha);
            }
            if w > 1 {
                put(i, y * w + (x + 1) % w, alpha);
                put(i, y * w + (x + w - 1) % w, alpha);
            }
        }
    }
    let mut p = TensorProgram::new();
    let u0 = p.add(Op::Input { r: b, c: n, bound: bound_of(2.0) })?;
    let s = p.add(Op::Public { r: n, c: n, bound: sm.max_abs() })?;
    let mut cur = u0;
    for _ in 0..steps {
        let m = p.add(Op::Contract { a: cur, w: s, trans_w: false })?;
        cur = p.add(Op::Clip { a: m, lo: -4 * ONE, hi: 4 * ONE })?;
    }
    let mut leaves = HashMap::new();
    leaves.insert(u0, synth("stencil-u", b, n, 2.0));
    leaves.insert(s, sm);
    Ok(Demo { prog: p, leaves, publics: vec![s], outputs: vec![cur], loss: None, updates: vec![] })
}

// ---------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// Private (through the exact reference backend) must equal clear on every node.
    fn assert_private_equals_clear(demo: &Demo, leaves: &HashMap<NodeId, IMat>) -> Vec<IMat> {
        let clear = run_clear(&demo.prog, leaves).unwrap();
        let mut out = ClearOutsourcer::from_leaves(&demo.prog, leaves).unwrap();
        let private = run_private(&demo.prog, leaves, &mut out).unwrap();
        assert_eq!(clear, private);
        assert_eq!(out.calls, demo.prog.counts().0);
        for (i, v) in clear.iter().enumerate() {
            assert!(v.max_abs() <= demo.prog.bounds[i], "node {i}: {} > bound {}", v.max_abs(), demo.prog.bounds[i]);
        }
        clear
    }

    #[test]
    fn lora_six_sgd_steps_private_equals_clear() {
        let demo = lora_step(8, 24, 4, 6).unwrap();
        let (n_out, n_bar) = demo.prog.counts();
        assert_eq!(n_out, 2); // forward W0 and dX through W0^T
        assert!(n_bar >= 3);
        let mut leaves = demo.leaves.clone();
        let l0 = {
            let v = run_clear(&demo.prog, &leaves).unwrap();
            demo.loss_value(&v).unwrap()
        };
        for _ in 0..6 {
            let vals = assert_private_equals_clear(&demo, &leaves);
            demo.advance(&mut leaves, &vals);
        }
        let l6 = demo.loss_value(&run_clear(&demo.prog, &leaves).unwrap()).unwrap();
        assert!(l6 < l0, "loss {l0} -> {l6}");
    }

    #[test]
    fn lora_step_reduces_loss_over_many_steps() {
        let demo = lora_step(16, 32, 4, 4).unwrap();
        let mut leaves = demo.leaves.clone();
        let l0 = demo.loss_value(&run_clear(&demo.prog, &leaves).unwrap()).unwrap();
        for _ in 0..30 {
            let vals = run_clear(&demo.prog, &leaves).unwrap();
            demo.advance(&mut leaves, &vals);
        }
        let l = demo.loss_value(&run_clear(&demo.prog, &leaves).unwrap()).unwrap();
        assert!(l < l0 * 0.9, "loss {l0} -> {l}");
    }

    #[test]
    fn four_step_2d_stencil_private_equals_clear() {
        let demo = stencil(5, 8, 6, 4).unwrap();
        assert_eq!(demo.prog.counts(), (4, 4));
        let vals = assert_private_equals_clear(&demo, &demo.leaves);
        // diffusion on a torus conserves the sum up to rounding and smooths the field
        let (u0, u_end) = (&demo.leaves[&0], &vals[demo.outputs[0]]);
        let var = |m: &IMat| m.d.iter().map(|&x| unquant(x).powi(2)).sum::<f64>();
        assert!(var(u_end) < var(u0));
        // 1-D degenerate shapes also build
        assert_private_equals_clear(&stencil(3, 1, 12, 2).unwrap(), &stencil(3, 1, 12, 2).unwrap().leaves);
    }

    #[test]
    fn classifier_chain_private_equals_clear() {
        let demo = classifier(8, 24, 16, 6).unwrap();
        let vals = assert_private_equals_clear(&demo, &demo.leaves);
        let pr = &vals[demo.outputs[0]];
        for i in 0..pr.r {
            let s: i64 = pr.d[i * pr.c..(i + 1) * pr.c].iter().sum();
            assert!((s - ONE).abs() <= pr.c as i64, "softmax row sum {s}");
        }
    }

    #[test]
    fn deep_chain_with_every_barrier_private_equals_clear() {
        // X -> W -> Gelu -> W -> RoPE -> (self-attention-like batched Q K^T) -> Softmax -> Clip, all checked
        let (b, d, heads) = (6, 16, 2);
        let mut p = TensorProgram::new();
        let x = p.add(Op::Input { r: b, c: d, bound: ONE }).unwrap();
        let w1 = p.add(Op::Public { r: d, c: d, bound: 40 }).unwrap();
        let w2 = p.add(Op::Public { r: d, c: d, bound: 40 }).unwrap();
        let z = p.add(Op::Contract { a: x, w: w1, trans_w: false }).unwrap();
        let g = p.add(Op::Gelu { a: z }).unwrap();
        let q = p.add(Op::Contract { a: g, w: w2, trans_w: false }).unwrap();
        let q = p.add(Op::Rope { a: q, head_dim: d / heads, pos0: 3, inverse: false }).unwrap();
        let k = p.add(Op::RmsNorm { a: q }).unwrap();
        let s = p.add(Op::MatMulPriv { a: q, b: k, ta: false, tb: true }).unwrap();
        let s = p.add(Op::Softmax { a: s }).unwrap();
        let o = p.add(Op::BatchedEinsum { a: s, b: k, batch: 1, ta: false, tb: false }).unwrap();
        let o = p.add(Op::Clip { a: o, lo: -ONE, hi: ONE }).unwrap();
        let mut leaves = HashMap::new();
        leaves.insert(x, synth("deep-x", b, d, 1.0));
        leaves.insert(w1, synth("deep-w1", d, d, 0.15));
        leaves.insert(w2, synth("deep-w2", d, d, 0.15));
        let demo = Demo { prog: p, leaves: leaves.clone(), publics: vec![w1, w2], outputs: vec![o], loss: None, updates: vec![] };
        assert_private_equals_clear(&demo, &leaves);
    }

    #[test]
    fn contract_range_is_checked_statically() {
        // boundary: k * Ba * Bw == RANGE is accepted, one more is rejected
        let k = 7usize;
        let (ba, bw) = (1 << 14, RANGE / (7 * (1 << 14))); // 7 * 2^14 * bw <= RANGE
        let mk = |ba: i64, bw: i64| -> Result<NodeId, ProgramError> {
            let mut p = TensorProgram::new();
            let x = p.add(Op::Input { r: 2, c: k, bound: ba })?;
            let w = p.add(Op::Public { r: k, c: 3, bound: bw })?;
            p.add(Op::Contract { a: x, w, trans_w: false })
        };
        assert!(mk(ba, bw).is_ok());
        assert!(matches!(mk(ba, bw + 1), Err(ProgramError::Range { .. })));
        // chain: the second layer's declared bound comes from the first layer's requantized bound, and the
        // product that would wrap without rescaling passes with it
        let mut p = TensorProgram::new();
        let x = p.add(Op::Input { r: 2, c: 32, bound: 3000 }).unwrap();
        let w = p.add(Op::Public { r: 32, c: 32, bound: 3000 }).unwrap();
        let y1 = p.add(Op::Contract { a: x, w, trans_w: false }).unwrap();
        assert_eq!(p.bounds[y1], requant_scalar(32 * 3000 * 3000));
        // 32 * 3000 * 3000 = 2.9e8 fits; a third layer on y1 (bound 1.1e6) would need 32 * 1.1e6 * 3000 = 1e11
        assert!(matches!(p.add(Op::Contract { a: y1, w, trans_w: false }), Err(ProgramError::Range { .. })));
        // a Clip barrier re-enters the range, and then the chain continues
        let c = p.add(Op::Clip { a: y1, lo: -3000, hi: 3000 }).unwrap();
        assert_eq!(p.bounds[c], 3000);
        assert!(p.add(Op::Contract { a: c, w, trans_w: false }).is_ok());
    }

    #[test]
    fn unchecked_accumulator_would_wrap_and_checked_programs_never_do() {
        // direct demonstration of the failure the static check prevents
        let big = IMat { r: 1, c: 4, d: vec![30000; 4] };
        let wb = IMat { r: 4, c: 1, d: vec![30000; 4] };
        let exact = 4i64 * 30000 * 30000; // 3.6e9 > RANGE
        assert!(exact > RANGE);
        let wrapped = IMat::from_field(&matmul(&big.to_field(), &wb.to_field()));
        assert_ne!(wrapped.d[0], exact);
        assert!(imatmul(&big, &wb).is_err());
        let mut p = TensorProgram::new();
        let x = p.add(Op::Input { r: 1, c: 4, bound: 30000 }).unwrap();
        let w = p.add(Op::Public { r: 4, c: 1, bound: 30000 }).unwrap();
        assert!(matches!(p.add(Op::Contract { a: x, w, trans_w: false }), Err(ProgramError::Range { .. })));
    }

    #[test]
    fn leaves_over_their_declared_bound_are_rejected() {
        let demo = classifier(2, 8, 8, 3).unwrap();
        let mut leaves = demo.leaves.clone();
        leaves.get_mut(&0).unwrap().d[0] = ONE + 1;
        assert_eq!(run_clear(&demo.prog, &leaves), Err(ProgramError::LeafOutOfBound { node: 0, declared: ONE, actual: ONE + 1 }));
        let mut out = demo.outsourcer();
        assert!(matches!(run_private(&demo.prog, &leaves, &mut out), Err(ProgramError::LeafOutOfBound { .. })));
        leaves.remove(&0);
        assert_eq!(run_clear(&demo.prog, &leaves), Err(ProgramError::MissingLeaf(0)));
    }

    #[test]
    fn private_path_needs_no_public_values() {
        let demo = classifier(3, 8, 8, 3).unwrap();
        let mut leaves = demo.leaves.clone();
        let mut out = demo.outsourcer();
        for p in &demo.publics {
            leaves.remove(p);
        }
        let private = run_private(&demo.prog, &leaves, &mut out).unwrap();
        let clear = run_clear(&demo.prog, &demo.leaves).unwrap();
        for (i, op) in demo.prog.ops.iter().enumerate() {
            if !matches!(op, Op::Public { .. }) {
                assert_eq!(private[i], clear[i], "node {i}");
            }
        }
    }

    #[test]
    fn ir_rejects_bad_programs() {
        let mut p = TensorProgram::new();
        let a = p.add(Op::Input { r: 2, c: 3, bound: 10 }).unwrap();
        let w = p.add(Op::Public { r: 4, c: 5, bound: 10 }).unwrap();
        assert!(p.add(Op::Contract { a, w, trans_w: false }).is_err()); // inner dims
        assert!(p.add(Op::Add { a, b: 99 }).is_err()); // forward reference
        let pr = p.add(Op::Param { r: 2, c: 3, bound: 10 }).unwrap();
        assert!(p.add(Op::Contract { a, w: pr, trans_w: false }).is_err()); // weight must be public
        // a public weight cannot be used as a private operand, nor in a barrier
        let w2 = p.add(Op::Public { r: 3, c: 3, bound: 10 }).unwrap();
        assert!(p.add(Op::Contract { a: w2, w: w2, trans_w: false }).is_err());
        assert!(p.add(Op::Silu { a: w2 }).is_err());
        assert!(p.add(Op::SgdUpdate { param: a, grad: a, lr_shift: 3 }).is_err());
        assert!(p.add(Op::SgdUpdate { param: pr, grad: a, lr_shift: 0 }).is_err());
        assert!(p.add(Op::Rope { a, head_dim: 2, pos0: 0, inverse: false }).is_err());
        assert!(p.add(Op::Input { r: 1, c: 1, bound: RANGE + 1 }).is_err());
    }

    #[test]
    fn nonlinear_vjps_match_finite_differences() {
        // d/dx sum(f(x) . c) on a single row, for several barrier chains
        let x0 = IMat::from_f64(1, 6, |_, j| [0.5, -1.2, 0.3, 2.0, -0.7, 1.1][j]);
        let cvec = [0.3, -0.5, 0.9, 0.1, -0.2, 0.4];
        let dy = IMat::from_f64(1, 6, |_, j| cvec[j]);
        let dot = |m: &IMat| -> f64 { m.d.iter().zip(cvec).map(|(&a, c)| unquant(a) * c).sum() };
        let n = |i| Op::RmsNorm { a: i };
        let chains: Vec<(&str, Box<dyn Fn(&IMat) -> IMat + '_>, Box<dyn Fn(&IMat) -> IMat + '_>)> = vec![
            (
                "silu(rmsnorm)",
                Box::new(|x| apply_unary(&Op::Silu { a: 0 }, &apply_unary(&n(0), x))),
                Box::new(|x| {
                    let n1 = apply_unary(&n(0), x);
                    apply_vjp(&Op::RmsNormVjp { x: 0, dy: 0 }, x, &apply_vjp(&Op::SiluVjp { x: 0, dy: 0 }, &n1, &dy))
                }),
            ),
            (
                "gelu",
                Box::new(|x| apply_unary(&Op::Gelu { a: 0 }, x)),
                Box::new(|x| apply_vjp(&Op::GeluVjp { x: 0, dy: 0 }, x, &dy)),
            ),
            (
                "softmax",
                Box::new(|x| apply_unary(&Op::Softmax { a: 0 }, x)),
                Box::new(|x| apply_vjp(&Op::SoftmaxVjp { y: 0, dy: 0 }, &apply_unary(&Op::Softmax { a: 0 }, x), &dy)),
            ),
            (
                "rope",
                Box::new(|x| apply_unary(&Op::Rope { a: 0, head_dim: 6, pos0: 5, inverse: false }, x)),
                Box::new(|x| {
                    let _ = x;
                    apply_unary(&Op::Rope { a: 0, head_dim: 6, pos0: 5, inverse: true }, &dy)
                }),
            ),
        ];
        for (name, f, vjp) in chains {
            let g = vjp(&x0);
            for j in 0..6 {
                let h = 0.05;
                let (mut xp, mut xm) = (x0.clone(), x0.clone());
                xp.d[j] += (h * ONE as f64) as i64;
                xm.d[j] -= (h * ONE as f64) as i64;
                let fd = (dot(&f(&xp)) - dot(&f(&xm))) / (2.0 * h);
                assert!((fd - unquant(g.d[j])).abs() < 0.08, "{name} coord {j}: fd {fd} vs vjp {}", unquant(g.d[j]));
            }
        }
    }

    #[test]
    fn rope_inverse_undoes_rope() {
        let x = synth("rope", 5, 8, 2.0);
        let fwd = Op::Rope { a: 0, head_dim: 4, pos0: 7, inverse: false };
        let inv = Op::Rope { a: 0, head_dim: 4, pos0: 7, inverse: true };
        let back = apply_unary(&inv, &apply_unary(&fwd, &x));
        assert!(back.d.iter().zip(&x.d).all(|(a, b)| (a - b).abs() <= 1));
    }

    #[test]
    fn backward_matches_finite_differences_through_private_products() {
        // L = 1/2 |Gelu(X P)|^2 with a private parameter P; seed cotangent = the output itself
        let (b, d, m) = (6, 8, 5);
        let mut p = TensorProgram::new();
        let x = p.add(Op::Input { r: b, c: d, bound: 2 * ONE }).unwrap();
        let pm = p.add(Op::Param { r: d, c: m, bound: 2 * ONE }).unwrap();
        let z = p.add(Op::MatMulPriv { a: x, b: pm, ta: false, tb: false }).unwrap();
        let y = p.add(Op::Gelu { a: z }).unwrap();
        let g = p.backward(y, y, &[x]).unwrap();
        let (gp, gx) = (g[&pm], g[&x]);
        let mut leaves = HashMap::new();
        leaves.insert(x, synth("fd-x", b, d, 1.0));
        leaves.insert(pm, synth("fd-p", d, m, 1.0));
        let loss = |l: &HashMap<NodeId, IMat>| -> f64 {
            let v = run_clear(&p, l).unwrap();
            0.5 * v[y].d.iter().map(|&a| unquant(a).powi(2)).sum::<f64>()
        };
        let vals = run_clear(&p, &leaves).unwrap();
        for (leaf, grad) in [(pm, gp), (x, gx)] {
            let shape = p.shapes[leaf];
            for idx in [0, shape.0 * shape.1 / 2, shape.0 * shape.1 - 1] {
                let step = 16; // 1/16 on the real scale
                let (mut lp, mut lm) = (leaves.clone(), leaves.clone());
                lp.get_mut(&leaf).unwrap().d[idx] += step;
                lm.get_mut(&leaf).unwrap().d[idx] -= step;
                let fd = (loss(&lp) - loss(&lm)) / (2.0 * unquant(step));
                let an = unquant(vals[grad].d[idx]);
                assert!((fd - an).abs() < 0.15 * fd.abs().max(an.abs()) + 0.15, "leaf {leaf} idx {idx}: fd {fd} vs {an}");
            }
        }
    }

    #[test]
    fn matmul_priv_vjp_covers_every_transpose_flag_combination() {
        // L = sum(C . G) for C = op(A) op(B): dA, dB from backward must equal the closed forms via imatmul
        for (ta, tb) in [(false, false), (true, false), (false, true), (true, true)] {
            let (m, k, n) = (3usize, 4usize, 5usize);
            let ash = if ta { (k, m) } else { (m, k) };
            let bsh = if tb { (n, k) } else { (k, n) };
            let mut p = TensorProgram::new();
            let a = p.add(Op::Param { r: ash.0, c: ash.1, bound: 3 * ONE }).unwrap();
            let bn = p.add(Op::Param { r: bsh.0, c: bsh.1, bound: 3 * ONE }).unwrap();
            let c = p.add(Op::MatMulPriv { a, b: bn, ta, tb }).unwrap();
            let gseed = p.add(Op::Input { r: m, c: n, bound: ONE }).unwrap();
            let g = p.backward(c, gseed, &[]).unwrap();
            let mut leaves = HashMap::new();
            leaves.insert(a, synth("tf-a", ash.0, ash.1, 2.0));
            leaves.insert(bn, synth("tf-b", bsh.0, bsh.1, 2.0));
            leaves.insert(gseed, synth("tf-g", m, n, 1.0));
            let v = run_clear(&p, &leaves).unwrap();
            let (av, bv, gv) = (&leaves[&a], &leaves[&bn], &leaves[&gseed]);
            let opa = if ta { av.t() } else { av.clone() }; // m x k
            let opb = if tb { bv.t() } else { bv.clone() }; // k x n
            let d_opa = requantize(&imatmul(gv, &opb.t()).unwrap());
            let d_opb = requantize(&imatmul(&opa.t(), gv).unwrap());
            assert_eq!(v[g[&a]], if ta { d_opa.t() } else { d_opa }, "dA ta={ta} tb={tb}");
            assert_eq!(v[g[&bn]], if tb { d_opb.t() } else { d_opb }, "dB ta={ta} tb={tb}");
        }
    }

    #[test]
    fn batched_einsum_vjp_matches_per_batch_products() {
        let (batch, m, k, n) = (3usize, 2usize, 4usize, 3usize);
        let mut p = TensorProgram::new();
        let a = p.add(Op::Param { r: batch * m, c: k, bound: 2 * ONE }).unwrap();
        let bn = p.add(Op::Param { r: batch * k, c: n, bound: 2 * ONE }).unwrap();
        let c = p.add(Op::BatchedEinsum { a, b: bn, batch, ta: false, tb: false }).unwrap();
        let gs = p.add(Op::Input { r: batch * m, c: n, bound: ONE }).unwrap();
        let g = p.backward(c, gs, &[]).unwrap();
        let mut leaves = HashMap::new();
        leaves.insert(a, synth("be-a", batch * m, k, 1.5));
        leaves.insert(bn, synth("be-b", batch * k, n, 1.5));
        leaves.insert(gs, synth("be-g", batch * m, n, 1.0));
        let v = run_clear(&p, &leaves).unwrap();
        for i in 0..batch {
            let sl = |mat: &IMat, rows: usize| IMat { r: rows, c: mat.c, d: mat.d[i * rows * mat.c..(i + 1) * rows * mat.c].to_vec() };
            let (ai, bi, gi) = (sl(&leaves[&a], m), sl(&leaves[&bn], k), sl(&leaves[&gs], m));
            assert_eq!(sl(&v[g[&a]], m), requantize(&imatmul(&gi, &bi.t()).unwrap()));
            assert_eq!(sl(&v[g[&bn]], k), requantize(&imatmul(&ai.t(), &gi).unwrap()));
        }
    }

    #[test]
    fn sgd_update_rounds_to_nearest() {
        let mut p = TensorProgram::new();
        let w = p.add(Op::Param { r: 1, c: 4, bound: 1000 }).unwrap();
        let g = p.add(Op::Input { r: 1, c: 4, bound: 1000 }).unwrap();
        let u = p.add(Op::SgdUpdate { param: w, grad: g, lr_shift: 3 }).unwrap();
        let mut leaves = HashMap::new();
        leaves.insert(w, IMat { r: 1, c: 4, d: vec![100, 100, 100, 100] });
        leaves.insert(g, IMat { r: 1, c: 4, d: vec![8, 3, 4, -4] });
        let v = run_clear(&p, &leaves).unwrap();
        // grad/8 rounded half up: 1, 0, 1 (0.5 rounds up), 0 (-0.5 rounds up to 0)
        assert_eq!(v[u].d, vec![99, 100, 99, 100]);
    }
}
