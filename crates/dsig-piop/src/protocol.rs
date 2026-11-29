//! The transcript schedule shared by prover and verifier: which tables commit, which run a
//! zerocheck, which run a GKR, which columns each phase evaluates, and the leaf and gate
//! formulas both sides apply.

use crate::ir::{BusTerm, ColumnKind, Cubic, PiopDescriptor, Table};
use dsig_field::{Ext5, Fp, Transcript};

pub(crate) const LABEL_STATEMENT: &[u8] = b"dsig-piop/v1/statement";
pub(crate) const LABEL_PUBLIC: &[u8] = b"dsig-piop/public";
pub(crate) const LABEL_DEFERRED: &[u8] = b"dsig-piop/deferred";
pub(crate) const LABEL_COMMIT: &[u8] = b"dsig-piop/commit";
pub(crate) const LABEL_EVALS: &[u8] = b"dsig-piop/evals";

pub(crate) struct Zerocheck {
    pub(crate) table: usize,
    pub(crate) gates: Vec<usize>,
    pub(crate) cubic: Vec<Option<Cubic>>,
    pub(crate) refs: Vec<usize>,
    pub(crate) degree: usize,
}

pub(crate) struct Gkr {
    pub(crate) table: usize,
    /// `(bus, term)` pairs located on this table, in bus order.
    pub(crate) terms: Vec<(usize, usize)>,
    pub(crate) refs: Vec<usize>,
}

pub(crate) struct Schedule {
    pub(crate) committed: Vec<usize>,
    pub(crate) zerochecks: Vec<Zerocheck>,
    pub(crate) gkrs: Vec<Gkr>,
}

impl Schedule {
    pub(crate) fn new(desc: &PiopDescriptor) -> Self {
        let mut committed = Vec::new();
        let mut zerochecks = Vec::new();
        let mut gkrs = Vec::new();
        for (ti, table) in desc.tables().iter().enumerate() {
            if table.columns().iter().any(|c| c.kind() == ColumnKind::Committed) {
                committed.push(ti);
            }
            let gates: Vec<usize> =
                desc.poly_gates().iter().enumerate().filter(|(_, g)| g.table() == ti).map(|(i, _)| i).collect();
            if !gates.is_empty() {
                let mut refs: Vec<usize> = gates.iter().flat_map(|&g| desc.poly_gates()[g].expr().columns()).collect();
                refs.sort_unstable();
                refs.dedup();
                let degree = gates.iter().map(|&g| desc.poly_gates()[g].expr().degree()).max().unwrap() + 1;
                let cubic = gates.iter().map(|&g| desc.poly_gates()[g].expr().cubic_affine()).collect();
                zerochecks.push(Zerocheck { table: ti, gates, cubic, refs, degree });
            }
            let terms: Vec<(usize, usize)> = desc
                .buses()
                .iter()
                .enumerate()
                .flat_map(|(b, bus)| bus.terms().iter().enumerate().filter(|(_, t)| t.table() == ti).map(move |(k, _)| (b, k)))
                .collect();
            if !terms.is_empty() {
                let mut refs: Vec<usize> = terms.iter().flat_map(|&(b, k)| desc.buses()[b].terms()[k].columns()).collect();
                refs.sort_unstable();
                refs.dedup();
                gkrs.push(Gkr { table: ti, terms, refs });
            }
        }
        Self { committed, zerochecks, gkrs }
    }
}

/// Whether `deferred` is a strictly increasing list of public columns of `desc`.
pub(crate) fn deferred_ok(desc: &PiopDescriptor, deferred: &[(usize, usize)]) -> bool {
    deferred.windows(2).all(|w| w[0] < w[1])
        && deferred.iter().all(|&(ti, ci)| {
            desc.tables().get(ti).and_then(|t| t.columns().get(ci)).is_some_and(|c| c.kind() == ColumnKind::Public)
        })
}

/// Whether the prover sends the value of column `(ti, ci)` at each evaluation point, leaving a
/// claim for the caller: committed columns and deferred public ones.
pub(crate) fn is_sent(table: &Table, deferred: &[(usize, usize)], ti: usize, ci: usize) -> bool {
    match table.columns()[ci].kind() {
        ColumnKind::Committed => true,
        ColumnKind::Public => deferred.binary_search(&(ti, ci)).is_ok(),
        ColumnKind::Preprocessed => false,
    }
}

/// Bind the descriptor and the public inputs before anything else. Deferred public columns are
/// not absorbed (the caller's commitment binds them); the list of them is.
pub(crate) fn bind_statement(desc: &PiopDescriptor, cols: &[Vec<Vec<Fp>>], deferred: &[(usize, usize)], t: &mut Transcript) {
    t.absorb(LABEL_STATEMENT, desc.pin());
    if !deferred.is_empty() {
        let list: Vec<u8> = deferred.iter().flat_map(|&(ti, ci)| [(ti as u64).to_le_bytes(), (ci as u64).to_le_bytes()]).flatten().collect();
        t.absorb(LABEL_DEFERRED, &list);
    }
    for (ti, table) in desc.tables().iter().enumerate() {
        for (ci, c) in table.columns().iter().enumerate() {
            if c.kind() == ColumnKind::Public && deferred.binary_search(&(ti, ci)).is_err() {
                t.absorb_fp(LABEL_PUBLIC, &cols[ti][ci]);
            }
        }
    }
}

pub(crate) fn powers(x: Ext5, n: usize) -> Vec<Ext5> {
    let mut out = Vec::with_capacity(n);
    let mut acc = Ext5::ONE;
    for _ in 0..n {
        out.push(acc);
        acc *= x;
    }
    out
}

/// `col -> position in refs` (refs are sorted).
pub(crate) fn slots(table: &Table, refs: &[usize]) -> Vec<usize> {
    let mut slot = vec![usize::MAX; table.columns().len()];
    for (k, &c) in refs.iter().enumerate() {
        slot[c] = k;
    }
    slot
}

/// `sum_j gamma^j g_j`.
pub(crate) fn gate_combination(desc: &PiopDescriptor, gates: &[usize], gpows: &[Ext5], col: impl Fn(usize) -> Ext5) -> Ext5 {
    gates.iter().zip(gpows).map(|(&g, p)| *p * desc.poly_gates()[g].expr().eval(&col)).sum()
}

fn gate_line_base(
    desc: &PiopDescriptor,
    zc: &Zerocheck,
    gpows: &[Ext5],
    slot: &[usize],
    lo: &[Ext5],
    step: &[Ext5],
    degree: usize,
    out: &mut [Ext5],
    work: &mut [Ext5],
) -> bool {
    if !lo[2..].iter().chain(&step[2..]).all(|v| v.as_base().is_some()) {
        return false;
    }
    let points = degree + 1;
    let cols = lo.len() - 2;
    let mut rows = vec![Fp::ZERO; points * cols];
    for x in 0..points {
        for c in 0..cols {
            rows[x * cols + c] = if x == 0 {
                lo[c + 2].as_base().unwrap()
            } else {
                rows[(x - 1) * cols + c] + step[c + 2].as_base().unwrap()
            };
        }
    }
    work[..points].fill(Ext5::ZERO);
    for (g, cubic) in zc.cubic.iter().enumerate() {
        if let Some(cubic) = cubic {
            let mut input = cubic.input.eval(&|c| lo[2 + slot[c]].as_base().unwrap());
            let input_step = cubic.input.eval_step(&|c| step[2 + slot[c]].as_base().unwrap());
            let mut output = lo[2 + slot[cubic.output]].as_base().unwrap();
            let output_step = step[2 + slot[cubic.output]].as_base().unwrap();
            for x in 0..points {
                if x != 1 {
                    let cube = input * input * input;
                    let value = if cubic.negated { cube - output } else { output - cube };
                    work[x] += gpows[g].mul_base(value);
                }
                input += input_step;
                output += output_step;
            }
        } else {
            for x in 0..points {
                if x != 1 {
                    let value = desc.poly_gates()[zc.gates[g]].expr().eval(|c| rows[x * cols + slot[c]]);
                    work[x] += gpows[g].mul_base(value);
                }
            }
        }
    }
    let (mut eq, mut mask) = (lo[0], lo[1]);
    for x in 0..points {
        if x != 1 {
            out[x] += eq * mask * work[x];
        }
        eq += step[0];
        mask += step[1];
    }
    true
}

/// Evaluate a zerocheck at every point on one adjacent-pair line, reusing each cubic gate's
/// affine input and slope. `work` has `(degree + 1) * (lo.len() + 1)` cells.
pub(crate) fn gate_line(
    desc: &PiopDescriptor,
    zc: &Zerocheck,
    gpows: &[Ext5],
    slot: &[usize],
    lo: &[Ext5],
    step: &[Ext5],
    degree: usize,
    out: &mut [Ext5],
    work: &mut [Ext5],
) {
    if gate_line_base(desc, zc, gpows, slot, lo, step, degree, out, work) {
        return;
    }
    let k = lo.len();
    let points = degree + 1;
    for x in 0..points {
        for c in 0..k {
            work[x * k + c] = if x == 0 { lo[c] } else { work[(x - 1) * k + c] + step[c] };
        }
    }
    let sums = points * k;
    work[sums..sums + points].fill(Ext5::ZERO);
    for (g, cubic) in zc.cubic.iter().enumerate() {
        if let Some(cubic) = cubic {
            let mut input = cubic.input.eval(&|c| lo[2 + slot[c]]);
            let input_step = cubic.input.eval_step(&|c| step[2 + slot[c]]);
            let mut output = lo[2 + slot[cubic.output]];
            let output_step = step[2 + slot[cubic.output]];
            for x in 0..points {
                if x != 1 {
                    let cube = input * input * input;
                    let value = if cubic.negated { cube - output } else { output - cube };
                    let row = &work[x * k..(x + 1) * k];
                    debug_assert_eq!(
                        value,
                        desc.poly_gates()[zc.gates[g]].expr().eval(|c| row[2 + slot[c]]),
                        "gate {} at {x}: {cubic:?}",
                        desc.poly_gates()[zc.gates[g]].name()
                    );
                    work[sums + x] += gpows[g] * value;
                }
                input += input_step;
                output += output_step;
            }
        } else {
            for x in 0..points {
                if x != 1 {
                    let row = &work[x * k..(x + 1) * k];
                    let value = desc.poly_gates()[zc.gates[g]].expr().eval(|c| row[2 + slot[c]]);
                    work[sums + x] += gpows[g] * value;
                }
            }
        }
    }
    for x in 0..points {
        if x != 1 {
            out[x] += work[x * k] * work[x * k + 1] * work[sums + x];
        }
    }
}

/// A term's leaf `(numerator, alpha - sum_k beta^k tuple_k)` at one row or point.
pub(crate) fn leaf(term: &BusTerm, alpha: Ext5, bpows: &[Ext5], col: impl Fn(usize) -> Ext5) -> (Ext5, Ext5) {
    let compressed: Ext5 = term.tuple().iter().zip(bpows).map(|(e, b)| *b * e.eval(&col)).sum();
    (term.numerator().eval(&col), alpha - compressed)
}

/// The same leaf on a base-field row.
pub(crate) fn leaf_base(term: &BusTerm, alpha: Ext5, bpows: &[Ext5], col: impl Fn(usize) -> Fp) -> (Ext5, Ext5) {
    let compressed: Ext5 = term.tuple().iter().zip(bpows).map(|(e, b)| *b * e.eval(&col)).sum();
    (Ext5::from_base(term.numerator().eval(&col)), alpha - compressed)
}

/// The widest tuple of any bus (how many powers of beta are needed).
pub(crate) fn max_arity(desc: &PiopDescriptor) -> usize {
    desc.buses().iter().flat_map(|b| b.terms()).map(|t| t.tuple().len()).max().unwrap_or(0)
}
