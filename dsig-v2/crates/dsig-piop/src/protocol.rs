//! The transcript schedule shared by prover and verifier: which tables commit, which run a
//! zerocheck, which run a GKR, which columns each phase evaluates, and the leaf and gate
//! formulas both sides apply.

use std::collections::HashMap;

use crate::ir::{BusTerm, ColumnKind, Cubic, EvalPoly, Expr, PiopDescriptor, Table};
use dsig_field::{Ext5, Fp, Transcript, WordChannel};

pub(crate) const LABEL_STATEMENT: &[u8] = b"dsig-piop/v1/statement";
pub(crate) const LABEL_PUBLIC: &[u8] = b"dsig-piop/public";
pub(crate) const LABEL_DEFERRED: &[u8] = b"dsig-piop/deferred";
pub(crate) const LABEL_COMMIT: &[u8] = b"dsig-piop/commit";
pub(crate) const LABEL_EVALS: &[u8] = b"dsig-piop/evals";
pub(crate) const LABEL_EVAL_SUM: &[u8] = b"dsig-piop/eval-check-sum";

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

/// The eval-check terms whose polynomial `V` lives on one table, grouped by value expression:
/// each group is one sum `sum_rows W(row) value(row)` with a weight `W` the verifier computes.
pub(crate) struct EvalTable {
    pub(crate) table: usize,
    /// `(check, term)` members of each group; the group's value is the first member's.
    pub(crate) groups: Vec<Vec<(usize, usize)>>,
    pub(crate) refs: Vec<usize>,
}

#[derive(Default)]
struct TableSchedule {
    zerocheck: Option<usize>,
    gkr: Option<usize>,
    eval: Option<usize>,
}

pub(crate) struct Schedule {
    pub(crate) committed: Vec<usize>,
    pub(crate) zerochecks: Vec<Zerocheck>,
    pub(crate) gkrs: Vec<Gkr>,
    pub(crate) evals: Vec<EvalTable>,
    by_table: Vec<TableSchedule>,
}

/// Column ids are dense within a validated table. Scanning a mask preserves
/// the sorted, duplicate-free order of the opening claims.
fn references<'a>(table: &Table, exprs: impl Iterator<Item = &'a Expr>) -> Vec<usize> {
    let mut used = vec![false; table.columns().len()];
    for expr in exprs {
        expr.mark_columns(&mut used);
    }
    used.into_iter().enumerate().filter_map(|(i, seen)| seen.then_some(i)).collect()
}

impl Schedule {
    pub(crate) fn new(desc: &PiopDescriptor) -> Self {
        #[derive(Default)]
        struct Bucket {
            gates: Vec<usize>,
            terms: Vec<(usize, usize)>,
            groups: Vec<Vec<(usize, usize)>>,
        }

        let mut buckets: Vec<_> = desc.tables().iter().map(|_| Bucket::default()).collect();
        for (i, gate) in desc.poly_gates().iter().enumerate() {
            buckets[gate.table()].gates.push(i);
        }
        for (b, bus) in desc.buses().iter().enumerate() {
            for (k, term) in bus.terms().iter().enumerate() {
                buckets[term.table()].terms.push((b, k));
            }
        }
        // Intern by structural equality within each table. Only the vectors
        // determine transcript order, including the first occurrence of a value.
        let mut ids = HashMap::new();
        for (c, check) in desc.eval_checks().iter().enumerate() {
            for (k, term) in check.terms().iter().enumerate() {
                let p = term.poly();
                let groups = &mut buckets[p.table()].groups;
                let id = ids.entry((p.table(), p.value())).or_insert_with(|| {
                    groups.push(Vec::new());
                    groups.len() - 1
                });
                groups[*id].push((c, k));
            }
        }
        drop(ids);

        let mut committed = Vec::new();
        let mut zerochecks = Vec::new();
        let mut gkrs = Vec::new();
        let mut evals = Vec::new();
        let mut by_table = Vec::with_capacity(buckets.len());
        for (ti, Bucket { gates, terms, groups }) in buckets.into_iter().enumerate() {
            let table = &desc.tables()[ti];
            let mut index = TableSchedule::default();
            if table.columns().iter().any(|c| c.kind() == ColumnKind::Committed) {
                committed.push(ti);
            }
            if !gates.is_empty() {
                let refs = references(table, gates.iter().map(|&g| desc.poly_gates()[g].expr()));
                let degree = gates.iter().map(|&g| desc.poly_gates()[g].expr().degree()).max().unwrap() + 1;
                let cubic = gates.iter().map(|&g| desc.poly_gates()[g].expr().cubic_affine()).collect();
                index.zerocheck = Some(zerochecks.len());
                zerochecks.push(Zerocheck { table: ti, gates, cubic, refs, degree });
            }
            if !terms.is_empty() {
                let refs = references(table, terms.iter().flat_map(|&(b, k)| {
                    let term = &desc.buses()[b].terms()[k];
                    core::iter::once(term.numerator()).chain(term.tuple())
                }));
                index.gkr = Some(gkrs.len());
                gkrs.push(Gkr { table: ti, terms, refs });
            }
            if !groups.is_empty() {
                let refs = references(table, groups.iter().map(|g| eval_value(desc, g[0])));
                index.eval = Some(evals.len());
                evals.push(EvalTable { table: ti, groups, refs });
            }
            by_table.push(index);
        }
        Self { committed, zerochecks, gkrs, evals, by_table }
    }

    pub(crate) fn zerocheck(&self, table: usize) -> Option<(usize, &Zerocheck)> {
        self.by_table[table].zerocheck.map(|i| (i, &self.zerochecks[i]))
    }

    pub(crate) fn gkr(&self, table: usize) -> Option<(usize, &Gkr)> {
        self.by_table[table].gkr.map(|i| (i, &self.gkrs[i]))
    }

    pub(crate) fn eval(&self, table: usize) -> Option<(usize, &EvalTable)> {
        self.by_table[table].eval.map(|i| (i, &self.evals[i]))
    }
}

/// The value expression of eval term `(check, term)`.
pub(crate) fn eval_value(desc: &PiopDescriptor, (c, k): (usize, usize)) -> &crate::ir::Expr {
    desc.eval_checks()[c].terms()[k].poly().value()
}

/// `x^e` for every exponent `e <= max` when the table is small, else by squaring.
struct Powers {
    x: Ext5,
    table: Vec<Ext5>,
}

impl Powers {
    const TABLE_MAX: u64 = 1 << 20;

    fn new(x: Ext5, max: u64) -> Self {
        let table = if max <= Self::TABLE_MAX { powers(x, max as usize + 1) } else { Vec::new() };
        Self { x, table }
    }

    fn get(&self, e: u64) -> Ext5 {
        match self.table.get(e as usize) {
            Some(v) => *v,
            None => self.x.pow(e),
        }
    }
}

/// `sum_rows weight(row) value(row) rho^exponent(row)` over the public and preprocessed columns
/// `cols` (the polynomial of a term's factor at `rho`).
fn eval_poly_at(desc: &PiopDescriptor, cols: &[Vec<Vec<Fp>>], p: &EvalPoly, pw: &Powers) -> Ext5 {
    let tc = &cols[p.table()];
    (0..desc.tables()[p.table()].rows())
        .map(|x| {
            let wv = tc[p.weight()][x] * p.value().eval(|c| tc[c][x]);
            if wv == Fp::ZERO { Ext5::ZERO } else { pw.get(tc[p.exponent()][x].value()).mul_base(wv) }
        })
        .sum()
}

/// For every eval table and group, the weight of each row:
/// `W(row) = sum_{(c, k)} cw[c] coeff rho^shift F(rho) weight(row) rho^exponent(row)`, so that
/// `sum_tables sum_groups sum_rows W value = sum_c cw[c] (check c at rho)`. Reads only public and
/// preprocessed columns of `cols`.
pub(crate) fn eval_weights(desc: &PiopDescriptor, cols: &[Vec<Vec<Fp>>], plan: &[EvalTable], rho: Ext5, cw: &[Ext5]) -> Vec<Vec<Vec<Ext5>>> {
    let max_exp = desc.eval_checks().iter().map(|c| c.degree()).max().unwrap_or(0);
    let pw = Powers::new(rho, max_exp);
    plan.iter()
        .map(|et| {
            let rows = desc.tables()[et.table].rows();
            let tc = &cols[et.table];
            et.groups
                .iter()
                .map(|g| {
                    let mut w = vec![Ext5::ZERO; rows];
                    for &(c, k) in g {
                        let term = &desc.eval_checks()[c].terms()[k];
                        let f = term.factor().map_or(Ext5::ONE, |f| eval_poly_at(desc, cols, f, &pw));
                        let scale = cw[c] * f * pw.get(term.shift()).mul_base(term.coeff());
                        let p = term.poly();
                        for (x, wx) in w.iter_mut().enumerate() {
                            let wt = tc[p.weight()][x];
                            if wt != Fp::ZERO {
                                *wx += scale * pw.get(tc[p.exponent()][x].value()).mul_base(wt);
                            }
                        }
                    }
                    w
                })
                .collect()
        })
        .collect()
}

/// Whether some eval term's factor reads a column in `deferred` (its value at `rho` would not
/// be computable by the verifier).
pub(crate) fn factor_reads_deferred(desc: &PiopDescriptor, deferred: &[(usize, usize)]) -> bool {
    desc.eval_checks().iter().flat_map(|c| c.terms()).filter_map(|t| t.factor()).any(|f| {
        f.value().columns().iter().any(|&c| deferred.binary_search(&(f.table(), c)).is_ok())
    })
}

/// Whether `deferred` is a strictly increasing list of public columns of `desc`, none of them
/// read by an eval term's factor.
pub(crate) fn deferred_ok(desc: &PiopDescriptor, deferred: &[(usize, usize)]) -> bool {
    !factor_reads_deferred(desc, deferred)
        && deferred.windows(2).all(|w| w[0] < w[1])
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
/// not absorbed (the caller's commitment binds them); the list of them is. Second-phase public
/// columns are not absorbed here: they are fixed after the second-phase challenge and absorbed
/// then ([`absorb_second_public`]).
pub(crate) fn bind_statement<T: WordChannel>(desc: &PiopDescriptor, cols: &[Vec<Vec<Fp>>], deferred: &[(usize, usize)], t: &mut T) {
    t.absorb_bytes(LABEL_STATEMENT, desc.pin());
    if !deferred.is_empty() {
        let list: Vec<u64> = deferred.iter().flat_map(|&(ti, ci)| [ti as u64, ci as u64]).collect();
        t.absorb_words(LABEL_DEFERRED, &list);
    }
    for (ti, table) in desc.tables().iter().enumerate() {
        for (ci, c) in table.columns().iter().enumerate() {
            if c.kind() == ColumnKind::Public && !c.second_phase() && deferred.binary_search(&(ti, ci)).is_err() {
                t.absorb_field(LABEL_PUBLIC, &cols[ti][ci]);
            }
        }
    }
}

pub(crate) const LABEL_SECOND_PUBLIC: &[u8] = b"dsig-piop/zk/phase2-public";

/// Absorb the second-phase public columns, in table and column order.
pub(crate) fn absorb_second_public(desc: &PiopDescriptor, cols: &[Vec<Vec<Fp>>], t: &mut Transcript) {
    if let Some(sp) = desc.second_phase() {
        for &(ti, ci) in sp.columns() {
            if desc.tables()[ti].columns()[ci].kind() == ColumnKind::Public {
                t.absorb_fp(LABEL_SECOND_PUBLIC, &cols[ti][ci]);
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

/// The tuple challenges of the term-folded fractional sum: `beta^0 .. beta^{A-1}` for a tuple's
/// entries (`A` = [`max_arity`]) and `beta^A`, which multiplies the bus index ([`bus_alpha`]).
pub(crate) fn bus_powers(desc: &PiopDescriptor, beta: Ext5) -> (Vec<Ext5>, Ext5) {
    let arity = max_arity(desc);
    let mut bpows = powers(beta, arity + 1);
    let bus_pow = bpows.pop().unwrap();
    (bpows, bus_pow)
}

/// The leaf offset of bus `b`: `alpha - beta^A b`. A leaf denominator `alpha - beta^A b -
/// sum_k beta^k t_k` is the tuple `t` padded with zeros to `A` entries and extended by `b`,
/// compressed at `beta`; tuples of different buses differ in that entry, so one fractional sum
/// over every bus is zero only if each bus balances (up to the count of `piop_sound`).
pub(crate) fn bus_alpha(alpha: Ext5, bus_pow: Ext5, b: usize) -> Ext5 {
    alpha - bus_pow * Ext5::from_base(Fp::new(b as u64))
}

/// The term variables of a table with `k` bus terms: `ceil(log2 k)`. Its fractional-sum tree
/// has `log_rows + term_vars(k)` variables, term `i`'s row `x` at leaf `i 2^log_rows + x`.
pub(crate) fn term_vars(k: usize) -> usize {
    k.next_power_of_two().trailing_zeros() as usize
}

#[test]
fn indexed_schedule_matches_descriptor_scans() {
    use crate::test_common::{DESCRIPTORS, load};

    let sorted = |mut ids: Vec<usize>| {
        ids.sort_unstable();
        ids.dedup();
        ids
    };
    for (name, cbor, pin) in DESCRIPTORS {
        let desc = load(cbor, pin);
        let plan = Schedule::new(&desc);
        let (mut zi, mut gi) = (0, 0);
        for ti in 0..desc.tables().len() {
            let gates: Vec<_> = desc.poly_gates().iter().enumerate()
                .filter_map(|(i, g)| (g.table() == ti).then_some(i)).collect();
            let terms: Vec<_> = desc.buses().iter().enumerate().flat_map(|(b, bus)| {
                bus.terms().iter().enumerate().filter_map(move |(k, t)| (t.table() == ti).then_some((b, k)))
            }).collect();
            assert_eq!(plan.zerocheck(ti).is_none(), gates.is_empty(), "{name}/{ti}");
            assert_eq!(plan.gkr(ti).is_none(), terms.is_empty(), "{name}/{ti}");
            if let Some((i, z)) = plan.zerocheck(ti) {
                assert_eq!((i, z.table), (zi, ti));
                assert_eq!(z.gates, gates);
                assert_eq!(z.refs, sorted(gates.iter().flat_map(|&i| desc.poly_gates()[i].expr().columns()).collect()));
                zi += 1;
            }
            if let Some((i, g)) = plan.gkr(ti) {
                assert_eq!((i, g.table), (gi, ti));
                assert_eq!(g.terms, terms);
                assert_eq!(g.refs, sorted(terms.iter().flat_map(|&(b, k)| desc.buses()[b].terms()[k].columns()).collect()));
                gi += 1;
            }
        }
        assert_eq!((plan.zerochecks.len(), plan.gkrs.len()), (zi, gi));
    }
}
