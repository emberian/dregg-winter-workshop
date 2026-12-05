//! DC optimal power flow instances with exact integer data, in cycle form.
//!
//! A network of `buses` buses and `lines` lines (a random spanning tree plus chords), integer
//! reactances `x_l`, units with integer costs and capacities, and integer loads. The LP has one
//! variable per unit output `g` and per line flow `f`, both boxed by physical limits, and
//! * one balance row per bus: `Σ_{units at n} g − Σ_{lines out of n} f + Σ_{lines into n} f = d_n`;
//! * one Kirchhoff voltage row per chord: the reactance-weighted flows around the chord's
//!   fundamental cycle sum to zero.
//!
//! Kirchhoff's voltage law on every fundamental cycle is equivalent to the existence of bus
//! angles `θ` with `x_l f_l = θ_a − θ_b`, so this is the B-θ DC-OPF with `θ` eliminated: no
//! unbounded angle variables, every variable boxed, and every coefficient an integer, which is
//! what the exact certificate and a rounded approximate dual want.
//!
//! The step across which warm starts are measured: the two zero-cost units are lost and every
//! load rises by 10%. The generator keeps the base and the stepped case feasible (as the float
//! phase judges it) whenever it caps a line, but it does not check the stepped case before any
//! cap, so a stepped instance can be infeasible: 50-bus seed 6 is, by an exact phase-1 minimum
//! of 54.6 MW. [`super::lp::Lp::elastic`] certifies that through the same certificate, and the examples
//! report it instead of a solve.
//!
//! These are synthetic instances of the same shape as `scripts/probe_optcert/pdhg_dcopf.py`
//! (50 buses / 78 lines / 12 units / 36 loads and 300 / 470 / 60 / 216), drawn from this crate's
//! deterministic generator, not the same numbers.

use super::lp::{Lp, Q, Row, Sense, q};
use super::simplex;
use dsig_field::rng::XofRng;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Size {
    pub buses: usize,
    pub lines: usize,
    pub units: usize,
    pub loads: usize,
}

pub const BUS50: Size = Size { buses: 50, lines: 78, units: 12, loads: 36 };
pub const BUS300: Size = Size { buses: 300, lines: 470, units: 60, loads: 216 };

#[derive(Clone, Debug)]
pub struct Line {
    pub from: usize,
    pub to: usize,
    /// reactance, integer units
    pub x: i64,
    /// thermal limit, MW
    pub limit: i64,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub bus: usize,
    pub cost: i64,
    pub gmin: i64,
    pub gmax: i64,
}

#[derive(Clone, Debug)]
pub struct DcOpf {
    pub buses: usize,
    /// the first `buses − 1` lines are the spanning tree, each `(parent, child)`
    pub lines: Vec<Line>,
    pub units: Vec<Unit>,
    pub load: Vec<Q>,
}

struct Draw(XofRng);

impl Draw {
    fn below(&mut self, n: u64) -> u64 {
        // rejection sampling, no modulo bias
        let zone = u64::MAX - u64::MAX % n;
        loop {
            let v = self.0.next_u64();
            if v < zone {
                return v % n;
            }
        }
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
    fn unit(&mut self) -> f64 {
        (self.0.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }
    fn distinct(&mut self, n: usize, k: usize) -> Vec<usize> {
        let mut v: Vec<usize> = (0..n).collect();
        for i in 0..k {
            let j = i + self.below((n - i) as u64) as usize;
            v.swap(i, j);
        }
        v.truncate(k);
        v
    }
}

impl DcOpf {
    pub fn generate(size: Size, seed: u64) -> Self {
        let mut s = [0u8; 32];
        s[..8].copy_from_slice(&seed.to_le_bytes());
        s[8..16].copy_from_slice(b"dcopf-v1");
        let mut r = Draw(XofRng::from_seed(s));
        let n = size.buses;
        let mut lines = Vec::new();
        let mut seen = BTreeSet::new();
        for i in 1..n {
            let p = r.below(i as u64) as usize;
            seen.insert((p, i));
            lines.push((p, i));
        }
        while lines.len() < size.lines {
            let (a, b) = (r.below(n as u64) as usize, r.below(n as u64) as usize);
            let (a, b) = (a.min(b), a.max(b));
            if a != b && seen.insert((a, b)) {
                lines.push((a, b));
            }
        }
        let xs: Vec<i64> = lines.iter().map(|_| r.range(5, 30)).collect();
        let gen_bus = r.distinct(n, size.units);
        let units: Vec<Unit> = gen_bus
            .iter()
            .enumerate()
            .map(|(k, &bus)| {
                let gmax = r.range(100, 400);
                let cost = if k < 2 { 0 } else { r.range(10, 60) };
                Unit { bus, cost, gmin: if k < 2 { 0 } else { gmax / 10 }, gmax }
            })
            .collect();
        let load_bus = r.distinct(n, size.loads);
        let raw: Vec<i64> = load_bus.iter().map(|_| r.range(20, 90)).collect();
        let total_raw: i64 = raw.iter().sum();
        let target: i64 = units.iter().map(|u| u.gmax).sum::<i64>() / 2;
        let mut load = vec![q(0); n];
        for (&b, &w) in load_bus.iter().zip(&raw) {
            load[b] = q(w * target / total_raw);
        }
        let mut net = DcOpf {
            buses: n,
            lines: lines.iter().zip(&xs).map(|(&(from, to), &x)| Line { from, to, x, limit: i64::MAX / 4 }).collect(),
            units,
            load,
        };
        // limits: the unconstrained merit-order flows times U[1.5, 3], at least 80 MW
        let g0 = net.merit_order();
        let f0 = net.flows(&g0);
        for (l, f) in net.lines.iter_mut().zip(&f0) {
            l.limit = ((f.abs() * (1.5 + 1.5 * r.unit())).ceil() as i64).max(80);
        }
        // cap the heaviest lines below their merit-order flow, one at a time, keeping the base
        // and the stepped case feasible, until 8 caps hold
        let mut order: Vec<usize> = (0..net.lines.len()).collect();
        order.sort_by(|&a, &b| f0[b].abs().total_cmp(&f0[a].abs()));
        let mut caps = 0;
        for k in order {
            let old = net.lines[k].limit;
            net.lines[k].limit = ((f0[k].abs() * 0.85).floor() as i64).max(5);
            if net.feasible() && net.step().feasible() {
                caps += 1;
            } else {
                net.lines[k].limit = old;
            }
            if caps == 8 {
                break;
            }
        }
        net
    }

    /// Both zero-cost units lost, every load +10%.
    pub fn step(&self) -> Self {
        let mut s = self.clone();
        for u in s.units.iter_mut().filter(|u| u.cost == 0) {
            u.gmin = 0;
            u.gmax = 0;
        }
        let k = Q::new(BigInt::from(11), BigInt::from(10));
        for d in s.load.iter_mut() {
            *d = &*d * &k;
        }
        s
    }

    fn feasible(&self) -> bool {
        // calibration trusts the float phase (a cap infeasible by less than its tolerance would
        // be kept); the exact solves of the base and the stepped LP are what decide
        simplex::solve_float(&self.lp(), None, 20 * (self.lines.len() + self.buses)).is_ok()
    }

    fn merit_order(&self) -> Vec<f64> {
        let total: f64 = self.load.iter().map(super::lp::to_f64).sum();
        let mut g: Vec<f64> = self.units.iter().map(|u| u.gmin as f64).collect();
        let mut rest = total - g.iter().sum::<f64>();
        let mut idx: Vec<usize> = (0..self.units.len()).collect();
        idx.sort_by_key(|&k| self.units[k].cost);
        for k in idx {
            let add = rest.min((self.units[k].gmax - self.units[k].gmin) as f64).max(0.0);
            g[k] += add;
            rest -= add;
        }
        g
    }

    /// Line flows of an injection by a dense float solve of the reduced Laplacian (bus 0 is the
    /// reference). Used only to calibrate limits.
    fn flows(&self, g: &[f64]) -> Vec<f64> {
        let n = self.buses;
        let mut inj: Vec<f64> = self.load.iter().map(|d| -super::lp::to_f64(d)).collect();
        for (u, gu) in self.units.iter().zip(g) {
            inj[u.bus] += gu;
        }
        let m = n - 1;
        let mut a = vec![0.0; m * m];
        for l in &self.lines {
            let b = 1.0 / l.x as f64;
            for (p, q2, s) in [(l.from, l.from, b), (l.to, l.to, b), (l.from, l.to, -b), (l.to, l.from, -b)] {
                if p > 0 && q2 > 0 {
                    a[(p - 1) * m + (q2 - 1)] += s;
                }
            }
        }
        let mut rhs: Vec<f64> = inj[1..].to_vec();
        for k in 0..m {
            let piv = (k..m).max_by(|&x, &y| a[x * m + k].abs().total_cmp(&a[y * m + k].abs())).expect("rows");
            for j in 0..m {
                a.swap(k * m + j, piv * m + j);
            }
            rhs.swap(k, piv);
            for i in k + 1..m {
                let f = a[i * m + k] / a[k * m + k];
                if f != 0.0 {
                    for j in k..m {
                        a[i * m + j] -= f * a[k * m + j];
                    }
                    rhs[i] -= f * rhs[k];
                }
            }
        }
        let mut th = vec![0.0; m];
        for i in (0..m).rev() {
            let s: f64 = (i + 1..m).map(|j| a[i * m + j] * th[j]).sum();
            th[i] = (rhs[i] - s) / a[i * m + i];
        }
        let theta = |v: usize| if v == 0 { 0.0 } else { th[v - 1] };
        self.lines.iter().map(|l| (theta(l.from) - theta(l.to)) / l.x as f64).collect()
    }

    /// Number of unit variables; line flows follow them.
    pub fn flow_var(&self, l: usize) -> usize {
        self.units.len() + l
    }

    pub fn lp(&self) -> Lp {
        let (nu, nl, n) = (self.units.len(), self.lines.len(), self.buses);
        let mut c: Vec<Q> = self.units.iter().map(|u| q(u.cost)).collect();
        c.extend(std::iter::repeat_n(q(0), nl));
        let mut lo: Vec<Q> = self.units.iter().map(|u| q(u.gmin)).collect();
        let mut hi: Vec<Q> = self.units.iter().map(|u| q(u.gmax)).collect();
        lo.extend(self.lines.iter().map(|l| q(-l.limit)));
        hi.extend(self.lines.iter().map(|l| q(l.limit)));
        let mut bal: Vec<BTreeMap<usize, i64>> = vec![BTreeMap::new(); n];
        for (k, u) in self.units.iter().enumerate() {
            *bal[u.bus].entry(k).or_default() += 1;
        }
        for (l, line) in self.lines.iter().enumerate() {
            *bal[line.from].entry(nu + l).or_default() -= 1;
            *bal[line.to].entry(nu + l).or_default() += 1;
        }
        let mut rows: Vec<Row> = bal
            .into_iter()
            .zip(&self.load)
            .map(|(m, d)| Row { coeffs: m.into_iter().filter(|&(_, v)| v != 0).map(|(j, v)| (j, q(v))).collect(), sense: Sense::Eq, rhs: d.clone() })
            .collect();
        // tree paths: θ_v = −Σ_{tree edges e on the path root → v} x_e f_e
        let mut parent_edge = vec![usize::MAX; n];
        for (l, line) in self.lines.iter().enumerate().take(n - 1) {
            parent_edge[line.to] = l;
        }
        let path = |mut v: usize| {
            let mut out = Vec::new();
            while v != 0 {
                let e = parent_edge[v];
                out.push(e);
                v = self.lines[e].from;
            }
            out
        };
        for (l, line) in self.lines.iter().enumerate().skip(n - 1) {
            // x_c f_c = θ_a − θ_b  ⇔  x_c f_c + Σ_{path a} x f − Σ_{path b} x f = 0
            let mut m: BTreeMap<usize, i64> = BTreeMap::new();
            *m.entry(nu + l).or_default() += line.x;
            for e in path(line.from) {
                *m.entry(nu + e).or_default() += self.lines[e].x;
            }
            for e in path(line.to) {
                *m.entry(nu + e).or_default() -= self.lines[e].x;
            }
            rows.push(Row { coeffs: m.into_iter().filter(|&(_, v)| v != 0).map(|(j, v)| (j, q(v))).collect(), sense: Sense::Eq, rhs: q(0) });
        }
        Lp { c, lo, hi, rows }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::lp::{CertError, GapBound};

    #[test]
    fn fifty_bus_base_and_step_solve_exactly_and_the_step_warm_starts() {
        let net = DcOpf::generate(BUS50, 0);
        let base = simplex::solve(&net.lp(), None, 5000).unwrap();
        let step = net.step();
        let warm = simplex::solve(&step.lp(), Some(&base.basis), 5000).unwrap();
        let cold = simplex::solve(&step.lp(), None, 5000).unwrap();
        assert_eq!(warm.certificate.check(&step.lp(), &GapBound::Absolute(q(0))).unwrap().primal, cold.certificate.check(&step.lp(), &GapBound::Absolute(q(0))).unwrap().primal);
        assert!(warm.pivots < cold.pivots, "warm {} cold {}", warm.pivots, cold.pivots);
        // the step costs more: the free units are gone
        let vb = base.certificate.check(&net.lp(), &GapBound::Absolute(q(0))).unwrap().primal;
        let vs = warm.certificate.check(&step.lp(), &GapBound::Absolute(q(0))).unwrap().primal;
        assert!(vs > vb);
    }

    #[test]
    fn base_certificate_is_refused_for_the_stepped_instance() {
        let net = DcOpf::generate(BUS50, 1);
        let base = simplex::solve(&net.lp(), None, 5000).unwrap();
        // the base dispatch uses the lost zero-cost units and serves the old load
        let err = base.certificate.check(&net.step().lp(), &GapBound::Absolute(q(0))).unwrap_err();
        assert!(matches!(err, CertError::OutOfBox(_) | CertError::RowViolated(_)), "{err:?}");
    }

    #[test]
    fn kirchhoff_rows_reject_a_flow_that_only_balances_buses() {
        // reroute: add a circulation around one chord's cycle; balance still holds, KVL fails
        let net = DcOpf::generate(BUS50, 2);
        let lp = net.lp();
        let sol = simplex::solve(&lp, None, 5000).unwrap();
        let mut x = sol.certificate.x.clone();
        let chord = net.buses - 1;
        let line = &net.lines[chord];
        let eps = Q::new(BigInt::from(1), BigInt::from(1000));
        // push eps along the chord a→b and back along the tree path b→a
        x[net.flow_var(chord)] += &eps;
        let mut v = line.to;
        let mut up_b = Vec::new();
        while v != 0 {
            let e = (0..net.buses - 1).find(|&e| net.lines[e].to == v).unwrap();
            up_b.push(e);
            v = net.lines[e].from;
        }
        let mut v = line.from;
        let mut up_a = Vec::new();
        while v != 0 {
            let e = (0..net.buses - 1).find(|&e| net.lines[e].to == v).unwrap();
            up_a.push(e);
            v = net.lines[e].from;
        }
        // flow from b to root is −f on b's path edges; from root to a is +f on a's path edges
        for e in &up_b {
            x[net.flow_var(*e)] -= &eps;
        }
        for e in &up_a {
            x[net.flow_var(*e)] += &eps;
        }
        let balance_ok = (0..net.buses).all(|i| lp.row_dot(i, &x) == lp.rows[i].rhs);
        assert!(balance_ok, "the circulation keeps every bus balanced");
        // the first chord's Kirchhoff row (row `buses`) sees the circulation; the certificate fails
        assert_ne!(lp.row_dot(net.buses, &x), lp.rows[net.buses].rhs);
        let cert = crate::optcert::lp::LpCertificate { x, y: sol.certificate.y.clone() };
        assert!(cert.check(&lp, &GapBound::Absolute(q(1_000_000))).is_err());
    }

    #[test]
    fn step_dual_rounded_to_dyadics_exports_to_an_integer_farkas_certificate() {
        // the exact simplex dual has ~150-bit entries and does not fit the i128 checker; a dual
        // rounded to 2^-12 (what the approximate backends emit) stays a valid bound through the
        // box and does fit
        let net = DcOpf::generate(BUS50, 0).step();
        let lp = net.lp();
        let sol = simplex::solve(&lp, None, 5000).unwrap();
        let opt = lp.objective(&sol.certificate.x);
        let y: Vec<Q> = sol.certificate.y.iter().map(|v| crate::optcert::lp::dyadic(crate::optcert::lp::to_f64(v), 12).unwrap()).collect();
        let rounded = crate::optcert::lp::LpCertificate { x: sol.certificate.x.clone(), y };
        let d = lp.dual_bound(&rounded.y);
        // still a valid lower bound: the box charges the rounding residual (what it costs is
        // measured, not asserted: |r_j| times the box width, summed over the variables)
        assert!(d <= opt);
        println!("rounded dual bound {} below the optimum", crate::optcert::lp::to_f64(&(&opt - &d)));
        let below = &d - Q::new(BigInt::from(1), BigInt::from(100));
        let (rows, m) = rounded.farkas_rows(&lp, &below).expect("fits i128");
        assert!(dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &m));
        // at the bound itself the combination is 0 <= 0, which is not a refutation
        let (rows, m) = rounded.farkas_rows(&lp, &d).expect("fits i128");
        assert!(!dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &m));
    }
}
