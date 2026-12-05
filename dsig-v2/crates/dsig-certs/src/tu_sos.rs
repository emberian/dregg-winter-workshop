//! Hoffman–Kruskal Total Unimodularity (TU) zero-integrality-gap LP certificates and
//! cleared-denominator rational Sum-of-Squares (SOS) / Positivstellensatz certificates.
//!
//! Mirrors `Dsig.Logic.TuAndSos` definition-for-definition and pairs each checker with an exact
//! rational witness synthesizer:
//! 1. **Total Unimodularity & Zero-Integrality-Gap LP** (`checkUnimodularBasisInv`,
//!    `checkNetworkTU`, `checkBipartiteTU`, `networkTU_ghouilaHouri`, `checkTuZeroGapCert`,
//!    `checkTuZeroGapCert_sound`):
//!    * [`synthesize_bipartite_coloring`] 2-colors the row-conflict graph of a `{0, 1}` incidence
//!      matrix to certify bipartite TU (rejecting odd cycles such as $K_3$),
//!    * [`synthesize_unimodular_basis_inv`] runs exact integer Gauss–Jordan elimination to invert
//!      unimodular bases ($\det B \in \{-1, +1\}$),
//!    * [`synthesize_tu_zero_gap`] solves $\max \{ c^\top x \mid A x \le b,\; x \ge 0 \}$ in exact
//!      rational arithmetic (Bland's anti-cycling simplex) and extracts integral primal-dual
//!      certificates `(x_star, y_star)` whenever the LP has zero integrality gap.
//! 2. **Rational SOS Positivity, Positivstellensatz & Fiat–Shamir `Fp61` Point Checks**
//!    (`checkExactSosCert_nonneg`, `checkPsatzUnsat_sound`, `checkExactSosCert_implies_atPoint`,
//!    `sosUnivariate_roots_le_deg`):
//!    * [`synthesize_sos_cert`] constructs the exact rational Gram matrix over the half-degree
//!      monomial basis and runs exact rational pivoted $L D L^\top$ Cholesky factorization to emit
//!      cleared-denominator integer SOS certificates $D \cdot P(x) = \sum_i w_i Q_i(x)^2$,
//!    * [`prove_sos_at_point`] and [`verify_sos_at_point`] bind `(target, cert_header)` into
//!      `dsig_field::Transcript` before squeezing the `Fp61` Schwartz–Zippel evaluation point,
//!      defeating planted-root forgeries while verifying in $O(|P| + \sum |Q_i|)$ field ops.

use std::collections::VecDeque;

use dsig_field::fp::P;
use dsig_field::{Field, Fp, Transcript};

pub const PROTOCOL_TU_SOS: &[u8] = b"dsig-certs/tu-sos";

// ============================================================================
// Exact GCD-Reduced Rational Helper (`Rat`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

fn lcm_i128(a: i128, b: i128) -> i128 {
    if a == 0 || b == 0 {
        0
    } else {
        (a.abs() / gcd_i128(a, b)) * b.abs()
    }
}

impl Rat {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn new(mut num: i128, mut den: i128) -> Self {
        assert!(den != 0, "Rat denominator must be nonzero");
        if den < 0 {
            num = -num;
            den = -den;
        }
        if num == 0 {
            return Self::ZERO;
        }
        let g = gcd_i128(num, den);
        Self { num: num / g, den: den / g }
    }

    fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn is_pos(self) -> bool {
        self.num > 0
    }

    fn is_neg(self) -> bool {
        self.num < 0
    }

    fn as_int(self) -> Option<i128> {
        (self.den == 1).then_some(self.num)
    }

    fn add(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den + rhs.num * self.den, self.den * rhs.den)
    }

    fn sub(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den - rhs.num * self.den, self.den * rhs.den)
    }

    fn mul(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.den * rhs.den)
    }

    fn div(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den, self.den * rhs.num)
    }

    fn lt(self, rhs: Self) -> bool {
        self.num * rhs.den < rhs.num * self.den
    }
}

// ============================================================================
// 1. Hoffman–Kruskal Total Unimodularity & Zero-Gap LP (`Dsig.Logic.TuAndSos`)
// ============================================================================

/// Inner product over `i128` (`Dsig.CertCheckers.dot`).
pub fn dot_i128(u: &[i128], v: &[i128]) -> i128 {
    u.iter().zip(v.iter()).map(|(&a, &b)| a * b).sum()
}

/// Matrix-vector product `(A x)_i = dot(A[i], x)` (`Dsig.Logic.matVecInt`).
pub fn mat_vec_int(a_mat: &[Vec<i128>], x: &[i128]) -> Vec<i128> {
    a_mat.iter().map(|row| dot_i128(row, x)).collect()
}

/// Transpose matrix-vector product `(A^T y)_j = ∑_i y_i * A[i, j]` (`Dsig.Logic.matTransVecInt`).
pub fn mat_trans_vec_int(n_cols: usize, a_mat: &[Vec<i128>], y: &[i128]) -> Vec<i128> {
    (0..n_cols)
        .map(|j| {
            a_mat
                .iter()
                .zip(y.iter())
                .map(|(row, &yi)| yi * row.get(j).copied().unwrap_or(0))
                .sum()
        })
        .collect()
}

/// Exact mirror of `Dsig.Logic.checkUnimodularBasisInv`: verifies `B * U = sgn * I_k` and
/// `U * B = sgn * I_k` over `ℤ` with `sgn ∈ {-1, 1}`.
pub fn check_unimodular_basis_inv(
    k: usize,
    b_mat: &[Vec<i128>],
    u_mat: &[Vec<i128>],
    sgn: i128,
) -> bool {
    if (sgn != 1 && sgn != -1) || b_mat.len() != k || u_mat.len() != k {
        return false;
    }
    if b_mat.iter().any(|r| r.len() != k) || u_mat.iter().any(|r| r.len() != k) {
        return false;
    }
    for i in 0..k {
        for j in 0..k {
            let bu: i128 = (0..k).map(|t| b_mat[i][t] * u_mat[t][j]).sum();
            let ub: i128 = (0..k).map(|t| u_mat[i][t] * b_mat[t][j]).sum();
            let diag = if i == j { sgn } else { 0 };
            if bu != diag || ub != diag {
                return false;
            }
        }
    }
    true
}

/// Synthesize an exact integer unimodular inverse `(U, sgn)` with `sgn = det(B) ∈ {-1, 1}`
/// such that `B * U = sgn * I_k` (`None` if `det(B) ∉ {-1, 1}`).
pub fn synthesize_unimodular_basis_inv(b_mat: &[Vec<i128>]) -> Option<(Vec<Vec<i128>>, i128)> {
    let k = b_mat.len();
    if k == 0 || b_mat.iter().any(|r| r.len() != k) {
        return None;
    }
    let mut aug = vec![vec![Rat::ZERO; 2 * k]; k];
    for i in 0..k {
        for j in 0..k {
            aug[i][j] = Rat::from_int(b_mat[i][j]);
        }
        aug[i][k + i] = Rat::ONE;
    }
    let mut det = Rat::ONE;
    for col in 0..k {
        let piv = (col..k).find(|&r| !aug[r][col].is_zero())?;
        if piv != col {
            aug.swap(piv, col);
            det = Rat::ZERO.sub(det);
        }
        let pv = aug[col][col];
        det = det.mul(pv);
        for j in 0..(2 * k) {
            aug[col][j] = aug[col][j].div(pv);
        }
        for r in 0..k {
            if r != col && !aug[r][col].is_zero() {
                let factor = aug[r][col];
                for j in 0..(2 * k) {
                    let sub_term = factor.mul(aug[col][j]);
                    aug[r][j] = aug[r][j].sub(sub_term);
                }
            }
        }
    }
    let det_int = det.as_int()?;
    if det_int != 1 && det_int != -1 {
        return None;
    }
    let sgn = det_int;
    let sgn_rat = Rat::from_int(sgn);
    let mut u_mat = vec![vec![0i128; k]; k];
    for i in 0..k {
        for j in 0..k {
            u_mat[i][j] = aug[i][k + j].mul(sgn_rat).as_int()?;
        }
    }
    debug_assert!(check_unimodular_basis_inv(k, b_mat, &u_mat, sgn));
    Some((u_mat, sgn))
}

/// Exact mirror of `Dsig.Logic.checkNetworkTU`.
pub fn check_network_tu(n_cols: usize, a_mat: &[Vec<i128>]) -> bool {
    if a_mat
        .iter()
        .any(|row| row.len() != n_cols || row.iter().any(|&v| v != -1 && v != 0 && v != 1))
    {
        return false;
    }
    for j in 0..n_cols {
        let pos_cnt = a_mat.iter().filter(|r| r[j] == 1).count();
        let neg_cnt = a_mat.iter().filter(|r| r[j] == -1).count();
        if pos_cnt > 1 || neg_cnt > 1 {
            return false;
        }
    }
    true
}

/// Exact mirror of `Dsig.Logic.checkBipartiteTU`.
pub fn check_bipartite_tu(n_cols: usize, a_mat: &[Vec<i128>], color: &[bool]) -> bool {
    if color.len() != a_mat.len() {
        return false;
    }
    if a_mat
        .iter()
        .any(|row| row.len() != n_cols || row.iter().any(|&v| v != 0 && v != 1))
    {
        return false;
    }
    for j in 0..n_cols {
        let mut false_ones = 0usize;
        let mut true_ones = 0usize;
        for (row, &c) in a_mat.iter().zip(color.iter()) {
            if row[j] == 1 {
                if c {
                    true_ones += 1;
                } else {
                    false_ones += 1;
                }
            }
        }
        if false_ones > 1 || true_ones > 1 {
            return false;
        }
    }
    true
}

/// Synthesize a row 2-coloring `color` certifying `check_bipartite_tu(n_cols, a_mat, &color)`
/// (returns `None` if any column has `> 2` ones, an entry is outside `{0, 1}`, or the row-conflict
/// hypergraph contains an odd cycle).
pub fn synthesize_bipartite_coloring(n_cols: usize, a_mat: &[Vec<i128>]) -> Option<Vec<bool>> {
    let m = a_mat.len();
    if a_mat
        .iter()
        .any(|row| row.len() != n_cols || row.iter().any(|&v| v != 0 && v != 1))
    {
        return None;
    }
    let mut adj = vec![Vec::new(); m];
    for j in 0..n_cols {
        let ones: Vec<usize> = (0..m).filter(|&i| a_mat[i][j] == 1).collect();
        if ones.len() > 2 {
            return None;
        }
        if ones.len() == 2 {
            let (u, v) = (ones[0], ones[1]);
            adj[u].push(v);
            adj[v].push(u);
        }
    }
    let mut color: Vec<Option<bool>> = vec![None; m];
    for start in 0..m {
        if color[start].is_some() {
            continue;
        }
        color[start] = Some(false);
        let mut q = VecDeque::from([start]);
        while let Some(u) = q.pop_front() {
            let cu = color[u].unwrap();
            for &v in &adj[u] {
                if let Some(cv) = color[v] {
                    if cv == cu {
                        return None;
                    }
                } else {
                    color[v] = Some(!cu);
                    q.push_back(v);
                }
            }
        }
    }
    let out: Vec<bool> = color.into_iter().map(|c| c.unwrap_or(false)).collect();
    debug_assert!(check_bipartite_tu(n_cols, a_mat, &out));
    Some(out)
}

/// Exact mirror of `Dsig.Logic.signedSubsetColSum`.
pub fn signed_subset_col_sum(
    a_mat: &[Vec<i128>],
    mask: &[bool],
    signs: &[i128],
    col: usize,
) -> i128 {
    a_mat
        .iter()
        .zip(mask.iter())
        .zip(signs.iter())
        .map(|((row, &keep), &s)| {
            if keep {
                s * row.get(col).copied().unwrap_or(0)
            } else {
                0
            }
        })
        .sum()
}

/// Primal-dual zero-integrality-gap certificate (`Dsig.Logic.TuZeroGapCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TuZeroGapCert {
    pub x_star: Vec<i128>,
    pub y_star: Vec<i128>,
}

fn check_vec_le(u: &[i128], v: &[i128]) -> bool {
    u.len() == v.len() && u.iter().zip(v.iter()).all(|(&a, &b)| a <= b)
}

/// Exact mirror of `Dsig.Logic.checkTuZeroGapCert` (`checkTuZeroGapCert_sound`).
pub fn check_tu_zero_gap_cert(
    n_vars: usize,
    a_mat: &[Vec<i128>],
    b_vec: &[i128],
    c_vec: &[i128],
    cert: &TuZeroGapCert,
) -> bool {
    let m = a_mat.len();
    if c_vec.len() != n_vars
        || cert.x_star.len() != n_vars
        || cert.y_star.len() != m
        || b_vec.len() != m
        || a_mat.iter().any(|r| r.len() != n_vars)
    {
        return false;
    }
    if cert.x_star.iter().any(|&z| z < 0) || cert.y_star.iter().any(|&z| z < 0) {
        return false;
    }
    let ax = mat_vec_int(a_mat, &cert.x_star);
    let aty = mat_trans_vec_int(n_vars, a_mat, &cert.y_star);
    check_vec_le(&ax, b_vec)
        && check_vec_le(c_vec, &aty)
        && dot_i128(c_vec, &cert.x_star) == dot_i128(b_vec, &cert.y_star)
}

/// Exact rational simplex synthesizer (with Bland's anti-cycling rule) for
/// $\max \{ c^\top x \mid A x \le b,\; x \ge 0 \}$ when $b \ge 0$.
///
/// Extracts BOTH the primal solution $x^\star$ and dual shadow prices $y^\star$; succeeds iff the
/// LP is bounded and has an **integral** primal-dual saddle point (`denom == 1`, guaranteed by
/// Hoffman–Kruskal whenever $A$ is TU and $b, c \in \mathbb{Z}$!).
pub fn synthesize_tu_zero_gap(
    n_vars: usize,
    a_mat: &[Vec<i128>],
    b_vec: &[i128],
    c_vec: &[i128],
) -> Option<TuZeroGapCert> {
    let m = a_mat.len();
    if c_vec.len() != n_vars
        || b_vec.len() != m
        || a_mat.iter().any(|r| r.len() != n_vars)
        || b_vec.iter().any(|&bi| bi < 0)
    {
        return None;
    }
    let total_vars = n_vars + m;
    // Tableau of size `(m + 1) x (total_vars + 1)`:
    // Rows `0..m`: `sum_j tab[i][j] * x_j = tab[i][total_vars]` with initial basis `n_vars + i`.
    // Objective row `m`: `z - sum_j c_j x_j = 0`, so reduced cost `tab[m][j] = -c_j` (negative => can improve!).
    let mut tab = vec![vec![Rat::ZERO; total_vars + 1]; m + 1];
    let mut basis: Vec<usize> = (0..m).map(|i| n_vars + i).collect();
    for i in 0..m {
        for j in 0..n_vars {
            tab[i][j] = Rat::from_int(a_mat[i][j]);
        }
        tab[i][n_vars + i] = Rat::ONE;
        tab[i][total_vars] = Rat::from_int(b_vec[i]);
    }
    for j in 0..n_vars {
        tab[m][j] = Rat::from_int(-c_vec[j]);
    }

    for _step in 0..10_000 {
        // Bland's rule: smallest column index `enter < total_vars` with `tab[m][enter] < 0`.
        let Some(enter) = (0..total_vars).find(|&j| tab[m][j].is_neg()) else {
            break;
        };
        // Minimum ratio test `tab[i][total_vars] / tab[i][enter]` among `tab[i][enter] > 0`,
        // breaking ties by smallest leaving basic variable index `basis[i]`.
        let mut leave_row: Option<(usize, Rat, usize)> = None;
        for i in 0..m {
            if tab[i][enter].is_pos() {
                let ratio = tab[i][total_vars].div(tab[i][enter]);
                let replace = match leave_row {
                    None => true,
                    Some((_, best_r, best_bvar)) => {
                        ratio.lt(best_r) || (ratio == best_r && basis[i] < best_bvar)
                    }
                };
                if replace {
                    leave_row = Some((i, ratio, basis[i]));
                }
            }
        }
        let (piv_r, _, _) = leave_row?; // `None` => unbounded LP
        let pv = tab[piv_r][enter];
        for j in 0..=total_vars {
            tab[piv_r][j] = tab[piv_r][j].div(pv);
        }
        for r in 0..=m {
            if r != piv_r && !tab[r][enter].is_zero() {
                let factor = tab[r][enter];
                for j in 0..=total_vars {
                    let sub_t = factor.mul(tab[piv_r][j]);
                    tab[r][j] = tab[r][j].sub(sub_t);
                }
            }
        }
        basis[piv_r] = enter;
    }

    if (0..total_vars).any(|j| tab[m][j].is_neg()) {
        return None;
    }

    // Read primal `x_star` (first `n_vars` variables) and dual `y_star` (objective-row coefficients
    // on the `m` slack columns `n_vars .. n_vars + m`!).
    let mut x_rat = vec![Rat::ZERO; n_vars];
    for (i, &bv) in basis.iter().enumerate() {
        if bv < n_vars {
            x_rat[bv] = tab[i][total_vars];
        }
    }
    let y_rat: Vec<Rat> = (0..m).map(|i| tab[m][n_vars + i]).collect();

    let mut x_star = Vec::with_capacity(n_vars);
    for r in x_rat {
        x_star.push(r.as_int()?);
    }
    let mut y_star = Vec::with_capacity(m);
    for r in y_rat {
        y_star.push(r.as_int()?);
    }
    let cert = TuZeroGapCert { x_star, y_star };
    check_tu_zero_gap_cert(n_vars, a_mat, b_vec, c_vec, &cert).then_some(cert)
}

// ============================================================================
// 2. Rational SOS Positivity, Positivstellensatz & `Fp61` Point Proofs
// ============================================================================

/// Canonical sparse multivariate polynomial with integer coefficients (`Dsig.Piop.SparseMvIntPoly`).
///
/// Each entry `(exps, coeff)` has trailing zeros stripped from `exps`, `coeff != 0`, and terms
/// strictly ordered by `mon_lt` (mirroring `Dsig.Piop.insertMvTerm` / `trimMon` / `monLt`!).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SparsePoly {
    pub terms: Vec<(Vec<usize>, i128)>,
}

fn trim_mon(exps: &[usize]) -> Vec<usize> {
    let mut end = exps.len();
    while end > 0 && exps[end - 1] == 0 {
        end -= 1;
    }
    exps[..end].to_vec()
}

fn mon_lt(a: &[usize], b: &[usize]) -> bool {
    let len = a.len().min(b.len());
    for i in 0..len {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    a.len() < b.len()
}

fn mon_mul(a: &[usize], b: &[usize]) -> Vec<usize> {
    let len = a.len().max(b.len());
    let mut raw = Vec::with_capacity(len);
    for i in 0..len {
        raw.push(a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0));
    }
    trim_mon(&raw)
}

fn int_to_fp(z: i128) -> Fp {
    let r = z.rem_euclid(P as i128) as u64;
    Fp::new(r)
}

impl SparsePoly {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn constant(c: i128) -> Self {
        let mut p = Self::zero();
        p.insert_term(Vec::new(), c);
        p
    }

    pub fn var(idx: usize) -> Self {
        let mut m = vec![0usize; idx + 1];
        m[idx] = 1;
        let mut p = Self::zero();
        p.insert_term(m, 1);
        p
    }

    pub fn insert_term(&mut self, mon: Vec<usize>, coeff: i128) {
        let m = trim_mon(&mon);
        if coeff == 0 {
            return;
        }
        for i in 0..self.terms.len() {
            if self.terms[i].0 == m {
                let sum = self.terms[i].1 + coeff;
                if sum == 0 {
                    self.terms.remove(i);
                } else {
                    self.terms[i].1 = sum;
                }
                return;
            }
            if mon_lt(&m, &self.terms[i].0) {
                self.terms.insert(i, (m, coeff));
                return;
            }
        }
        self.terms.push((m, coeff));
    }

    pub fn canon(&self) -> Self {
        let mut out = Self::zero();
        for (m, c) in &self.terms {
            out.insert_term(m.clone(), *c);
        }
        out
    }

    pub fn add_poly(&self, rhs: &Self) -> Self {
        let mut out = self.canon();
        for (m, c) in &rhs.terms {
            out.insert_term(m.clone(), *c);
        }
        out
    }

    pub fn neg_poly(&self) -> Self {
        let mut out = Self::zero();
        for (m, c) in &self.terms {
            out.insert_term(m.clone(), -*c);
        }
        out
    }

    pub fn sub_poly(&self, rhs: &Self) -> Self {
        self.add_poly(&rhs.neg_poly())
    }

    pub fn scale(&self, w: i128) -> Self {
        if w == 0 {
            return Self::zero();
        }
        let mut out = Self::zero();
        for (m, c) in &self.terms {
            out.insert_term(m.clone(), w * *c);
        }
        out
    }

    pub fn mul_poly(&self, rhs: &Self) -> Self {
        let mut out = Self::zero();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &rhs.terms {
                out.insert_term(mon_mul(m1, m2), *c1 * *c2);
            }
        }
        out
    }

    pub fn eval_i128(&self, env: &[i128]) -> i128 {
        let mut total = 0i128;
        for (m, c) in &self.terms {
            let mut mon_val = 1i128;
            for (var_idx, &exp) in m.iter().enumerate() {
                if exp > 0 {
                    let xv = env.get(var_idx).copied().unwrap_or(0);
                    mon_val *= xv.pow(exp as u32);
                }
            }
            total += *c * mon_val;
        }
        total
    }

    pub fn eval_fp(&self, env: &[Fp]) -> Fp {
        let mut total = Fp::ZERO;
        for (m, c) in &self.terms {
            let mut mon_val = Fp::ONE;
            for (var_idx, &exp) in m.iter().enumerate() {
                if exp > 0 {
                    let xv = env.get(var_idx).copied().unwrap_or(Fp::ZERO);
                    mon_val *= xv.pow(exp as u64);
                }
            }
            total += int_to_fp(*c) * mon_val;
        }
        total
    }

    pub fn max_var_count(&self) -> usize {
        self.terms.iter().map(|(m, _)| m.len()).max().unwrap_or(0)
    }

    fn absorb_into(&self, tr: &mut Transcript, label: &[u8]) {
        let canon = self.canon();
        let mut buf = Vec::new();
        buf.extend_from_slice(&(canon.terms.len() as u64).to_le_bytes());
        for (m, c) in &canon.terms {
            buf.extend_from_slice(&(m.len() as u64).to_le_bytes());
            for &e in m {
                buf.extend_from_slice(&(e as u64).to_le_bytes());
            }
            buf.extend_from_slice(&c.to_le_bytes());
        }
        tr.absorb(label, &buf);
    }
}

/// Exact rational SOS decomposition certificate (`Dsig.Logic.SosCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosCert {
    pub denom: i128,
    pub terms: Vec<(i128, SparsePoly)>,
}

pub fn sos_decomp_poly(terms: &[(i128, SparsePoly)]) -> SparsePoly {
    let mut acc = SparsePoly::zero();
    for (w, q) in terms {
        let sq = q.mul_poly(q).scale(*w);
        acc = acc.add_poly(&sq);
    }
    acc
}

/// Exact mirror of `Dsig.Logic.checkExactSosCert` (`checkExactSosCert_nonneg`).
pub fn check_exact_sos_cert(target: &SparsePoly, cert: &SosCert) -> bool {
    if cert.denom <= 0 || cert.terms.iter().any(|(w, _)| *w < 0) {
        return false;
    }
    target.canon().scale(cert.denom) == sos_decomp_poly(&cert.terms)
}

/// Semialgebraic Positivstellensatz refutation certificate (`Dsig.Logic.PsatzUnsatCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PsatzUnsatCert {
    pub denom: i128,
    pub base_sos: Vec<(i128, SparsePoly)>,
    pub hyp_multipliers: Vec<Vec<(i128, SparsePoly)>>,
}

/// Exact mirror of `Dsig.Logic.checkPsatzUnsat` (`checkPsatzUnsat_sound`).
pub fn check_psatz_unsat(hyps: &[SparsePoly], cert: &PsatzUnsatCert) -> bool {
    if cert.denom <= 0
        || hyps.len() != cert.hyp_multipliers.len()
        || cert.base_sos.iter().any(|(w, _)| *w < 0)
    {
        return false;
    }
    let mut total = SparsePoly::constant(cert.denom).add_poly(&sos_decomp_poly(&cert.base_sos));
    for (g, mult) in hyps.iter().zip(cert.hyp_multipliers.iter()) {
        if mult.iter().any(|(w, _)| *w < 0) {
            return false;
        }
        let s_g = sos_decomp_poly(mult).mul_poly(g);
        total = total.add_poly(&s_g);
    }
    total.terms.is_empty()
}

/// Synthesize an exact cleared-denominator rational SOS certificate `SosCert` for an
/// inhomogeneous degree-`<= 2` polynomial in `n_vars` variables via exact rational Gram-matrix
/// construction and pivoted $L D L^\top$ Cholesky factorization!
///
/// Basis: $v(x) = [1, x_0, x_1, \dots, x_{n-1}]^\top$. Every quadratic polynomial $P(x)$ has a
/// unique symmetric rational Gram matrix $G$ such that $P(x) = v(x)^\top G v(x)$, and $P$ is SOS
/// iff $G \succeq 0$!
pub fn synthesize_quadratic_sos_cert(n_vars: usize, target: &SparsePoly) -> Option<SosCert> {
    let canon = target.canon();
    let dim = 1 + n_vars;
    let mut gram = vec![vec![Rat::ZERO; dim]; dim];

    for (m, coeff) in &canon.terms {
        if m.len() > n_vars {
            return None;
        }
        let deg: usize = m.iter().sum();
        if deg > 2 {
            return None;
        }
        if deg == 0 {
            gram[0][0] = gram[0][0].add(Rat::from_int(*coeff));
        } else if deg == 1 {
            let i = m.iter().position(|&e| e == 1)?;
            let half = Rat::new(*coeff, 2);
            gram[0][1 + i] = gram[0][1 + i].add(half);
            gram[1 + i][0] = gram[1 + i][0].add(half);
        } else {
            // Either `x_i^2` or `x_i * x_j` (`i < j`).
            if let Some(i) = m.iter().position(|&e| e == 2) {
                gram[1 + i][1 + i] = gram[1 + i][1 + i].add(Rat::from_int(*coeff));
            } else {
                let mut vars = m
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, &e)| (e == 1).then_some(idx));
                let i = vars.next()?;
                let j = vars.next()?;
                let half = Rat::new(*coeff, 2);
                gram[1 + i][1 + j] = gram[1 + i][1 + j].add(half);
                gram[1 + j][1 + i] = gram[1 + j][1 + i].add(half);
            }
        }
    }

    // Symmetric diagonal-pivoted rational LDL^T decomposition:
    // At each step, if any diagonal entry is `< 0`, `G` is NOT positive semidefinite!
    // If all remaining diagonal entries are `0`, any nonzero off-diagonal entry also refutes PSD!
    let mut a = gram;
    let mut perm: Vec<usize> = (0..dim).collect();
    let mut rank_terms: Vec<(Rat, Vec<Rat>)> = Vec::new(); // `(d_k > 0, row_in_original_basis)`

    for k in 0..dim {
        if (k..dim).any(|i| a[i][i].is_neg()) {
            return None;
        }
        let piv = (k..dim).find(|&i| a[i][i].is_pos());
        let Some(p) = piv else {
            // All remaining diagonals are zero; PSD iff entire remaining block is zero!
            for i in k..dim {
                for j in k..dim {
                    if !a[i][j].is_zero() {
                        return None;
                    }
                }
            }
            break;
        };
        if p != k {
            a.swap(k, p);
            for row in &mut a {
                row.swap(k, p);
            }
            perm.swap(k, p);
        }
        let dk = a[k][k];
        // Linear form `l_k(x) = x_{perm[k]} + sum_{j > k} (a[k][j] / dk) * x_{perm[j]}`
        let mut coeffs_orig = vec![Rat::ZERO; dim];
        coeffs_orig[perm[k]] = Rat::ONE;
        for j in (k + 1)..dim {
            coeffs_orig[perm[j]] = a[k][j].div(dk);
        }
        // Rank-1 Schur complement update: `a[i][j] -= a[i][k] * a[k][j] / dk` for `i, j > k`.
        for i in (k + 1)..dim {
            let factor = a[i][k].div(dk);
            for j in (k + 1)..dim {
                let sub_t = factor.mul(a[k][j]);
                a[i][j] = a[i][j].sub(sub_t);
            }
        }
        rank_terms.push((dk, coeffs_orig));
    }

    // Clear rational denominators cleanly:
    // Each term is `dk * (L_k(x) / s_k)^2 = (dk / s_k^2) * Q_k(x)^2`, where `Q_k(x) ∈ ℤ[x]`!
    let mut scaled_terms: Vec<(Rat, SparsePoly)> = Vec::with_capacity(rank_terms.len());
    for (dk, coeffs) in rank_terms {
        let mut s_k = 1i128;
        for c in &coeffs {
            s_k = lcm_i128(s_k, c.den);
        }
        let s_rat = Rat::from_int(s_k);
        let mut q_poly = SparsePoly::zero();
        for (basis_idx, c) in coeffs.iter().enumerate() {
            let ci = c.mul(s_rat).as_int()?;
            if ci != 0 {
                let mon = if basis_idx == 0 {
                    Vec::new()
                } else {
                    let mut m = vec![0usize; basis_idx];
                    m[basis_idx - 1] = 1;
                    m
                };
                q_poly.insert_term(mon, ci);
            }
        }
        let w_rat = dk.div(s_rat.mul(s_rat));
        scaled_terms.push((w_rat, q_poly));
    }

    let mut denom = 1i128;
    for (w_rat, _) in &scaled_terms {
        denom = lcm_i128(denom, w_rat.den);
    }
    let denom_rat = Rat::from_int(denom);
    let mut terms = Vec::with_capacity(scaled_terms.len());
    for (w_rat, q_poly) in scaled_terms {
        let wi = w_rat.mul(denom_rat).as_int()?;
        terms.push((wi, q_poly));
    }

    let cert = SosCert { denom, terms };
    check_exact_sos_cert(&canon, &cert).then_some(cert)
}

/// Exact mirror of `Dsig.Logic.checkSosAtPoint` (`checkExactSosCert_implies_atPoint`).
pub fn check_sos_at_point(target: &SparsePoly, cert: &SosCert, r: &[Fp]) -> bool {
    if cert.denom <= 0 || cert.terms.iter().any(|(w, _)| *w < 0) {
        return false;
    }
    let lhs = int_to_fp(cert.denom) * target.eval_fp(r);
    let mut rhs = Fp::ZERO;
    for (w, q) in &cert.terms {
        let qr = q.eval_fp(r);
        rhs += int_to_fp(*w) * qr.square();
    }
    lhs == rhs
}

/// Fiat–Shamir bound succinct SOS evaluation proof at a transcript-derived `Fp61` challenge vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosPointProof {
    pub challenge: Vec<Fp>,
    pub target_eval: Fp,
    pub term_evals: Vec<Fp>,
}

fn derive_sos_challenge(target: &SparsePoly, cert: &SosCert, n_vars: usize) -> Vec<Fp> {
    let mut tr = Transcript::new(PROTOCOL_TU_SOS);
    target.absorb_into(&mut tr, b"target");
    tr.absorb(b"denom", &cert.denom.to_le_bytes());
    tr.absorb(b"num_terms", &(cert.terms.len() as u64).to_le_bytes());
    for (w, q) in &cert.terms {
        tr.absorb(b"weight", &w.to_le_bytes());
        q.absorb_into(&mut tr, b"q_poly");
    }
    (0..n_vars).map(|_| tr.challenge_fp()).collect()
}

/// Bind `(target, cert)` into a Fiat–Shamir `Transcript`, derive `r ∈ Fp61^n`, and check `cert` at `r`.
pub fn prove_sos_at_point(target: &SparsePoly, cert: &SosCert) -> Option<SosPointProof> {
    if cert.denom <= 0 || cert.terms.iter().any(|(w, _)| *w < 0) {
        return None;
    }
    let n_vars = target
        .max_var_count()
        .max(cert.terms.iter().map(|(_, q)| q.max_var_count()).max().unwrap_or(0));
    let challenge = derive_sos_challenge(target, cert, n_vars);
    let target_eval = target.eval_fp(&challenge);
    let term_evals: Vec<Fp> = cert.terms.iter().map(|(_, q)| q.eval_fp(&challenge)).collect();
    let lhs = int_to_fp(cert.denom) * target_eval;
    let mut rhs = Fp::ZERO;
    for ((w, _), &qr) in cert.terms.iter().zip(term_evals.iter()) {
        rhs += int_to_fp(*w) * qr.square();
    }
    (lhs == rhs).then_some(SosPointProof { challenge, target_eval, term_evals })
}

/// Verify a Fiat–Shamir bound SOS point proof (re-deriving the challenge from `Transcript` so a
/// prover cannot plant a challenge root of a non-zero residual!).
pub fn verify_sos_at_point(
    target: &SparsePoly,
    cert: &SosCert,
    proof: &SosPointProof,
) -> bool {
    if cert.denom <= 0
        || cert.terms.len() != proof.term_evals.len()
        || cert.terms.iter().any(|(w, _)| *w < 0)
    {
        return false;
    }
    let n_vars = target
        .max_var_count()
        .max(cert.terms.iter().map(|(_, q)| q.max_var_count()).max().unwrap_or(0));
    let expected_r = derive_sos_challenge(target, cert, n_vars);
    if proof.challenge != expected_r {
        return false;
    }
    check_sos_at_point(target, cert, &expected_r)
}
