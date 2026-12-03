//! Shout: read-only memory checking with virtual `d`-dimensional one-hot addresses (Setty,
//! Thaler, Wahby).
//!
//! A public table `T` of `K = B^d` entries is read at `N` addresses `a_j`, giving public values
//! `rv_j = T[a_j]`. Write `a = (c_1, ..., c_d)` in base `B` (chunk 1 lowest). The prover commits,
//! for each dimension `i`, the indicator column `ra_i(k, j) = [c_i(a_j) = k]` of `B N` cells in
//! `{0, 1}` (cell `k + B j`, so address bits are the low variables), all `d` columns stacked in
//! one WHIR commitment over `F_p`. The `K N` one-hot matrix `ra(k, j) = prod_i ra_i(k_i, j)` is
//! never materialised. Nothing in `E` is committed: no inverse columns, no multiplicities.
//!
//! With `r` drawn after the commitment:
//!
//! 1. *Read checking*, `rv(r) = sum_{k, j} eq(r, j) ra(k, j) T(k)`, in two phases. Address phase:
//!    the dense `K`-table `F(k) = sum_j eq(r, j) ra(k, j)` against `T` (degree 2, `log K`
//!    rounds), ending in `F(rho) T(rho)`; the verifier evaluates `T(rho)` itself. Cycle phase:
//!    `F(rho) = sum_j eq(r, j) prod_i ra_i(rho_i, j)` (degree `d + 1`, `log N` rounds), ending in
//!    the claims `ra_i(rho_i, r')`.
//! 2. *Booleanity*, `sum_x eq(z, x) sum_i gamma^i (ra_i(x)^2 - ra_i(x)) = 0` (degree 3,
//!    `log B + log N` rounds). The prover keeps each column sparse: it has at most `N` non-zero
//!    cells, and folding never increases that count.
//! 3. *Hamming weight*, `sum_k ra_i(k, j) = 1` for every `j`: a multilinear identity in `j`, so
//!    checked at a random `r_h` as the single evaluation `ra_i(1/2, ..., 1/2, r_h) = 1 / B`.
//!
//! Booleanity and Hamming weight make every column of every `ra_i` one-hot, so `ra` is one-hot
//! and read checking proves `rv_j = T[a_j]` for all `j`. All `3d` evaluation claims are opened
//! together by one WHIR proof.
//!
//! On cost with WHIR: committed cells are `d B N`, each a full codeword symbol after encoding,
//! so `{0, 1}` values do not make the commitment cheaper per cell; the dimension `d` trades
//! commitment size (`d B N`) against cycle-phase degree (`d + 1`). Packing 60 indicator bits
//! into one `F_p` cell would cut the committed cells sixty-fold, but evaluation claims on the
//! unpacked bits are not linear in packed cells, and WHIR over a prime field has no
//! ring-switching reduction to bridge them; it is not done here.

use dsig_field::poly::{eq_eval, eq_table, mle_eval_base};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, column_vars, commit, open, stacked_point, verify};

use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, prove_product, verify_rounds};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShoutParams {
    /// Dimensions.
    pub d: usize,
    /// `log2 B`.
    pub log_b: usize,
    /// `log2 N`.
    pub log_n: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShoutError {
    /// Wrong lengths or round counts.
    Shape,
    /// The address phase does not end in `F(rho) T(rho)`.
    Address,
    /// The cycle phase does not end in `eq(r, r') prod_i ra_i(rho_i, r')`.
    Cycle,
    /// The booleanity sumcheck does not end in its weighted sum.
    Booleanity,
    Whir(WhirError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutProof {
    pub commitment: Commitment,
    pub address_rounds: Vec<Vec<Ext5>>,
    /// `F(rho)`.
    pub f: Ext5,
    pub cycle_rounds: Vec<Vec<Ext5>>,
    /// `ra_i(rho_i, r')`.
    pub read_evals: Vec<Ext5>,
    pub bool_rounds: Vec<Vec<Ext5>>,
    /// `ra_i(rho_b)`.
    pub bool_evals: Vec<Ext5>,
    pub whir: WhirProof,
}

impl ShoutProof {
    pub fn size_bytes(&self) -> usize {
        let rounds = |r: &[Vec<Ext5>]| r.iter().map(Vec::len).sum::<usize>();
        let exts = rounds(&self.address_rounds)
            + 1
            + rounds(&self.cycle_rounds)
            + self.read_evals.len()
            + rounds(&self.bool_rounds)
            + self.bool_evals.len();
        exts * 40 + self.commitment.to_bytes().len() + self.whir.to_bytes().len()
    }
}

/// A sparse indicator column: sorted, distinct `(cell, value)` pairs, cell `k + B j`.
pub type Column = Vec<(u32, Fp)>;

impl ShoutParams {
    pub fn log_k(&self) -> usize {
        self.d * self.log_b
    }

    /// Variables of one indicator column.
    pub fn column_vars(&self) -> usize {
        self.log_b + self.log_n
    }

    /// Variables of the stacked commitment.
    pub fn stack_vars(&self) -> usize {
        self.column_vars() + column_vars(self.d)
    }

    /// Base-field cells committed (stacking pads `d` to a power of two).
    pub fn committed_cells(&self) -> usize {
        1 << self.stack_vars()
    }

    pub fn whir(&self) -> Result<WhirParams, ShoutError> {
        WhirParams::new(self.stack_vars(), false).map_err(|_| ShoutError::Shape)
    }

    fn check(&self) -> Result<(), ShoutError> {
        if self.d == 0 || self.log_b == 0 || self.log_k() > 32 || self.column_vars() > 32 || self.d + 1 >= dsig_field::sumcheck::MAX_DEGREE {
            return Err(ShoutError::Shape);
        }
        Ok(())
    }

    /// The honest indicator columns of `addresses`.
    pub fn indicators(&self, addresses: &[u32]) -> Vec<Column> {
        let mask = (1u32 << self.log_b) - 1;
        (0..self.d)
            .map(|i| {
                addresses
                    .iter()
                    .enumerate()
                    .map(|(j, a)| (((a >> (i * self.log_b)) & mask) + ((j as u32) << self.log_b), Fp::ONE))
                    .collect()
            })
            .collect()
    }
}

fn bind_statement(p: &ShoutParams, table: &[Fp], values: &[Fp], commitment: &Commitment, t: &mut Transcript) {
    let mut desc = b"dsig-hypergraph/shout/v1".to_vec();
    for x in [p.d, p.log_b, p.log_n] {
        desc.extend_from_slice(&(x as u64).to_le_bytes());
    }
    t.absorb(b"shout/params", &desc);
    t.absorb_fp(b"shout/table", table);
    t.absorb_fp(b"shout/values", values);
    t.absorb(b"shout/commitment", &commitment.to_bytes());
}

fn bind_joint_statement(
    p: &ShoutParams, table: &[Fp], tags: &[Fp], commitment: &Commitment, r: &[Ext5],
    beta_addr: Ext5, beta_tag: Ext5, value: Ext5, t: &mut Transcript,
) {
    bind_statement(p, table, &[], commitment, t);
    t.absorb_fp(b"shout/tags", tags);
    t.absorb_ext(b"shout/joint-query/v3", r);
    t.absorb_ext(b"shout/joint-claim", &[beta_addr, beta_tag, value]);
}

/// The `3d` WHIR claims, in a fixed order.
fn claims(p: &ShoutParams, read: (&[Ext5], &[Ext5], &[Ext5]), boolean: (&[Ext5], &[Ext5]), r_h: &[Ext5]) -> Vec<(Vec<Ext5>, Ext5)> {
    let (rho, r_cycle, read_evals) = read;
    let (rho_b, bool_evals) = boolean;
    let half = Ext5::from_u64(2).inverse();
    let inv_b = Ext5::from_u64(1 << p.log_b).inverse();
    let mut out = Vec::with_capacity(3 * p.d);
    for i in 0..p.d {
        let rho_i = &rho[i * p.log_b..(i + 1) * p.log_b];
        out.push((stacked_point(i, p.d, &[rho_i, r_cycle].concat()), read_evals[i]));
        out.push((stacked_point(i, p.d, rho_b), bool_evals[i]));
        let mut h = vec![half; p.log_b];
        h.extend_from_slice(r_h);
        out.push((stacked_point(i, p.d, &h), inv_b));
    }
    out
}

/// Prove `T[a_j]` for the honest indicators of `addresses`; the values are `T[a_j]`.
pub fn prove_reads(p: &ShoutParams, table: &[Fp], addresses: &[u32], t: &mut Transcript, rng: &mut XofRng) -> Result<ShoutProof, ShoutError> {
    if addresses.len() != 1 << p.log_n || addresses.iter().any(|a| (*a as usize) >= table.len()) {
        return Err(ShoutError::Shape);
    }
    let values: Vec<Fp> = addresses.iter().map(|a| table[*a as usize]).collect();
    prove_from_indicators(p, table, &values, &p.indicators(addresses), t, rng)
}

/// Run the prover on arbitrary indicator columns and claimed values. Verification fails (except
/// with negligible probability) unless every column is the one-hot encoding of some addresses
/// with `values[j] = T[a_j]`.
pub fn prove_from_indicators(
    p: &ShoutParams,
    table: &[Fp],
    values: &[Fp],
    columns: &[Column],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<ShoutProof, ShoutError> {
    prove_impl(p, table, values, columns, t, rng, false)
}

/// The prover. With `rescale_f` it plays the adversary of the unit tests: after an honest
/// address phase it announces the `F(rho)` that makes the verifier's address check pass for the
/// claimed `values`, so only the cycle-phase check can catch false values.
fn prove_impl(
    p: &ShoutParams,
    table: &[Fp],
    values: &[Fp],
    columns: &[Column],
    t: &mut Transcript,
    rng: &mut XofRng,
    rescale_f: bool,
) -> Result<ShoutProof, ShoutError> {
    p.check()?;
    let (b, n, k) = (1usize << p.log_b, 1usize << p.log_n, 1usize << p.log_k());
    if table.len() != k || values.len() != n || columns.len() != p.d {
        return Err(ShoutError::Shape);
    }
    let cells = b * n;
    if columns.iter().any(|c| c.windows(2).any(|w| w[0].0 >= w[1].0) || c.last().is_some_and(|x| x.0 as usize >= cells)) {
        return Err(ShoutError::Shape);
    }
    let params = p.whir()?;
    let mut stacked = vec![Fp::ZERO; p.committed_cells()];
    for (i, col) in columns.iter().enumerate() {
        for (cell, v) in col {
            stacked[i * cells + *cell as usize] = *v;
        }
    }
    let (commitment, state) = commit(&params, &stacked, rng);
    drop(stacked);
    bind_statement(p, table, values, &commitment, t);

    // Read checking, address phase.
    let r = t.challenge_exts(p.log_n);
    let eq_r = eq_table(&r);
    let by_cycle: Vec<Vec<usize>> = columns.iter().map(|c| cycle_offsets(c, p.log_b, n)).collect();
    let mut f_table = vec![Ext5::ZERO; k];
    let mut idx = vec![0usize; p.d];
    for j in 0..n {
        let lists: Vec<&[(u32, Fp)]> = (0..p.d).map(|i| &columns[i][by_cycle[i][j]..by_cycle[i][j + 1]]).collect();
        if lists.iter().any(|l| l.is_empty()) {
            continue;
        }
        // Every combination of one non-zero cell per dimension.
        idx.iter_mut().for_each(|x| *x = 0);
        loop {
            let mut addr = 0usize;
            let mut v = Fp::ONE;
            for i in 0..p.d {
                let (cell, x) = lists[i][idx[i]];
                addr |= ((cell as usize) & (b - 1)) << (i * p.log_b);
                v *= x;
            }
            f_table[addr] += eq_r[j].mul_base(v);
            let mut i = 0;
            while i < p.d {
                idx[i] += 1;
                if idx[i] < lists[i].len() {
                    break;
                }
                idx[i] = 0;
                i += 1;
            }
            if i == p.d {
                break;
            }
        }
    }
    let t_ext: Vec<Ext5> = table.iter().map(|x| Ext5::from_base(*x)).collect();
    let before = rescale_f.then(|| t.clone());
    let (address_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![f_table, t_ext], None);
    let f = match before {
        Some(mut tv) => {
            let claim = mle_eval_base(values, &r);
            let (_, fin) = verify_rounds(&mut tv, DEFAULT_ROUND_LABEL, claim, &address_rounds, p.log_k(), 2).ok_or(ShoutError::Shape)?;
            fin * finals[1].inverse()
        }
        None => finals[0],
    };
    t.absorb_ext(b"shout/f", &[f]);

    // Read checking, cycle phase.
    let mut factors = vec![eq_r];
    for (i, col) in columns.iter().enumerate() {
        let eq_i = eq_table(&rho[i * p.log_b..(i + 1) * p.log_b]);
        let mut g = vec![Ext5::ZERO; n];
        for (cell, v) in col {
            g[(*cell >> p.log_b) as usize] += eq_i[(*cell as usize) & (b - 1)].mul_base(*v);
        }
        factors.push(g);
    }
    let (cycle_rounds, r_cycle, finals) = prove_product(t, DEFAULT_ROUND_LABEL, factors, None);
    let read_evals = finals[1..].to_vec();
    t.absorb_ext(b"shout/read", &read_evals);

    // Booleanity.
    let z = t.challenge_exts(p.column_vars());
    let gamma = t.challenge_ext();
    let (bool_rounds, rho_b, bool_evals) = booleanity(t, columns, &z, gamma, p.log_b);
    t.absorb_ext(b"shout/bool", &bool_evals);

    // Hamming weight.
    let r_h = t.challenge_exts(p.log_n);
    let claims = claims(p, (&rho, &r_cycle, &read_evals), (&rho_b, &bool_evals), &r_h);
    let whir = open(&params, state, &claims, t).map_err(ShoutError::Whir)?;
    Ok(ShoutProof { commitment, address_rounds, f, cycle_rounds, read_evals, bool_rounds, bool_evals, whir })
}

/// `out[j]..out[j + 1]` is the range of `col` with cycle `j`.
fn cycle_offsets(col: &[(u32, Fp)], log_b: usize, n: usize) -> Vec<usize> {
    let mut out = vec![0usize; n + 1];
    for (cell, _) in col {
        out[(*cell >> log_b) as usize + 1] += 1;
    }
    for j in 0..n {
        out[j + 1] += out[j];
    }
    out
}

/// The sparse booleanity sumcheck. Returns rounds, point and every column at the point.
fn booleanity(t: &mut Transcript, columns: &[Column], z: &[Ext5], gamma: Ext5, split: usize) -> (Vec<Vec<Ext5>>, Vec<Ext5>, Vec<Ext5>) {
    let vars = z.len();
    let mut cols: Vec<Vec<(u32, Ext5)>> = columns.iter().map(|c| c.iter().map(|(i, v)| (*i, Ext5::from_base(*v))).collect()).collect();
    let coefs: Vec<Ext5> = core::iter::successors(Some(Ext5::ONE), |g| Some(*g * gamma)).take(cols.len()).collect();
    let eq_hi_full = eq_table(&z[split..]);
    let mut eq_acc = Ext5::ONE;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for round in 0..vars {
        let low_bits = split.saturating_sub(round + 1);
        let eq_lo = eq_table(&z[round + 1..round + 1 + low_bits]);
        let eq_hi_local;
        let eq_hi: &[Ext5] = if round < split {
            &eq_hi_full
        } else {
            eq_hi_local = eq_table(&z[round + 1..]);
            &eq_hi_local
        };
        let mask = (1usize << low_bits) - 1;
        let mut q = [Ext5::ZERO; 4];
        for (col, coef) in cols.iter().zip(&coefs) {
            let mut qc = [Ext5::ZERO; 4];
            for_each_pair(col, |m, v0, v1| {
                let w = eq_lo[m & mask] * eq_hi[m >> low_bits];
                let step = v1 - v0;
                let mut f = v0;
                for qt in qc.iter_mut() {
                    *qt += w * f * (f - Ext5::ONE);
                    f += step;
                }
            });
            for (a, b) in q.iter_mut().zip(qc) {
                *a += *coef * b;
            }
        }
        let zr = z[round];
        let eq1 = |x: Ext5| (Ext5::ONE - zr) * (Ext5::ONE - x) + zr * x;
        let full: Vec<Ext5> = (0..4).map(|x| eq_acc * eq1(Ext5::from_u64(x as u64)) * q[x]).collect();
        let (msg, r) = dsig_field::sumcheck::prover_round(t, DEFAULT_ROUND_LABEL, &full);
        rounds.push(msg);
        point.push(r);
        eq_acc *= eq1(r);
        for col in cols.iter_mut() {
            let mut next = Vec::with_capacity(col.len());
            for_each_pair(col, |m, v0, v1| next.push((m as u32, v0 + r * (v1 - v0))));
            *col = next;
        }
    }
    let finals = cols.iter().map(|c| c.first().map_or(Ext5::ZERO, |x| x.1)).collect();
    (rounds, point, finals)
}

/// Visit `(m, v[2m], v[2m + 1])` for every `m` with a non-zero cell, in order.
fn for_each_pair(col: &[(u32, Ext5)], mut f: impl FnMut(usize, Ext5, Ext5)) {
    let mut i = 0;
    while i < col.len() {
        let (cell, v) = col[i];
        let m = (cell >> 1) as usize;
        if cell & 1 == 0 {
            if i + 1 < col.len() && col[i + 1].0 == cell + 1 {
                f(m, v, col[i + 1].1);
                i += 2;
            } else {
                f(m, v, Ext5::ZERO);
                i += 1;
            }
        } else {
            f(m, Ext5::ZERO, v);
            i += 1;
        }
    }
}

/// Verify that `values[j] = table[a_j]` for the addresses committed in `proof`.
pub fn verify_reads(p: &ShoutParams, table: &[Fp], values: &[Fp], proof: &ShoutProof, t: &mut Transcript) -> Result<(), ShoutError> {
    p.check()?;
    if table.len() != 1 << p.log_k() || values.len() != 1 << p.log_n {
        return Err(ShoutError::Shape);
    }
    if proof.read_evals.len() != p.d || proof.bool_evals.len() != p.d {
        return Err(ShoutError::Shape);
    }
    let params = p.whir()?;
    bind_statement(p, table, values, &proof.commitment, t);
    let r = t.challenge_exts(p.log_n);
    let claim = mle_eval_base(values, &r);
    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, claim, &proof.address_rounds, p.log_k(), 2).ok_or(ShoutError::Shape)?;
    if fin != proof.f * mle_eval_base(table, &rho) {
        return Err(ShoutError::Address);
    }
    t.absorb_ext(b"shout/f", &[proof.f]);
    let (r_cycle, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, proof.f, &proof.cycle_rounds, p.log_n, p.d + 1).ok_or(ShoutError::Shape)?;
    if fin != eq_eval(&r, &r_cycle) * proof.read_evals.iter().copied().product::<Ext5>() {
        return Err(ShoutError::Cycle);
    }
    t.absorb_ext(b"shout/read", &proof.read_evals);
    let z = t.challenge_exts(p.column_vars());
    let gamma = t.challenge_ext();
    let (rho_b, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, Ext5::ZERO, &proof.bool_rounds, p.column_vars(), 3).ok_or(ShoutError::Shape)?;
    let mut coef = Ext5::ONE;
    let mut sum = Ext5::ZERO;
    for e in &proof.bool_evals {
        sum += coef * (*e * *e - *e);
        coef *= gamma;
    }
    if fin != eq_eval(&z, &rho_b) * sum {
        return Err(ShoutError::Booleanity);
    }
    t.absorb_ext(b"shout/bool", &proof.bool_evals);
    let r_h = t.challenge_exts(p.log_n);
    let claims = claims(p, (&rho, &r_cycle, &proof.read_evals), (&rho_b, &proof.bool_evals), &r_h);
    verify(&params, &proof.commitment, &claims, &proof.whir, t).map_err(ShoutError::Whir)
}

/// Commit to the one-hot indicator columns of `addresses` before the external seam challenge is drawn.
pub fn commit_indicators(
    p: &ShoutParams,
    addresses: &[u32],
    rng: &mut XofRng,
) -> Result<(Commitment, dsig_whir::ProverState, Vec<Column>), ShoutError> {
    p.check()?;
    let (b, n, k) = (1usize << p.log_b, 1usize << p.log_n, 1usize << p.log_k());
    if addresses.len() != n || addresses.iter().any(|&a| (a as usize) >= k) {
        return Err(ShoutError::Shape);
    }
    let columns = p.indicators(addresses);
    let cells = b * n;
    let params = p.whir()?;
    let mut stacked = vec![Fp::ZERO; p.committed_cells()];
    for (i, col) in columns.iter().enumerate() {
        for &(cell, v) in col {
            stacked[i * cells + cell as usize] = v;
        }
    }
    let (commitment, state) = commit(&params, &stacked, rng);
    Ok((commitment, state, columns))
}

/// Prove the joint multi-table Shout read relation
/// `<eq(r_query, .), T_joint[a]> = claim_joint` for
/// `T_joint(k) = table[k] + beta_addr * Fp(k) + beta_tag * tags[k]`
/// without revealing individual read values or addresses.
///
/// The per-entry `tags[k]` column binds each concatenated table slice to its table ID
/// (`Dsig.Compiler.WRegion.concatMultiTableFp_sound`), preventing cross-table spillover.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_joint_eval(
    p: &ShoutParams,
    table: &[Fp],
    tags: &[Fp],
    commitment: Commitment,
    state: dsig_whir::ProverState,
    columns: &[Column],
    r_query: &[Ext5],
    beta_addr: Ext5,
    beta_tag: Ext5,
    t: &mut Transcript,
) -> Result<ShoutProof, ShoutError> {
    p.check()?;
    let (b, n, k) = (1usize << p.log_b, 1usize << p.log_n, 1usize << p.log_k());
    if table.len() != k || tags.len() != k || columns.len() != p.d || r_query.len() != p.log_n {
        return Err(ShoutError::Shape);
    }
    let params = p.whir()?;
    let eq_r = eq_table(r_query);
    let by_cycle: Vec<Vec<usize>> = columns.iter().map(|c| cycle_offsets(c, p.log_b, n)).collect();
    let mut f_table = vec![Ext5::ZERO; k];
    let mut idx = vec![0usize; p.d];
    for j in 0..n {
        let lists: Vec<&[(u32, Fp)]> = (0..p.d).map(|i| &columns[i][by_cycle[i][j]..by_cycle[i][j + 1]]).collect();
        if lists.iter().any(|l| l.is_empty()) {
            continue;
        }
        idx.iter_mut().for_each(|x| *x = 0);
        loop {
            let mut addr = 0usize;
            let mut v = Fp::ONE;
            for i in 0..p.d {
                let (cell, x) = lists[i][idx[i]];
                addr |= ((cell as usize) & (b - 1)) << (i * p.log_b);
                v *= x;
            }
            f_table[addr] += eq_r[j].mul_base(v);
            let mut i = 0;
            while i < p.d {
                idx[i] += 1;
                if idx[i] < lists[i].len() {
                    break;
                }
                idx[i] = 0;
                i += 1;
            }
            if i == p.d {
                break;
            }
        }
    }
    let t_ext: Vec<Ext5> = table
        .iter()
        .zip(tags)
        .enumerate()
        .map(|(addr, (&tv, &tg))| {
            Ext5::from_base(tv) + beta_addr.mul_base(Fp::new(addr as u64)) + beta_tag.mul_base(tg)
        })
        .collect();
    let value = f_table.iter().zip(&t_ext).map(|(&a, &b)| a * b).sum();
    bind_joint_statement(p, table, tags, &commitment, r_query, beta_addr, beta_tag, value, t);
    let (address_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![f_table, t_ext], None);
    let f = finals[0];
    t.absorb_ext(b"shout/f", &[f]);

    let mut factors = vec![eq_r];
    for (i, col) in columns.iter().enumerate() {
        let eq_i = eq_table(&rho[i * p.log_b..(i + 1) * p.log_b]);
        let mut g = vec![Ext5::ZERO; n];
        for &(cell, v) in col {
            g[(cell >> p.log_b) as usize] += eq_i[(cell as usize) & (b - 1)].mul_base(v);
        }
        factors.push(g);
    }
    let (cycle_rounds, r_cycle, finals) = prove_product(t, DEFAULT_ROUND_LABEL, factors, None);
    let read_evals = finals[1..].to_vec();
    t.absorb_ext(b"shout/read", &read_evals);

    let z = t.challenge_exts(p.column_vars());
    let gamma = t.challenge_ext();
    let (bool_rounds, rho_b, bool_evals) = booleanity(t, columns, &z, gamma, p.log_b);
    t.absorb_ext(b"shout/bool", &bool_evals);

    let r_h = t.challenge_exts(p.log_n);
    let claims = claims(p, (&rho, &r_cycle, &read_evals), (&rho_b, &bool_evals), &r_h);
    let whir = open(&params, state, &claims, t).map_err(ShoutError::Whir)?;
    Ok(ShoutProof { commitment, address_rounds, f, cycle_rounds, read_evals, bool_rounds, bool_evals, whir })
}

/// Verify the joint multi-table Shout read relation
/// `<eq(r_query, .), T_joint[a]> = claim_joint` where
/// `T_joint(k) = table[k] + beta_addr * Fp(k) + beta_tag * tags[k]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_joint_eval(
    p: &ShoutParams,
    table: &[Fp],
    tags: &[Fp],
    r_query: &[Ext5],
    beta_addr: Ext5,
    beta_tag: Ext5,
    claim_joint: Ext5,
    proof: &ShoutProof,
    t: &mut Transcript,
) -> Result<(), ShoutError> {
    p.check()?;
    if table.len() != 1 << p.log_k() || tags.len() != 1 << p.log_k() || r_query.len() != p.log_n {
        return Err(ShoutError::Shape);
    }
    if proof.read_evals.len() != p.d || proof.bool_evals.len() != p.d {
        return Err(ShoutError::Shape);
    }
    let params = p.whir()?;
    bind_joint_statement(p, table, tags, &proof.commitment, r_query, beta_addr, beta_tag, claim_joint, t);
    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, claim_joint, &proof.address_rounds, p.log_k(), 2).ok_or(ShoutError::Shape)?;
    let id_mle: Ext5 = rho
        .iter()
        .enumerate()
        .map(|(bit, &rb)| rb.mul_base(Fp::new(1u64 << bit)))
        .sum();
    let t_joint_rho = mle_eval_base(table, &rho) + beta_addr * id_mle + beta_tag * mle_eval_base(tags, &rho);
    if fin != proof.f * t_joint_rho {
        return Err(ShoutError::Address);
    }
    t.absorb_ext(b"shout/f", &[proof.f]);
    let (r_cycle, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, proof.f, &proof.cycle_rounds, p.log_n, p.d + 1).ok_or(ShoutError::Shape)?;
    if fin != eq_eval(r_query, &r_cycle) * proof.read_evals.iter().copied().product::<Ext5>() {
        return Err(ShoutError::Cycle);
    }
    t.absorb_ext(b"shout/read", &proof.read_evals);
    let z = t.challenge_exts(p.column_vars());
    let gamma = t.challenge_ext();
    let (rho_b, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, Ext5::ZERO, &proof.bool_rounds, p.column_vars(), 3).ok_or(ShoutError::Shape)?;
    let mut coef = Ext5::ONE;
    let mut sum = Ext5::ZERO;
    for e in &proof.bool_evals {
        sum += coef * (*e * *e - *e);
        coef *= gamma;
    }
    if fin != eq_eval(&z, &rho_b) * sum {
        return Err(ShoutError::Booleanity);
    }
    t.absorb_ext(b"shout/bool", &proof.bool_evals);
    let r_h = t.challenge_exts(p.log_n);
    let claims = claims(p, (&rho, &r_cycle, &proof.read_evals), (&rho_b, &proof.bool_evals), &r_h);
    verify(&params, &proof.commitment, &claims, &proof.whir, t).map_err(ShoutError::Whir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn joint_read_binds_table_tags_query_weight_and_claim() {
        let p = ShoutParams { d: 2, log_b: 2, log_n: 5 };
        let mut rng = SplitMix64::new(19);
        let table: Vec<_> = (0..16).map(|_| rng.fp()).collect();
        let tags: Vec<_> = (0..16).map(|i| Fp::new((i / 4) as u64)).collect();
        let addresses: Vec<_> = (0..32).map(|_| (rng.next_u64() % 16) as u32).collect();
        let query: Vec<_> = (0..p.log_n).map(|_| rng.ext5()).collect();
        let beta = rng.ext5();
        let beta_tag = rng.ext5();
        let reads: Vec<_> = addresses.iter().map(|&a| {
            Ext5::from_base(table[a as usize])
                + beta.mul_base(Fp::new(u64::from(a)))
                + beta_tag.mul_base(tags[a as usize])
        }).collect();
        let claim = dsig_field::poly::mle_eval(&reads, &query);
        let transcript = || Transcript::new(b"joint-read-test");
        let (commitment, state, columns) = commit_indicators(&p, &addresses, &mut XofRng::from_seed([5; 32])).unwrap();
        let proof = prove_joint_eval(&p, &table, &tags, commitment, state, &columns, &query, beta, beta_tag, &mut transcript()).unwrap();
        let check = |table: &[Fp], tags: &[Fp], query: &[Ext5], beta, beta_tag, claim| {
            verify_joint_eval(&p, table, tags, query, beta, beta_tag, claim, &proof, &mut transcript())
        };
        assert_eq!(check(&table, &tags, &query, beta, beta_tag, claim), Ok(()));
        assert!(check(&table, &tags, &query, beta, beta_tag, claim + Ext5::ONE).is_err());
        assert!(check(&table, &tags, &query, beta + Ext5::ONE, beta_tag, claim).is_err());
        assert!(check(&table, &tags, &query, beta, beta_tag + Ext5::ONE, claim).is_err());
        let mut changed_query = query.clone();
        changed_query[0] += Ext5::ONE;
        assert!(check(&table, &tags, &changed_query, beta, beta_tag, claim).is_err());
        let mut changed_table = table.clone();
        changed_table[0] += Fp::ONE;
        assert!(check(&changed_table, &tags, &query, beta, beta_tag, claim).is_err());
        let mut changed_tags = tags.clone();
        changed_tags[0] += Fp::ONE;
        assert!(check(&table, &changed_tags, &query, beta, beta_tag, claim).is_err());
    }

    #[test]
    fn the_cycle_check_stops_a_rescaled_address_claim() {
        let p = ShoutParams { d: 2, log_b: 2, log_n: 5 };
        let mut rng = SplitMix64::new(8);
        let table: Vec<Fp> = (0..16).map(|_| rng.fp()).collect();
        let addresses: Vec<u32> = (0..32).map(|_| (rng.next_u64() % 16) as u32).collect();
        let mut values: Vec<Fp> = addresses.iter().map(|a| table[*a as usize]).collect();
        values[7] += Fp::ONE;
        let cols = p.indicators(&addresses);
        let t = || Transcript::new(b"cheat");
        let proof = prove_impl(&p, &table, &values, &cols, &mut t(), &mut XofRng::from_seed([2; 32]), true).unwrap();
        assert_eq!(verify_reads(&p, &table, &values, &proof, &mut t()), Err(ShoutError::Cycle));
        // The same adversary with true values is just the honest prover.
        values[7] -= Fp::ONE;
        let proof = prove_impl(&p, &table, &values, &cols, &mut t(), &mut XofRng::from_seed([2; 32]), true).unwrap();
        assert_eq!(verify_reads(&p, &table, &values, &proof, &mut t()), Ok(()));
    }
}
