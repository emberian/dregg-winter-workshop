//! A lower bound on a linear objective over a committed right-hand side, proved in zero knowledge.
//!
//! **Statement** (`Dsig.Emit.Certs.LpBoundSound.compileLpBoundDescriptor_sound`): the constraint
//! matrix `A`, the objective `c` and the claim `L` are public; the right-hand side `b` is
//! committed. Every rational `x` with `A x <= b` has `L <= c . x`. The proof does not show that
//! `A x <= b` has a solution.
//!
//! **Certificate** (`Dsig.CertCheckers.LpBoundCertificate`): a scaled dual solution, row
//! multipliers `y >= 0` and an objective multiplier `y0 >= 1` with `yᵀA + y0 c = 0` and
//! `yᵀb + y0 L <= 0`. An optimal dual point certifies the optimum itself.
//!
//! **Proof** ([`LpBoundCircuit`]): the Lean generator `compileLpBoundDescriptor` with one row per
//! constraint. Entries of `A`, `b`, `c` and `L` are read in `[-half, half)`, row multipliers in
//! `[0, 2^range_bits)`, `y0` in `[1, 2^range_bits]`, and `-(yᵀb + y0 L)` must be below
//! `2^range_bits`.
//!
//! `b` is bound only by the proof's own commitment: the verifier learns that *some* committed `b`
//! has the bound, not which. Tying it to a commitment the verifier already holds is not done here.

use crate::pinned;
use crate::tropical_circuit::int_fp;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-certs/lp-bound";

/// The public part: constraint rows `a`, objective `c`, claim `claim`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LpBoundStatement {
    pub a: Vec<Vec<i128>>,
    pub c: Vec<i128>,
    pub claim: i128,
}

/// The private part: the right-hand side `b` and the multipliers `y` (one per row), `y0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LpBoundWitness {
    pub b: Vec<i128>,
    pub y: Vec<i128>,
    pub y0: i128,
}

/// `Dsig.CertCheckers.LpBoundCertificate` over the integers: `y >= 0`, `y0 >= 1`,
/// `yᵀA + y0 c = 0` columnwise, `yᵀb + y0 L <= 0`. Rows and vectors are zero past their end.
pub fn check_lp_bound(s: &LpBoundStatement, w: &LpBoundWitness) -> bool {
    let vars = s.c.len().max(s.a.iter().map(Vec::len).max().unwrap_or(0));
    w.y.iter().all(|&v| v >= 0)
        && w.y0 >= 1
        && (0..vars).all(|j| {
            let c = s.c.get(j).copied().unwrap_or(0);
            let rows = w.y.iter().zip(&s.a).map(|(&y, row)| (y, row.get(j).copied().unwrap_or(0)));
            checked_combination(w.y0, c, rows) == Some(0)
        })
        && bound_sum(s, w).is_some_and(|fb| fb <= 0)
}

fn checked_combination(y0: i128, c: i128, mut rows: impl Iterator<Item = (i128, i128)>) -> Option<i128> {
    rows.try_fold(y0.checked_mul(c)?, |acc, (y, a)| acc.checked_add(y.checked_mul(a)?))
}

fn bound_sum(s: &LpBoundStatement, w: &LpBoundWitness) -> Option<i128> {
    checked_combination(w.y0, s.claim, w.y.iter().copied().zip(w.b.iter().copied()))
}

/// A pinned `lp_bound` descriptor and its dimensions.
pub struct LpBoundCircuit {
    desc: PiopDescriptor,
    rows: usize,
    vars: usize,
    range_bits: u32,
}

impl LpBoundCircuit {
    /// `compileLpBoundDescriptor 4 3 10`.
    pub fn r16_v3() -> Self {
        Self::load(pinned::Pinned::LpBoundR16V3.load(), 3, 10)
    }

    fn load(desc: PiopDescriptor, vars: usize, range_bits: u32) -> Self {
        let (_, row) = desc.table("row").expect("row table");
        let rows = row.rows();
        let shape = (0..vars).all(|j| row.column(&format!("a{j}")).is_some()) && row.column(&format!("a{vars}")).is_none();
        assert!(shape, "descriptor shape matches vars");
        assert_eq!(desc.table("rng").expect("rng table").1.rows(), 1 << range_bits);
        Self { desc, rows, vars, range_bits }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn row_capacity(&self) -> usize {
        self.rows
    }

    pub fn var_capacity(&self) -> usize {
        self.vars
    }

    pub fn half(&self) -> i128 {
        1 << (self.range_bits - 1)
    }

    fn in_window(&self, x: i128) -> bool {
        -self.half() <= x && x < self.half()
    }

    /// Whether the statement fits: at most `row_capacity` rows of at most `var_capacity`
    /// coefficients, every entry, the objective and the claim in `[-half, half)`.
    pub fn statement_fits(&self, s: &LpBoundStatement) -> bool {
        s.a.len() <= self.rows
            && s.a.iter().all(|r| r.len() <= self.vars && r.iter().all(|&v| self.in_window(v)))
            && s.c.len() <= self.vars
            && s.c.iter().all(|&v| self.in_window(v))
            && self.in_window(s.claim)
    }

    /// Whether the witness fits the descriptor's ranges (it need not be a valid certificate).
    pub fn witness_fits(&self, s: &LpBoundStatement, w: &LpBoundWitness) -> bool {
        let r = 1i128 << self.range_bits;
        w.b.len() <= self.rows
            && w.y.len() <= self.rows
            && w.b.iter().all(|&v| self.in_window(v))
            && w.y.iter().all(|&v| (0..r).contains(&v))
            && (1..=r).contains(&w.y0)
            && bound_sum(s, w).is_some_and(|fb| -r < fb && fb <= 0)
    }

    fn padded(v: &[i128], n: usize) -> Vec<i128> {
        let mut v = v.to_vec();
        v.resize(n, 0);
        v
    }

    fn a_entry(s: &LpBoundStatement, i: usize, j: usize) -> i128 {
        s.a.get(i).and_then(|r| r.get(j)).copied().unwrap_or(0)
    }

    fn public_columns(&self, s: &LpBoundStatement) -> Option<Vec<(&'static str, String, Vec<Fp>)>> {
        if !self.statement_fits(s) {
            return None;
        }
        let mut cols: Vec<(&'static str, String, Vec<Fp>)> = (0..self.vars)
            .map(|j| ("row", format!("a{j}"), (0..self.rows).map(|i| int_fp(Self::a_entry(s, i, j))).collect()))
            .collect();
        let c = Self::padded(&s.c, self.vars);
        cols.extend((0..self.vars).map(|j| ("bnd", format!("c{j}"), vec![int_fp(c[j]), Fp::ZERO])));
        cols.push(("bnd", "claim".into(), vec![int_fp(s.claim), Fp::ZERO]));
        Some(cols)
    }

    /// Fill every committed column from `w` (which need not be a valid certificate). Columns follow
    /// `Dsig.Emit.Certs.lpBoundAssign`.
    pub fn witness(&self, s: &LpBoundStatement, w: &LpBoundWitness) -> Witness<'_> {
        assert!(w.b.len() <= self.rows && w.y.len() <= self.rows, "one entry per row");
        let b = Self::padded(&w.b, self.rows);
        let y = Self::padded(&w.y, self.rows);
        let c = Self::padded(&s.c, self.vars);
        let mut out = Witness::new(&self.desc);
        for (t, col, v) in self.public_columns(s).expect("statement fits the descriptor") {
            out.set(t, &col, v).expect("public column");
        }
        let range = 1usize << self.range_bits;
        let half = self.half();
        let bump = |m: &mut Vec<u64>, x: i128| {
            if (0..range as i128).contains(&x) {
                m[x as usize] += 1;
            }
        };
        let (mut m_y, mut m_b, mut m_fb, mut m_y0, mut m_claim) =
            (vec![0u64; range], vec![0u64; range], vec![0u64; range], vec![0u64; range], vec![0u64; range]);
        let mut m_a = vec![vec![0u64; range]; self.vars];
        let mut m_c = vec![vec![0u64; range]; self.vars];
        // the running sums start at the objective row's contribution
        let y0 = int_fp(w.y0);
        let mut acc: Vec<Fp> = c.iter().map(|&cj| y0 * int_fp(cj)).collect();
        let mut accb = y0 * int_fp(s.claim);
        let o = acc.clone();
        let ob = accb;
        let mut s_cols = vec![Vec::with_capacity(self.rows); self.vars];
        let mut t_cols = vec![Vec::with_capacity(self.rows); self.vars];
        let (mut sb_col, mut tb_col) = (Vec::new(), Vec::new());
        for i in 0..self.rows {
            let yi = int_fp(y[i]);
            bump(&mut m_y, y[i]);
            bump(&mut m_b, b[i] + half);
            for j in 0..self.vars {
                let aij = Self::a_entry(s, i, j);
                bump(&mut m_a[j], aij + half);
                s_cols[j].push(acc[j]);
                acc[j] += yi * int_fp(aij);
                t_cols[j].push(acc[j]);
            }
            sb_col.push(accb);
            accb += yi * int_fp(b[i]);
            tb_col.push(accb);
        }
        if let Some(slack) = bound_sum(s, w).and_then(i128::checked_neg) {
            bump(&mut m_fb, slack);
        }
        bump(&mut m_y0, w.y0 - 1);
        bump(&mut m_claim, s.claim + half);
        bump(&mut m_claim, half);
        for j in 0..self.vars {
            bump(&mut m_c[j], c[j] + half);
            bump(&mut m_c[j], half);
        }
        let fps = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
        let mut put = |t: &str, col: &str, v: Vec<Fp>| out.set(t, col, v).expect("committed column");
        put("row", "b", b.iter().map(|&v| int_fp(v)).collect());
        put("row", "y", y.iter().map(|&v| int_fp(v)).collect());
        for j in 0..self.vars {
            put("row", &format!("s{j}"), std::mem::take(&mut s_cols[j]));
            put("row", &format!("t{j}"), std::mem::take(&mut t_cols[j]));
            put("bnd", &format!("o{j}"), vec![o[j], Fp::ZERO]);
            put("rng", &format!("m_a{j}"), fps(std::mem::take(&mut m_a[j])));
            put("rng", &format!("m_c{j}"), fps(std::mem::take(&mut m_c[j])));
        }
        put("row", "sb", sb_col);
        put("row", "tb", tb_col);
        put("bnd", "y0", vec![y0, Fp::ZERO]);
        put("bnd", "ob", vec![ob, Fp::ZERO]);
        put("bnd", "fb", vec![Fp::ZERO, accb]);
        put("rng", "m_y", fps(m_y));
        put("rng", "m_b", fps(m_b));
        put("rng", "m_fb", fps(m_fb));
        put("rng", "m_y0", fps(m_y0));
        put("rng", "m_claim", fps(m_claim));
        out
    }

    /// HVZK proof of the bound, from the (possibly invalid) witness `w`.
    pub fn prove(&self, s: &LpBoundStatement, w: &LpBoundWitness, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(s, w), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, s: &LpBoundStatement, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let mut p = PublicInputs::new(&self.desc);
        for (t, col, v) in self.public_columns(s).ok_or(ZkVerifyError::Shape)? {
            p.set(t, &col, v).map_err(ZkVerifyError::PublicInputs)?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL))
    }
}
