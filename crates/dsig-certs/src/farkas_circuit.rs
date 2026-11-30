//! Infeasibility of a public integer system `A x <= b`, proved in zero knowledge.
//!
//! **Certificate** (`Dsig.CertCheckers.checkFarkasUnsat`, sound by
//! `farkasUnsat_implies_infeasible`): non-negative integer multipliers `y` with `yᵀA = 0` and
//! `yᵀb < 0`. [`crate::lrat_farkas::synthesize_farkas`] produces one.
//!
//! **Proof** ([`FarkasCircuit`]): the Lean generator `Dsig.Emit.Certs.compileFarkasDescriptor`
//! compiles that check into a `dsig-piop` descriptor with one row per inequality. `A` and `b` are
//! public, `y` stays private. Entries of `A` and `b` are read in `[-half, half)`, multipliers in
//! `[0, 2^range_bits)`, and `-yᵀb` must be at most `2^range_bits`.

use crate::lrat_farkas::{Inequality, synthesize_farkas};
use crate::pinned;
use crate::tropical_circuit::int_fp;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-certs/farkas";

/// A pinned Farkas descriptor and its dimensions.
pub struct FarkasCircuit {
    desc: PiopDescriptor,
    rows: usize,
    vars: usize,
    range_bits: u32,
}

impl FarkasCircuit {
    /// `compileFarkasDescriptor 3 3 10`.
    pub fn r8_v3() -> Self {
        Self::load(pinned::Pinned::FarkasR8V3.load(), 3, 10)
    }

    /// A descriptor `dsig-emit farkas` wrote, loaded under the pin it printed (with
    /// [`pinned::load_user`]). The dimensions are read from the descriptor and must be ones
    /// `compileFarkasDescriptor_sound` covers. The infeasibility guarantee rests on the pin: only
    /// the shape is checked here, so a descriptor of the same shape with a check removed would
    /// load too, under its own pin.
    pub fn from_user(desc: PiopDescriptor) -> Result<Self, String> {
        let (_, row) = desc.table("row").ok_or("no row table")?;
        let (_, rng) = desc.table("rng").ok_or("no rng table")?;
        let vars = (0..).take_while(|j| row.column(&format!("a{j}")).is_some()).count();
        let range_bits = rng.rows().trailing_zeros();
        let log_rows = row.rows().trailing_zeros();
        if vars == 0 || rng.rows() != 1 << range_bits || row.rows() != 1 << log_rows || desc.table("bnd").is_none() {
            return Err("not a farkas descriptor".into());
        }
        if !(1..=24).contains(&range_bits) || log_rows + 2 * range_bits > 60 {
            return Err("dimensions outside those the soundness theorem covers".into());
        }
        Ok(Self::load(desc, vars, range_bits))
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

    /// `system` as `row_capacity` rows of `var_capacity` coefficients and a bound, padded with
    /// `0 <= 0`. `None` when it does not fit or an entry leaves `[-half, half)`.
    pub fn padded_system(&self, system: &[Inequality]) -> Option<Vec<(Vec<i128>, i128)>> {
        let ok = |x: i128| -self.half() <= x && x < self.half();
        let fits = system.len() <= self.rows
            && system.iter().all(|r| r.coeff.len() <= self.vars && r.coeff.iter().all(|&c| ok(c)) && ok(r.bound));
        fits.then(|| {
            (0..self.rows)
                .map(|i| match system.get(i) {
                    Some(r) => {
                        let mut a = r.coeff.clone();
                        a.resize(self.vars, 0);
                        (a, r.bound)
                    }
                    None => (vec![0; self.vars], 0),
                })
                .collect()
        })
    }

    /// Multipliers from [`synthesize_farkas`], padded to `row_capacity`. `None` when the system is
    /// feasible or the certificate leaves the window.
    pub fn synthesize(&self, system: &[Inequality]) -> Option<Vec<i128>> {
        let sys = self.padded_system(system)?;
        let mut y = synthesize_farkas(system)?;
        y.resize(self.rows, 0);
        let fb: i128 = sys.iter().zip(&y).map(|((_, b), &yi)| yi * b).sum();
        let fits = y.iter().all(|&v| (0..1 << self.range_bits).contains(&v)) && -fb <= 1 << self.range_bits;
        fits.then_some(y)
    }

    fn public_columns(&self, system: &[Inequality]) -> Vec<(String, Vec<Fp>)> {
        let sys = self.padded_system(system).expect("system fits the descriptor");
        let mut cols: Vec<(String, Vec<Fp>)> =
            (0..self.vars).map(|j| (format!("a{j}"), sys.iter().map(|(a, _)| int_fp(a[j])).collect())).collect();
        cols.push(("b".into(), sys.iter().map(|&(_, b)| int_fp(b)).collect()));
        cols
    }

    /// Fill every committed column from the multipliers `y` (which need not be valid).
    pub fn witness(&self, system: &[Inequality], y: &[i128]) -> Witness<'_> {
        assert_eq!(y.len(), self.rows, "one multiplier per row");
        let sys = self.padded_system(system).expect("system fits the descriptor");
        let mut w = Witness::new(&self.desc);
        for (c, v) in self.public_columns(system) {
            w.set("row", &c, v).expect("public column");
        }
        let range = 1usize << self.range_bits;
        let half = self.half();
        let mut m_y = vec![0u64; range];
        let mut m_b = vec![0u64; range];
        let mut m_fb = vec![0u64; range];
        let mut m_a = vec![vec![0u64; range]; self.vars];
        let bump = |m: &mut Vec<u64>, x: i128| {
            if (0..range as i128).contains(&x) {
                m[x as usize] += 1;
            }
        };
        let mut s = vec![Fp::ZERO; self.vars];
        let mut sb = Fp::ZERO;
        let mut s_cols = vec![Vec::with_capacity(self.rows); self.vars];
        let mut t_cols = vec![Vec::with_capacity(self.rows); self.vars];
        let (mut sb_col, mut tb_col) = (Vec::new(), Vec::new());
        for (i, (a, b)) in sys.iter().enumerate() {
            let yi = int_fp(y[i]);
            bump(&mut m_y, y[i]);
            bump(&mut m_b, b + half);
            for j in 0..self.vars {
                bump(&mut m_a[j], a[j] + half);
                s_cols[j].push(s[j]);
                s[j] += yi * int_fp(a[j]);
                t_cols[j].push(s[j]);
            }
            sb_col.push(sb);
            sb += yi * int_fp(*b);
            tb_col.push(sb);
        }
        let fb: i128 = sys.iter().zip(y).map(|((_, b), &yi)| yi * b).sum();
        bump(&mut m_fb, -fb - 1);
        let fps = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
        let mut put = |t: &str, c: &str, v: Vec<Fp>| w.set(t, c, v).expect("committed column");
        put("row", "y", y.iter().map(|&v| int_fp(v)).collect());
        for j in 0..self.vars {
            put("row", &format!("s{j}"), std::mem::take(&mut s_cols[j]));
            put("row", &format!("t{j}"), std::mem::take(&mut t_cols[j]));
            put("rng", &format!("m_a{j}"), fps(std::mem::take(&mut m_a[j])));
        }
        put("row", "sb", sb_col);
        put("row", "tb", tb_col);
        put("bnd", "fb", vec![Fp::ZERO, sb]);
        put("rng", "m_y", fps(m_y));
        put("rng", "m_b", fps(m_b));
        put("rng", "m_fb", fps(m_fb));
        w
    }

    /// HVZK proof that `system` is infeasible, from the (possibly invalid) multipliers `y`.
    pub fn prove(&self, system: &[Inequality], y: &[i128], rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(system, y), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, system: &[Inequality], proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let mut p = PublicInputs::new(&self.desc);
        for (c, v) in self.public_columns(system) {
            p.set("row", &c, v).map_err(ZkVerifyError::PublicInputs)?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL))
    }
}
