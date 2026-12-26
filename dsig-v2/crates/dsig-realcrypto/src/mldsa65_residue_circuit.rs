//! The `mldsa65_residue` descriptor (`Dsig.Emit.MlDsa.mlDsa65ResidueDescriptor`): ML-DSA-65
//! verification without the row machine `m`. One eval check (`residue`) states, for each row
//! `r < k` of `A`,
//!
//! ```text
//!     sum_s A_rs z_s - 2^13 c t1_r - w'_r = q k_r + (X^256 + 1) h_r      over Z[X]
//! ```
//!
//! with `A = NTT^{-1}(A_hat)` public (table `pa`, computed here from `ExpandA(rho)`), `t1` public
//! (table `pt`), `z` in the 20-bit-ranged table `z`, `c` read from the last block of `sb`, `w'`
//! read from the hint table `h`, and the quotients `k_r` (32 bits, `k + 2^31`) and `h_r` in `hr`.
//!
//! The circuit is [`MlDsaCircuit::residue`]; it shares the statement, the choices, the hint
//! table and the sponge and SampleInBall tables with `mldsa65_verify`
//! (`crate::mldsa65_circuit`). This module fills what only the residue descriptor has: `z`,
//! `hr`, `pa` and `pt`. The prover computes `P = sum_s A_rs z_s - 2^13 c t1_r` exactly over the
//! integers ([`mldsa65::residue_product`]); `w'_j = (P_j - P_{j+256}) mod q`,
//! `h_j = P_{256+j}` and `k_j = (P_j - P_{j+256} - w'_j) / q`.

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs};

use crate::mldsa65::{self, BETA, GAMMA1, K, L, N, Q};
use crate::mldsa65_circuit::{
    Assignment, Choices, Fill, MlDsaCircuit, MlDsaDescriptor, Shared, Statement, fp_of,
};

pub const RESIDUE_PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-residue-verify";

/// The table names, in descriptor order.
pub const RESIDUE_TABLES: [&str; 13] =
    ["z", "h", "hr", "kin", "kout", "st", "sp", "sb", "pa", "pt", "kf", "kpin", "kpout"];

/// `gamma1 - beta - 1`: a stored `z` coefficient is `z + ZOFF`.
const ZOFF: i128 = (GAMMA1 - BETA - 1) as i128;
/// `2^20 - 1 - 2 ZOFF`: `zs + ZTOP < 2^20` iff `zs <= 2 ZOFF`.
const ZTOP: i128 = 393;
/// `k + KOFF` is the 32-bit number `kb` holds.
const KOFF: i128 = 1 << 31;
/// Row `r` of the identity sits at exponents `RES_BASE + RES_STRIDE r + n`.
const RES_BASE: u64 = 44032;
const RES_STRIDE: u64 = 2304;

const _: () = assert!(ZOFF == 524_091 && ZTOP + 2 * ZOFF == (1 << 20) - 1);

/// How the prover picks the quotient `k_j` of `P_j - P_{j+256} - w'_j` by `q`. The two agree
/// when the division is exact (`w'` is the true `w'_approx`); a prover whose `w'` is not picks
/// one of them and is refused by a different constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quotient {
    /// The floor of the integer quotient: a 32-bit number, and the identity misses by the
    /// remainder (refused by the eval check).
    Integer,
    /// `(P_j - P_{j+256} - w'_j) q^{-1}` in `Fp`, centered: the identity holds in `Fp`, and `k` is
    /// not a 32-bit number unless the division is exact (refused by the booleanity of `kb31`).
    Field,
}

/// The layout this module fills, checked against the preprocessed columns.
pub(crate) fn check_layout(desc: &PiopDescriptor) {
    let names: Vec<&str> = desc.tables().iter().map(|t| t.name()).collect();
    assert_eq!(names, RESIDUE_TABLES, "descriptor tables");
    let checks: Vec<&str> = desc.eval_checks().iter().map(|c| c.name()).collect();
    assert_eq!(checks, ["residue"], "one eval check");
    let [z, h, hr, pa, pt] = ["z", "h", "hr", "pa", "pt"].map(|name| Fill::preprocessed(desc, name));
    for s in 0..L {
        for j in 0..N {
            let row = N * s + j;
            assert!(z.u("live", row) == 1 && z.u("ex", row) == j as u64 && z.u(&format!("w{s}"), row) == 1, "z row {row}");
        }
    }
    for t in 0..K * N {
        let (r, j) = (t / N, t % N);
        let ex = RES_BASE + RES_STRIDE * r as u64 + j as u64;
        assert!(h.u("wa", t) == ex && hr.u("ex", t) == ex && hr.u("live", t) == 1, "w' and k of row {t}");
        assert_eq!(hr.u("hl", t), (j < N - 1) as u64, "hq of row {t}");
        assert!(pt.u("live", t) == 1 && pt.u("ex", t) == RES_STRIDE * r as u64 + j as u64, "pt row {t}");
        for s in 0..L {
            let row = N * (L * r + s) + j;
            assert!(pa.u("ex", row) == RES_STRIDE * r as u64 + j as u64 && pa.u(&format!("w{s}"), row) == 1, "pa row {row}");
        }
    }
}

/// Fill just the two public columns, including zero padding to the descriptor's row counts.
pub(crate) fn set_public_key(public: &mut PublicInputs<'_>, st: &Statement) {
    let column = |name| vec![Fp::ZERO; public.descriptor().table(name).expect("key table").1.rows()];
    let (mut pa, mut pt) = (column("pa"), column("pt"));
    fill_key_columns(&mut pa, &mut pt, &mldsa65::a_from_a_hat(&st.a_hat), &st.t1);
    public.set("pa", "a", pa).expect("pa.a");
    public.set("pt", "t", pt).expect("pt.t");
}

/// `pa` holds `A_rs[i]` on row `256 (5 r + s) + i`, `pt` holds `t1_r[i]` on row `256 r + i`.
fn fill_key_columns(pa: &mut [Fp], pt: &mut [Fp], a: &[[[i64; N]; L]], t1: &[[u16; N]]) {
    for r in 0..K {
        for i in 0..N {
            pt[N * r + i] = Fp::new(t1[r][i] as u64);
            for s in 0..L {
                pa[N * (L * r + s) + i] = Fp::new(a[r][s][i] as u64);
            }
        }
    }
}

/// The representative of `f` in `(-p/2, p/2]`.
fn centered(f: Fp) -> i128 {
    let (v, p) = (f.value() as i128, dsig_field::fp::P as i128);
    if v > p / 2 { v - p } else { v }
}

impl MlDsaCircuit {
    /// The `mldsa65_residue` assignment of a prover that runs `tamper` on its `w'_approx` before
    /// filling `h`, `hr` and the sponge, and picks its quotients `k` by `quotient`.
    /// [`MlDsaCircuit::assign`] is `tamper = |_| {}`, `Quotient::Integer`.
    pub fn assign_residue(
        &self,
        st: &Statement,
        ch: &Choices,
        tamper: &dyn Fn(&mut [[i64; N]]),
        quotient: Quotient,
    ) -> Assignment {
        assert_eq!(self.variant(), MlDsaDescriptor::Residue, "the residue descriptor");
        let desc = self.descriptor();
        let mut sh = Shared::new(desc);
        let (mut closes, challenge) = sh.fill_challenge(ch);
        let c = challenge.c();

        // P = sum_s A_rs z_s - 2^13 c t1_r over Z, and w' = P mod (q, X^256 + 1).
        let a = mldsa65::a_from_a_hat(&st.a_hat);
        let prods: Vec<Vec<i64>> = (0..K).map(|r| mldsa65::residue_product(&a[r], &st.t1[r], &c, &ch.z)).collect();
        let hi = |r: usize, j: usize| prods[r].get(j + N).copied().unwrap_or(0);
        let mut w_approx: Vec<[i64; N]> =
            (0..K).map(|r| core::array::from_fn(|j| (prods[r][j] - hi(r, j)).rem_euclid(Q))).collect();
        tamper(&mut w_approx);
        let (ok, w1) = sh.fill_hint(&w_approx, &ch.h);
        closes &= ok;

        // z: `z + ZOFF` and `z + ZOFF + ZTOP`, 20 bits each.
        let mut z = Fill::new(desc, "z");
        for s in 0..L {
            for j in 0..N {
                let (row, zs) = (N * s + j, ch.z[s][j] as i128 + ZOFF);
                closes &= z.set_bits_exact("zb", 20, row, zs) & z.set_bits_exact("zc", 20, row, zs + ZTOP);
            }
        }

        // hr: `k + 2^31` in 32 bits and `h_j = P_{256+j}` (`j < 255`).
        let mut hr = Fill::new(desc, "hr");
        let q_inv = Fp::new(Q as u64).inverse();
        for t in 0..K * N {
            let (r, j) = (t / N, t % N);
            let num = prods[r][j] as i128 - hi(r, j) as i128 - w_approx[r][j] as i128;
            closes &= num % Q as i128 == 0;
            let k = match quotient {
                Quotient::Integer => num.div_euclid(Q as i128),
                Quotient::Field => centered(fp_of(num) * q_inv),
            };
            closes &= hr.set_bits_exact("kb", 32, t, k + KOFF);
            if j < N - 1 {
                hr.set_fp("hq", t, fp_of(hi(r, j) as i128));
            }
        }

        let (mut pa, mut pt) = (Fill::new(desc, "pa"), Fill::new(desc, "pt"));
        let (i, j) = (pa.col("a"), pt.col("t"));
        fill_key_columns(&mut pa.cols[i], &mut pt.cols[j], &a, &st.t1);
        sh.fill_sponge(&st.mu, &w1);
        Assignment { fills: sh.into_fills(vec![z, hr, pa, pt]), tables: &RESIDUE_TABLES, closes, c, w_approx, w1 }
    }
}
