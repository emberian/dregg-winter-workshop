//! HVZK proof of ML-DSA-65 verification (FIPS 204 Algorithm 8): the prover knows a signature
//! `(c_tilde, z, h)` that `ML-DSA.Verify_internal` accepts on the public message representative
//! `mu` under the public key `(rho, t1)`. The signature stays private.
//!
//! The constraint system is `Dsig.Emit.MlDsa.mlDsa65DescriptorK`, loaded under its pin
//! ([`crate::pinned`]). Its public columns are `m.pub` (`t1` and `A_hat`) and `kin.mub` (the bits
//! of `mu`). `A_hat = ExpandA(rho)` is computed here, natively, from the public key
//! ([`Statement::new`]); [`Statement::with_a_hat`] refuses a supplied `A_hat` that is not
//! `ExpandA(rho)`. `mu = H(H(pk, 64) || M', 64)` is computed natively by [`Statement::for_message`].
//!
//! The nine Keccak-f[1600] permutations of the sponge are part of the descriptor: the `kf`
//! table computes their 24 rounds and `kpin`, `kpout` link them to the `kin` / `kout` state bits
//! (`Dsig.Emit.MlDsa.KeccakF`). The descriptor has no coprocessor call, so `Sat` is the whole
//! relation. `Dsig.Emit.MlDsa.mlDsa65K_sound_witness` (Lean) proves that `Sat` of the descriptor
//! and these public columns imply that the signature read off the witness is accepted by
//! `verifyDecoded 2` (Algorithm 8 with SampleInBall read from the first two SHAKE256 blocks).
//! [`MlDsaCircuit::verify`] runs `dsig_piop::verify_zk_closed`, a PIOP for `Sat` with its own
//! soundness error (the PIOP's soundness is not mechanised in Lean).
//!
//! The witness is filled by column name from a prover's [`Choices`]: the signature `(z, h)`, the
//! nine Keccak output states it claims, and which SampleInBall candidate bytes it accepts.
//! Everything else (`w'_approx`, the challenge `c`, the sponge input bits, every quotient, bit
//! decomposition and multiplicity) is derived from those, running the descriptor's own
//! preprocessed program for the row machine `m`.
//!
//! The same type proves the residue descriptor `mlDsa65ResidueDescriptor`
//! ([`MlDsaDescriptor::Residue`], [`MlDsaCircuit::residue`], `crate::mldsa65_residue_circuit`),
//! which replaces `m` by one eval check. Both share the statement, the choices, the hint table
//! and the sponge and SampleInBall tables ([`Shared`]); only the filling of the tables each has
//! alone and the public columns differ.

use std::cell::Cell;
use std::collections::HashMap;
use std::sync::OnceLock;

use dsig_field::keccak::{RC, State, keccak_f, round};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::{ColumnKind, EvalCheck, EvalPoly};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

use crate::mldsa65::{
    self, BETA, GAMMA1, GAMMA2, K, KeccakSite, L, N, OMEGA, PublicKey, Q, TAU, VerifyTrace,
};
use crate::pinned::Pinned;

pub const PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-verify";

/// The table names, in descriptor order.
pub const TABLES: [&str; 10] = ["m", "h", "kin", "kout", "st", "sp", "sb", "kf", "kpin", "kpout"];

/// Keccak-f[1600] permutations of the circuit: `0..7` absorb `mu || w1Encode(w1)`, `7` is
/// `SampleInBall`'s `H(c_tilde)` block 0 (`c_tilde || pad`), and `8` is squeeze block 1
/// (`kin[8] = kout[7]`).
pub const PERMS: usize = 9;
/// Permutations absorbing `mu || w1Encode(w1)`.
const COMMIT_PERMS: usize = 7;

/// Rows of `kin` / `kout` per permutation.
const STATE_ROWS: usize = 2048;
const STATE_BITS: usize = 1600;
const RATE_BITS: usize = 1088;
/// Candidate bytes of SampleInBall the circuit reads: bytes `8..136` of block 0 (`kout[7]`)
/// followed by bytes `0..136` of block 1 (`kout[8]`), `128 + 136 = 264`.
pub const ST_ROWS: usize = 264;
/// Total rows of the `st` table (`2^9`), holding `ST_ROWS` live candidate bytes followed by done
/// padding rows.
const ST_TABLE_ROWS: usize = 512;
/// Hint rows `256 r + j`.
const H_LIVE: usize = K * N;

// The layout of `mlProg` (`Dsig.Emit.MlDsa`): where the free inputs and the public multipliers
// sit. `MlDsaCircuit::get` checks it against the preprocessed columns.
fn ntt_addr(p: usize, l: usize, j: usize) -> usize {
    16384 + (p * 9 + l) * 256 + j
}
fn zs_addr(s: usize, j: usize) -> usize {
    1024 + s * 256 + j
}
fn cpl_addr(x: usize) -> usize {
    3584 + x
}
fn cmi_addr(x: usize) -> usize {
    3840 + x
}
fn pw_addr(r: usize, j: usize, i: usize) -> usize {
    4096 + (r * 256 + j) * 7 + i
}

/// `gamma1 - beta - 1`: `z + ZOFF` is the free row of a coefficient of `z`.
const ZOFF: i64 = GAMMA1 - BETA - 1;

/// Every column of one table, by name. Preprocessed columns come from the descriptor.
#[derive(Clone, Debug)]
pub struct Fill {
    pub(crate) table: usize,
    rows: usize,
    index: HashMap<String, usize>,
    pub(crate) cols: Vec<Vec<Fp>>,
}

impl Fill {
    pub(crate) fn new(desc: &PiopDescriptor, name: &str) -> Fill {
        let (table, t) = desc.table(name).expect("table");
        let rows = t.rows();
        let index = t.columns().iter().enumerate().map(|(i, c)| (c.name().to_string(), i)).collect();
        let cols = (0..t.columns().len()).map(|c| t.preprocessed_values(c).unwrap_or_else(|| vec![Fp::ZERO; rows])).collect();
        Fill { table, rows, index, cols }
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub(crate) fn col(&self, name: &str) -> usize {
        *self.index.get(name).unwrap_or_else(|| panic!("column {name}"))
    }

    pub fn get(&self, name: &str, row: usize) -> Fp {
        self.cols[self.col(name)][row]
    }

    /// The value as an integer (every column of this circuit is a small integer, except `sb.inv`).
    pub fn u(&self, name: &str, row: usize) -> u64 {
        self.get(name, row).value()
    }

    pub fn set_fp(&mut self, name: &str, row: usize, v: Fp) {
        let c = self.col(name);
        self.cols[c][row] = v;
    }

    pub fn set(&mut self, name: &str, row: usize, v: u64) {
        self.set_fp(name, row, Fp::new(v));
    }

    pub(crate) fn bump(&mut self, name: &str, row: usize) {
        let c = self.col(name);
        self.cols[c][row] += Fp::ONE;
    }

    /// The bit columns `<prefix>0 ..` of `v` (its low `n` bits). Returns whether `v < 2^n`.
    pub fn set_bits(&mut self, prefix: &str, n: usize, row: usize, v: u64) -> bool {
        for j in 0..n {
            self.set(&format!("{prefix}{j}"), row, (v >> j) & 1);
        }
        v >> n == 0
    }

    /// The bit columns `<prefix>0 ..` holding `v` exactly in `Fp`: the low `n - 1` bits of
    /// `v mod 2^(n-1)`, and the rest `(v - low) / 2^(n-1)` in the top column, which is a bit iff
    /// `0 <= v < 2^n`. A value out of range is refused by the booleanity of the top column alone.
    /// Returns whether `v < 2^n` and `v >= 0`.
    pub fn set_bits_exact(&mut self, prefix: &str, n: usize, row: usize, v: i128) -> bool {
        let half = 1i128 << (n - 1);
        let low = v.rem_euclid(half);
        for j in 0..n - 1 {
            self.set(&format!("{prefix}{j}"), row, ((low >> j) & 1) as u64);
        }
        self.set_fp(&format!("{prefix}{}", n - 1), row, fp_of((v - low) / half));
        (0..2 * half).contains(&v)
    }

    pub fn bits(&self, prefix: &str, n: usize, row: usize) -> u64 {
        (0..n).map(|j| self.u(&format!("{prefix}{j}"), row) << j).sum()
    }
}

/// The statement: `A_hat`, `t1`, `mu`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub a_hat: Vec<[[i64; N]; L]>,
    pub t1: Vec<[u16; N]>,
    pub mu: [u8; 64],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public key does not decode.
    PublicKey,
    /// The supplied `A_hat` is not `ExpandA(rho)`.
    ExpandA,
    /// A coefficient of `A_hat` is outside `[0, q)` or one of `t1` outside `[0, 2^10)`.
    Range,
    Proof(ZkVerifyError),
}

impl Statement {
    /// Every coefficient in the range the Lean statement's public columns assume.
    pub fn in_range(&self) -> bool {
        self.a_hat.len() == K
            && self.t1.len() == K
            && self.a_hat.iter().flatten().flatten().all(|&a| (0..Q).contains(&a))
            && self.t1.iter().flatten().all(|&t| t < 1 << 10)
    }

    /// `(ExpandA(rho), t1, mu)` for the encoded public key `pk`.
    pub fn new(pk: &[u8], mu: &[u8; 64]) -> Result<Statement, VerifyError> {
        let pk = PublicKey::from_bytes(pk).ok_or(VerifyError::PublicKey)?;
        Ok(Statement { a_hat: mldsa65::expand_a_hat(&pk.rho), t1: pk.t1, mu: *mu })
    }

    /// The statement for the formatted message `M'`: `mu = H(H(pk, 64) || M', 64)`.
    pub fn for_message(pk: &[u8], m_prime: &[u8]) -> Result<Statement, VerifyError> {
        let mut tr = [0u8; 64];
        mldsa65::shake256(pk, &mut tr);
        let mut mu = [0u8; 64];
        mldsa65::shake256(&[&tr[..], m_prime].concat(), &mut mu);
        Statement::new(pk, &mu)
    }

    /// The statement with a supplied `A_hat`, which must be `ExpandA(rho)`.
    pub fn with_a_hat(pk: &[u8], mu: &[u8; 64], a_hat: &[[[i64; N]; L]]) -> Result<Statement, VerifyError> {
        let s = Statement::new(pk, mu)?;
        if s.a_hat != a_hat {
            return Err(VerifyError::ExpandA);
        }
        Ok(s)
    }
}

/// What the prover chooses; the assignment is derived from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choices {
    /// `z` (centered).
    pub z: Vec<[i32; N]>,
    pub h: Vec<[bool; N]>,
    /// The claimed output of each Keccak-f[1600] permutation of the circuit.
    pub kout: [State; PERMS],
    /// Which of the 264 candidate bytes SampleInBall accepts.
    pub accepts: [bool; ST_ROWS],
}

/// The FIPS rule on the candidate bytes `bytes`: the loop fills index `cur = 256 - tau ..`, and a
/// byte is accepted iff it is at most `cur`.
pub fn fips_accepts(bytes: &[u8; ST_ROWS]) -> [bool; ST_ROWS] {
    let mut cur = N - TAU;
    core::array::from_fn(|t| {
        let a = cur < N && bytes[t] as usize <= cur;
        cur += a as usize;
        a
    })
}

fn state_bit(s: &State, n: usize) -> bool {
    n < STATE_BITS && (s[n / 64] >> (n % 64)) & 1 == 1
}

fn state_byte(s: &State, b: usize) -> u8 {
    (s[b / 8] >> (8 * (b % 8))) as u8
}

/// The 264 SampleInBall candidate bytes of the claimed outputs of permutations `7` and `8`:
/// bytes `8..136` of `kout[7]` followed by bytes `0..136` of `kout[8]`.
pub fn candidate_bytes(kout7: &State, kout8: &State) -> [u8; ST_ROWS] {
    core::array::from_fn(|t| if t < 128 { state_byte(kout7, 8 + t) } else { state_byte(kout8, t - 128) })
}

impl Choices {
    /// The honest choices of an accepted verification trace (1- or 2-block SampleInBall).
    pub fn honest(tr: &VerifyTrace) -> Choices {
        assert!(tr.accepted, "the signature verifies");
        let inputs: Vec<&State> = tr
            .keccak_inputs
            .iter()
            .zip(&tr.keccak_sites)
            .filter(|(_, s)| **s == KeccakSite::Commitment)
            .map(|(s, _)| s)
            .collect();
        assert_eq!(inputs.len(), COMMIT_PERMS, "H(mu || w1Encode(w1), 48) takes seven permutations");
        let sib_inputs: Vec<&State> = tr
            .keccak_inputs
            .iter()
            .zip(&tr.keccak_sites)
            .filter(|(_, s)| **s == KeccakSite::SampleInBall)
            .map(|(s, _)| s)
            .collect();
        assert!(
            (1..=2).contains(&sib_inputs.len()),
            "SampleInBall takes one or two permutations (got {})",
            sib_inputs.len()
        );
        let mut kout: [State; PERMS] = [[0u64; 25]; PERMS];
        for p in 0..COMMIT_PERMS {
            let mut s = *inputs[p];
            keccak_f(&mut s);
            kout[p] = s;
        }
        let mut s7 = *sib_inputs[0];
        keccak_f(&mut s7);
        kout[7] = s7;
        if sib_inputs.len() == 2 {
            assert_eq!(*sib_inputs[1], kout[7], "second SampleInBall permutation starts from kout[7]");
        }
        let mut s8 = kout[7];
        keccak_f(&mut s8);
        kout[8] = s8;
        let accepts = fips_accepts(&candidate_bytes(&kout[7], &kout[8]));
        Choices { z: tr.z.clone(), h: tr.h.clone(), kout, accepts }
    }
}

/// A full assignment, one [`Fill`] per table in descriptor order.
#[derive(Clone, Debug)]
pub struct Assignment {
    /// One per table, in descriptor order.
    pub fills: Vec<Fill>,
    /// The table names, in descriptor order.
    pub tables: &'static [&'static str],
    /// Every derived value fits its decomposition and every derived equation closes. A sanity
    /// flag of the filler, not the relation: [`MlDsaCircuit::violations`] is the exact check.
    pub closes: bool,
    /// The challenge `c` the assignment encodes.
    pub c: [i32; N],
    /// `w'_approx` and `w1 = UseHint(h, w'_approx)`.
    pub w_approx: Vec<[i64; N]>,
    pub w1: Vec<[u8; N]>,
}

impl Assignment {
    pub fn fill(&self, table: &str) -> &Fill {
        &self.fills[self.tables.iter().position(|t| *t == table).expect("table")]
    }

    pub fn fill_mut(&mut self, table: &str) -> &mut Fill {
        &mut self.fills[self.tables.iter().position(|t| *t == table).expect("table")]
    }

    /// Whether each `kout` state is Keccak-f[1600] of its `kin` state (with the bits `1600 ..`
    /// zero). The descriptor enforces the first `1600` bits of each through `kf`.
    pub fn keccak_holds(&self) -> bool {
        let (kin, kout) = (self.fill("kin"), self.fill("kout"));
        (0..PERMS).all(|p| {
            let mut s = [0u64; 25];
            for i in 0..STATE_BITS {
                s[i / 64] |= kin.u("bit", STATE_ROWS * p + i) << (i % 64);
            }
            keccak_f(&mut s);
            (0..STATE_ROWS).all(|i| kout.u("bit", STATE_ROWS * p + i) == state_bit(&s, i) as u64)
        })
    }
}


/// Which pinned ML-DSA-65 descriptor a [`MlDsaCircuit`] proves against.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MlDsaDescriptor {
    /// `mlDsa65DescriptorK`: `w'_approx` from the row machine `m` (eighteen NTTs).
    Verify,
    /// `mlDsa65ResidueDescriptor`: `w'_approx` from the eval check `residue` over `Z[X]`.
    Residue,
}

impl MlDsaDescriptor {
    pub const ALL: [MlDsaDescriptor; 2] = [MlDsaDescriptor::Verify, MlDsaDescriptor::Residue];

    pub fn pinned(self) -> Pinned {
        match self {
            MlDsaDescriptor::Verify => Pinned::MlDsa65Verify,
            MlDsaDescriptor::Residue => Pinned::MlDsa65Residue,
        }
    }

    /// The table names, in descriptor order.
    pub fn tables(self) -> &'static [&'static str] {
        match self {
            MlDsaDescriptor::Verify => &TABLES,
            MlDsaDescriptor::Residue => &crate::mldsa65_residue_circuit::RESIDUE_TABLES,
        }
    }

    /// The transcript label of its proofs.
    pub fn protocol(self) -> &'static [u8] {
        match self {
            MlDsaDescriptor::Verify => PROTOCOL,
            MlDsaDescriptor::Residue => crate::mldsa65_residue_circuit::RESIDUE_PROTOCOL,
        }
    }
}

/// A pinned ML-DSA-65 descriptor and the filling of its witness.
pub struct MlDsaCircuit {
    pub(crate) desc: PiopDescriptor,
    variant: MlDsaDescriptor,
}

impl MlDsaCircuit {
    /// The `mldsa65_verify` circuit.
    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<MlDsaCircuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| {
            let desc = Pinned::MlDsa65Verify.load();
            let names: Vec<&str> = desc.tables().iter().map(|t| t.name()).collect();
            assert_eq!(names, TABLES, "descriptor tables");
            let m = Fill::new(&desc, "m");
            let sa: Vec<usize> = (0..m.rows()).filter(|&a| m.u("sa", a) == 1).collect();
            let mut want: Vec<usize> = (0..K)
                .flat_map(|r| (0..N).flat_map(move |j| (0..L).map(move |s| pw_addr(r, j, s)).chain([ntt_addr(6 + r, 0, j)])))
                .collect();
            want.sort_unstable();
            assert_eq!(sa, want, "public multipliers sit at the t1 and A_hat rows");
            let free = |a: usize| m.u("op", a) == 0 && m.u("fx", a) == 0;
            let inputs = (0..N).all(|j| {
                free(cpl_addr(j)) && free(cmi_addr(j)) && (0..L).all(|s| free(zs_addr(s, j))) && (0..K).all(|r| free(ntt_addr(12 + r, 0, j)))
            });
            assert!(inputs, "z, c and w'_approx sit at free rows");
            check_shared_layout(&desc);
            Self { desc, variant: MlDsaDescriptor::Verify }
        })
    }

    /// The `mldsa65_residue` circuit.
    pub fn residue() -> &'static Self {
        static CIRCUIT: OnceLock<MlDsaCircuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| {
            let desc = Pinned::MlDsa65Residue.load();
            crate::mldsa65_residue_circuit::check_layout(&desc);
            check_shared_layout(&desc);
            Self { desc, variant: MlDsaDescriptor::Residue }
        })
    }

    pub fn of(variant: MlDsaDescriptor) -> &'static Self {
        match variant {
            MlDsaDescriptor::Verify => Self::get(),
            MlDsaDescriptor::Residue => Self::residue(),
        }
    }

    pub fn variant(&self) -> MlDsaDescriptor {
        self.variant
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    /// Total rows over all tables.
    pub fn rows(&self) -> usize {
        self.desc.tables().iter().map(|t| t.rows()).sum()
    }

    /// Committed cells over all tables.
    pub fn committed_cells(&self) -> usize {
        self.desc
            .tables()
            .iter()
            .map(|t| t.rows() * t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count())
            .sum()
    }

    /// The assignment derived from `ch` for statement `st`.
    pub fn assign(&self, st: &Statement, ch: &Choices) -> Assignment {
        match self.variant {
            MlDsaDescriptor::Verify => self.assign_rows(st, ch),
            MlDsaDescriptor::Residue => {
                self.assign_residue(st, ch, &|_| {}, crate::mldsa65_residue_circuit::Quotient::Integer)
            }
        }
    }

    /// `mldsa65_verify`: the shared tables, then the row machine `m`.
    fn assign_rows(&self, st: &Statement, ch: &Choices) -> Assignment {
        let mut sh = Shared::new(&self.desc);
        let mut m = Fill::new(&self.desc, "m");
        let (mut closes, c) = sh.fill_challenge(ch);
        for r in 0..sh.sb.rows() {
            if sh.sb.u("lastb", r) == 1 {
                m.bump("m2", sh.sb.u("mpa", r) as usize);
                m.bump("m3", sh.sb.u("mma", r) as usize);
            }
        }

        // w'_approx from the claimed challenge, and its UseHint.
        let w_approx = mldsa65::w_approx(&st.a_hat, &st.t1, &c.c(), &ch.z);
        let (ok, w1) = sh.fill_hint(&w_approx, &ch.h);
        closes &= ok;
        for t in 0..H_LIVE {
            m.bump("m1", sh.h.u("wa", t) as usize);
        }

        // m: free inputs, public multipliers, then the program.
        let mut free: Vec<Option<u64>> = vec![None; m.rows()];
        for j in 0..N {
            for s in 0..L {
                // The representative mod q; the exact row `3144 + 8 zs` decides whether it is small.
                free[zs_addr(s, j)] = Some((ch.z[s][j] as i64 + ZOFF).rem_euclid(Q) as u64);
            }
            free[cpl_addr(j)] = Some(c.pl[j]);
            free[cmi_addr(j)] = Some(c.mi[j]);
            for r in 0..K {
                free[ntt_addr(12 + r, 0, j)] = Some(w_approx[r][j] as u64);
                m.set("pub", ntt_addr(6 + r, 0, j), st.t1[r][j] as u64);
                for s in 0..L {
                    m.set("pub", pw_addr(r, j, s), st.a_hat[r][s][j] as u64);
                }
            }
        }
        closes &= run_program(&mut m, &free);

        sh.fill_sponge(&st.mu, &w1);
        Assignment { fills: sh.into_fills(vec![m]), tables: &TABLES, closes, c: c.c(), w_approx, w1 }
    }

    /// Every gate (`table/gate`) that does not vanish on some row, every bus (`bus/name`) whose
    /// fractional sum is not zero, and every eval check (`eval/name`) whose polynomial is not
    /// zero: exactly the constraints the assignment violates.
    pub fn violations(&self, a: &Assignment) -> Vec<String> {
        let mut out = Vec::new();
        for g in self.desc.poly_gates() {
            let f = &a.fills[g.table()];
            if (0..f.rows).any(|row| g.expr().eval(|c| f.cols[c][row]) != Fp::ZERO) {
                out.push(format!("{}/{}", a.tables[g.table()], g.name()));
            }
        }
        for bus in self.desc.buses() {
            let mut sums: HashMap<Vec<u64>, Fp> = HashMap::new();
            for term in bus.terms() {
                let f = &a.fills[term.table()];
                for row in 0..f.rows {
                    let n = term.numerator().eval(|c| f.cols[c][row]);
                    if n != Fp::ZERO {
                        let key = term.tuple().iter().map(|e| e.eval(|c| f.cols[c][row]).value()).collect();
                        *sums.entry(key).or_insert(Fp::ZERO) += n;
                    }
                }
            }
            if sums.values().any(|v| *v != Fp::ZERO) {
                out.push(format!("bus/{}", bus.name()));
            }
        }
        for check in self.desc.eval_checks() {
            if !eval_check_holds(&a.fills, check) {
                out.push(format!("eval/{}", check.name()));
            }
        }
        out
    }

    /// Every committed and public column.
    pub fn witness(&self, a: &Assignment) -> Witness<'_> {
        let mut wit = Witness::new(&self.desc);
        for f in &a.fills {
            let t = &self.desc.tables()[f.table];
            for (i, c) in t.columns().iter().enumerate() {
                if matches!(c.kind(), ColumnKind::Committed | ColumnKind::Public) {
                    wit.set(t.name(), c.name(), f.cols[i].clone()).expect("column");
                }
            }
        }
        wit
    }

    /// The statement as the verifier's public columns.
    pub fn public_inputs(&self, st: &Statement) -> PublicInputs<'_> {
        let mut p = PublicInputs::new(&self.desc);
        match self.variant {
            MlDsaDescriptor::Verify => {
                let mut m = Fill::new(&self.desc, "m");
                for j in 0..N {
                    for r in 0..K {
                        m.set("pub", ntt_addr(6 + r, 0, j), st.t1[r][j] as u64);
                        for s in 0..L {
                            m.set("pub", pw_addr(r, j, s), st.a_hat[r][s][j] as u64);
                        }
                    }
                }
                p.set("m", "pub", m.cols[m.col("pub")].clone()).expect("m.pub");
            }
            MlDsaDescriptor::Residue => {
                let (pa, pt) = crate::mldsa65_residue_circuit::public_tables(&self.desc, st);
                p.set("pa", "a", pa.cols[pa.col("a")].clone()).expect("pa.a");
                p.set("pt", "t", pt.cols[pt.col("t")].clone()).expect("pt.t");
            }
        }
        let mut kin = Fill::new(&self.desc, "kin");
        set_mu(&mut kin, &st.mu);
        p.set("kin", "mub", kin.cols[kin.col("mub")].clone()).expect("kin.mub");
        p
    }

    /// Prove an arbitrary (possibly dishonest) assignment.
    pub fn prove_assignment(&self, a: &Assignment, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(a), rng, &mut Transcript::new(self.variant.protocol())).expect("complete witness");
        assert!(keccak.is_empty(), "no coprocessor obligation");
        proof
    }

    /// Verify `proof` for the public key `pk` and the formatted message `m_prime`: the statement
    /// (`A_hat = ExpandA(rho)`, `t1`, `mu = H(H(pk, 64) || M', 64)`) is computed here from them
    /// ([`Statement::for_message`]). This is the statement `mlDsa65K_sound_witness` names.
    pub fn verify_message(&self, pk: &[u8], m_prime: &[u8], proof: &ZkPiopProof) -> Result<(), VerifyError> {
        self.verify(&Statement::for_message(pk, m_prime)?, proof)
    }

    /// Run `verify_zk` on `proof` for the public columns of `st`. The descriptor constrains
    /// Keccak-f itself, so an accepting result leaves nothing to discharge. The proof is about
    /// the `A_hat`, `t1` and `mu` in `st` as given; [`Self::verify_message`] computes them from a
    /// public key and message. The residue descriptor's public `A = NTT^{-1}(A_hat)` is computed
    /// here from `st.a_hat`.
    pub fn verify(&self, st: &Statement, proof: &ZkPiopProof) -> Result<(), VerifyError> {
        if !st.in_range() {
            return Err(VerifyError::Range);
        }
        verify_zk_closed(&self.public_inputs(st), proof, &mut Transcript::new(self.variant.protocol()))
            .map_err(VerifyError::Proof)
    }
}

/// Whether the polynomial of `check` is zero on the assignment's columns, computed exactly in
/// `Fp[X]`: every term `coeff X^shift F(X) V(X)` expanded over the rows of its tables. An
/// exponent above the check's degree bound is a violation too.
fn eval_check_holds(fills: &[Fill], check: &EvalCheck) -> bool {
    let deg = check.degree();
    let sparse = |p: &EvalPoly| -> Vec<(u64, Fp)> {
        let f = &fills[p.table()];
        (0..f.rows)
            .filter_map(|x| {
                let v = f.cols[p.weight()][x] * p.value().eval(|c| f.cols[c][x]);
                (v != Fp::ZERO).then(|| (f.cols[p.exponent()][x].value(), v))
            })
            .collect()
    };
    let mut acc = vec![Fp::ZERO; deg as usize + 1];
    for term in check.terms() {
        let fac = term.factor().map_or_else(|| vec![(0, Fp::ONE)], sparse);
        let val = sparse(term.poly());
        for &(ef, fv) in &fac {
            let s = term.coeff() * fv;
            for &(ev, vv) in &val {
                let e = term.shift() + ef + ev;
                if e > deg {
                    return false;
                }
                acc[e as usize] += s * vv;
            }
        }
    }
    acc.iter().all(|v| *v == Fp::ZERO)
}

/// The sponge rows of `kin`: only absorbed message bits are unfixed, and `mu` is the first 512.
fn check_shared_layout(desc: &PiopDescriptor) {
    let kin = Fill::new(desc, "kin");
    let msg_rows = (0..kin.rows()).all(|r| {
        let (p, i) = (r / STATE_ROWS, r % STATE_ROWS);
        (kin.u("isc", r) == 1 || (p < COMMIT_PERMS && i < RATE_BITS)) && (kin.u("ismu", r) == 0 || r < 512)
    });
    assert!(msg_rows, "only absorbed message bits are unfixed, and mu is the first 512");
    assert!(desc.keccak_gkr_calls().is_empty(), "Keccak-f is constrained by the kf tables, not by a coprocessor call");
}

/// `kin.mub`: the bits of `mu`.
fn set_mu(kin: &mut Fill, mu: &[u8; 64]) {
    for r in 0..kin.rows() {
        if kin.u("ismu", r) == 1 {
            kin.set("mub", r, ((mu[r / 8] >> (r % 8)) & 1) as u64);
        }
    }
}

/// `v` in `Fp` (`v` may be negative).
pub(crate) fn fp_of(v: i128) -> Fp {
    Fp::new(v.rem_euclid(dsig_field::fp::P as i128) as u64)
}

/// The challenge as SampleInBall leaves it: `c = pl - mi`.
pub(crate) struct Challenge {
    pub(crate) pl: [u64; N],
    pub(crate) mi: [u64; N],
}

impl Challenge {
    pub(crate) fn c(&self) -> [i32; N] {
        core::array::from_fn(|x| self.pl[x] as i32 - self.mi[x] as i32)
    }
}

/// The tables both descriptors share, filled the same way: the hint table `h`, SampleInBall
/// (`st`, `sp`, `sb`) and the sponge (`kin`, `kout`, `kf`, `kpin`, `kpout`). Pulls into tables
/// only one descriptor has (`m`) are the caller's.
pub(crate) struct Shared {
    pub(crate) h: Fill,
    kin: Fill,
    kout: Fill,
    st: Fill,
    sp: Fill,
    pub(crate) sb: Fill,
    kf: Fill,
    kpin: Fill,
    kpout: Fill,
}

impl Shared {
    pub(crate) fn new(desc: &PiopDescriptor) -> Shared {
        let f = |n: &str| Fill::new(desc, n);
        Shared {
            h: f("h"),
            kin: f("kin"),
            kout: f("kout"),
            st: f("st"),
            sp: f("sp"),
            sb: f("sb"),
            kf: f("kf"),
            kpin: f("kpin"),
            kpout: f("kpout"),
        }
    }

    /// Every fill, with `others`, in descriptor order.
    pub(crate) fn into_fills(self, others: Vec<Fill>) -> Vec<Fill> {
        let Shared { h, kin, kout, st, sp, sb, kf, kpin, kpout } = self;
        let mut fills = others;
        fills.extend([h, kin, kout, st, sp, sb, kf, kpin, kpout]);
        fills.sort_by_key(|f| f.table);
        fills
    }

    /// `kout` from the claimed permutation outputs, then SampleInBall: the rejection loop over
    /// the candidate bytes (`st`) and the steps of Algorithm 29 (`sp`, `sb`). Returns whether
    /// every derived value fits and the challenge.
    pub(crate) fn fill_challenge(&mut self, ch: &Choices) -> (bool, Challenge) {
        let Shared { kout, st: stt, sp, sb, .. } = self;
        let mut closes = true;
        // kout: the claimed permutation outputs.
        for p in 0..PERMS {
            for i in 0..STATE_ROWS {
                kout.set("bit", STATE_ROWS * p + i, state_bit(&ch.kout[p], i) as u64);
            }
        }

        // st: the SampleInBall rejection loop over the 264 candidate bytes (`0..ST_ROWS`)
        // followed by done padding rows (`ST_ROWS..ST_TABLE_ROWS`).
        assert_eq!(stt.rows(), ST_TABLE_ROWS, "st table has 512 rows");
        let bytes: Vec<u64> = (0..ST_TABLE_ROWS)
            .map(|t| (0..8).map(|b| kout.u("bit", stt.u(&format!("ba{b}"), t) as usize) << b).sum())
            .collect();
        let mut cur = (N - TAU) as u64;
        let mut steps: Vec<(usize, u64)> = Vec::with_capacity(TAU);
        for t in 0..ST_TABLE_ROWS {
            let bt = bytes[t];
            closes &= stt.set_bits("b", 8, t, bt);
            let dn = cur == N as u64;
            let le = if t < ST_ROWS { ch.accepts[t] || dn } else { bt <= cur };
            closes &= le == (bt <= cur);
            let dl = if le { cur.wrapping_sub(bt) } else { bt.wrapping_sub(cur + 1) };
            closes &= stt.set_bits("dl", 9, t, dl & 0x1ff) && dl < 1 << 9;
            let acc = le && !dn;
            stt.set("le", t, le as u64);
            stt.set("dn", t, dn as u64);
            stt.set("acc", t, acc as u64);
            stt.set("cur", t, cur);
            if !dn {
                closes &= stt.set_bits("dd", 6, t, 255u64.wrapping_sub(cur) & 0x3f) && cur <= 255 && 255 - cur < 64;
            }
            if acc {
                steps.push((t, bt));
            }
            let nxt = cur + acc as u64;
            stt.set("nxt", t, nxt);
            stt.set("itag", t, if acc { cur } else { 0 });
            if t + 1 < ST_TABLE_ROWS {
                stt.bump("mch", t);
            }
            cur = nxt;
            if t + 1 == ST_ROWS {
                closes &= cur == N as u64 && steps.len() == TAU;
            }
        }

        // sp, sb: the steps of Algorithm 29 and the state of `c` before and after each.
        let (mut pl, mut mi) = ([0u64; N], [0u64; N]);
        for (i, &(t, j)) in steps.iter().enumerate() {
            let j = j as usize;
            let s = kout.u("bit", sp.u("sa", i) as usize);
            let target = N - TAU + i;
            sp.set("j", i, j as u64);
            sp.set("s", i, s);
            sp.set("rvp", i, pl[j]);
            sp.set("rvm", i, mi[j]);
            stt.bump("mst", t);
            let (bpl, bmi) = (pl, mi);
            pl[target] = bpl[j];
            mi[target] = bmi[j];
            pl[j] = 1 - s;
            mi[j] = s;
            for x in 0..N {
                let r = 256 * i + x;
                sb.set("plp", r, bpl[x]);
                sb.set("mip", r, bmi[x]);
                sb.set("pl", r, pl[x]);
                sb.set("mi", r, mi[x]);
                sb.set("e", r, (x == j) as u64);
                let diff = Fp::new(x as u64) - Fp::new(j as u64);
                sb.set_fp("inv", r, if x == j { Fp::ZERO } else { diff.inverse() });
                sb.set("j", r, j as u64);
                sb.set("s", r, s);
                sb.set("rvp", r, bpl[j]);
                sb.set("rvm", r, bmi[j]);
            }
            sb.bump("mrv", (sp.u("base", i) + j as u64) as usize);
        }
        for r in 0..sb.rows() {
            if sb.u("live", r) == 1 {
                sp.bump("msp", sb.u("blk", r) as usize);
            }
            if sb.u("nfb", r) == 1 {
                sb.bump("mnx", sb.u("pa", r) as usize);
            }
        }
        (closes, Challenge { pl, mi })
    }

    /// `h`: Decompose, UseHint and the hint weight of each coefficient of `w_approx` (canonical,
    /// in `[0, q)`). Returns whether every derived value fits and `w1 = UseHint(h, w_approx)`.
    pub(crate) fn fill_hint(&mut self, w_approx: &[[i64; N]], hint: &[[bool; N]]) -> (bool, Vec<[u8; N]>) {
        let Shared { h, kin, .. } = self;
        let mut closes = true;
        let w1: Vec<[u8; N]> =
            w_approx.iter().zip(hint).map(|(w, hr)| core::array::from_fn(|j| mldsa65::use_hint(hr[j], w[j]) as u8)).collect();
        let mut acc = 0u64;
        for t in 0..H_LIVE {
            let (r, j) = (t / N, t % N);
            let w = w_approx[r][j] as u64;
            let hb = hint[r][j] as u64;
            let g2 = GAMMA2 as u64;
            let (hp, s) = ((w + g2 - 1) / (2 * g2), (w + g2 - 1) % (2 * g2));
            let pos = s >= g2;
            let o = w1[r][j] as u64;
            let rhs = hp as i64 + if hb == 1 { if pos { 1 } else { -1 } } else { 0 };
            let (c1, c2) = if rhs < 0 { (0, 1) } else if rhs >= 16 { (1, 0) } else { (0, 0) };
            closes &= h.set_bits("wb", 23, t, w) & h.set_bits("wc", 23, t, w + 8191);
            closes &= h.set_bits("hp", 5, t, hp) & h.set_bits("s", 19, t, s) & h.set_bits("sd", 19, t, s + 512);
            closes &= h.set_bits("d", 18, t, if pos { s - g2 } else { g2 - 1 - s });
            closes &= h.set_bits("o", 4, t, o);
            closes &= o as i64 + 16 * c1 == rhs + 16 * c2;
            h.set("pos", t, pos as u64);
            h.set("hb", t, hb);
            h.set("c1", t, c1 as u64);
            h.set("c2", t, c2 as u64);
            h.set("accin", t, acc);
            acc += hb;
            h.set("acc", t, acc);
            if t + 1 < H_LIVE {
                h.bump("macc", t);
            }
            for b in 0..4 {
                kin.bump(&format!("mw{b}"), h.u(&format!("ka{b}"), t) as usize);
            }
        }
        let e = (OMEGA as u64).wrapping_sub(acc);
        closes &= h.set_bits("e", 6, H_LIVE - 1, e & 0x3f) && acc <= OMEGA as u64;
        (closes, w1)
    }

    /// `kin`: the absorbed blocks of `mu || w1Encode(w1)` and of `c_tilde`, XOR the previous
    /// output; the reads of `kout`; then the Keccak tables.
    pub(crate) fn fill_sponge(&mut self, mu: &[u8; 64], w1: &[[u8; N]]) {
        let Shared { kin, kout, st: stt, sp, kf, kpin, kpout, .. } = self;
        let msg: Vec<u8> = [&mu[..], &mldsa65::w1_encode(w1)].concat();
        let padded = |m: &[u8], blocks: usize| -> Vec<u8> {
            let mut v = m.to_vec();
            v.resize(blocks * RATE_BITS / 8, 0);
            v[m.len()] ^= 0x1f;
            *v.last_mut().expect("nonempty") ^= 0x80;
            v
        };
        let blocks = padded(&msg, COMMIT_PERMS);
        for r in 0..kin.rows() {
            let (p, i) = (r / STATE_ROWS, r % STATE_ROWS);
            // Rows without a fixed block bit are message bits (`check_shared_layout`).
            let blk = if kin.u("isc", r) == 1 {
                kin.u("cv", r)
            } else {
                let n = RATE_BITS * p + i;
                ((blocks[n / 8] >> (n % 8)) & 1) as u64
            };
            if kin.u("ismu", r) == 1 {
                kin.set("mub", r, blk);
            }
            let (prev, bit) = if kin.u("sx", r) == 1 {
                let prev = kout.u("bit", kin.u("pa", r) as usize);
                kout.bump("mp", kin.u("pa", r) as usize);
                (prev, prev ^ blk)
            } else {
                (0, blk)
            };
            kin.set("blk", r, blk);
            kin.set("prev", r, prev);
            kin.set("bit", r, bit);
        }
        for i in 0..sp.rows() {
            if sp.u("live", i) == 1 {
                kout.bump("ms", sp.u("sa", i) as usize);
            }
        }
        for t in 0..stt.rows() {
            for b in 0..8 {
                kout.bump(&format!("mb{b}"), stt.u(&format!("ba{b}"), t) as usize);
            }
        }
        fill_keccak(kin, kout, kf, kpin, kpout);
    }
}

thread_local! {
    static ROW_MACHINE_RUNS: Cell<usize> = const { Cell::new(0) };
}

/// How many times this thread has run the row machine `m` (the NTTs and pointwise products of
/// `mldsa65_verify`, [`run_program`]).
pub fn row_machine_runs() -> usize {
    ROW_MACHINE_RUNS.with(Cell::get)
}

/// Fill `kf`, `kpin`, `kpout`: the 24 rounds of Keccak-f[1600] of each `kin` state, and the state
/// bits of `kin` / `kout` 32 to a row. `kf` is computed from `kin`, so a `kout` that is not
/// Keccak-f of `kin` breaks the `kf_wout` / `kf_bout` link.
fn fill_keccak(kin: &Fill, kout: &Fill, kf: &mut Fill, kpin: &mut Fill, kpout: &mut Fill) {
    for r in 0..kpin.rows() {
        for j in 0..32 {
            kpin.set(&format!("b{j}"), r, kin.u("bit", 32 * r + j));
            kpout.set(&format!("b{j}"), r, kout.u("bit", 32 * r + j));
        }
    }
    let bit = |s: &State, n: usize| (s[n / 64] >> (n % 64)) & 1;
    for p in 0..PERMS {
        let mut s: State = [0; 25];
        for n in 0..STATE_BITS {
            s[n / 64] |= kin.u("bit", STATE_ROWS * p + n) << (n % 64);
        }
        for (rd, &rc) in RC.iter().enumerate() {
            let t = 24 * p + rd;
            for n in 0..STATE_BITS {
                kf.set(&format!("a{n}"), t, bit(&s, n));
            }
            let par: [u64; 5] = core::array::from_fn(|x| s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]);
            for x in 0..5 {
                let d = par[(x + 4) % 5] ^ par[(x + 1) % 5].rotate_left(1);
                for z in 0..64 {
                    kf.set(&format!("cx{x}z{z}"), t, (par[x] >> z) & 1);
                    kf.set(&format!("dx{x}z{z}"), t, (d >> z) & 1);
                }
            }
            round(&mut s, rc);
            for n in 0..STATE_BITS {
                kf.set(&format!("o{n}"), t, bit(&s, n));
            }
        }
    }
}

/// Fill every row of `m` by running its preprocessed program: free rows from `free` (or `0`),
/// fixed rows from `kc`, computed rows `[v] + q [k] = x + (zp + sa pub + sc u) y` from the rows
/// they read, with the read multiplicities. Exact rows whose sum is not a 23-bit number get the
/// reduced pair `(t mod q, t / q)`. Returns whether every computed row closes: quotients below
/// `2^24`, `[k] = 0` on exact rows and `x + zp y ≡ 0` on zero rows.
fn run_program(m: &mut Fill, free: &[Option<u64>]) -> bool {
    ROW_MACHINE_RUNS.with(|n| n.set(n.get() + 1));
    let rows = m.rows();
    let mut val: Vec<Option<u64>> = vec![None; rows];
    let mut ok = true;
    for a0 in 0..rows {
        let mut stack = vec![a0];
        while let Some(&a) = stack.last() {
            if val[a].is_some() {
                stack.pop();
                continue;
            }
            if m.u("fx", a) == 1 {
                ok &= m.u("op", a) == 0;
                val[a] = Some(m.u("kc", a));
                continue;
            }
            if m.u("op", a) == 0 {
                val[a] = Some(free[a].unwrap_or(0));
                continue;
            }
            let (ax, ay) = (m.u("ax", a) as usize, m.u("ay", a) as usize);
            let au = (m.u("sc", a) == 1).then(|| m.u("au", a) as usize);
            let pending: Vec<usize> = [Some(ax), Some(ay), au].into_iter().flatten().filter(|&r| val[r].is_none()).collect();
            if !pending.is_empty() {
                stack.extend(pending);
                continue;
            }
            let (x, y) = (val[ax].expect("read"), val[ay].expect("read"));
            let u = au.map_or(0, |r| val[r].expect("read"));
            let mult = m.u("zp", a) as u128 + m.u("sa", a) as u128 * m.u("pub", a) as u128 + u as u128;
            let t = x as u128 + mult * y as u128;
            let q = Q as u128;
            let (v, k) = if m.u("zr", a) == 1 {
                ok &= t % q == 0;
                (0, t / q)
            } else if m.u("ex", a) == 1 && t < 1 << 23 {
                (t, 0)
            } else if m.u("ex", a) == 1 {
                // Not a 23-bit number: the reduced pair, which only `m_ex` (`[k] = 0`) refuses.
                ok = false;
                (t % q, t / q)
            } else {
                (t % q, t / q)
            };
            ok &= k < 1 << 24;
            m.set("x", a, x);
            m.set("y", a, y);
            m.set("u", a, u);
            m.set_bits("k", 24, a, k as u64 & 0xff_ffff);
            val[a] = Some(v as u64);
            m.bump("mx", ax);
            m.bump("my", ay);
            if let Some(r) = au {
                m.bump("mu", r);
            }
        }
    }
    for (a, v) in val.iter().enumerate() {
        ok &= m.set_bits("v", 23, a, v.expect("every row evaluated"));
    }
    ok
}
