//! Verified, composable angelic `@witness` certificates and multi-word arithmetic for `panzk-zkvm`.
//!
//! Mirrors the Lean-verified constructions in `lean/PanZk/Compile/AngelicCert.lean`:
//!
//! * **[`U256AddGlue`]**: exact 4-limb ripple-carry 256-bit addition (`AngelicCert.u256RecordAddStmt`,
//!   proved sound by `u256RecordAdd_twistRam_binary_sound`).
//! * **[`U256ModWitnessGlue`]**: angelic `@witness (q, r)` 256-bit modular reduction (`r < M` via
//!   ripple-borrow `u256Sub`, non-overflowing `q * M + r == x`, proved sound by
//!   `AngelicCert.u256ModReduce_sound`).
//! * **[`FarkasCertGlue`]**: verified angelic `@farkas_cert` linear-infeasibility certificate
//!   checker (`y_i < 2^16` overflow guard, `y^T A = 0`, signed `y^T b <s 0`, proved sound by
//!   `AngelicCert.farkas_twistRam_binary_sound` with wraparound forgery falsifier
//!   `farkas_unbounded_witness_wraparound_forges_feasible_system`).
//! * **[`MerkleVerifyGlue`]**: verified depth-`D` angelic `@merkle_verify` inclusion proof over
//!   `@blake3` or `@sha256` with guarded direction bits `dir_d in {0, 1}`, constant-time branchless
//!   conditional swap, and 1-line typed FFI per level (`AngelicCert.merkleVerifyProg`, proved sound
//!   by `merkle_verify_angelic_sound`).

use crate::app_glue::{
    AppGlueError, CompiledGlue, GlueBuilder, GlueExp, GluePublicInputs, GlueWitness, HashCoproc,
    SliceId, VarId,
};

/// Little-endian 256-bit unsigned integer (`[w0, w1, w2, w3]`).
pub type U256 = [u64; 4];

/// Maximum exclusive bound for Farkas matrix/RHS coefficients and angelic multipliers
/// (`|A_{i,j}| < 2^16`, `|b_i| < 2^16`, `y_i < 2^16`, `m < 2^16`) guaranteeing exact signed
/// 64-bit accumulation without wraparound (`AngelicCert.farkas_sum_in_bounds`).
pub const FARKAS_BOUND: u64 = 1 << 16;

fn bytes32_to_words(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

fn words4_to_bytes32(words: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &w) in words.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

// ---------------------------------------------------------------------------
// Pure reference helpers matching `PanZk.Compile.AngelicCert`
// ---------------------------------------------------------------------------

/// Exact 4-limb ripple-carry `U256` addition returning `(sum, carry_out)`.
pub fn u256_add(a: U256, b: U256) -> (U256, bool) {
    let mut out = [0u64; 4];
    let mut carry = false;
    for i in 0..4 {
        let (ab, c1) = a[i].overflowing_add(b[i]);
        let (sum, c2) = ab.overflowing_add(u64::from(carry));
        out[i] = sum;
        carry = c1 || c2;
    }
    (out, carry)
}

/// Exact 4-limb ripple-borrow `U256` subtraction returning `(diff, borrow_out)`.
/// `borrow_out == true` iff `a < b` (`AngelicCert.u256Sub_borrow_iff_lt`).
pub fn u256_sub(a: U256, b: U256) -> (U256, bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for i in 0..4 {
        let (ab, b1) = a[i].overflowing_sub(b[i]);
        let (diff, b2) = ab.overflowing_sub(u64::from(borrow));
        out[i] = diff;
        borrow = b1 || b2;
    }
    (out, borrow)
}

/// Exact non-overflowing `U256 * u64` returning `None` if the product exceeds `2^256 - 1`.
pub fn u256_mul_u64(m: U256, q: u64) -> Option<U256> {
    let mut out = [0u64; 4];
    let mut carry: u128 = 0;
    for i in 0..4 {
        let prod = (m[i] as u128) * (q as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
    }
    if carry == 0 { Some(out) } else { None }
}

/// Pure Merkle root computation matching `AngelicCert.merkleRoot` (little-endian `idx` bits:
/// bit `d` is `1` iff the running hash is the right child at level `d`).
pub fn compute_merkle_root(
    hash: HashCoproc,
    leaf: &[u8; 32],
    idx: u64,
    siblings: &[[u8; 32]],
) -> [u8; 32] {
    let mut cur = *leaf;
    let mut cur_idx = idx;
    for sib in siblings {
        let mut buf = [0u8; 64];
        if (cur_idx & 1) == 1 {
            buf[0..32].copy_from_slice(sib);
            buf[32..64].copy_from_slice(&cur);
        } else {
            buf[0..32].copy_from_slice(&cur);
            buf[32..64].copy_from_slice(sib);
        }
        cur = hash.hash_bytes(&buf);
        cur_idx >>= 1;
    }
    cur
}

/// Pure Pancake-exact error accumulator for `@farkas_cert` (`AngelicCert.farkasCheckStmt`),
/// returning `0` iff all range guards (`y_i < 2^16`), dual column equations (`y^T A = 0`), and
/// strict signed RHS negativity (`y^T b <s 0`) hold.
pub fn eval_farkas_result(a: &[Vec<i64>], b: &[i64], y: &[u64]) -> u64 {
    let m = b.len();
    let n = a.first().map_or(0, Vec::len);
    assert_eq!(a.len(), m);
    assert_eq!(y.len(), m);
    let mut err = 0u64;
    for &yi in y {
        err |= u64::from(yi < FARKAS_BOUND) ^ 1;
    }
    for j in 0..n {
        let mut acc = 0u64;
        for i in 0..m {
            acc = acc.wrapping_add(y[i].wrapping_mul(a[i][j] as u64));
        }
        err |= acc;
    }
    let mut rhs = 0u64;
    for i in 0..m {
        rhs = rhs.wrapping_add(y[i].wrapping_mul(b[i] as u64));
    }
    err |= u64::from((rhs as i64) < 0) ^ 1;
    err
}

// ---------------------------------------------------------------------------
// Helper builders for multi-word `u256` inside `GlueBuilder`
// ---------------------------------------------------------------------------

fn emit_u256_add(
    b: &mut GlueBuilder,
    a: [VarId; 4],
    rhs: [VarId; 4],
    prefix: &str,
) -> ([VarId; 4], VarId) {
    let mut out = [VarId(0); 4];
    let mut carry = b.sec_var(format!("{prefix}_c0"));
    b.assign(carry, GlueExp::konst(0));
    for i in 0..4 {
        let tmp = b.sec_var(format!("{prefix}_ab_{i}"));
        b.assign(tmp, GlueExp::add(GlueExp::var(a[i]), GlueExp::var(rhs[i])));
        let dst = b.sec_var(format!("{prefix}_sum_{i}"));
        b.assign(dst, GlueExp::add(GlueExp::var(tmp), GlueExp::var(carry)));
        let next_c = b.sec_var(format!("{prefix}_c_{}", i + 1));
        b.assign(
            next_c,
            GlueExp::or(
                GlueExp::lt(GlueExp::var(tmp), GlueExp::var(a[i])),
                GlueExp::lt(GlueExp::var(dst), GlueExp::var(tmp)),
            ),
        );
        out[i] = dst;
        carry = next_c;
    }
    (out, carry)
}

fn emit_u256_sub_borrow(
    b: &mut GlueBuilder,
    a: [VarId; 4],
    rhs: [VarId; 4],
    prefix: &str,
) -> ([VarId; 4], VarId) {
    let mut out = [VarId(0); 4];
    let mut borrow = b.sec_var(format!("{prefix}_b0"));
    b.assign(borrow, GlueExp::konst(0));
    for i in 0..4 {
        let ab = b.sec_var(format!("{prefix}_ab_{i}"));
        b.assign(ab, GlueExp::sub(GlueExp::var(a[i]), GlueExp::var(rhs[i])));
        let diff = b.sec_var(format!("{prefix}_diff_{i}"));
        b.assign(diff, GlueExp::sub(GlueExp::var(ab), GlueExp::var(borrow)));
        let next_b = b.sec_var(format!("{prefix}_b_{}", i + 1));
        b.assign(
            next_b,
            GlueExp::or(
                GlueExp::lt(GlueExp::var(a[i]), GlueExp::var(rhs[i])),
                GlueExp::and(
                    GlueExp::var(borrow),
                    GlueExp::eq(GlueExp::var(ab), GlueExp::konst(0)),
                ),
            ),
        );
        out[i] = diff;
        borrow = next_b;
    }
    (out, borrow)
}

/// Exact widening 64×64 -> (lo64, hi64) multiplication via 32-bit half-word products inside 64-bit
/// Pancake arithmetic (zero overflow on any 64-bit operands).
fn emit_mul_u64_wide(b: &mut GlueBuilder, x: VarId, y: VarId, prefix: &str) -> (VarId, VarId) {
    let mask32 = 0xFFFF_FFFFu64;
    let x0 = b.sec_var(format!("{prefix}_x0"));
    let x1 = b.sec_var(format!("{prefix}_x1"));
    let y0 = b.sec_var(format!("{prefix}_y0"));
    let y1 = b.sec_var(format!("{prefix}_y1"));
    b.assign(x0, GlueExp::and(GlueExp::var(x), GlueExp::konst(mask32)));
    b.assign(x1, GlueExp::shr(GlueExp::var(x), 32));
    b.assign(y0, GlueExp::and(GlueExp::var(y), GlueExp::konst(mask32)));
    b.assign(y1, GlueExp::shr(GlueExp::var(y), 32));

    let p00 = b.sec_var(format!("{prefix}_p00"));
    let p01 = b.sec_var(format!("{prefix}_p01"));
    let p10 = b.sec_var(format!("{prefix}_p10"));
    let p11 = b.sec_var(format!("{prefix}_p11"));
    b.assign(p00, GlueExp::mul(GlueExp::var(x0), GlueExp::var(y0)));
    b.assign(p01, GlueExp::mul(GlueExp::var(x0), GlueExp::var(y1)));
    b.assign(p10, GlueExp::mul(GlueExp::var(x1), GlueExp::var(y0)));
    b.assign(p11, GlueExp::mul(GlueExp::var(x1), GlueExp::var(y1)));

    let mid = b.sec_var(format!("{prefix}_mid"));
    b.assign(
        mid,
        GlueExp::add(
            GlueExp::add(
                GlueExp::shr(GlueExp::var(p00), 32),
                GlueExp::and(GlueExp::var(p01), GlueExp::konst(mask32)),
            ),
            GlueExp::and(GlueExp::var(p10), GlueExp::konst(mask32)),
        ),
    );

    let lo = b.sec_var(format!("{prefix}_lo"));
    b.assign(
        lo,
        GlueExp::or(
            GlueExp::and(GlueExp::var(p00), GlueExp::konst(mask32)),
            GlueExp::shl(GlueExp::and(GlueExp::var(mid), GlueExp::konst(mask32)), 32),
        ),
    );

    let hi = b.sec_var(format!("{prefix}_hi"));
    b.assign(
        hi,
        GlueExp::add(
            GlueExp::add(
                GlueExp::var(p11),
                GlueExp::add(
                    GlueExp::shr(GlueExp::var(p01), 32),
                    GlueExp::shr(GlueExp::var(p10), 32),
                ),
            ),
            GlueExp::shr(GlueExp::var(mid), 32),
        ),
    );
    (lo, hi)
}

// ---------------------------------------------------------------------------
// 1. Verified 256-bit Record Addition & Angelic `@witness` Modular Reduction
// ---------------------------------------------------------------------------

/// Verified 4-limb `u256` addition over secret zero-copy slices (`AngelicCert.u256RecordAddStmt`).
pub struct U256AddGlue {
    pub compiled: CompiledGlue,
    pub out_vars: [VarId; 4],
    pub carry_var: VarId,
    pub a_slice: SliceId,
    pub b_slice: SliceId,
}

impl U256AddGlue {
    pub fn build() -> Result<Self, AppGlueError> {
        let mut b = GlueBuilder::new();
        let out_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("out_{i}")));
        let carry_var = b.pub_var("carry");
        let a_slice = b.sec_slice("a_u256", 4);
        let b_slice = b.sec_slice("b_u256", 4);

        let a_vars: [VarId; 4] = core::array::from_fn(|i| b.load_word(a_slice, i, format!("a_{i}")));
        let b_vars: [VarId; 4] = core::array::from_fn(|i| b.load_word(b_slice, i, format!("b_{i}")));
        let (sum, carry) = emit_u256_add(&mut b, a_vars, b_vars, "add256");

        for i in 0..4 {
            b.assert_eq(GlueExp::var(sum[i]), GlueExp::var(out_vars[i]));
        }
        b.assert_eq(GlueExp::var(carry), GlueExp::var(carry_var));

        let compiled = b.build().compile()?;
        Ok(Self { compiled, out_vars, carry_var, a_slice, b_slice })
    }

    pub fn inputs_and_witness(
        &self,
        a: U256,
        b: U256,
        expected_out: U256,
        expected_carry: bool,
    ) -> (GluePublicInputs, GlueWitness) {
        let mut pub_inputs = GluePublicInputs::default();
        for i in 0..4 {
            pub_inputs.vars.insert(self.out_vars[i], expected_out[i]);
        }
        pub_inputs.vars.insert(self.carry_var, u64::from(expected_carry));
        let mut witness = GlueWitness::default();
        witness.slices.insert(self.a_slice, a.to_vec());
        witness.slices.insert(self.b_slice, b.to_vec());
        (pub_inputs, witness)
    }
}

/// Verified angelic `@witness (q, r)` 256-bit modular reduction (`AngelicCert.u256ModReduce_sound`):
/// proves `r < M` (via `u256Sub` borrow == 1) and non-overflowing `q * M + r == x` for public
/// 256-bit `(x, M)` and secret angelic quotient `q : u64` + remainder `r : U256`.
pub struct U256ModWitnessGlue {
    pub compiled: CompiledGlue,
    pub x_vars: [VarId; 4],
    pub m_vars: [VarId; 4],
    pub r_pub_vars: [VarId; 4],
    pub q_witness: VarId,
    pub r_witness: [VarId; 4],
}

impl U256ModWitnessGlue {
    pub fn build() -> Result<Self, AppGlueError> {
        let mut b = GlueBuilder::new();
        let x_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("x_{i}")));
        let m_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("m_{i}")));
        let r_pub_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("r_pub_{i}")));

        let q_witness = b.sec_var("w_q");
        let r_witness: [VarId; 4] = core::array::from_fn(|i| b.sec_var(format!("w_r_{i}")));

        // 1. Bind remainder witness to public remainder output and enforce `r < M` via borrow-out.
        for i in 0..4 {
            b.assert_eq(GlueExp::var(r_witness[i]), GlueExp::var(r_pub_vars[i]));
        }
        let (_, r_lt_m) = emit_u256_sub_borrow(&mut b, r_witness, m_vars, "rem_lt_m");
        b.assert_eq(GlueExp::var(r_lt_m), GlueExp::konst(1));

        // 2. Compute exact non-overflowing `p = q * M` (asserting top carry == 0).
        let mut p_vars = [VarId(0); 4];
        let mut mul_carry = b.sec_var("mul_c0");
        b.assign(mul_carry, GlueExp::konst(0));
        for i in 0..4 {
            let (lo, hi) = emit_mul_u64_wide(&mut b, m_vars[i], q_witness, &format!("qm_{i}"));
            let sum_lo = b.sec_var(format!("qm_sum_{i}"));
            b.assign(sum_lo, GlueExp::add(GlueExp::var(lo), GlueExp::var(mul_carry)));
            let c_lo = b.sec_var(format!("qm_clo_{i}"));
            b.assign(c_lo, GlueExp::lt(GlueExp::var(sum_lo), GlueExp::var(lo)));
            let next_carry = b.sec_var(format!("qm_hi_{i}"));
            b.assign(next_carry, GlueExp::add(GlueExp::var(hi), GlueExp::var(c_lo)));
            // `hi <= (2^64-1)*(2^64-1)>>64 = 2^64 - 2`, so `hi + c_lo <= 2^64 - 1` never overflows!
            p_vars[i] = sum_lo;
            mul_carry = next_carry;
        }
        b.assert_zero(GlueExp::var(mul_carry));

        // 3. Enforce `u256Add(p, r) == (x, false)` (exact equality with zero 256-bit carry-out).
        let (reconstructed, add_carry) = emit_u256_add(&mut b, p_vars, r_witness, "qm_plus_r");
        for i in 0..4 {
            b.assert_eq(GlueExp::var(reconstructed[i]), GlueExp::var(x_vars[i]));
        }
        b.assert_zero(GlueExp::var(add_carry));

        let compiled = b.build().compile()?;
        Ok(Self { compiled, x_vars, m_vars, r_pub_vars, q_witness, r_witness })
    }

    pub fn inputs_and_witness(
        &self,
        x: U256,
        modulus: U256,
        q: u64,
        r: U256,
    ) -> (GluePublicInputs, GlueWitness) {
        let mut pub_inputs = GluePublicInputs::default();
        for i in 0..4 {
            pub_inputs.vars.insert(self.x_vars[i], x[i]);
            pub_inputs.vars.insert(self.m_vars[i], modulus[i]);
            pub_inputs.vars.insert(self.r_pub_vars[i], r[i]);
        }
        let mut witness = GlueWitness::default();
        witness.vars.insert(self.q_witness, q);
        for i in 0..4 {
            witness.vars.insert(self.r_witness[i], r[i]);
        }
        (pub_inputs, witness)
    }
}

// ---------------------------------------------------------------------------
// 2. Verified Angelic `@farkas_cert` Linear-Infeasibility Certificate Checker
// ---------------------------------------------------------------------------

/// Verified angelic `@farkas_cert` checker (`AngelicCert.farkasCheckStmt`):
/// given a fixed public integer linear system `A x <= b` (`m < 2^16`, `|A_{i,j}|, |b_i| < 2^16`),
/// proves in zero knowledge that the prover knows a non-negative integer dual certificate
/// `y_0 .. y_{m-1}` (`0 <= y_i < 2^16`) satisfying `y^T A = 0` and `y^T b < 0`, which
/// mathematically proves `A x <= b` has NO integer solution (`AngelicCert.farkas_cert_infeasible`)!
pub struct FarkasCertGlue {
    pub m: usize,
    pub n: usize,
    pub a: Vec<Vec<i64>>,
    pub b: Vec<i64>,
    pub compiled: CompiledGlue,
    pub y_witness: Vec<VarId>,
}

impl FarkasCertGlue {
    pub fn build(a: Vec<Vec<i64>>, b_vec: Vec<i64>) -> Result<Self, AppGlueError> {
        let m = b_vec.len();
        if m == 0 || m >= FARKAS_BOUND as usize || a.len() != m {
            return Err(AppGlueError::InvalidProgram(
                "Farkas system must have 1 <= m < 2^16 rows matching b.len()".into(),
            ));
        }
        let n = a[0].len();
        let bound = FARKAS_BOUND as i64;
        for row in &a {
            if row.len() != n {
                return Err(AppGlueError::InvalidProgram("ragged Farkas matrix A".into()));
            }
            for &v in row {
                if v <= -bound || v >= bound {
                    return Err(AppGlueError::InvalidProgram(
                        "Farkas matrix entry violates |A_{i,j}| < 2^16 overflow bound".into(),
                    ));
                }
            }
        }
        for &v in &b_vec {
            if v <= -bound || v >= bound {
                return Err(AppGlueError::InvalidProgram(
                    "Farkas RHS entry violates |b_i| < 2^16 overflow bound".into(),
                ));
            }
        }

        let mut gb = GlueBuilder::new();
        // Angelic `@witness` dual multipliers `y_0 .. y_{m-1}`, each range-guarded by `y_i < 2^16`
        // to eliminate `mod 2^64` wraparound forgery (`farkas_sum_in_bounds`).
        let mut y_witness = Vec::with_capacity(m);
        for i in 0..m {
            let yi = gb.witness_var(format!("y_{i}"), |w| {
                GlueExp::xor(GlueExp::lt(GlueExp::var(w), GlueExp::konst(FARKAS_BOUND)), GlueExp::konst(1))
            });
            y_witness.push(yi);
        }

        // Assert `sum_i y_i * A_{i,j} == 0` for every column `j < n`.
        for j in 0..n {
            let mut acc: Option<GlueExp> = None;
            for i in 0..m {
                let c = a[i][j];
                if c == 0 {
                    continue;
                }
                let term = GlueExp::mul(GlueExp::var(y_witness[i]), GlueExp::konst(c as u64));
                acc = Some(match acc {
                    None => term,
                    Some(prev) => GlueExp::add(prev, term),
                });
            }
            if let Some(col_sum) = acc {
                gb.assert_zero(col_sum);
            }
        }

        // Assert signed `sum_i y_i * b_i <s 0`.
        let mut rhs_acc: Option<GlueExp> = None;
        for i in 0..m {
            let c = b_vec[i];
            if c == 0 {
                continue;
            }
            let term = GlueExp::mul(GlueExp::var(y_witness[i]), GlueExp::konst(c as u64));
            rhs_acc = Some(match rhs_acc {
                None => term,
                Some(prev) => GlueExp::add(prev, term),
            });
        }
        let rhs_expr = rhs_acc.unwrap_or_else(|| GlueExp::konst(0));
        gb.assert_zero(GlueExp::xor(GlueExp::slt(rhs_expr, GlueExp::konst(0)), GlueExp::konst(1)));

        let compiled = gb.build().compile()?;
        Ok(Self { m, n, a, b: b_vec, compiled, y_witness })
    }

    pub fn inputs_and_witness(&self, y: &[u64]) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        if y.len() != self.m {
            return Err(AppGlueError::Witness(format!(
                "expected {} Farkas multipliers, got {}",
                self.m,
                y.len()
            )));
        }
        let mut witness = GlueWitness::default();
        for (i, &yi) in y.iter().enumerate() {
            witness.vars.insert(self.y_witness[i], yi);
        }
        Ok((GluePublicInputs::default(), witness))
    }
}

// ---------------------------------------------------------------------------
// 3. Verified Angelic `@merkle_verify` Inclusion Proof (`@blake3` / `@sha256`)
// ---------------------------------------------------------------------------

/// Verified depth-`D` angelic `@merkle_verify` inclusion proof (`AngelicCert.merkleVerifyProg`):
/// proves knowledge of a secret 32-byte `leaf`, secret `depth`-bit leaf index `idx < 2^depth`
/// (encoded as guarded angelic `@witness` bits `dir_d in {0, 1}`), and `depth` secret 32-byte
/// sibling nodes hashing via `@blake3` or `@sha256` to a public 32-byte `pub_root`!
pub struct MerkleVerifyGlue {
    pub depth: usize,
    pub hash: HashCoproc,
    pub compiled: CompiledGlue,
    pub root_vars: [VarId; 4],
    pub leaf_slice: SliceId,
    pub sibling_slices: Vec<SliceId>,
    pub dir_witness: Vec<VarId>,
}

impl MerkleVerifyGlue {
    pub fn build(depth: usize, hash: HashCoproc) -> Result<Self, AppGlueError> {
        if depth == 0 {
            return Err(AppGlueError::InvalidProgram("Merkle depth must be >= 1".into()));
        }
        let mut b = GlueBuilder::new();
        let root_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("pub_root_{i}")));
        let leaf_slice = b.sec_slice("leaf", 4);
        let mut sibling_slices = Vec::with_capacity(depth);
        let mut dir_witness = Vec::with_capacity(depth);

        let mut cur_slice = leaf_slice;
        for d in 0..depth {
            let sib_slice = b.sec_slice(format!("sib_{d}"), 4);
            sibling_slices.push(sib_slice);

            // Angelic `@witness` direction bit guarded by `(dir_d >> 1) == 0` (`dir_d in {0, 1}`).
            let dir_var = b.witness_var(format!("dir_{d}"), |w| GlueExp::shr(GlueExp::var(w), 1));
            dir_witness.push(dir_var);

            let cur_w: [VarId; 4] =
                core::array::from_fn(|k| b.load_word(cur_slice, k, format!("cur_{d}_{k}")));
            let sib_w: [VarId; 4] =
                core::array::from_fn(|k| b.load_word(sib_slice, k, format!("sib_{d}_{k}")));

            // Branchless conditional swap: `mask = 0 - dir_d`, `diff = cur ^ sib`.
            let mask = b.sec_var(format!("mask_{d}"));
            b.assign(mask, GlueExp::sub(GlueExp::konst(0), GlueExp::var(dir_var)));

            let buf_slice = b.sec_slice(format!("hash_buf_{d}"), 8);
            for k in 0..4 {
                let diff = b.sec_var(format!("diff_{d}_{k}"));
                b.assign(diff, GlueExp::xor(GlueExp::var(cur_w[k]), GlueExp::var(sib_w[k])));
                let masked = b.sec_var(format!("masked_{d}_{k}"));
                b.assign(masked, GlueExp::and(GlueExp::var(diff), GlueExp::var(mask)));
                b.store_word(buf_slice, k, GlueExp::xor(GlueExp::var(cur_w[k]), GlueExp::var(masked)));
                b.store_word(buf_slice, 4 + k, GlueExp::xor(GlueExp::var(sib_w[k]), GlueExp::var(masked)));
            }

            // 1-line typed coprocessor FFI (`@blake3` or `@sha256`) hashing 64 bytes -> 32 bytes!
            let next_slice = b.sec_slice(format!("node_{}", d + 1), 4);
            b.ffi(hash.kind(64), buf_slice, next_slice);
            cur_slice = next_slice;
        }

        for k in 0..4 {
            let rw = b.load_word(cur_slice, k, format!("root_out_{k}"));
            b.assert_eq(GlueExp::var(rw), GlueExp::var(root_vars[k]));
        }

        let compiled = b.build().compile()?;
        Ok(Self { depth, hash, compiled, root_vars, leaf_slice, sibling_slices, dir_witness })
    }

    pub fn inputs_and_witness(
        &self,
        leaf: &[u8; 32],
        idx: u64,
        siblings: &[[u8; 32]],
        pub_root: &[u8; 32],
    ) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        if siblings.len() != self.depth {
            return Err(AppGlueError::Witness(format!(
                "expected {} Merkle siblings, got {}",
                self.depth,
                siblings.len()
            )));
        }
        let root_w = bytes32_to_words(pub_root);
        let mut pub_inputs = GluePublicInputs::default();
        for k in 0..4 {
            pub_inputs.vars.insert(self.root_vars[k], root_w[k]);
        }
        let mut witness = GlueWitness::default();
        witness.slices.insert(self.leaf_slice, bytes32_to_words(leaf).to_vec());
        for d in 0..self.depth {
            witness.slices.insert(self.sibling_slices[d], bytes32_to_words(&siblings[d]).to_vec());
            witness.vars.insert(self.dir_witness[d], (idx >> d) & 1);
        }
        Ok((pub_inputs, witness))
    }

    /// Variant allowing callers (e.g. negative tests) to pass arbitrary raw direction words `dirs`
    /// directly without masking to `{0, 1}`.
    pub fn inputs_and_raw_witness(
        &self,
        leaf: &[u8; 32],
        raw_dirs: &[u64],
        siblings: &[[u8; 32]],
        pub_root: &[u8; 32],
    ) -> Result<(GluePublicInputs, GlueWitness), AppGlueError> {
        if siblings.len() != self.depth || raw_dirs.len() != self.depth {
            return Err(AppGlueError::Witness("depth mismatch".into()));
        }
        let root_w = bytes32_to_words(pub_root);
        let mut pub_inputs = GluePublicInputs::default();
        for k in 0..4 {
            pub_inputs.vars.insert(self.root_vars[k], root_w[k]);
        }
        let mut witness = GlueWitness::default();
        witness.slices.insert(self.leaf_slice, bytes32_to_words(leaf).to_vec());
        for d in 0..self.depth {
            witness.slices.insert(self.sibling_slices[d], bytes32_to_words(&siblings[d]).to_vec());
            witness.vars.insert(self.dir_witness[d], raw_dirs[d]);
        }
        Ok((pub_inputs, witness))
    }
}

/// Convert 4 little-endian u64 words to a 32-byte digest/hash value.
pub fn words_to_bytes32(words: &[u64; 4]) -> [u8; 32] {
    words4_to_bytes32(words)
}
