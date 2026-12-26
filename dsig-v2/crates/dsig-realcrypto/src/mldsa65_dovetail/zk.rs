// SPDX-License-Identifier: AGPL-3.0-or-later
//! The blinded-challenge presentation ([`super::DovetailBlindLinked`], Lean
//! `Dsig.Emit.MlDsaDovetailBlind`) in zero knowledge: the same `2^17`-cell table and the same
//! identities, proved by [`dsig_lattice_pcs::zk_dovetail`] instead of two `OuterLab71` openings.
//!
//! `MLDB1` keeps `c_tilde` and the quotients in committed cells, and still publishes, a showing:
//! the weights of its two tables, 320 projections and the row evaluations and folded witness of
//! two openings, the round messages and evaluations of the Keccak GKR, the claim reduction and the
//! gate sum-check, and the lift's integers. All are functions of the signature under fresh public
//! coefficients, so showings of one credential are linkable and, with enough of them, its cells
//! are solvable. `MLDZ1` sends none of them unmasked:
//!
//! * the table is the head of a hidden tape (`lnp_lite`: a Module-LWE hiding commitment, no
//!   weight, no projection of the table, a masked opening that is uniform on a box);
//! * the Keccak GKR runs with Libra masks, its boundary values under masks that are tape cells;
//!   there is no claim reduction, since the tape's proof takes any linear form;
//! * the lift's integers are sent under 58-bit masks and are uniform on a window;
//! * the gate sum-check of `Cells.Ok` and the bit check of the tape carry committed masks;
//! * the module equations need no committed quotient: see below.
//!
//! # The module equations without a quotient
//!
//! `S = sum W w' + sum W z + <V, c>` is a multiple of `q` (`|S| < 2^57`), and `MLDB1` commits
//! `S / q` after it knows `W`. Here the weights are split into [`LIMBS`] limbs of [`LIMB_BITS`]
//! bits, `W = sum_l 2^(4 l) W_l`, so that `S = sum_l 2^(4 l) S_l` with `|S_l| < 2^38`, and the
//! prover sends, for masks `u_l` (37 bits) and `v_l` (uniform modulo `q`) committed with the table,
//! `T_l = S_l + q u_l + v_l - 2^4 v_(l+1)` (`v_0 = v_LIMBS = 0`). The masks cancel modulo `q` in
//! `sum_l 2^(4 l) T_l`, so the verifier checks that this sum is a multiple of `q`, and each `T_l` is
//! one linear identity on the tape, exact over the integers because both sides are below `p`.
//! `T_l mod q` is uniform for `l < LIMBS - 1` and the last is determined by the others; the prover
//! stops if `floor(T_l / q)` leaves a window that every honest value reaches under exactly one
//! `u_l`, so what is sent is uniform on the window. A showing stops this way with probability
//! below `2^-15` ([`DovetailZkError::Restart`]): nothing was sent, and the holder starts again.

use dsig_field::poly::mle_eval;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::jl::TailError;
use dsig_lattice_pcs::keccak_dovetail::GkrError;
use dsig_lattice_pcs::lnp_lite::{LnpError, LnpLiteProof};
use dsig_lattice_pcs::zk_dovetail::{
    BinClaim, BoolLayout, BoolMasks, BoolProof, GateLayout, GateMasks, GateOut, GateProof, HASH_MASK_BITS, HashMasks,
    LIFT_MASK_CELLS, LibraProof, LinAcc, MaskRejected, Tape, ZkHashProof, ZkTapeCommitted, ZkTapeParams, bool_alloc,
    bool_degrees, bool_mask_bits, bool_prove, bool_vars_for, bool_verify, commit_tape, gate_alloc, gate_claims,
    gate_degrees, gate_mask_bits, gate_prove, gate_verify, hash_alloc, hash_prove, hash_verify, lift_alloc, lift_prove,
    lift_verify, prove_tape, read_lift, tape_root_bytes, verify_tape, write_lift,
};

use super::*;

/// Protocol domain tag of zero-knowledge blinded-challenge `ML-DSA-65` presentations (`MLDZ1`).
pub const DOVETAIL_ZK_PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-dovetail-zk/v1";
const DOVETAIL_ZK_WIRE_MAGIC: &[u8; 5] = b"MLDZ1";

/// Bits of one limb of a module weight.
pub const LIMB_BITS: usize = 4;
/// Limbs of a module weight (`24 >= 23` bits).
pub const LIMBS: usize = 6;
const LIMB_MAX: i128 = (1 << LIMB_BITS) - 1;
const U_BITS: usize = 37;
const U_HALF: i128 = 1 << (U_BITS - 1);
const V_BITS: usize = 23;
const MOD_CELL: usize = U_BITS + V_BITS;
/// Masked limb sums a showing carries.
pub const MOD_CLAIMS: usize = REPS * LIMBS;

/// `sum |x|` over the cells a module equation reads, for any bits: `w'` and `z'` at their top
/// weights, `nz - 2 neg` at most `2`.
const X_MAX: i128 = (K * N) as i128 * WP_MAX as i128 + (L * N) as i128 * Z_MAX as i128 + 2 * N as i128;
/// `|floor((S_l + v_l - 16 v_(l+1)) / q)|` is below this.
const MOD_SHIFT: i128 = (LIMB_MAX * X_MAX + (1 << LIMB_BITS) * Q as i128) / Q as i128 + 2;
/// The window of `floor(T_l / q)`.
const MOD_LO: i128 = -U_HALF + MOD_SHIFT;
const MOD_HI: i128 = U_HALF - 1 - MOD_SHIFT;

// Each limb identity holds over the integers: its two sides differ by less than `p`.
const _: () = assert!(LIMB_BITS * LIMBS >= 23 && (Q as i128) < (1 << V_BITS));
const _: () = assert!(
    2 * (Q as i128) * U_HALF + LIMB_MAX * X_MAX + (2 << LIMB_BITS) * (1 << V_BITS) + SIGMA as i128 * LIMB_MAX * ((L * N) as i128)
        < dsig_field::fp::P as i128
);

#[inline]
fn limb(w: i64, l: usize) -> i128 {
    ((w >> (LIMB_BITS * l)) as i128) & LIMB_MAX
}

/// Where the masks are on the tape, after the `2^17` table cells.
struct ZkLayout {
    hash_at: usize,
    lift_at: usize,
    mod_at: usize,
    gate: GateLayout,
    bits: BoolLayout,
    len: usize,
}

fn zk_layout() -> ZkLayout {
    let hash_at = 1 << RECORD_VARS;
    let lift_at = hash_at + HASH_MASK_BITS;
    let mod_at = lift_at + LIFT_MASK_CELLS;
    let gate_at = mod_at + MOD_CLAIMS * MOD_CELL;
    let bits_at = gate_at + gate_mask_bits(GATE_VARS);
    let bits = BoolLayout::at(bits_at, bool_vars_for(bits_at));
    ZkLayout { hash_at, lift_at, mod_at, gate: GateLayout::at(gate_at, GATE_VARS), bits, len: bits_at + bool_mask_bits(bits.vars) }
}

impl ZkLayout {
    /// The cells of `u` for `rep`'s limb `l`; `v` follows it (unused for limb `0`).
    fn u_at(&self, rep: usize, l: usize) -> usize {
        self.mod_at + MOD_CELL * (LIMBS * rep + l)
    }

    fn v_at(&self, rep: usize, l: usize) -> usize {
        self.u_at(rep, l) + U_BITS
    }
}

/// Cells of the hidden tape of a presentation.
pub fn zk_tape_bits() -> usize {
    zk_layout().len
}

/// Cached parameters of the hidden tape at `tier`.
pub fn zk_params(tier: SecurityTier) -> &'static ZkTapeParams {
    static EVERYDAY80: OnceLock<ZkTapeParams> = OnceLock::new();
    static STANDARD128: OnceLock<ZkTapeParams> = OnceLock::new();
    let slot = match tier {
        SecurityTier::Everyday80 => &EVERYDAY80,
        SecurityTier::Standard128 => &STANDARD128,
    };
    slot.get_or_init(|| {
        let mut seed = [0u8; 32];
        shake256_parts(&[b"dsig-realcrypto/mldsa65-dovetail-zk/crs/v1", &[tier as u8]], &mut seed);
        ZkTapeParams::setup(tier, zk_tape_bits(), seed).expect("the tape of a presentation has an lnp-lite shape")
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DovetailZkError {
    /// The signature, its context or its `SampleInBall` trace is not one this presentation proves.
    Witness(DovetailBlindError),
    ContextLength,
    Shape,
    /// A masked integer left its window. Nothing was sent; start again from the commitment.
    Restart,
    Hash(GkrError),
    Lift,
    Module,
    Gate,
    Bits,
    Tape(TailError),
    Prove(LnpError),
}

/// Zero-knowledge blinded-challenge `ML-DSA-65` Dovetail linked proof (`MLDZ1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailZkProof {
    pub tier: SecurityTier,
    pub hash: ZkHashProof,
    /// The lift's 320 masked integers.
    pub lifted: Vec<u64>,
    /// `T[LIMBS rep + l]`, the masked limb sums of the module equations.
    pub module: Vec<i64>,
    pub gate: GateProof,
    pub bits: BoolProof,
    pub tape: LnpLiteProof,
}

impl DovetailZkProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let params = zk_params(self.tier);
        let (hash, tape) = (self.hash.to_bytes(), self.tape.to_bytes(&params.shape));
        let mut out = Vec::with_capacity(16 + hash.len() + tape.len() + 8 * (self.lifted.len() + self.module.len()) + 8192);
        out.extend_from_slice(DOVETAIL_ZK_WIRE_MAGIC);
        out.push(self.tier as u8);
        out.extend_from_slice(&(hash.len() as u32).to_le_bytes());
        out.extend_from_slice(&hash);
        write_lift(&self.lifted, &mut out);
        for t in &self.module {
            out.extend_from_slice(&t.to_le_bytes());
        }
        self.gate.write(&mut out);
        self.bits.write(&mut out);
        out.extend_from_slice(&tape);
        out
    }

    pub fn from_bytes(expected_tier: SecurityTier, bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(DOVETAIL_ZK_WIRE_MAGIC)?;
        let (&tier, rest) = rest.split_first()?;
        let tier = SecurityTier::from_u8(tier)?;
        if tier != expected_tier {
            return None;
        }
        let (n, rest) = rest.split_at_checked(4)?;
        let (hash, mut rest) = rest.split_at_checked(u32::from_le_bytes(n.try_into().ok()?) as usize)?;
        let hash = ZkHashProof::from_bytes(hash)?;
        let lifted = read_lift(&mut rest)?;
        let (module, mut rest) = rest.split_at_checked(8 * MOD_CLAIMS)?;
        let module = module.chunks_exact(8).map(|c| i64::from_le_bytes(c.try_into().unwrap())).collect();
        let layout = zk_layout();
        let gate = GateProof::read(&mut rest, GATE_VARS)?;
        let bits = BoolProof::read(&mut rest, layout.bits.vars)?;
        let tape = LnpLiteProof::from_bytes(&zk_params(tier).shape, rest)?;
        Some(Self { tier, hash, lifted, module, gate, bits, tape })
    }

    /// The wire by what each byte is.
    pub fn bytes(&self) -> DovetailZkBytes {
        let layout = zk_layout();
        let (gkr, bank_opening) = (self.hash.gkr.to_bytes().len(), self.hash.opening.to_bytes().len());
        DovetailZkBytes {
            framing: DOVETAIL_ZK_WIRE_MAGIC.len() + 1 + 4 + (self.hash.to_bytes().len() - gkr - bank_opening - BANK_ROOT_BYTES),
            gkr,
            bank_root: BANK_ROOT_BYTES,
            bank_opening,
            lift: 8 * self.lifted.len(),
            module: 8 * self.module.len(),
            gate_rounds: LibraProof::wire_bytes(&gate_degrees(GATE_VARS)),
            gate_values: 4 * EXT_BYTES,
            bit_rounds: LibraProof::wire_bytes(&bool_degrees(layout.bits.vars)),
            bit_values: EXT_BYTES,
            tape: self.tape.to_bytes(&zk_params(self.tier).shape).len(),
        }
    }

    /// Bytes of each part: the masked GKR with its bank opening, the lift, the module limbs, the
    /// two masked sum-checks, the tape's proof.
    pub fn byte_parts(&self) -> [usize; 5] {
        let layout = zk_layout();
        [
            self.hash.to_bytes().len(),
            8 * self.lifted.len(),
            8 * self.module.len(),
            LibraProof::wire_bytes(&gate_degrees(GATE_VARS)) + LibraProof::wire_bytes(&bool_degrees(layout.bits.vars)) + 5 * EXT_BYTES,
            self.tape.to_bytes(&zk_params(self.tier).shape).len(),
        ]
    }
}

/// Bytes of the bank's root in a [`ZkHashProof`].
const BANK_ROOT_BYTES: usize = dsig_binfield::BIN_DIGEST_BYTES;

/// A [`DovetailZkProof`]'s wire, part by part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DovetailZkBytes {
    /// The magic, the tier and the length prefixes.
    pub framing: usize,
    /// The masked Keccak GKR: its masked round messages and masked layer values.
    pub gkr: usize,
    pub bank_root: usize,
    /// The hiding opening of the GKR's mask bank.
    pub bank_opening: usize,
    /// The lift's 320 masked integers.
    pub lift: usize,
    /// The module equations' masked limb sums.
    pub module: usize,
    pub gate_rounds: usize,
    pub gate_values: usize,
    pub bit_rounds: usize,
    pub bit_values: usize,
    /// The hidden tape's `lnp_lite` proof.
    pub tape: usize,
}

impl DovetailZkBytes {
    pub const fn total(&self) -> usize {
        self.framing
            + self.gkr
            + self.bank_root
            + self.bank_opening
            + self.lift
            + self.module
            + self.gate_rounds
            + self.gate_values
            + self.bit_rounds
            + self.bit_values
            + self.tape
    }
}

/// What the gate sum-check of `Cells.Ok` runs on, drawn after the module limbs are bound.
struct GateChallenges {
    e_lo: Vec<Ext5>,
    e_hi: Vec<Ext5>,
    m_arr: Vec<Ext5>,
}

fn draw_gate_challenges(t: &mut BinTranscript) -> GateChallenges {
    let rho_gate: [Ext5; GATE_VARS] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(t));
    let r_x: [Ext5; 8] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(t));
    let gamma_nz = WordChannel::challenge::<Ext5>(t);
    let gamma_neg = WordChannel::challenge::<Ext5>(t);
    GateChallenges {
        e_lo: eq_table(&r_x[..4]),
        e_hi: eq_table(&r_x[4..]),
        m_arr: blind_gate_weights_table(&rho_gate, gamma_nz, gamma_neg),
    }
}

fn absorb_module(t: &mut BinTranscript, module: &[i64]) {
    let words: Vec<u64> = module.iter().map(|&x| x as u64).collect();
    WordChannel::absorb_words(t, b"mldsa65-dovetail-zk/module", &words);
}

/// The integer identities of the presentation as one form on the tape, under powers of a
/// challenge drawn here: the `UseHint` cells and the hint weight, the `Cells.Ok` identities and
/// the gate sum-check's evaluations and masks, and the [`MOD_CLAIMS`] limb identities.
#[allow(clippy::too_many_arguments)]
fn arith_claims(
    t: &mut BinTranscript,
    lay: &ZkLayout,
    key: &KeyCong,
    ww: &[[Poly; K]],
    gc: &GateChallenges,
    module: &[i64],
    gate: &GateProof,
    gate_out: &GateOut,
    acc: &mut LinAcc,
) {
    let alpha: Ext5 = WordChannel::challenge(t);
    let total = BLIND_TOTAL_IDENTITIES + MOD_CLAIMS + 2;
    let mut pw = Vec::with_capacity(total);
    let mut p = Ext5::ONE;
    for _ in 0..total {
        pw.push(p);
        p *= alpha;
    }
    let a_limb = &pw[BLIND_TOTAL_IDENTITIES..BLIND_TOTAL_IDENTITIES + MOD_CLAIMS];
    // The identities `MLDB1` batches, without its module equations: the limb identities below
    // stand for them.
    let mut main = pw[..BLIND_TOTAL_IDENTITIES].to_vec();
    main[M_HINT + 1..M_HINT + 1 + REPS].fill(Ext5::ZERO);

    let lam = shared_lambda(&main, ww);
    for_each_shared_word(&lam, |at, tw, l| {
        for (k, &x) in tw.iter().enumerate() {
            acc.w[at + k] += l.mul_base(Fp::new(x));
        }
    });
    acc.rhs += shared_rhs(&main);

    let eq_sc = eq_table(&gate_out.libra.point);
    let (bw, blind_rhs) = build_blind_weights_and_rhs(&main, key, &gc.e_lo, &gc.e_hi, &eq_sc, &gate.finals);
    for (slot, w) in acc.w[BLIND_SIB_STREAM_AT..BLIND_PAD_AT].iter_mut().zip(bw) {
        *slot += w;
    }
    acc.rhs += blind_rhs;
    let evals_at = IDENTITIES + BLIND_LIN_COUNT;
    gate_claims(
        acc,
        &lay.gate,
        gate,
        gate_out,
        mle_eval(&gc.m_arr, &gate_out.libra.point),
        [pw[total - 2], pw[total - 1]],
        [main[evals_at], main[evals_at + 1], main[evals_at + 2], main[evals_at + 3]],
    );

    // Limb identity `(rep, l)`: `sum W_l w' + sum W_l z' + <V_l, nz - 2 neg> + q u + v_l - 16 v_(l+1)
    // = T + sigma sum W_l + q 2^36`, `u` and `v` the integers of their cells.
    let combined = |weight: &dyn Fn(usize) -> i64| -> Ext5 {
        let mut c = Ext5::ZERO;
        for rep in 0..REPS {
            let w = weight(rep);
            for l in 0..LIMBS {
                c += scale(a_limb[LIMBS * rep + l], limb(w, l));
            }
        }
        c
    };
    let tw = weights();
    for k in 0..K * N {
        let c = combined(&|rep| ww[rep][k / N][k % N]);
        for (j, &x) in tw.wp.iter().enumerate() {
            acc.w[HINT_AT + CELL * k + WP_OFF + j] += c.mul_base(Fp::new(x));
        }
    }
    let mut z_sum = Ext5::ZERO;
    for m in 0..L * N {
        let c = combined(&|rep| key.wz[rep][m / N][m % N]);
        z_sum += c;
        for (j, &x) in tw.z.iter().enumerate() {
            acc.w[Z_AT + Z_BITS * m + j] += c.mul_base(Fp::new(x));
        }
    }
    acc.rhs += scale(z_sum, SIGMA as i128);
    for i in 0..N {
        let c = combined(&|rep| key.vt[rep][i]);
        acc.w[BLIND_NZ_AT + i] += c;
        acc.w[BLIND_NEG_AT + i] -= c + c;
    }
    for rep in 0..REPS {
        for l in 0..LIMBS {
            let a = a_limb[LIMBS * rep + l];
            acc.add_int_cell(lay.u_at(rep, l), U_BITS, scale(a, Q as i128));
            if l >= 1 {
                acc.add_int_cell(lay.v_at(rep, l), V_BITS, a);
            }
            if l + 1 < LIMBS {
                acc.add_int_cell(lay.v_at(rep, l + 1), V_BITS, scale(a, -(1 << LIMB_BITS)));
            }
            acc.rhs += scale(a, module[LIMBS * rep + l] as i128 + Q as i128 * U_HALF);
        }
    }
}

/// The masked limb sums of the honest table, or [`MaskRejected`] when one leaves its window.
fn module_values(
    tape: &Tape,
    lay: &ZkLayout,
    c_poly: &[i32; N],
    ww: &[[Poly; K]],
    key: &KeyCong,
) -> Result<Vec<i64>, MaskRejected> {
    let (bits, tw) = (tape.words(), weights());
    let wp: Vec<i128> = (0..K * N).map(|k| read_word(bits, HINT_AT + CELL * k + WP_OFF, &tw.wp) as i128).collect();
    let z: Vec<i128> = (0..L * N).map(|m| read_word(bits, Z_AT + Z_BITS * m, &tw.z) as i128 - SIGMA as i128).collect();
    let mut out = Vec::with_capacity(MOD_CLAIMS);
    for rep in 0..REPS {
        for l in 0..LIMBS {
            let mut s = 0i128;
            for k in 0..K * N {
                s += limb(ww[rep][k / N][k % N], l) * wp[k];
            }
            for m in 0..L * N {
                s += limb(key.wz[rep][m / N][m % N], l) * z[m];
            }
            for i in 0..N {
                s += limb(key.vt[rep][i], l) * c_poly[i] as i128;
            }
            let u = tape.get(lay.u_at(rep, l), U_BITS) as i128 - U_HALF;
            let v = if l >= 1 { tape.get(lay.v_at(rep, l), V_BITS) as i128 } else { 0 };
            let v_next = if l + 1 < LIMBS { tape.get(lay.v_at(rep, l + 1), V_BITS) as i128 } else { 0 };
            let t = s + Q as i128 * u + v - (v_next << LIMB_BITS);
            if !(MOD_LO..=MOD_HI).contains(&t.div_euclid(Q as i128)) {
                return Err(MaskRejected);
            }
            out.push(t as i64);
        }
    }
    Ok(out)
}

/// The verifier's check of the limb sums: each in its window, and each equation's recombination a
/// multiple of `q`.
fn module_ok(module: &[i64]) -> bool {
    module.len() == MOD_CLAIMS
        && module.iter().all(|&t| (MOD_LO..=MOD_HI).contains(&(t as i128).div_euclid(Q as i128)))
        && module.chunks_exact(LIMBS).all(|limbs| {
            let total: i128 = limbs.iter().enumerate().map(|(l, &t)| (t as i128) << (LIMB_BITS * l)).sum();
            total.rem_euclid(Q as i128) == 0
        })
}

fn module_alloc(tape: &mut Tape, rng: &mut XofRng) {
    for cell in 0..MOD_CLAIMS {
        let at = tape.alloc(MOD_CELL);
        tape.put(at, U_BITS, rng.next_u64());
        if cell % LIMBS != 0 {
            let v = loop {
                let x = rng.next_u64() & ((1 << V_BITS) - 1);
                if x < Q as u64 {
                    break x;
                }
            };
            tape.put(at + U_BITS, V_BITS, v);
        }
    }
}

/// What a showing sends beside the tape's proof.
type Parts = (ZkHashProof, Vec<u64>, Vec<i64>, GateProof, BoolProof);

/// The prover's statement: every sub-protocol in order, on the transcript the tape's proof
/// continues, leaving the batched form in `acc`.
#[allow(clippy::too_many_arguments)]
fn prove_statement(
    t: &mut BinTranscript,
    lay: &ZkLayout,
    hb: &HashBatch,
    root: &[u8],
    mac_claim: RecordClaim,
    key: &KeyData,
    c_poly: &[i32; N],
    tape: &Tape,
    hash_masks: &HashMasks,
    gate_masks: &GateMasks,
    bool_masks: &BoolMasks,
    bank_rng: &mut XofRng,
    acc: &mut LinAcc,
) -> Result<Parts, DovetailZkError> {
    let restart = |_: MaskRejected| DovetailZkError::Restart;
    let table = &tape.words()[..(1 << RECORD_VARS) / 64];
    let (hash, mut claims) = hash_prove(hb, table, hash_masks, root, bank_rng, t).map_err(DovetailZkError::Hash)?;
    claims.push(BinClaim::of_table(mac_claim));
    let lifted = lift_prove(t, tape, &claims, lay.lift_at, acc).map_err(restart)?;

    let beta = draw_beta(t);
    let ww = shared_ww(&beta);
    let key_c = key_cong(key, &beta);
    let module = module_values(tape, lay, c_poly, &ww, &key_c).map_err(restart)?;
    absorb_module(t, &module);
    let gc = draw_gate_challenges(t);
    let (ga, gb, gcc, gd) = eval_blind_gates(table, &gc.e_lo, &gc.e_hi);
    let (gate, gate_out) = gate_prove(t, GATE_VARS, gc.m_arr.clone(), [ga, gb, gcc, gd], gate_masks);
    arith_claims(t, lay, &key_c, &ww, &gc, &module, &gate, &gate_out, acc);
    let bits = bool_prove(t, tape, &lay.bits, bool_masks, acc).ok_or(DovetailZkError::Restart)?;
    Ok((hash, lifted, module, gate, bits))
}

/// The verifier's statement: the checks of every sub-protocol, and the form the tape must satisfy.
#[allow(clippy::too_many_arguments)]
fn verify_statement(
    t: &mut BinTranscript,
    lay: &ZkLayout,
    hb: &HashBatch,
    root: &[u8],
    mac_claim: RecordClaim,
    key: &KeyData,
    hash: &ZkHashProof,
    lifted: &[u64],
    module: &[i64],
    gate: &GateProof,
    bits: &BoolProof,
) -> Result<LinAcc, DovetailZkError> {
    let mut acc = LinAcc::new(lay.len);
    let mut claims = hash_verify(hb, lay.hash_at, root, hash, t).map_err(DovetailZkError::Hash)?;
    claims.push(BinClaim::of_table(mac_claim));
    lift_verify(t, lay.len, &claims, lay.lift_at, lifted, &mut acc).ok_or(DovetailZkError::Lift)?;

    let beta = draw_beta(t);
    let ww = shared_ww(&beta);
    let key_c = key_cong(key, &beta);
    if !module_ok(module) {
        return Err(DovetailZkError::Module);
    }
    absorb_module(t, module);
    let gc = draw_gate_challenges(t);
    let gate_out = gate_verify(t, GATE_VARS, gate).ok_or(DovetailZkError::Gate)?;
    arith_claims(t, lay, &key_c, &ww, &gc, module, gate, &gate_out, &mut acc);
    bool_verify(t, lay.len, &lay.bits, bits, &mut acc).ok_or(DovetailZkError::Bits)?;
    Ok(acc)
}

pub struct DovetailZkCommitted {
    tier: SecurityTier,
    params: &'static ZkTapeParams,
    key: Arc<KeyData>,
    rec_layout: RecordLayout,
    publics: Box<[State; 2 + CHAIN]>,
    public_outs: Box<[State; 2 + CHAIN]>,
    stmt_digest: [u8; 32],
    prefix_blocks: [u128; 4],
    shared_blocks: [u128; LINK_BLOCKS],
    masks: [u128; LINK_REPS],
    c_poly: [i32; N],
    tape: Tape,
    hash_masks: HashMasks,
    gate_masks: GateMasks,
    bool_masks: BoolMasks,
    committed: ZkTapeCommitted,
    root: Vec<u8>,
    rng: XofRng,
    transcript: BinTranscript,
}

pub struct DovetailZkPhase2 {
    inner: DovetailZkCommitted,
    a: [[u128; LINK_BLOCKS]; LINK_REPS],
    link_challenge: [u8; 40],
    macs: [u128; LINK_REPS],
}

/// [`super::DovetailBlindLinked`] in zero knowledge.
pub struct DovetailZkBlindLinked;

impl DovetailZkBlindLinked {
    /// Phase 1: commit the witness of a signature on the digest `e` and every mask of the showing.
    /// `seed` is the showing's randomness: every showing needs a fresh one.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        e: &[u8; 32],
        sig_bytes: &[u8],
        masks: &[u128; LINK_REPS],
        seed: [u8; 32],
    ) -> Result<DovetailZkCommitted, DovetailZkError> {
        let BlindWitness { bits, c_poly, publics, public_outs, e_blocks: [e_lo, e_hi] } =
            blind_witness(key, ctx, e, sig_bytes, masks).map_err(DovetailZkError::Witness)?;
        let mut rng = XofRng::from_seed(seed);
        let lay = zk_layout();
        let mut tape = Tape::new(&bits);
        let hash_masks = hash_alloc(&mut tape, &mut rng);
        lift_alloc(&mut tape, &mut rng);
        module_alloc(&mut tape, &mut rng);
        let (_, gate_masks) = gate_alloc(&mut tape, GATE_VARS, &mut rng);
        let (_, bool_masks) = bool_alloc(&mut tape, &mut rng);
        assert_eq!(tape.len(), lay.len);

        let params = zk_params(tier);
        let committed = commit_tape(params, &tape, &mut rng).map_err(DovetailZkError::Prove)?;
        let root = committed.root_bytes();
        let stmt_digest = blind_statement_digest(tier, key, ctx, prefix_pair);
        let mut transcript = BinTranscript::new(DOVETAIL_ZK_PROTOCOL);
        transcript.absorb_header(b"mldsa65-dovetail-zk/stmt", &stmt_digest);
        transcript.absorb_header(b"mldsa65-dovetail-zk/root", &root);

        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        Ok(DovetailZkCommitted {
            tier,
            params,
            key: key.clone(),
            rec_layout: blind_linked_digest32_layout(ctx.len()),
            publics,
            public_outs,
            stmt_digest,
            prefix_blocks: [p0_lo, p0_hi, p1_lo, p1_hi],
            shared_blocks: [p0_lo, p0_hi, p1_lo, p1_hi, e_lo, e_hi],
            masks: *masks,
            c_poly,
            tape,
            hash_masks,
            gate_masks,
            bool_masks,
            committed,
            root,
            rng,
            transcript,
        })
    }

    /// Verify a [`DovetailZkProof`] against `external_root` and `macs`, returning the joint
    /// 40-byte `link_challenge`.
    pub fn verify_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        external_root: &[u8],
        macs: &[u128; LINK_REPS],
        proof: &DovetailZkProof,
    ) -> Result<[u8; 40], DovetailZkError> {
        if ctx.len() > MAX_DOVETAIL_CTX_LEN {
            return Err(DovetailZkError::ContextLength);
        }
        if proof.tier != tier {
            return Err(DovetailZkError::Shape);
        }
        let params = zk_params(tier);
        let lay = zk_layout();
        let stmt_digest = blind_statement_digest(tier, key, ctx, prefix_pair);
        let root = tape_root_bytes(&proof.tape.u_ts);
        let mut t = BinTranscript::new(DOVETAIL_ZK_PROTOCOL);
        t.absorb_header(b"mldsa65-dovetail-zk/stmt", &stmt_digest);
        t.absorb_header(b"mldsa65-dovetail-zk/root", &root);
        t.absorb_header(b"mldsa65-dovetail-zk/external", external_root);
        let link_challenge = t.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        absorb_macs(&mut t, macs);
        let zeta = t.challenge_ext();
        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        let mac_claim = build_mac_record_claim(&[p0_lo, p0_hi, p1_lo, p1_hi], &a, macs, zeta);

        let rec_layout = blind_linked_digest32_layout(ctx.len());
        let (publics, public_outs) = blind_linked_public_states(key, ctx);
        let hb = HashBatch {
            rec: &rec_layout,
            records: 1,
            publics: &publics,
            public_outs: &public_outs,
            statement: &stmt_digest,
        };
        let mut failed = None;
        verify_tape(
            params,
            &mut t,
            |t| match verify_statement(
                t,
                &lay,
                &hb,
                &root,
                mac_claim,
                key,
                &proof.hash,
                &proof.lifted,
                &proof.module,
                &proof.gate,
                &proof.bits,
            ) {
                Ok(acc) => Some(acc),
                Err(e) => {
                    failed = Some(e);
                    None
                }
            },
            &proof.tape,
        )
        .map_err(|e| failed.take().unwrap_or(DovetailZkError::Tape(e)))?;
        Ok(link_challenge)
    }
}

impl DovetailZkCommitted {
    /// The tape's commitment, bound before the link challenge.
    pub fn commitment_root_bytes(&self) -> Vec<u8> {
        self.root.clone()
    }

    pub fn draw_phase2(mut self, external_root: &[u8]) -> DovetailZkPhase2 {
        self.transcript.absorb_header(b"mldsa65-dovetail-zk/external", external_root);
        let link_challenge = self.transcript.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        let macs: [u128; LINK_REPS] = core::array::from_fn(|r| {
            a[r].iter().zip(&self.shared_blocks).fold(self.masks[r], |acc, (&aj, &xj)| acc ^ gf128_mul_link(aj, xj))
        });
        DovetailZkPhase2 { inner: self, a, link_challenge, macs }
    }
}

impl DovetailZkPhase2 {
    pub fn link_challenge(&self) -> [u8; 40] {
        self.link_challenge
    }

    pub fn macs(&self) -> &[u128; LINK_REPS] {
        &self.macs
    }

    /// Phase 2. [`DovetailZkError::Restart`] (probability below `2^-15`, the same for every
    /// witness) means nothing may be sent of this showing: commit again with a fresh seed.
    pub fn finish(self) -> Result<DovetailZkProof, DovetailZkError> {
        let DovetailZkPhase2 { inner, a, macs, .. } = self;
        let DovetailZkCommitted {
            tier,
            params,
            key,
            rec_layout,
            publics,
            public_outs,
            stmt_digest,
            prefix_blocks,
            c_poly,
            tape,
            hash_masks,
            gate_masks,
            bool_masks,
            committed,
            root,
            mut rng,
            mut transcript,
            ..
        } = inner;
        absorb_macs(&mut transcript, &macs);
        let zeta = transcript.challenge_ext();
        let mac_claim = build_mac_record_claim(&prefix_blocks, &a, &macs, zeta);
        let lay = zk_layout();
        let hb = HashBatch {
            rec: &rec_layout,
            records: 1,
            publics: &publics[..],
            public_outs: &public_outs[..],
            statement: &stmt_digest,
        };
        let mut bank_seed = [0u8; 32];
        rng.fill(&mut bank_seed);
        let mut bank_rng = XofRng::from_seed(bank_seed);
        let mut outcome = None;
        let tape_proof = prove_tape(
            params,
            committed,
            &mut transcript,
            |t| {
                let mut acc = LinAcc::new(lay.len);
                let res = prove_statement(
                    t,
                    &lay,
                    &hb,
                    &root,
                    mac_claim,
                    &key,
                    &c_poly,
                    &tape,
                    &hash_masks,
                    &gate_masks,
                    &bool_masks,
                    &mut bank_rng,
                    &mut acc,
                );
                match &res {
                    Ok(parts) => {
                        debug_assert!(module_ok(&parts.2), "the module equations vanish modulo q");
                        debug_assert_eq!(acc.eval(&tape), acc.rhs, "the honest tape satisfies the batched form");
                    }
                    Err(_) => acc = LinAcc::new(lay.len),
                }
                outcome = Some(res);
                acc
            },
            &mut rng,
        );
        let (hash, lifted, module, gate, bits) = outcome.unwrap_or(Err(DovetailZkError::Shape))?;
        let tape = tape_proof.map_err(DovetailZkError::Prove)?;
        Ok(DovetailZkProof { tier, hash, lifted, module, gate, bits, tape })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use std::time::Instant;

    const TIER: SecurityTier = SecurityTier::Everyday80;
    const CTX: &[u8] = b"DRGVC/MLDSA65/v1";
    const PREFIX: ([u8; 32], [u8; 32]) = ([0x11u8; 32], [0x22u8; 32]);
    const EXTERNAL: [u8; 32] = [0x77u8; 32];

    struct Credential {
        key: Arc<KeyData>,
        e: [u8; 32],
        sig: Vec<u8>,
    }

    fn credential(seed: u8, e: [u8; 32]) -> Credential {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([seed; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        let sig = sk.sign_deterministic(&e, CTX).unwrap().encode().as_slice().to_vec();
        Credential { key: KeyData::new(&pk).unwrap(), e, sig }
    }

    fn link_masks(n: u64) -> [u128; LINK_REPS] {
        core::array::from_fn(|r| (0x9e37_79b9_7f4a_7c15u128 * (n as u128 + 3)).wrapping_mul(0x1_0000_0001_0000_0001 + r as u128))
    }

    /// One showing; a restart is retried with the next seed, as a holder does.
    fn show(c: &Credential, n: u64) -> (DovetailZkProof, [u128; LINK_REPS], [u8; 40], std::time::Duration) {
        for attempt in 0..4u8 {
            let mut seed = [attempt; 32];
            seed[..8].copy_from_slice(&n.to_le_bytes());
            let started = Instant::now();
            let committed =
                DovetailZkBlindLinked::commit_digest32(TIER, &c.key, CTX, &PREFIX, &c.e, &c.sig, &link_masks(n), seed)
                    .unwrap();
            let phase2 = committed.draw_phase2(&EXTERNAL);
            let (macs, link) = (*phase2.macs(), phase2.link_challenge());
            match phase2.finish() {
                Ok(proof) => return (proof, macs, link, started.elapsed()),
                Err(DovetailZkError::Restart) => continue,
                Err(e) => panic!("the honest prover failed: {e:?}"),
            }
        }
        panic!("four restarts in a row");
    }

    fn verify(c: &Credential, macs: &[u128; LINK_REPS], proof: &DovetailZkProof) -> Result<[u8; 40], DovetailZkError> {
        DovetailZkBlindLinked::verify_digest32(TIER, &c.key, CTX, &PREFIX, &EXTERNAL, macs, proof)
    }

    #[test]
    fn dovetail_zk_layout_and_limb_window() {
        let lay = zk_layout();
        assert_eq!(lay.hash_at, 1 << RECORD_VARS);
        assert!(lay.len <= 1 << lay.bits.vars && lay.bits.vars == 18);
        // A showing restarts with probability below 2^-15: `MOD_CLAIMS` windows, each missing
        // `2 MOD_SHIFT` of `2^37` values.
        assert!((MOD_CLAIMS as i128) * 2 * MOD_SHIFT * (1 << 15) < 2 * U_HALF);
        // The limbs of a weight recompose to it.
        for w in [0i64, 1, Q - 1, 0x55_5555, 0x2a_aaaa] {
            assert_eq!((0..LIMBS).map(|l| limb(w, l) << (LIMB_BITS * l)).sum::<i128>(), w as i128);
        }
        assert!(module_ok(&[0; MOD_CLAIMS]));
        let mut one = [0i64; MOD_CLAIMS];
        one[7] = 1;
        assert!(!module_ok(&one));
        one[7] = Q;
        assert!(module_ok(&one));
        one[7] = (MOD_HI as i64 + 1) * Q;
        assert!(!module_ok(&one));
    }

    #[test]
    fn dovetail_zk_tape_has_a_shape_at_both_tiers() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let shape = ZkTapeParams::shape(tier, zk_tape_bits()).expect("a shape");
            println!(
                "MLDZ1 {tier:?}: {} tape rings, {} tail rings in {} rounds, ranks {}/{}/{}, tape proof about {} B, {:.2} expected opening attempts",
                shape.s_rings,
                shape.tail_plan.n0,
                shape.tail_plan.rounds.len(),
                shape.kappa_s,
                shape.kappa_v,
                shape.kappa_o,
                shape.estimate_bytes(),
                shape.expected_attempts(),
            );
        }
    }

    #[test]
    fn dovetail_zk_completeness_wire_and_refusals() {
        let c = credential(0x42, [0xA5; 32]);
        let (proof, macs, link, took) = show(&c, 1);
        let wire = proof.to_bytes();
        let decoded = DovetailZkProof::from_bytes(TIER, &wire).unwrap();
        assert_eq!(decoded, proof);
        assert!(DovetailZkProof::from_bytes(SecurityTier::Standard128, &wire).is_none());
        assert!(DovetailZkProof::from_bytes(TIER, &wire[..wire.len() - 1]).is_none());
        let started = Instant::now();
        assert_eq!(verify(&c, &macs, &decoded).unwrap(), link);
        println!(
            "MLDZ1 {TIER:?}: tape {} bits in {} rings; proved in {took:?}, verified in {:?}; {} B = hash {} + lift {} + module {} + sum-checks {} + tape {}",
            zk_tape_bits(),
            zk_params(TIER).shape.s_rings,
            started.elapsed(),
            wire.len(),
            proof.byte_parts()[0],
            proof.byte_parts()[1],
            proof.byte_parts()[2],
            proof.byte_parts()[3],
            proof.byte_parts()[4],
        );
        assert_eq!(wire.len(), 6 + 4 + proof.byte_parts().iter().sum::<usize>());
        assert_eq!(wire.len(), proof.bytes().total());

        // Neither `c_tilde` nor anything else of the signature is on the wire.
        let c_tilde = Signature::from_bytes(&c.sig).unwrap().c_tilde;
        assert!(!wire.windows(CTILDE_BYTES).any(|w| w == c_tilde));
        assert!(!wire.windows(16).any(|w| c.sig.windows(16).any(|s| s == w)));

        // Another statement: context, issuer prefix, external root, MACs, key.
        assert!(DovetailZkBlindLinked::verify_digest32(TIER, &c.key, b"DRGVC/MLDSA65/v2", &PREFIX, &EXTERNAL, &macs, &proof).is_err());
        let other_prefix = ([0x11u8; 32], [0x23u8; 32]);
        assert!(DovetailZkBlindLinked::verify_digest32(TIER, &c.key, CTX, &other_prefix, &EXTERNAL, &macs, &proof).is_err());
        assert!(DovetailZkBlindLinked::verify_digest32(TIER, &c.key, CTX, &PREFIX, &[0x78u8; 32], &macs, &proof).is_err());
        let mut bad_macs = macs;
        bad_macs[1] ^= 1 << 77;
        assert!(verify(&c, &bad_macs, &proof).is_err());
        let other = credential(0x43, [0xA5; 32]);
        assert!(verify(&other, &macs, &proof).is_err());

        // Every part of the proof is bound.
        let mut bad = proof.clone();
        bad.lifted[200] ^= 2;
        assert!(matches!(verify(&c, &macs, &bad), Err(DovetailZkError::Tape(_))));
        let mut bad = proof.clone();
        bad.lifted[200] ^= 1;
        assert_eq!(verify(&c, &macs, &bad), Err(DovetailZkError::Lift));
        let mut bad = proof.clone();
        bad.module[3] += 1;
        assert_eq!(verify(&c, &macs, &bad), Err(DovetailZkError::Module));
        let mut bad = proof.clone();
        bad.module[3] += Q;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.gate.finals[2] += Ext5::ONE;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.gate.libra.rounds[5][0] += Ext5::ONE;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.bits.b_hat += Ext5::ONE;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.hash.gkr.layers[4].below += BinExt::ONE;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.hash.bank.root[0] ^= 1;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.tape.zbar[0] += 1;
        assert!(verify(&c, &macs, &bad).is_err());
        let mut bad = proof.clone();
        bad.tape.u_ts[0].0[0] += Fp::ONE;
        assert!(verify(&c, &macs, &bad).is_err());

        // A signature that does not verify has no commitment.
        let mut forged = c.sig.clone();
        forged[100] ^= 1;
        assert!(matches!(
            DovetailZkBlindLinked::commit_digest32(TIER, &c.key, CTX, &PREFIX, &c.e, &forged, &link_masks(9), [9; 32]),
            Err(DovetailZkError::Witness(_))
        ));
    }

    /// A table that is wrong in one cell fails the statement: for each kind of cell, either the
    /// verifier's checks refuse what the prover's algorithm sends for the changed tape, or the
    /// form the verifier asks of the tape is false on it (and the tape's proof is of that form).
    #[test]
    fn dovetail_zk_statement_is_false_on_a_table_wrong_in_one_cell() {
        let c = credential(0x42, [0xA5; 32]);
        let lay = zk_layout();
        let cells = [
            ("z", Z_AT + 7),
            ("hint flag", HINT_AT + CELL * 300 + DP),
            ("w'", HINT_AT + CELL * 9 + WP_OFF + 3),
            ("w1", W1_AT + 77),
            ("chain state", 900),
            ("e", LINK_E_AT + 5),
            ("mu", LINK_MU_AT + 100),
            ("MAC mask", LINK_MASK_AT + 64),
            ("c_tilde", BLIND_CTILDE_AT + 3),
            ("SampleInBall stream", BLIND_SIB_STREAM_AT + 70),
            ("acc", BLIND_ACC_AT + 2),
            ("gap", BLIND_GAP_AT + 11),
            ("position", BLIND_POS_HI_AT + 33),
            ("index", BLIND_J_LO_AT + 33),
            ("read", BLIND_RD_STEP_AT + 17),
            ("nz", BLIND_NZ_AT + 40),
            ("neg", BLIND_NEG_AT + 41),
        ];
        for (n, (name, cell)) in cells.into_iter().enumerate() {
            let seed = [n as u8 + 1; 32];
            let mut p =
                DovetailZkBlindLinked::commit_digest32(TIER, &c.key, CTX, &PREFIX, &c.e, &c.sig, &link_masks(n as u64), seed)
                    .unwrap();
            let bit = p.tape.bit(cell);
            p.tape.put(cell, 1, !bit as u64);
            let hb = HashBatch {
                rec: &p.rec_layout,
                records: 1,
                publics: &p.publics[..],
                public_outs: &p.public_outs[..],
                statement: &p.stmt_digest,
            };
            let zeta = BinExt::from_gf64(dsig_binfield::GF2_64(3 + n as u64));
            let a = mac_challenges(&[n as u8; 40]);
            let macs: [u128; LINK_REPS] = core::array::from_fn(|r| {
                a[r].iter().zip(&p.shared_blocks).fold(p.masks[r], |acc, (&aj, &xj)| acc ^ gf128_mul_link(aj, xj))
            });
            let mac_claim = || build_mac_record_claim(&p.prefix_blocks, &a, &macs, zeta);
            let transcript = || BinTranscript::new(b"mldsa65-dovetail-zk/one-cell");
            let mut acc = LinAcc::new(lay.len);
            let sent = prove_statement(
                &mut transcript(),
                &lay,
                &hb,
                &p.root,
                mac_claim(),
                &p.key,
                &p.c_poly,
                &p.tape,
                &p.hash_masks,
                &p.gate_masks,
                &p.bool_masks,
                &mut XofRng::from_seed(seed),
                &mut acc,
            );
            let Ok((hash, lifted, module, gate, bits)) = sent else {
                assert_eq!(sent.err(), Some(DovetailZkError::Restart));
                continue;
            };
            let asked = verify_statement(
                &mut transcript(),
                &lay,
                &hb,
                &p.root,
                mac_claim(),
                &p.key,
                &hash,
                &lifted,
                &module,
                &gate,
                &bits,
            );
            // The prover's own form differs here: a false sum-check claim makes its first round
            // inconsistent, and the verifier's form follows the messages, not the table.
            if let Ok(form) = asked {
                assert_ne!(form.eval(&p.tape), form.rhs, "a wrong {name} cell ({cell}) satisfies the statement");
            }
        }

        // The unchanged table satisfies it.
        let p = DovetailZkBlindLinked::commit_digest32(TIER, &c.key, CTX, &PREFIX, &c.e, &c.sig, &link_masks(50), [50; 32])
            .unwrap();
        let hb = HashBatch {
            rec: &p.rec_layout,
            records: 1,
            publics: &p.publics[..],
            public_outs: &p.public_outs[..],
            statement: &p.stmt_digest,
        };
        let a = mac_challenges(&[50u8; 40]);
        let macs: [u128; LINK_REPS] = core::array::from_fn(|r| {
            a[r].iter().zip(&p.shared_blocks).fold(p.masks[r], |acc, (&aj, &xj)| acc ^ gf128_mul_link(aj, xj))
        });
        let mac_claim = || build_mac_record_claim(&p.prefix_blocks, &a, &macs, BinExt::ONE);
        let transcript = || BinTranscript::new(b"mldsa65-dovetail-zk/one-cell");
        let mut acc = LinAcc::new(lay.len);
        let (hash, lifted, module, gate, bits) = prove_statement(
            &mut transcript(),
            &lay,
            &hb,
            &p.root,
            mac_claim(),
            &p.key,
            &p.c_poly,
            &p.tape,
            &p.hash_masks,
            &p.gate_masks,
            &p.bool_masks,
            &mut XofRng::from_seed([51; 32]),
            &mut acc,
        )
        .unwrap();
        let form =
            verify_statement(&mut transcript(), &lay, &hb, &p.root, mac_claim(), &p.key, &hash, &lifted, &module, &gate, &bits)
                .unwrap();
        assert_eq!(form, acc);
        assert_eq!(form.eval(&p.tape), form.rhs);
    }

    #[test]
    fn dovetail_zk_ten_showings_of_one_credential() {
        let c = credential(0x42, [0xA5; 32]);
        let shows: Vec<_> = (0..10u64).map(|n| show(&c, 100 + n)).collect();
        let mut times: Vec<_> = shows.iter().map(|s| s.3).collect();
        times.sort();
        println!("MLDZ1 ten showings: proving time min {:?}, median {:?}, max {:?}", times[0], times[5], times[9]);
        let wires: Vec<Vec<u8>> = shows.iter().map(|s| s.0.to_bytes()).collect();
        let fixed = |p: &DovetailZkProof| {
            let b = p.bytes();
            [b.gkr, b.bank_root, b.lift, b.module, b.gate_rounds, b.gate_values, b.bit_rounds, b.bit_values]
        };
        for (s, wire) in shows.iter().zip(&wires) {
            assert_eq!(verify(&c, &s.1, &s.0).unwrap(), s.2);
            // Every part but two has one length. The bank's opening shares Merkle siblings between
            // its queries and the tape's proof ends in a Golomb-Rice code: both lengths follow the
            // showing's coins and masked opening, not the credential.
            assert_eq!(fixed(&s.0), fixed(&shows[0].0));
            assert_eq!(wire.len(), s.0.bytes().total());
        }
        let (short, long) = (wires.iter().map(Vec::len).min().unwrap(), wires.iter().map(Vec::len).max().unwrap());
        println!("MLDZ1 ten showings: {short} to {long} B; {:?}", shows[0].0.bytes());

        // No field element, masked integer or commitment of one showing is in another.
        for i in 0..10 {
            for j in 0..i {
                let (a, b) = (&shows[i].0, &shows[j].0);
                assert_ne!(tape_root_bytes(&a.tape.u_ts), tape_root_bytes(&b.tape.u_ts));
                assert_ne!(a.hash.bank, b.hash.bank);
                assert_ne!(a.hash.gkr.top_masked, b.hash.gkr.top_masked);
                assert!(a.hash.gkr.layers.iter().zip(&b.hash.gkr.layers).all(|(x, y)| x.finals != y.finals && x.below != y.below));
                assert!(a.lifted.iter().zip(&b.lifted).all(|(x, y)| x != y));
                assert!(a.module.iter().zip(&b.module).all(|(x, y)| x != y));
                assert!(a.gate.finals.iter().zip(&b.gate.finals).all(|(x, y)| x != y));
                assert!(a.gate.libra.rounds.iter().flatten().zip(b.gate.libra.rounds.iter().flatten()).all(|(x, y)| x != y));
                assert_ne!(a.bits.b_hat, b.bits.b_hat);
                assert!(a.bits.libra.rounds.iter().flatten().zip(b.bits.libra.rounds.iter().flatten()).all(|(x, y)| x != y));
                assert_ne!(a.tape.v0, b.tape.v0);
                assert_ne!(a.tape.zbar, b.tape.zbar);
                // Two wires agree on no 8 aligned bytes past the header but the fixed framing.
                let same = wires[i].chunks_exact(8).zip(wires[j].chunks_exact(8)).skip(2).filter(|(x, y)| x == y).count();
                assert!(same * 50 < wires[i].len() / 8, "{same} equal words between showings {i} and {j}");
            }
        }

        // The masked integers fill their windows. Lift: 3,200 integers uniform below `2^59`, so
        // their top bit is a fair coin. Module: `floor(T / q)` uniform on a window symmetric
        // about `-1/2`, so its sign is one, and `T mod q` of the masked limbs is uniform.
        let top = shows.iter().flat_map(|s| &s.0.lifted).filter(|&&u| u >> 58 == 1).count();
        assert!((1400..=1800).contains(&top), "{top} of 3,200 lifted integers in the upper half");
        let quotients: Vec<i128> = shows.iter().flat_map(|s| &s.0.module).map(|&t| (t as i128).div_euclid(Q as i128)).collect();
        let negative = quotients.iter().filter(|&&k| k < 0).count();
        assert!((130..=230).contains(&negative), "{negative} of 360 limb quotients negative");
        assert!(quotients.iter().any(|&k| k.abs() > U_HALF / 2) && quotients.iter().any(|&k| k.abs() < U_HALF / 2));
        let low = shows
            .iter()
            .flat_map(|s| s.0.module.chunks_exact(LIMBS))
            .flat_map(|limbs| &limbs[..LIMBS - 1])
            .filter(|&&t| (t as i128).rem_euclid(Q as i128) < Q as i128 / 2)
            .count();
        assert!((110..=190).contains(&low), "{low} of 300 masked residues in the lower half");

        // The rank of what a verifier collects: the ten showings' module limbs, as vectors over
        // the rationals, are independent (a deterministic or low-rank part would show here).
        let rows: Vec<Vec<f64>> = shows.iter().map(|s| s.0.module.iter().map(|&t| t as f64 / (1u64 << 59) as f64).collect()).collect();
        assert_eq!(rank(rows), 10);
    }

    fn rank(mut rows: Vec<Vec<f64>>) -> usize {
        let (mut rank, cols) = (0, rows[0].len());
        for col in 0..cols {
            let Some(p) = (rank..rows.len()).max_by(|&a, &b| rows[a][col].abs().total_cmp(&rows[b][col].abs())) else { break };
            if rows[p][col].abs() < 1e-9 {
                continue;
            }
            rows.swap(rank, p);
            for r in rank + 1..rows.len() {
                let f = rows[r][col] / rows[rank][col];
                for k in col..cols {
                    rows[r][k] -= f * rows[rank][k];
                }
            }
            rank += 1;
            if rank == rows.len() {
                break;
            }
        }
        rank
    }
}
