//! Public parameters, commitments, claims, and proof structures for `dsig-ring-switch`.

use dsig_binfield::BinExt;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp};
use dsig_whir::{
    Commitment as WhirCommitment, ProverState as WhirProverState, Regime, ScheduleError, WhirError,
    WhirParams, WhirProof,
};

pub const MIN_WHIR_VARS: usize = 10;
pub const BIN_BITS: usize = 320;
pub const LOG_BIN_SLOTS: usize = 9; // 2^9 = 512 >= 320
pub const LIBRA_SLOT_VARS: usize = 4; // supports padded sumcheck degree <= 15

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RingSwitchError {
    InvalidParams,
    Schedule(ScheduleError),
    NonBooleanWitness { index: usize, value: u8 },
    WitnessLength { expected: usize, got: usize },
    Shape,
    SumcheckStage1,
    SumcheckStage2,
    WhirBits(WhirError),
    WhirAux(WhirError),
}

/// Sumcheck rounds of stage 1 (`log_n` bit variables + 1 blinding variable) and stage 2
/// (`LOG_BIN_SLOTS + l2` aux variables + 1 blinding variable).
pub(crate) const fn sumcheck_rounds(log_n: usize, l2: usize) -> (usize, usize) {
    (log_n + 1, LOG_BIN_SLOTS + l2 + 1)
}

/// Variables of the `Libra` slot index: one slot per sumcheck round, padded to a power of two.
pub(crate) fn libra_slot_vars(log_n: usize, l2: usize) -> usize {
    let (a, b) = sumcheck_rounds(log_n, l2);
    (a + b).next_power_of_two().trailing_zeros() as usize
}

/// Variables of every stacked `aux_whir` column: `2 * 512 * 2^l2` rows (`rows0` plus its blinding half).
pub(crate) const fn aux_column_vars(l2: usize) -> usize {
    sumcheck_rounds(0, l2).1
}

/// Variables of the packed `Libra` limb bank: 5 limbs (`column_vars(5) = 3`), each holding
/// `2^libra_slot_vars` slots of `2^LIBRA_SLOT_VARS` coefficients. The bank must fit in one aux
/// column, so `with_split` requires
/// `LIBRA_SLOT_VARS + libra_slot_vars + 3 <= LOG_BIN_SLOTS + l2 + 1`, which with
/// `libra_slot_vars = ceil(log2(log_n + l2 + 11))` reduces to `log_n <= 2^(l2 + 3) - l2 - 11`
/// (`l2 = 2`: `log_n <= 19`; `l2 >= 3` holds for every `log_n <= 28`).
pub(crate) fn libra_column_vars(log_n: usize, l2: usize) -> usize {
    LIBRA_SLOT_VARS + libra_slot_vars(log_n, l2) + dsig_whir::column_vars(5)
}

/// Parameters for opening a `2^log_n` bit-vector across `Fp61/Ext5` and `GF(2^64)/BinExt`.
#[derive(Clone, Debug, PartialEq)]
pub struct RingSwitchParams {
    pub log_n: usize,
    pub l1: usize,
    pub l2: usize,
    pub k1: usize,
    pub top_radix1: usize,
    pub k2: usize,
    pub top_radix2: usize,
    /// Stacked auxiliary columns: `H`, `d_0..d_{k1-1}`, `D'`, and packed `Libra` masks (`k1 + 3`).
    pub aux_cols: usize,
    pub b_whir: WhirParams,
    pub aux_whir: WhirParams,
}

impl RingSwitchParams {
    /// AM-GM work-balanced split (`2^l1 ~ 320 * 2^l2`, i.e. `l1 = (log_n + 8) / 2` for `log_n >= 12`,
    /// `log_n / 2` for tiny `log_n`) minimizing total `O(2^l1 + 320 * 2^l2)` verifier work.
    pub fn new(log_n: usize) -> Result<Self, RingSwitchError> {
        let l1 = if log_n >= 12 { ((log_n + 8) / 2).min(log_n - 2) } else { log_n / 2 };
        Self::with_split(log_n, l1, Regime::JohnsonLinear)
    }

    /// Symmetric `sqrt(N) x sqrt(N)` split (`l1 = log_n / 2`, `l2 = log_n - l1`).
    pub fn symmetric_half(log_n: usize) -> Result<Self, RingSwitchError> {
        Self::with_split(log_n, log_n / 2, Regime::JohnsonLinear)
    }

    /// Explicit `(l1, l2 = log_n - l1)` split and WHIR proximity regime.
    pub fn with_split(log_n: usize, l1: usize, regime: Regime) -> Result<Self, RingSwitchError> {
        if !(4..=28).contains(&log_n) || l1 == 0 || l1 >= log_n {
            return Err(RingSwitchError::InvalidParams);
        }
        let l2 = log_n - l1;
        if l2 < 2 {
            return Err(RingSwitchError::InvalidParams);
        }
        let half_p = (dsig_field::fp::P as u128) / 2;
        if (1u128 << l1) >= half_p || (1u128 << (l2 + 8)) >= half_p {
            return Err(RingSwitchError::InvalidParams);
        }
        if libra_column_vars(log_n, l2) > aux_column_vars(l2) {
            return Err(RingSwitchError::InvalidParams);
        }
        let k1 = l1.div_ceil(3);
        let top_radix1 = 1usize << (l1 - 3 * (k1 - 1));
        let q2_bits = l2 + 8;
        let k2 = q2_bits.div_ceil(3);
        let top_radix2 = 1usize << (q2_bits - 3 * (k2 - 1));
        let aux_cols = k1 + 3; // H, d_0..d_{k1-1}, D', packed Libra limb bank
        let b_vars = (log_n + 1).max(MIN_WHIR_VARS);
        let col_vars = aux_cols.next_power_of_two().trailing_zeros() as usize;
        let aux_vars = (LOG_BIN_SLOTS + l2 + 1 + col_vars).max(MIN_WHIR_VARS);

        let mk = |v: usize| WhirParams::with_regime(v, regime, true).map_err(RingSwitchError::Schedule);
        Ok(Self {
            log_n,
            l1,
            l2,
            k1,
            top_radix1,
            k2,
            top_radix2,
            aux_cols,
            b_whir: mk(b_vars)?,
            aux_whir: mk(aux_vars)?,
        })
    }

    /// Re-verify every derived radix/quotient bound (`2^{l1} < p61/2`, `2^{l2+8} < p61/2`),
    /// split invariant (`l1 + l2 == log_n`), and HVZK WHIR schedule against canonical construction.
    pub fn validate(&self) -> Result<(), RingSwitchError> {
        if !self.b_whir.zk() || !self.aux_whir.zk() {
            return Err(RingSwitchError::InvalidParams);
        }
        let half_p = (dsig_field::fp::P as u128) / 2;
        if self.l1 >= 60
            || self.l2 >= 52
            || (1u128 << self.l1) >= half_p
            || (1u128 << (self.l2 + 8)) >= half_p
        {
            return Err(RingSwitchError::InvalidParams);
        }
        let canonical = Self::with_split(self.log_n, self.l1, self.b_whir.schedule.config.regime)?;
        if *self != canonical {
            return Err(RingSwitchError::InvalidParams);
        }
        Ok(())
    }
}

/// Dual evaluation claim on the committed bit-vector `b in {0, 1}^{2^log_n}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingSwitchClaim {
    pub r_p: Vec<Ext5>,
    pub v_p: Ext5,
    pub r_bin: Vec<BinExt>,
    pub v_bin: BinExt,
}

/// Caller-supplied HVZK WHIR commitment to the blinded bit-vector `b_hat(x, z_0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessCommitment(pub WhirCommitment);

/// Single-use HVZK prover state for a committed bit-vector.
pub struct WitnessState {
    pub(crate) bits: Vec<u8>,
    pub(crate) padded_evals: Vec<Fp>,
    pub(crate) whir_state: WhirProverState,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoupledSumcheckProof {
    pub rounds: Vec<Vec<Ext5>>,
    pub libra_limb_evals: Vec<Ext5>,
}

/// Complete HVZK cross-characteristic opening proof (zero seam hashing, single auxiliary WHIR).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingSwitchProof {
    pub aux_commit: WhirCommitment,
    pub bridge_u0: Ext5,
    pub bridge_ca: Ext5,
    pub stage1_sc: CoupledSumcheckProof,
    pub b_blinded_eval: Ext5,
    pub stage2_sc: CoupledSumcheckProof,
    pub aux_blinded_evals: Vec<Ext5>,
    pub b_whir_proof: WhirProof,
    pub aux_whir_proof: WhirProof,
}

/// Commit to `bits` (`0` or `1`) using fresh OS entropy.
pub fn commit_bits_os(
    params: &RingSwitchParams,
    bits: &[u8],
) -> Result<(WitnessCommitment, WitnessState), RingSwitchError> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG entropy");
    commit_bits(params, bits, &mut rng)
}

/// Commit to `bits` (`0` or `1`) in HVZK `dsig-whir` with 1-bit hypercube blinding.
pub fn commit_bits(
    params: &RingSwitchParams,
    bits: &[u8],
    rng: &mut XofRng,
) -> Result<(WitnessCommitment, WitnessState), RingSwitchError> {
    let n = 1usize << params.log_n;
    if bits.len() != n {
        return Err(RingSwitchError::WitnessLength { expected: n, got: bits.len() });
    }
    for (index, &b) in bits.iter().enumerate() {
        if b > 1 {
            return Err(RingSwitchError::NonBooleanWitness { index, value: b });
        }
    }
    let raw: Vec<Fp> = bits.iter().map(|&b| Fp::from(b == 1)).collect();
    Ok(commit_raw_unchecked(params, bits.to_vec(), &raw, rng))
}

#[doc(hidden)]
pub fn commit_raw_unchecked(
    params: &RingSwitchParams,
    bits_tag: Vec<u8>,
    raw_z0: &[Fp],
    rng: &mut XofRng,
) -> (WitnessCommitment, WitnessState) {
    let n = 1usize << params.log_n;
    assert_eq!(raw_z0.len(), n);
    let mut padded = vec![Fp::ZERO; 1usize << params.b_whir.num_vars()];
    padded[..n].copy_from_slice(raw_z0);
    for slot in &mut padded[n..2 * n] {
        *slot = rng.fp();
    }
    let (comm, whir_state) = dsig_whir::commit(&params.b_whir, &padded, rng);
    (WitnessCommitment(comm), WitnessState { bits: bits_tag, padded_evals: padded, whir_state })
}
