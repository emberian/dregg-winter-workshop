//! The hiding mode of the PIOP for any [`PiopDescriptor`]: `Libra` univariate-sum sumcheck masking,
//! 2-bit hypercube column blinding and the hiding mode of `dsig-whir`. It is designed to be
//! honest-verifier zero-knowledge; **no composed zero-knowledge theorem exists**.
//!
//! What is proved, per component:
//! * The Libra-masked sumcheck (the algebra is [`dsig_field::libra`]): Lean has a simulator
//!   bijection at fixed coins, relative to a shared final value
//!   (`Dsig.Crypto.HalfDimRingSwitch.libra_masked_sumcheck_simulator_bijection`).
//! * The 2-bit column blinding and the blinded denominator inverses of the fractional sum: no
//!   theorem.
//! * The hiding of `dsig-whir`: not stated in Lean.
//! * The composition of these into one simulator for the whole transcript: not proved.
//!
//! Soundness of [`verify_zk`] is likewise not proved against `Dsig.Ir.Sat` (the theorem-chain
//! action list in `notes/theorem-chain.md`, item 3).
//!
//! # Why PCS-only masking was insufficient
//!
//! Plain [`crate::prove`] sends unmasked sumcheck round evaluations, unmasked column evaluations at
//! challenge points, and unmasked per-table LogUp-GKR intermediate/root fractions (which evaluate
//! each table's witness rational generating function in the clear).
//!
//! # The construction (`prove_zk` / `verify_zk`)
//!
//! 1. **2-Bit Hypercube Column Blinding**: Every committed column `C : {0,1}^n -> F_p` is extended
//!    to `C_hat : {0,1}^(n+2) -> F_p` (`(x, z_0, z_1)`), with `C_hat(x, 0, 0) = C(x)` and three
//!    independent uniformly random hypercube copies on `(1, 0), (0, 1), (1, 1)`, committed via
//!    [`dsig_whir::commit`] (`zk = true`). Evaluating `C_hat` at up to three distinct challenge
//!    points outside `z_0 = z_1 = 0` yields independent uniform `Ext5` values.
//! 2. **Committed Libra Univariate-Sum Masks (`[XZZPS19]`)**: For every sumcheck of `m` rounds and
//!    padded degree `d_zk = 2^ell - 1`, a random univariate-sum mask `G(X_0, ..., X_{m-1}) =
//!    sum_{i=0..m-1} g_i(X_i)` is committed in Round 1 inside a single hiding WHIR oracle via
//!    `g_i(X) = H_i~(X, X^2, ..., X^(2^(ell-1)), 0, ...)`. The prover sends `S_G = sum_{x} G(x)`,
//!    draws `rho != 0`, and runs sumcheck on `F + rho * G`, making every round message uniform and
//!    witness-independent. The proof then carries one `E` value `g_i(r_i)` per round, and each is
//!    bound to the commitment by a single WHIR claim (see [`libra_claim`]).
//! 3. **Zero-Leakage Cross-Table Fractional Sum**: After `(alpha, beta)` are drawn, the prover
//!    commits blinded denominator inverses `psi_hat(x, z_0, z_1)` (`psi_hat(x, 0, 0) = q(x)^-1`,
//!    random on `(z_0, z_1) != (0, 0)`), checks `(1 - z_0)(1 - z_1)(q * psi_hat - 1) = 0` per table
//!    (enforcing both `q(x) != 0` and exact inversion), and runs **one** Libra-masked global
//!    sumcheck over `{0,1}^(n_max + 2)` across all fractional channels simultaneously, revealing
//!    zero per-table sums and zero intermediate GKR tree layers.

use dsig_field::libra::{self, LIMB_SLOT_VARS, LibraRounds, LimbMaskBank, limb_mask_opening_point, power_mask_degree};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, line_round_evals_by};
use dsig_field::{Ext5, Fp, Transcript, memstat, poly};
use dsig_whir::pair::{PairParams, PairProof};
use dsig_whir::{Commitment as WhirCommitment, WhirError, WhirParams, WhirProof, column_vars};

use crate::ir::ColumnKind;
use crate::oracle::KeccakObligation;
use crate::protocol::{self, Schedule};
use crate::witness::{PublicInputs, Witness, WitnessError};

const MIN_WHIR_VARS: usize = 10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkVerifyError {
    PublicInputs(WitnessError),
    Shape,
    DenominatorZero,
    Zerocheck { table: String },
    InverseCheck { table: String },
    ChannelBalance,
    Whir(WhirError),
    /// The proof verified but leaves Keccak relations that the closed verifier cannot check
    /// ([`verify_zk_closed`]); use [`verify_zk_open`] and discharge them.
    UndischargedKeccak { count: usize },
}

/// The Keccak-f relations a verified hiding-mode proof leaves to the caller: [`verify_zk`]
/// checks the descriptor's constraints but not that the Keccak call tables hold real
/// permutations. Nothing in the hiding path can discharge them yet (no hiding-mode Keccak
/// coprocessor exists), so there is deliberately no way to turn this value into acceptance: the
/// obligations can be inspected, or taken by name with [`Self::into_obligations`], which makes
/// the caller responsible for them. A `discharge` taking the coprocessor's verified evidence
/// belongs here once that coprocessor exists; a closure-taking one would let `|_| true` waive
/// them. Dropping a value that still holds obligations panics: a verifier that forgets them
/// fails closed instead of accepting.
#[must_use = "a proof with Keccak obligations is not verified until they are discharged"]
#[derive(Debug, PartialEq, Eq)]
pub struct KeccakPending {
    obligations: Vec<KeccakObligation>,
}

impl KeccakPending {
    pub fn obligations(&self) -> &[KeccakObligation] {
        &self.obligations
    }

    /// Take the obligations; the caller is now responsible for checking them. A caller that
    /// forwards them should keep them in a `KeccakPending` rather than a bare `Vec`.
    pub fn into_obligations(mut self) -> Vec<KeccakObligation> {
        std::mem::take(&mut self.obligations)
    }
}

impl Drop for KeccakPending {
    fn drop(&mut self) {
        if !self.obligations.is_empty() && !std::thread::panicking() {
            panic!("{} Keccak obligation(s) of a verified proof were dropped undischarged", self.obligations.len());
        }
    }
}

/// [`verify_zk`] for descriptors whose proofs must leave no Keccak obligation: any remaining
/// obligation is an error.
pub fn verify_zk_closed(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<(), ZkVerifyError> {
    let pending = verify_zk_open(public, proof, t)?;
    match pending.into_obligations().len() {
        0 => Ok(()),
        count => Err(ZkVerifyError::UndischargedKeccak { count }),
    }
}

/// [`verify_zk`] returning the Keccak obligations as a [`KeccakPending`] the caller must
/// discharge.
pub fn verify_zk_open(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<KeccakPending, ZkVerifyError> {
    verify_zk(public, proof, t).map(|obligations| KeccakPending { obligations })
}

#[derive(Clone, Debug)]
pub struct MaskedSumcheckProof {
    pub mask_sum: Ext5,
    /// `rounds` entries, each of length `d_zk` (`evals[0], evals[2..=d_zk]`).
    pub rounds: Vec<Vec<Ext5>>,
    /// `g_i(r_i)` for each round `i`: one `E` value per round, opened by one WHIR claim.
    pub mask_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct TableRoundProof {
    pub sumcheck: MaskedSumcheckProof,
    pub committed_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct InverseRoundProof {
    pub sumcheck: MaskedSumcheckProof,
    pub committed_evals: Vec<Ext5>,
    pub psi_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct GlobalChannelProof {
    pub sumcheck: MaskedSumcheckProof,
    /// Per `plan.gkrs` entry: `(committed_evals, psi_evals)` at `(r_bus[..n_t], zeta_0, zeta_1)`.
    pub table_evals: Vec<(Vec<Ext5>, Vec<Ext5>)>,
}

/// A complete proof of the hiding-mode PIOP and its WHIR openings.
#[derive(Clone, Debug)]
pub struct ZkPiopProof {
    /// One commitment to every committed table's stack and the Libra masks ([`BatchLayout`]).
    pub batch_commit: WhirCommitment,
    pub psi_commit: Option<WhirCommitment>,
    pub zerochecks: Vec<TableRoundProof>,
    pub inv_checks: Vec<InverseRoundProof>,
    pub channel_check: Option<GlobalChannelProof>,
    /// The Libra block's first cell, sent only when the batch has no other claim to open.
    pub anchor_eval: Option<Ext5>,
    pub whir: WhirOpenings,
}

/// The WHIR openings of the batch and `psi` commitments ([`whir_plan`] decides which form a
/// descriptor uses).
#[derive(Clone, Debug)]
pub enum WhirOpenings {
    /// Each commitment opened by its own proof (`psi` absent without buses).
    Separate { batch: WhirProof, psi: Option<WhirProof> },
    /// Both opened by one shared-rounds proof ([`dsig_whir::pair`]).
    Pair(PairProof),
}

/// How a descriptor's commitments are made and opened: one shared-rounds pair when the `psi`
/// stack has exactly the batch's variables, separate shipped schedules otherwise. Prover and
/// verifier both derive it from the descriptor. A size without the schedule it needs (a pair plan
/// for equal sizes, a single plan otherwise) is an error, never a different form.
enum WhirPlan {
    Separate { batch: WhirParams, psi: Option<WhirParams> },
    Pair(PairParams),
}

fn whir_plan(batch_vars: usize, psi_vars: Option<usize>) -> Result<WhirPlan, usize> {
    whir_plan_with(batch_vars, psi_vars, PairParams::shipped)
}

/// [`whir_plan`] with the pair lookup as a parameter (the test replaces it to show that a missing
/// pair plan is an error even where single plans exist).
fn whir_plan_with<E>(
    batch_vars: usize,
    psi_vars: Option<usize>,
    pair: impl Fn(usize) -> Result<PairParams, E>,
) -> Result<WhirPlan, usize> {
    if psi_vars == Some(batch_vars) {
        return pair(batch_vars).map(WhirPlan::Pair).map_err(|_| batch_vars);
    }
    let psi = match psi_vars {
        Some(v) => Some(WhirParams::new(v, true).map_err(|_| v)?),
        None => None,
    };
    Ok(WhirPlan::Separate { batch: WhirParams::new(batch_vars, true).map_err(|_| batch_vars)?, psi })
}

impl WhirPlan {
    fn batch(&self) -> WhirParams {
        match self {
            WhirPlan::Separate { batch, .. } => batch.clone(),
            WhirPlan::Pair(p) => p.single(),
        }
    }
    fn psi(&self) -> Option<WhirParams> {
        match self {
            WhirPlan::Separate { psi, .. } => psi.clone(),
            WhirPlan::Pair(p) => Some(p.single()),
        }
    }
}

impl ZkPiopProof {
    /// Encoded lengths of the WHIR openings: `(batch, psi)` when separate, `(pair, 0)` when the
    /// two commitments share one opening.
    pub fn whir_bytes(&self) -> (usize, usize) {
        match &self.whir {
            WhirOpenings::Separate { batch, psi } => (batch.to_bytes().len(), psi.as_ref().map_or(0, |w| w.to_bytes().len())),
            WhirOpenings::Pair(pp) => (pp.to_bytes().len(), 0),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let put_u32 = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        let put_exts = |out: &mut Vec<u8>, xs: &[Ext5]| {
            put_u32(out, xs.len());
            for x in xs {
                out.extend_from_slice(&x.to_bytes());
            }
        };
        let put_sc = |out: &mut Vec<u8>, sc: &MaskedSumcheckProof| {
            out.extend_from_slice(&sc.mask_sum.to_bytes());
            put_u32(out, sc.rounds.len());
            for r in &sc.rounds {
                put_exts(out, r);
            }
            put_exts(out, &sc.mask_evals);
        };
        let put_comm = |out: &mut Vec<u8>, c: &WhirCommitment| {
            let b = c.to_bytes();
            put_u32(out, b.len());
            out.extend_from_slice(&b);
        };
        let put_whir = |out: &mut Vec<u8>, p: &WhirProof| {
            let b = p.to_bytes();
            put_u32(out, b.len());
            out.extend_from_slice(&b);
        };

        put_comm(&mut out, &self.batch_commit);
        match &self.psi_commit {
            Some(c) => {
                out.push(1);
                put_comm(&mut out, c);
            }
            None => out.push(0),
        }
        put_u32(&mut out, self.zerochecks.len());
        for z in &self.zerochecks {
            put_sc(&mut out, &z.sumcheck);
            put_exts(&mut out, &z.committed_evals);
        }
        put_u32(&mut out, self.inv_checks.len());
        for ic in &self.inv_checks {
            put_sc(&mut out, &ic.sumcheck);
            put_exts(&mut out, &ic.committed_evals);
            put_exts(&mut out, &ic.psi_evals);
        }
        match &self.channel_check {
            Some(cc) => {
                out.push(1);
                put_sc(&mut out, &cc.sumcheck);
                put_u32(&mut out, cc.table_evals.len());
                for (ce, pe) in &cc.table_evals {
                    put_exts(&mut out, ce);
                    put_exts(&mut out, pe);
                }
            }
            None => out.push(0),
        }
        match &self.anchor_eval {
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.to_bytes());
            }
            None => out.push(0),
        }
        match &self.whir {
            WhirOpenings::Separate { batch, psi } => {
                out.push(0);
                put_whir(&mut out, batch);
                match psi {
                    Some(wp) => {
                        out.push(1);
                        put_whir(&mut out, wp);
                    }
                    None => out.push(0),
                }
            }
            WhirOpenings::Pair(pp) => {
                out.push(1);
                let b = pp.to_bytes();
                put_u32(&mut out, b.len());
                out.extend_from_slice(&b);
            }
        }
        out
    }

    /// The inverse of [`ZkPiopProof::to_bytes`]. Rejects truncated input, trailing bytes,
    /// non-canonical field limbs, flag bytes other than `0`/`1`, and lengths that exceed the
    /// remaining input. Shape against a descriptor is checked by [`verify_zk`], not here.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ZkVerifyError> {
        let mut r = ProofReader(bytes);
        let batch_commit = r.commitment()?;
        let psi_commit = if r.flag()? { Some(r.commitment()?) } else { None };
        let n = r.count(4)?;
        let mut zerochecks = Vec::with_capacity(n);
        for _ in 0..n {
            let sumcheck = r.sumcheck()?;
            zerochecks.push(TableRoundProof { sumcheck, committed_evals: r.exts()? });
        }
        let n = r.count(4)?;
        let mut inv_checks = Vec::with_capacity(n);
        for _ in 0..n {
            let sumcheck = r.sumcheck()?;
            let committed_evals = r.exts()?;
            inv_checks.push(InverseRoundProof { sumcheck, committed_evals, psi_evals: r.exts()? });
        }
        let channel_check = if r.flag()? {
            let sumcheck = r.sumcheck()?;
            let n = r.count(8)?;
            let mut table_evals = Vec::with_capacity(n);
            for _ in 0..n {
                let ce = r.exts()?;
                table_evals.push((ce, r.exts()?));
            }
            Some(GlobalChannelProof { sumcheck, table_evals })
        } else {
            None
        };
        let anchor_eval = if r.flag()? { Some(r.ext()?) } else { None };
        let whir = if r.flag()? {
            WhirOpenings::Pair(PairProof::from_bytes(r.blob()?).map_err(ZkVerifyError::Whir)?)
        } else {
            let batch = r.whir()?;
            let psi = if r.flag()? { Some(r.whir()?) } else { None };
            WhirOpenings::Separate { batch, psi }
        };
        if !r.0.is_empty() {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        Ok(Self { batch_commit, psi_commit, zerochecks, inv_checks, channel_check, anchor_eval, whir })
    }
}

/// Cursor over [`ZkPiopProof::to_bytes`] output.
struct ProofReader<'a>(&'a [u8]);

impl<'a> ProofReader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ZkVerifyError> {
        if self.0.len() < n {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    fn u32(&mut self) -> Result<usize, ZkVerifyError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
    }

    /// A length prefix for items of at least `min_item` bytes each, bounded by the input left.
    fn count(&mut self, min_item: usize) -> Result<usize, ZkVerifyError> {
        let n = self.u32()?;
        if n.saturating_mul(min_item) > self.0.len() {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        Ok(n)
    }

    fn flag(&mut self) -> Result<bool, ZkVerifyError> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ZkVerifyError::Whir(WhirError::Encoding)),
        }
    }

    fn ext(&mut self) -> Result<Ext5, ZkVerifyError> {
        let b: &[u8; dsig_field::ext5::EXT_BYTES] = self.take(dsig_field::ext5::EXT_BYTES)?.try_into().unwrap();
        Ext5::from_bytes(b).ok_or(ZkVerifyError::Whir(WhirError::Encoding))
    }

    fn exts(&mut self) -> Result<Vec<Ext5>, ZkVerifyError> {
        let n = self.count(dsig_field::ext5::EXT_BYTES)?;
        (0..n).map(|_| self.ext()).collect()
    }

    fn sumcheck(&mut self) -> Result<MaskedSumcheckProof, ZkVerifyError> {
        let mask_sum = self.ext()?;
        let n = self.count(4)?;
        let mut rounds = Vec::with_capacity(n);
        for _ in 0..n {
            rounds.push(self.exts()?);
        }
        Ok(MaskedSumcheckProof { mask_sum, rounds, mask_evals: self.exts()? })
    }

    fn blob(&mut self) -> Result<&'a [u8], ZkVerifyError> {
        let n = self.count(1)?;
        self.take(n)
    }

    fn commitment(&mut self) -> Result<WhirCommitment, ZkVerifyError> {
        WhirCommitment::from_bytes(self.blob()?).map_err(ZkVerifyError::Whir)
    }

    fn whir(&mut self) -> Result<WhirProof, ZkVerifyError> {
        WhirProof::from_bytes(self.blob()?).map_err(ZkVerifyError::Whir)
    }
}

fn padded_whir_vars(raw_vars: usize) -> usize {
    raw_vars.max(MIN_WHIR_VARS)
}

fn batch_inverse(values: &mut [Ext5]) {
    let mut products = Vec::with_capacity(values.len() + 1);
    products.push(Ext5::ONE);
    for &v in values.iter() {
        products.push(if v == Ext5::ZERO { products.last().copied().unwrap() } else { products.last().copied().unwrap() * v });
    }
    let mut inverse = products.last().copied().unwrap().inverse();
    for i in (0..values.len()).rev() {
        let v = values[i];
        if v != Ext5::ZERO {
            values[i] = inverse * products[i];
            inverse *= v;
        }
    }
}

/// The batched commitment's layout: block `b` holds `2^width` cells from `offset`, inside
/// `2^vars` cells. Every committed column `C_hat` (`4 rows` cells) is one block, in table and
/// column order, and the last block is the Libra masks.
///
/// The blocks are packed largest first (stably, in block order), so every offset is a multiple
/// of its block's size (`Dsig.Piop.Batch.packFrom_aligned`) and a claim at `pt` on block `b` is the
/// claim at `pt` followed by the Boolean bits of `offset / 2^width` on the batch
/// (`Dsig.Piop.Batch.mle_batchPoint`); [`BatchLayout::point`] is that map.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BatchLayout {
    vars: usize,
    /// `(width, offset)` per block.
    blocks: Vec<(usize, usize)>,
}

impl BatchLayout {
    fn new(widths: &[usize]) -> Self {
        let mut order: Vec<usize> = (0..widths.len()).collect();
        order.sort_by(|&a, &b| widths[b].cmp(&widths[a]));
        let mut blocks = vec![(0, 0); widths.len()];
        let mut end = 0usize;
        for &b in &order {
            blocks[b] = (widths[b], end);
            end += 1 << widths[b];
        }
        let vars = padded_whir_vars(end.max(1).next_power_of_two().trailing_zeros() as usize);
        Self { vars, blocks }
    }

    /// One block per committed column of the descriptor, then the Libra masks of
    /// `total_sc_rounds` slots; with, per table and column, the column's block.
    fn for_descriptor(desc: &crate::ir::PiopDescriptor, total_sc_rounds: usize) -> (Self, Vec<Vec<Option<usize>>>) {
        let mut widths = Vec::new();
        let col_block = desc
            .tables()
            .iter()
            .map(|table| {
                table
                    .columns()
                    .iter()
                    .map(|c| {
                        (c.kind() == ColumnKind::Committed).then(|| {
                            widths.push(table.log_rows() + 2);
                            widths.len() - 1
                        })
                    })
                    .collect()
            })
            .collect();
        let slot_vars = total_sc_rounds.max(1).next_power_of_two().trailing_zeros() as usize;
        widths.push(LIMB_SLOT_VARS + slot_vars + column_vars(5));
        (Self::new(&widths), col_block)
    }

    fn range(&self, b: usize) -> core::ops::Range<usize> {
        let (w, off) = self.blocks[b];
        off..off + (1 << w)
    }

    /// The batched point of the claim at `pt` on block `b`.
    fn point(&self, b: usize, pt: &[Ext5]) -> Vec<Ext5> {
        let (w, off) = self.blocks[b];
        assert_eq!(pt.len(), w, "a block claim has one coordinate per block variable");
        let idx = off >> w;
        let mut out = pt.to_vec();
        out.extend((0..self.vars - w).map(|i| Ext5::from_u64((idx >> i) as u64 & 1)));
        out
    }
}

/// The `psi` commitment's layout: one block per bus term (in `plan.gkrs` order) and limb, of its
/// table's `n_t + 2` variables, packed like [`BatchLayout`]. `None` without bus terms.
fn psi_layout(desc: &crate::ir::PiopDescriptor, plan: &Schedule) -> Option<BatchLayout> {
    let widths: Vec<usize> = plan
        .gkrs
        .iter()
        .flat_map(|g| core::iter::repeat_n(desc.tables()[g.table].log_rows() + 2, 5 * g.terms.len()))
        .collect();
    (!widths.is_empty()).then(|| BatchLayout::new(&widths))
}

/// The claims of the `psi` opening, tagged with their block until here.
fn psi_claims(tagged: Vec<(usize, Vec<Ext5>, Ext5)>) -> Vec<(Vec<Ext5>, Ext5)> {
    #[cfg(test)]
    let drop = teeth::DROP_PSI_BLOCK.get();
    #[cfg(not(test))]
    let drop: Option<usize> = None;
    tagged.into_iter().filter(|(b, _, _)| Some(*b) != drop).map(|(_, z, v)| (z, v)).collect()
}

/// The claims of the batched opening: each committed column's claims (points on its block), then
/// the Libra claims, all sent to the batch by [`BatchLayout::point`]. If there are none, the
/// opening needs one: the returned anchor is the point of the Libra block's first cell, a uniform
/// mask value the caller opens.
fn batched_claims(
    layout: &BatchLayout,
    #[cfg_attr(not(test), allow(unused_mut))] mut per_column: Vec<Vec<(Vec<Ext5>, Ext5)>>,
    #[cfg_attr(not(test), allow(unused_mut))] mut libra: Vec<(Vec<Ext5>, Ext5)>,
) -> (Vec<(Vec<Ext5>, Ext5)>, Option<Vec<Ext5>>) {
    let libra_block = per_column.len();
    assert_eq!(layout.blocks.len(), libra_block + 1);
    #[cfg(test)]
    if let Some(b) = teeth::DROP_BLOCK.get() {
        if b < libra_block { per_column[b].clear() } else { libra.clear() }
    }
    let claims: Vec<(Vec<Ext5>, Ext5)> = per_column
        .into_iter()
        .enumerate()
        .flat_map(|(pos, cs)| cs.into_iter().map(move |(z, v)| (layout.point(pos, &z), v)))
        .chain(libra.into_iter().map(|(z, v)| (layout.point(libra_block, &z), v)))
        .collect();
    let anchor = claims.is_empty().then(|| layout.point(libra_block, &vec![Ext5::ZERO; layout.blocks[libra_block].0]));
    (claims, anchor)
}

/// The blinded columns `C_hat` of every table: committed columns are their blocks of the batch,
/// the others are `C_hat(x, 0, 0) = raw(x)` and zero on the three blinding
/// copies.
struct ColumnHats<'a> {
    batch: &'a [Fp],
    layout: &'a BatchLayout,
    /// Per table and column, the committed column's block.
    col_block: &'a [Vec<Option<usize>>],
    raw: &'a [Vec<Vec<Fp>>],
}

impl ColumnHats<'_> {
    /// The `4 rows` cells of committed column `ci` of table `ti`.
    fn committed(&self, ti: usize, ci: usize) -> Option<&[Fp]> {
        Some(&self.batch[self.layout.range(self.col_block[ti][ci]?)])
    }

    /// `C_hat[i]` for `i < 4 rows`.
    fn get(&self, ti: usize, ci: usize, i: usize) -> Fp {
        match self.committed(ti, ci) {
            Some(hat) => hat[i],
            None => self.raw[ti][ci].get(i).copied().unwrap_or(Fp::ZERO),
        }
    }

    /// `C_hat` as a sumcheck table, read in place.
    fn table(&self, ti: usize, ci: usize) -> SumTable<'_> {
        let len = 4 * self.raw[ti][ci].len();
        SumTable::plain(Cells::Base { vals: self.committed(ti, ci).unwrap_or(&self.raw[ti][ci]), len })
    }
}

fn pad_point(mut pt: Vec<Ext5>, target_vars: usize) -> Vec<Ext5> {
    assert!(pt.len() <= target_vars, "padding never drops coordinates");
    pt.resize(target_vars, Ext5::ZERO);
    pt
}

/// `(ell, d_zk)`: the width of the power mask that covers a round of degree `raw_deg`, and the
/// masked round degree `2^ell - 1`.
fn zk_degree_params(raw_deg: usize) -> (usize, usize) {
    let (ell, d_zk) = power_mask_degree(raw_deg);
    assert!(ell <= LIMB_SLOT_VARS);
    (ell, d_zk)
}

/// The Libra mask bank and the next unused slot.
struct LibraPool {
    bank: LimbMaskBank,
    cursor: usize,
}

impl LibraPool {
    fn new(total_rounds: usize, rng: &mut XofRng) -> Self {
        Self { bank: LimbMaskBank::sample(total_rounds, rng), cursor: 0 }
    }
}

/// The WHIR claim on the Libra commitment that opens `g_slot(r_i)` and nothing else.
///
/// The committed stack is `M(u, s, l) = limbs[l][16 s + u]`, with the 3 column bits `l` padded to
/// 8 columns (columns `5..8` are zero). At [`limb_mask_opening_point`], `M~ = c * g_slot(r_i)`.
/// Opening each limb separately at its own stacked point would reveal the 5 values
/// `limbs[l]~(pt_u(r_i)) in E`, i.e. 25 `F_p` equations on the mask where Libra reveals 5; for
/// `2^ell <= 4` they determine every limb polynomial of the slot and hence `g_slot`.
fn libra_claim(slot: usize, slot_vars: usize, r_i: Ext5, ell: usize, g_ri: Ext5, whir_vars: usize) -> (Vec<Ext5>, Ext5) {
    let (pt, c) = limb_mask_opening_point(slot_vars, slot, r_i, ell);
    (pad_point(pt, whir_vars), g_ri * c)
}

/// `sum_l X^l limb_vals[l]`: the `E` value whose 5 base-field limb columns evaluate to `limb_vals`.
fn combine_ext5_limbs(limb_vals: &[Ext5; 5]) -> Ext5 {
    let mut total = Ext5::ZERO;
    for (limb, &v) in limb_vals.iter().enumerate() {
        let mut basis = [Fp::ZERO; 5];
        basis[limb] = Fp::ONE;
        total += v * Ext5(basis);
    }
    total
}

/// After the bus weights: `rho`, `eps` and the eval weights `W` of every eval table and group,
/// with check `c` weighted by `eps^(c + 1)`. Draws nothing when there are no eval checks.
fn eval_channel_weights(desc: &crate::ir::PiopDescriptor, cols: &[Vec<Vec<Fp>>], plan: &Schedule, t: &mut Transcript) -> Vec<Vec<Vec<Ext5>>> {
    if plan.evals.is_empty() {
        return Vec::new();
    }
    let rho = t.challenge_ext();
    let cw = protocol::powers(t.challenge_ext(), desc.eval_checks().len() + 1).split_off(1);
    protocol::eval_weights(desc, cols, &plan.evals, rho, &cw)
}

fn eval_line(
    lo: &[Ext5],
    step: &[Ext5],
    degree: usize,
    f: impl Fn(&[Ext5]) -> Ext5,
    out: &mut [Ext5],
    work: &mut [Ext5],
) {
    let k = lo.len();
    for x in 0..=degree {
        for c in 0..k {
            work[x * k + c] = if x == 0 { lo[c] } else { work[(x - 1) * k + c] + step[c] };
        }
    }
    for x in 0..=degree {
        if x != 1 {
            out[x] += f(&work[x * k..(x + 1) * k]);
        }
    }
}

/// The cells of a sumcheck table. Borrowed cells are read in place and lifted to `E` pair by
/// pair; the first fold replaces them with owned `E` cells of half the length.
enum Cells<'a> {
    /// `vals` then zeros up to `len`.
    Base { vals: &'a [Fp], len: usize },
    /// `E` cells stored as their 5 base-field limbs, limb `l` of cell `i` at `stack[starts[l] + i]`.
    Limbs { stack: &'a [Fp], starts: [usize; 5], len: usize },
    Owned(Vec<Ext5>),
}

impl Cells<'_> {
    fn len(&self) -> usize {
        match self {
            Cells::Base { len, .. } => *len,
            Cells::Limbs { len, .. } => *len,
            Cells::Owned(v) => v.len(),
        }
    }

    /// `(c[i], c[i+1] - c[i])`.
    #[inline]
    fn pair(&self, i: usize) -> (Ext5, Ext5) {
        match self {
            Cells::Base { vals, .. } => {
                let lo = vals.get(i).copied().unwrap_or(Fp::ZERO);
                let hi = vals.get(i + 1).copied().unwrap_or(Fp::ZERO);
                (Ext5::from_base(lo), Ext5::from_base(hi - lo))
            }
            Cells::Limbs { .. } => {
                let (lo, hi) = (self.at(i), self.at(i + 1));
                (lo, hi - lo)
            }
            Cells::Owned(v) => (v[i], v[i + 1] - v[i]),
        }
    }

    #[inline]
    fn at(&self, i: usize) -> Ext5 {
        match self {
            Cells::Base { vals, .. } => Ext5::from_base(vals.get(i).copied().unwrap_or(Fp::ZERO)),
            Cells::Limbs { stack, starts, len } => {
                debug_assert!(i < *len, "a limb read past its block would read the next block");
                Ext5(starts.map(|s| stack[s + i]))
            }
            Cells::Owned(v) => v[i],
        }
    }

    fn fold(&self, r: Ext5) -> Vec<Ext5> {
        match self {
            Cells::Base { vals, len } => {
                let at = |i: usize| vals.get(i).copied().unwrap_or(Fp::ZERO);
                dsig_field::par::map_range(len / 2, 1 << 13, |j| {
                    let (lo, hi) = (at(2 * j), at(2 * j + 1));
                    if lo == hi { Ext5::from_base(lo) } else { r * (hi - lo) + lo }
                })
            }
            Cells::Limbs { len, .. } => dsig_field::par::map_range(len / 2, 1 << 13, |j| {
                let (lo, hi) = (self.at(2 * j), self.at(2 * j + 1));
                if lo == hi { lo } else { lo + r * (hi - lo) }
            }),
            Cells::Owned(v) => poly::fold(v, r),
        }
    }
}

/// A sumcheck table, possibly a table of `2^n_t` rows lifted to `2^n_max` rows by replication.
///
/// The logical table has index `(z * hi + h) * lo + x` (`x < lo` lowest) and its value there is
/// `cells[z * lo + x]`: it does not depend on `h < hi`. Rounds bind the lowest variable first, so
/// the `x` rounds fold `cells`, the `h` rounds see equal pairs (a zero step, and folding leaves the
/// values alone), and once `lo = hi = 1` the cells are the logical table. A table that is not
/// lifted has `hi = 1` and `lo` its length.
struct SumTable<'a> {
    cells: Cells<'a>,
    lo: usize,
    hi: usize,
}

impl<'a> SumTable<'a> {
    fn plain(cells: Cells<'a>) -> Self {
        let lo = cells.len();
        Self { cells, lo, hi: 1 }
    }

    /// `cells` laid out as `z * rows + x`, replicated `rep` times along the variables between `x`
    /// and `z`.
    fn lifted(cells: Cells<'a>, rows: usize, rep: usize) -> Self {
        assert!(rows.is_power_of_two() && rep.is_power_of_two() && cells.len() % rows == 0);
        Self { cells, lo: rows, hi: rep }
    }

    fn len(&self) -> usize {
        self.cells.len() * self.hi
    }

    /// `(T[2j], T[2j+1] - T[2j])` of the logical table.
    #[inline]
    fn pair(&self, j: usize) -> (Ext5, Ext5) {
        let l = 2 * j;
        if self.hi == 1 {
            self.cells.pair(l)
        } else if self.lo >= 2 {
            // `lo` and `hi` are powers of two: `z = l / (hi lo)`, `x = l % lo`.
            let (lo_bits, hi_bits) = (self.lo.trailing_zeros(), self.hi.trailing_zeros());
            self.cells.pair(((l >> (lo_bits + hi_bits)) << lo_bits) | (l & (self.lo - 1)))
        } else {
            (self.cells.at(l >> self.hi.trailing_zeros()), Ext5::ZERO)
        }
    }

    /// Bind the lowest variable to `r`.
    fn fold(&mut self, r: Ext5) {
        if self.lo >= 2 || self.hi == 1 {
            self.cells = Cells::Owned(self.cells.fold(r));
            self.lo = (self.lo / 2).max(1);
        } else {
            self.hi /= 2;
        }
    }

    /// The value once every variable is bound.
    fn last(&self) -> Ext5 {
        assert_eq!(self.len(), 1);
        self.cells.at(0)
    }
}

/// Run a Libra-masked `m`-round sumcheck on `sum_x f(T_0(x), ..., T_{k-1}(x)) = 0`, pushing one
/// [`libra_claim`] per round onto `libra_claims`.
fn prove_masked_sumcheck(
    mut tables: Vec<SumTable<'_>>,
    raw_deg: usize,
    f: impl Fn(&[Ext5], &[Ext5], usize, &mut [Ext5], &mut [Ext5]) + Sync,
    pool: &mut LibraPool,
    whir_vars: usize,
    libra_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut Transcript,
) -> (Vec<Ext5>, Vec<Ext5>, MaskedSumcheckProof) {
    let (ell, d_zk) = zk_degree_params(raw_deg);
    let m = tables[0].len().trailing_zeros() as usize;
    assert!(m >= 1 && tables.iter().all(|tab| tab.len() == 1 << m));
    let start_slot = pool.cursor;
    pool.cursor += m;

    let mask = pool.bank.view(start_slot, m, ell);
    let mask_sum = libra::mask_sum(&mask);
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[mask_sum]);
    let rho_mask = t.challenge_ext();

    let k = tables.len();
    let mut point = Vec::with_capacity(m);
    let mut round_msgs = Vec::with_capacity(m);
    let mut mask_evals = Vec::with_capacity(m);
    let mut libra = LibraRounds::new(&mask);
    let mut f_claim = Ext5::ZERO;

    for i in 0..m {
        let line = |lo: &[Ext5], step: &[Ext5], out: &mut [Ext5], work: &mut [Ext5]| f(lo, step, raw_deg, out, work);
        let gather = |j: usize, lo: &mut [Ext5], step: &mut [Ext5]| {
            for (c, tab) in tables.iter().enumerate() {
                (lo[c], step[c]) = tab.pair(j);
            }
        };
        let mut f_evals = line_round_evals_by(1 << (m - 1 - i), k, raw_deg, (raw_deg + 1) * (k + 1), &gather, &line);
        f_evals.resize(d_zk + 1, Ext5::ZERO);
        f_evals[1] = f_claim - f_evals[0];
        for x in raw_deg + 1..=d_zk {
            f_evals[x] = poly::interpolate_at(&f_evals[..=raw_deg], Ext5::from_u64(x as u64));
        }

        let mut msg = encode_round_evals(&f_evals);
        libra.mask_message(&mask, rho_mask, &mut msg);
        t.absorb_ext(b"dsig-piop/zk/sc-round", &msg);
        let r_i = t.challenge_ext();
        f_claim = poly::interpolate_at(&f_evals[..=raw_deg], r_i);
        for tab in &mut tables {
            tab.fold(r_i);
        }
        let gi_ri = libra.bind(&mask, r_i);
        libra_claims.push(libra_claim(start_slot + i, pool.bank.slot_vars, r_i, ell, gi_ri, whir_vars));
        mask_evals.push(gi_ri);
        point.push(r_i);
        round_msgs.push(msg);
    }
    t.absorb_ext(b"dsig-piop/zk/libra-evals", &mask_evals);

    (point, tables.iter().map(SumTable::last).collect(), MaskedSumcheckProof { mask_sum, rounds: round_msgs, mask_evals })
}

/// Replay a Libra-masked sumcheck on the verifier side, returning `(point, reduced_F)`. The
/// verifier derives each round's [`libra_claim`] from the sent `g_i(r_i)` and its own `r_i`.
fn replay_masked_sumcheck(
    rounds: usize,
    raw_deg: usize,
    sc: &MaskedSumcheckProof,
    slot_start: &mut usize,
    slot_vars: usize,
    whir_vars: usize,
    libra_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Ext5), ZkVerifyError> {
    let (ell, d_zk) = zk_degree_params(raw_deg);
    if sc.rounds.len() != rounds || sc.mask_evals.len() != rounds {
        return Err(ZkVerifyError::Shape);
    }
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[sc.mask_sum]);
    let rho_mask = t.challenge_ext();
    let mut claim = rho_mask * sc.mask_sum;
    let mut point = Vec::with_capacity(rounds);
    for msg in &sc.rounds {
        if msg.len() != d_zk {
            return Err(ZkVerifyError::Shape);
        }
        t.absorb_ext(b"dsig-piop/zk/sc-round", msg);
        let mut evals = Vec::with_capacity(d_zk + 1);
        evals.push(msg[0]);
        evals.push(claim - msg[0]);
        evals.extend_from_slice(&msg[1..]);
        let r_i = t.challenge_ext();
        claim = poly::interpolate_at(&evals, r_i);
        point.push(r_i);
    }
    for (&r_i, &g_ri) in point.iter().zip(&sc.mask_evals) {
        libra_claims.push(libra_claim(*slot_start, slot_vars, r_i, ell, g_ri, whir_vars));
        *slot_start += 1;
    }
    t.absorb_ext(b"dsig-piop/zk/libra-evals", &sc.mask_evals);
    Ok((point, libra::unmask(claim, rho_mask, &sc.mask_evals)))
}

/// Produce a hiding-mode proof using fresh OS entropy (`XofRng::from_os()`).
pub fn prove_zk_os(
    witness: &Witness,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG entropy");
    prove_zk(witness, &mut rng, t)
}

/// Produce a hiding-mode proof (`Libra` + column blinding + hiding `dsig-whir`) for `witness`.
pub fn prove_zk(
    witness: &Witness,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    witness.check()?;
    let desc = witness.descriptor();
    let raw_cols = witness.columns();
    let plan = Schedule::new(desc);
    protocol::bind_statement(desc, raw_cols, &[], t);
    memstat::phase("zk/before-prove");

    // Count total sumcheck rounds across all phases to size `LibraPool`.
    let zc_rounds: usize = plan.zerochecks.iter().map(|zc| desc.tables()[zc.table].log_rows() + 2).sum();
    let inv_rounds: usize = plan.gkrs.iter().map(|g| desc.tables()[g.table].log_rows() + 2).sum();
    let n_max = desc.tables().iter().map(|tb| tb.log_rows()).max().unwrap_or(1);
    let bus_rounds = if plan.gkrs.is_empty() && plan.evals.is_empty() { 0 } else { n_max + 2 };
    let total_sc_rounds = zc_rounds + inv_rounds + bus_rounds;

    // 1. One batched table holds every committed column `C_hat` and the Libra masks, one block
    // each ([`BatchLayout`]). A committed column's block is its `4 rows` cells: the raw values on
    // `z_0 = z_1 = 0` and fresh blinding on the other three copies. A public or preprocessed
    // column is zero off `z_0 = z_1 = 0` and is read from `raw_cols` through [`ColumnHats`]. The
    // blinding is drawn table by table and column by column, then the Libra masks, then the
    // commitment's own.
    let (layout, col_block) = BatchLayout::for_descriptor(desc, total_sc_rounds);
    let mut batch = vec![Fp::ZERO; 1 << layout.vars];
    for (ti, blocks) in col_block.iter().enumerate() {
        let rows = desc.tables()[ti].rows();
        for (ci, b) in blocks.iter().enumerate() {
            if let Some(b) = *b {
                let hat = &mut batch[layout.range(b)];
                hat[..rows].copy_from_slice(&raw_cols[ti][ci]);
                for slot in &mut hat[rows..] {
                    *slot = rng.fp();
                }
            }
        }
    }
    memstat::phase("zk/blind-columns");

    let mut pool = LibraPool::new(total_sc_rounds, rng);
    let libra_block = layout.blocks.len() - 1;
    let libra_wvars = layout.blocks[libra_block].0;
    {
        let block = &mut batch[layout.range(libra_block)];
        let limb_len = pool.bank.limbs[0].len();
        assert_eq!(limb_len << column_vars(5), block.len(), "Libra block width");
        for (l, limb) in pool.bank.limbs.iter().enumerate() {
            block[l * limb_len..(l + 1) * limb_len].copy_from_slice(limb);
        }
    }
    let psi_lay = psi_layout(desc, &plan);
    let whir_plan = whir_plan(layout.vars, psi_lay.as_ref().map(|l| l.vars)).map_err(|vars| WitnessError::NoSchedule { vars })?;
    let batch_params = whir_plan.batch();
    #[cfg(test)]
    let tampered = teeth::TAMPER_BLOCK.get().map(|b| {
        let mut copy = batch.clone();
        copy[layout.range(b).start] += Fp::ONE;
        copy
    });
    #[cfg(test)]
    let committed: &[Fp] = tampered.as_deref().unwrap_or(&batch);
    #[cfg(not(test))]
    let committed: &[Fp] = &batch;
    let (batch_commit, batch_state) = dsig_whir::commit(&batch_params, committed, rng);
    t.absorb(b"dsig-piop/zk/batch-commit", &batch_commit.to_bytes());
    let hats = ColumnHats { batch: &batch, layout: &layout, col_block: &col_block, raw: raw_cols };
    memstat::phase("zk/commit-batch");

    // 2. Draw channel challenges `(alpha, beta)` and commit Round-2 blinded `psi` inverses if buses exist.
    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));

    // `psi`: for each `g` in `plan.gkrs` and each of its terms, an `E` table of `4 rows_g` cells,
    // committed as its 5 base-field limb columns. Every limb column is one block of the `psi`
    // commitment at its own table's size ([`psi_layout`]), packed largest first like the batch.
    let total_terms: usize = plan.gkrs.iter().map(|g| g.terms.len()).sum();
    let mut psi_stack: Vec<Fp> = Vec::new();

    let psi_bundle = if let Some(lay) = &psi_lay {
        psi_stack = vec![Fp::ZERO; 1 << lay.vars];
        let mut col = 0usize;
        for g in &plan.gkrs {
            let rows = desc.tables()[g.table].rows();
            let tc = &raw_cols[g.table];
            for &(b, k) in &g.terms {
                let term = &desc.buses()[b].terms()[k];
                let mut psi = vec![Ext5::ZERO; 4 * rows];
                for x in 0..rows {
                    let (_, den) = protocol::leaf_base(term, alpha, &bpows, |c| tc[c][x]);
                    psi[x] = den;
                }
                batch_inverse(&mut psi[..rows]);
                for slot in &mut psi[rows..] {
                    *slot = rng.ext5();
                }
                for limb in 0..5 {
                    let block = &mut psi_stack[lay.range(col + limb)];
                    for (cell, val) in block.iter_mut().zip(&psi) {
                        *cell = val.0[limb];
                    }
                }
                col += 5;
            }
        }
        let params = whir_plan.psi().expect("a psi layout has psi parameters");
        #[cfg(test)]
        let tampered = teeth::TAMPER_PSI_BLOCK.get().map(|b| {
            let mut copy = psi_stack.clone();
            copy[lay.range(b).start] += Fp::ONE;
            copy
        });
        #[cfg(test)]
        let committed: &[Fp] = tampered.as_deref().unwrap_or(&psi_stack);
        #[cfg(not(test))]
        let committed: &[Fp] = &psi_stack;
        let (comm, state) = dsig_whir::commit(&params, committed, rng);
        t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
        Some((comm, params, state))
    } else {
        None
    };
    memstat::phase("zk/commit-psi");
    // Term `j`'s `psi`, read from its five limb blocks of the `psi` commitment.
    let psi_cells = |j: usize| {
        let lay = psi_lay.as_ref().expect("a bus term has a psi block");
        Cells::Limbs { stack: &psi_stack, starts: core::array::from_fn(|l| lay.range(5 * j + l).start), len: 1 << lay.blocks[5 * j].0 }
    };

    let mut per_column_claims: Vec<Vec<(Vec<Ext5>, Ext5)>> = vec![Vec::new(); layout.blocks.len() - 1];
    let mut libra_whir_claims: Vec<(Vec<Ext5>, Ext5)> = Vec::new();
    let mut psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)> = Vec::new();


    // 3. Zerocheck sumchecks on `(x, z_0, z_1)`.
    let mut zerochecks = Vec::with_capacity(plan.zerochecks.len());
    for zc in &plan.zerochecks {
        let table = &desc.tables()[zc.table];
        let m = table.log_rows() + 2;
        let gpows = protocol::powers(t.challenge_ext(), zc.gates.len());
        let tau = t.challenge_exts(m);
        let slot = protocol::slots(table, &zc.refs);
        let rows = table.rows();
        let ones = vec![Fp::ONE; rows];
        let mut tables = vec![SumTable::plain(Cells::Owned(poly::eq_table(&tau))), SumTable::plain(Cells::Base { vals: &ones, len: 4 * rows })];
        tables.extend(zc.refs.iter().map(|&c| hats.table(zc.table, c)));
        let raw_deg = zc.degree + 1; // +1 for `mask_z01` (degree 2 in `(z_0, z_1)`, individual degree 1 each!)
        let (point, finals, sc) = prove_masked_sumcheck(
            tables,
            raw_deg,
            |lo, step, degree, out, work| protocol::gate_line(desc, zc, &gpows, &slot, lo, step, degree, out, work),
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        let mut committed_evals = Vec::new();
        for (&c, &val) in zc.refs.iter().zip(&finals[2..]) {
            if table.columns()[c].kind() == ColumnKind::Committed {
                committed_evals.push(val);
                per_column_claims[col_block[zc.table][c].expect("committed")].push((point.to_vec(), val));
            }
        }
        t.absorb_ext(b"dsig-piop/zk/zc-evals", &committed_evals);
        zerochecks.push(TableRoundProof { sumcheck: sc, committed_evals });
    }
    memstat::phase("zk/zerochecks");

    // 4. Round-2 denominator-inverse checks & global cross-table fractional sumcheck.
    let mut inv_checks = Vec::with_capacity(plan.gkrs.len());
    let mut term_offset = 0usize;
    for g in &plan.gkrs {
        let table = &desc.tables()[g.table];
        let m = table.log_rows() + 2;
        let rows = table.rows();
        let ipows = protocol::powers(t.challenge_ext(), g.terms.len());
        let tau = t.challenge_exts(m);
        let slot = protocol::slots(table, &g.refs);

        let ones = vec![Fp::ONE; rows];
        let mut tables = vec![SumTable::plain(Cells::Owned(poly::eq_table(&tau))), SumTable::plain(Cells::Base { vals: &ones, len: 4 * rows })];
        tables.extend(g.refs.iter().map(|&c| hats.table(g.table, c)));
        let psi_start_in_tabs = tables.len();
        for ti_local in 0..g.terms.len() {
            tables.push(SumTable::plain(psi_cells(term_offset + ti_local)));
        }

        let raw_deg = 4;
        let (point, finals, sc) = prove_masked_sumcheck(
            tables,
            raw_deg,
            |lo, step, degree, out, work| {
                eval_line(
                    lo,
                    step,
                    degree,
                    |v| {
                        let mut s = Ext5::ZERO;
                        for (ti_local, &(b, k)) in g.terms.iter().enumerate() {
                            let term = &desc.buses()[b].terms()[k];
                            let (_, den) = protocol::leaf(term, alpha, &bpows, |c| v[2 + slot[c]]);
                            let psi_v = v[psi_start_in_tabs + ti_local];
                            s += ipows[ti_local] * (den * psi_v - Ext5::ONE);
                        }
                        v[0] * v[1] * s
                    },
                    out,
                    work,
                )
            },
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        let mut committed_evals = Vec::new();
        for (&c, &val) in g.refs.iter().zip(&finals[2..psi_start_in_tabs]) {
            if table.columns()[c].kind() == ColumnKind::Committed {
                committed_evals.push(val);
                per_column_claims[col_block[g.table][c].expect("committed")].push((point.to_vec(), val));
            }
        }
        t.absorb_ext(b"dsig-piop/zk/inv-col-evals", &committed_evals);

        // Record the 5 base-field limbs of each `psi` at `point` (padded with zeros to `n_max + 2`).
        let lay = psi_lay.as_ref().expect("a bus term has a psi block");
        let mut psi_limb_evals = Vec::with_capacity(5 * g.terms.len());
        for ti_local in 0..g.terms.len() {
            let col_base = 5 * (term_offset + ti_local);
            for limb in 0..5 {
                let col_idx = col_base + limb;
                let lv = poly::mle_eval_base(&psi_stack[lay.range(col_idx)], &point);
                psi_limb_evals.push(lv);
                psi_whir_claims.push((col_idx, lay.point(col_idx, &point), lv));
            }
        }
        t.absorb_ext(b"dsig-piop/zk/inv-psi-evals", &psi_limb_evals);
        inv_checks.push(InverseRoundProof { sumcheck: sc, committed_evals, psi_evals: psi_limb_evals });
        term_offset += g.terms.len();
    }
    memstat::phase("zk/inverse-checks");

    // Global cross-table fractional sumcheck over `{0,1}^(n_max + 2)`:
    // Place `z_0, z_1` in the TOP two variables `(n_max, n_max + 1)` and `x_0..x_{n_max-1}` in the
    // LOW `n_max` variables! Why? Because for a smaller table of `n_t <= n_max` row variables,
    // `C_hat(x_0..x_{n_t-1}, z_0, z_1)` simply ignores `x_{n_t}..x_{n_max-1}` (replicated `2^(n_max - n_t)`
    // times along `x_{n_t..n_max}`), so at `(r_x[0..n_max], zeta_0, zeta_1)` its evaluation is
    // **EXACTLY `C_hat~(r_x[0..n_t], zeta_0, zeta_1)`**!!
    //
    // Eval checks join the same sum: after `rho` and `eps`, each group `g` on table `t` adds
    // `mask_z01 * value_g * W_g` (`W_g` zero off `z_0 = z_1 = 0`), whose sum over the hypercube is
    // `sum_rows W_g value_g`. The check weights are `eps, eps^2, ..`, so no eval check can cancel
    // a bus (whose weights are `1, l, l^2, ..`).
    let channel_check = if !plan.gkrs.is_empty() || !plan.evals.is_empty() {
        let lpows = if plan.gkrs.is_empty() { Vec::new() } else { protocol::powers(t.challenge_ext(), desc.buses().len()) };
        let eval_w = eval_channel_weights(desc, raw_cols, &plan, t);
        let max_rows = 1usize << n_max;
        let ones = vec![Fp::ONE; max_rows];

        // Build one lifted numerator table and one lifted `psi` table per term across all `gkrs`,
        // or even faster: sum `(b, k)` into a single degree-2 sum `mask_z01 * sum_j num_j * psi_j`!
        // Each term's numerator and `psi` stay at their own table's `4 rows_t` cells and are
        // lifted to `4 max_rows` by [`SumTable::lifted`].
        let mut nums: Vec<Vec<Fp>> = Vec::with_capacity(total_terms);
        let mut weights = Vec::with_capacity(total_terms);
        let mut lifts = Vec::with_capacity(total_terms);
        for g in &plan.gkrs {
            let table = &desc.tables()[g.table];
            let n_t = table.log_rows();
            let rows_t = table.rows();
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t) as u64).inverse());
            for &(b, k) in &g.terms {
                let term = &desc.buses()[b].terms()[k];
                weights.push(lpows[b] * inv_rep);
                nums.push((0..4 * rows_t).map(|i| term.numerator().eval(|c| hats.get(g.table, c, i))).collect());
                lifts.push((lifts.len(), rows_t, 1usize << (n_max - n_t)));
            }
        }
        // Eval groups: the value on all `4 rows_t` cells, `W` on the `rows_t` cells of `z = 0`.
        let mut eval_vals: Vec<(Vec<Fp>, usize, usize)> = Vec::new();
        let mut eval_ws: Vec<Vec<Ext5>> = Vec::new();
        for (et, ws) in plan.evals.iter().zip(eval_w) {
            let n_t = desc.tables()[et.table].log_rows();
            let rows_t = 1usize << n_t;
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t) as u64).inverse());
            for (g, mut wg) in et.groups.iter().zip(ws) {
                let value = protocol::eval_value(desc, g[0]);
                let vals: Vec<Fp> = (0..4 * rows_t).map(|i| value.eval(|c| hats.get(et.table, c, i))).collect();
                wg.resize(4 * rows_t, Ext5::ZERO);
                weights.push(inv_rep);
                eval_vals.push((vals, rows_t, 1usize << (n_max - n_t)));
                eval_ws.push(wg);
            }
        }
        let mut tables = vec![SumTable::plain(Cells::Base { vals: &ones, len: 4 * max_rows })];
        for (num, &(j, rows_t, rep)) in nums.iter().zip(&lifts) {
            tables.push(SumTable::lifted(Cells::Base { vals: num, len: num.len() }, rows_t, rep));
            tables.push(SumTable::lifted(psi_cells(j), rows_t, rep));
        }
        for ((vals, rows_t, rep), wg) in eval_vals.iter().zip(eval_ws) {
            tables.push(SumTable::lifted(Cells::Base { vals, len: vals.len() }, *rows_t, *rep));
            tables.push(SumTable::lifted(Cells::Owned(wg), *rows_t, *rep));
        }

        let raw_deg = 3; // `mask_z01 * num * psi`
        let (pt_bus, _, sc) = prove_masked_sumcheck(
            tables,
            raw_deg,
            |lo, step, degree, out, work| {
                eval_line(
                    lo,
                    step,
                    degree,
                    |v| {
                        let mut s = Ext5::ZERO;
                        for (idx, &w) in weights.iter().enumerate() {
                            s += w * v[1 + 2 * idx] * v[2 + 2 * idx];
                        }
                        v[0] * s
                    },
                    out,
                    work,
                )
            },
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        let zeta = &pt_bus[n_max..n_max + 2];
        let mut table_evals = Vec::with_capacity(plan.gkrs.len() + plan.evals.len());
        let mut t_off = 0usize;
        for g in &plan.gkrs {
            let lay = psi_lay.as_ref().expect("a bus term has a psi block");
            let table = &desc.tables()[g.table];
            let n_t = table.log_rows();
            let mut sub_pt = pt_bus[..n_t].to_vec();
            sub_pt.extend_from_slice(zeta);

            let mut comm_evals = Vec::new();
            for &c in &g.refs {
                if table.columns()[c].kind() == ColumnKind::Committed {
                    let val = poly::mle_eval_base(hats.committed(g.table, c).expect("committed"), &sub_pt);
                    comm_evals.push(val);
                    per_column_claims[col_block[g.table][c].expect("committed")].push((sub_pt.to_vec(), val));
                }
            }
            let mut psi_evals = Vec::with_capacity(5 * g.terms.len());
            for ti_local in 0..g.terms.len() {
                let col_base = 5 * (t_off + ti_local);
                for limb in 0..5 {
                    let col_idx = col_base + limb;
                    let lv = poly::mle_eval_base(&psi_stack[lay.range(col_idx)], &sub_pt);
                    psi_evals.push(lv);
                    psi_whir_claims.push((col_idx, lay.point(col_idx, &sub_pt), lv));
                }
            }
            t.absorb_ext(b"dsig-piop/zk/bus-col-evals", &comm_evals);
            t.absorb_ext(b"dsig-piop/zk/bus-psi-evals", &psi_evals);
            table_evals.push((comm_evals, psi_evals));
            t_off += g.terms.len();
        }
        for et in &plan.evals {
            let table = &desc.tables()[et.table];
            let mut sub_pt = pt_bus[..table.log_rows()].to_vec();
            sub_pt.extend_from_slice(zeta);
            let mut comm_evals = Vec::new();
            for &c in &et.refs {
                if table.columns()[c].kind() == ColumnKind::Committed {
                    let val = poly::mle_eval_base(hats.committed(et.table, c).expect("committed"), &sub_pt);
                    comm_evals.push(val);
                    per_column_claims[col_block[et.table][c].expect("committed")].push((sub_pt.to_vec(), val));
                }
            }
            t.absorb_ext(b"dsig-piop/zk/eval-col-evals", &comm_evals);
            table_evals.push((comm_evals, Vec::new()));
        }
        Some(GlobalChannelProof { sumcheck: sc, table_evals })
    } else {
        None
    };
    memstat::phase("zk/channel-check");

    // 5. Open the batched commitment and the `psi` commitment.
    let (mut batch_claims, anchor) = batched_claims(&layout, per_column_claims, libra_whir_claims);
    let anchor_eval = anchor.map(|z| {
        let v = Ext5::from_base(batch[layout.range(libra_block).start]);
        t.absorb_ext(b"dsig-piop/zk/anchor-eval", &[v]);
        batch_claims.push((z, v));
        v
    });
    drop(hats);
    drop(batch);
    drop(psi_stack);
    let (psi_commit, whir) = match (&whir_plan, psi_bundle) {
        (WhirPlan::Pair(pp), Some((comm, _, state))) => {
            let mut branch = t.clone();
            branch.absorb(b"dsig-piop/zk/open-pair", &[]);
            let pclaims = psi_claims(psi_whir_claims);
            let proof = dsig_whir::pair::open_pair(pp, batch_state, state, [&batch_claims, &pclaims], &mut branch).expect("WHIR pair open");
            (Some(comm), WhirOpenings::Pair(proof))
        }
        (WhirPlan::Pair(_), None) => unreachable!("a pair plan has a psi layout"),
        (WhirPlan::Separate { .. }, psi_bundle) => {
            let mut jobs = vec![(batch_params, Some(batch_state), batch_claims, None)];
            let psi_commit = match psi_bundle {
                Some((comm, params, state)) => {
                    jobs.push((params, Some(state), psi_claims(psi_whir_claims), None));
                    Some(comm)
                }
                None => None,
            };
            dsig_field::par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
                for (j, (params, state, claims, out)) in part.iter_mut().enumerate() {
                    let mut branch = t.clone();
                    branch.absorb(b"dsig-piop/zk/open-batch", &((off + j) as u64).to_le_bytes());
                    *out = Some(dsig_whir::open(params, state.take().unwrap(), claims, &mut branch).expect("WHIR open"));
                }
            });
            let mut opened = jobs.into_iter().map(|(_, _, _, proof)| proof.unwrap());
            let batch = opened.next().expect("batched opening");
            (psi_commit, WhirOpenings::Separate { batch, psi: opened.next() })
        }
    };
    memstat::phase("zk/whir-open");

    let proof = ZkPiopProof {
        batch_commit,
        psi_commit,
        zerochecks,
        inv_checks,
        channel_check,
        anchor_eval,
        whir,
    };
    if memstat::ENABLED {
        // The digest pins the proof bytes under a seeded `rng`, so a memory refactor that keeps
        // it is a no-op on the transcript and on every value the proof carries.
        let bytes = proof.to_bytes();
        let bytes_len = bytes.len();
        let digest: String = dsig_field::keccak::keccak256(&bytes).iter().map(|b| format!("{b:02x}")).collect();
        drop(bytes);
        memstat::phase("zk/serialize-for-digest");
        eprint!("{}memstat proof {} bytes keccak256 {digest}\n", memstat::report(), bytes_len);
    }
    Ok((proof, crate::oracle::Claims::new(desc).keccak))
}

/// Verify a hiding-mode proof (`Libra` + column blinding + hiding `dsig-whir`) against `public`,
/// returning any remaining `KeccakObligation`s. Crate-private: callers use [`verify_zk_closed`] or
/// [`verify_zk_open`], so the obligations cannot be dropped silently.
/// A claim the PIOP half of [`verify_zk`] leaves on committed column `column` of table `table`:
/// its blinded extension `C_hat` (`n_t + 2` variables) has `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkColumnClaim {
    pub table: usize,
    pub column: usize,
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// A claim on the Libra mask bank: the mask of `slot`, read as a polynomial of degree
/// `2^ell - 1` ([`limb_mask_opening_point`]), has `value` at `r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLibraClaim {
    pub slot: usize,
    pub ell: usize,
    pub r: Ext5,
    pub value: Ext5,
}

/// A claim on base-field limb `limb` of the blinded inverse `psi_hat` of bus term `term` (terms
/// numbered in `Schedule::gkrs` order): it has `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkPsiClaim {
    pub term: usize,
    pub limb: usize,
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// The claims of the PIOP half of [`verify_zk`], in the order it makes them; the WHIR openings
/// of step 5 are these, mapped onto the batch and `psi` layouts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZkClaims {
    pub columns: Vec<ZkColumnClaim>,
    pub libra: Vec<ZkLibraClaim>,
    pub psi: Vec<ZkPsiClaim>,
}

/// The PIOP half of [`verify_zk`] (steps 1-4: shape, transcript, the masked sumchecks and their
/// final checks) and the claims it leaves, **without the WHIR openings**: an `Ok` here does not
/// verify a proof. It exists for the differential KAT against the Lean model
/// (`Dsig.Piop.PiopZkVerifier`), whose claims are these.
#[doc(hidden)]
pub fn verify_zk_unopened(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<ZkClaims, ZkVerifyError> {
    verify_zk_piop(public, proof, t).map(|half| half.claims)
}

/// What [`verify_zk_piop`] hands to the openings: the claims mapped onto each commitment.
struct PiopHalf {
    claims: ZkClaims,
    layout: BatchLayout,
    whir_plan: WhirPlan,
    psi_params: Option<WhirParams>,
    per_column_claims: Vec<Vec<(Vec<Ext5>, Ext5)>>,
    libra_whir_claims: Vec<(Vec<Ext5>, Ext5)>,
    psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)>,
}

fn verify_zk(
    public: &PublicInputs,
    proof: &ZkPiopProof,
    t: &mut Transcript,
) -> Result<Vec<KeccakObligation>, ZkVerifyError> {
    let PiopHalf { claims: _, layout, whir_plan, psi_params, per_column_claims, libra_whir_claims, psi_whir_claims } =
        verify_zk_piop(public, proof, t)?;
    let batch_params = whir_plan.batch();

    // 5. Verify the batched opening and the `psi` opening.
    let (mut batch_claims, anchor) = batched_claims(&layout, per_column_claims, libra_whir_claims);
    match (anchor, proof.anchor_eval) {
        (None, None) => {}
        (Some(z), Some(v)) => {
            t.absorb_ext(b"dsig-piop/zk/anchor-eval", &[v]);
            batch_claims.push((z, v));
        }
        _ => return Err(ZkVerifyError::Shape),
    }
    match (&whir_plan, &proof.whir) {
        (WhirPlan::Pair(pp), WhirOpenings::Pair(wp)) => {
            let comm = proof.psi_commit.as_ref().ok_or(ZkVerifyError::Shape)?;
            let pclaims = psi_claims(psi_whir_claims);
            let mut branch = t.clone();
            branch.absorb(b"dsig-piop/zk/open-pair", &[]);
            dsig_whir::pair::verify_pair(pp, [&proof.batch_commit, comm], [&batch_claims, &pclaims], wp, &mut branch)
                .map_err(ZkVerifyError::Whir)?;
        }
        (WhirPlan::Separate { .. }, WhirOpenings::Separate { batch, psi }) => {
            if psi.is_some() != psi_params.is_some() {
                return Err(ZkVerifyError::Shape);
            }
            let mut jobs = vec![(batch_params, &proof.batch_commit, batch_claims, batch)];
            if let (Some(params), Some(comm), Some(wp)) = (&psi_params, &proof.psi_commit, psi) {
                jobs.push((params.clone(), comm, psi_claims(psi_whir_claims), wp));
            }
            let checks = dsig_field::par::map_range(jobs.len(), 1, |j| {
                let (params, comm, claims, wp) = &jobs[j];
                let mut branch = t.clone();
                branch.absorb(b"dsig-piop/zk/open-batch", &(j as u64).to_le_bytes());
                dsig_whir::verify(params, comm, claims, wp, &mut branch).map_err(ZkVerifyError::Whir)
            });
            for check in checks {
                check?;
            }
        }
        _ => return Err(ZkVerifyError::Shape),
    }

    Ok(crate::oracle::Claims::new(public.descriptor()).keccak)
}

/// The Libra claims of one replayed masked sumcheck: slot `slot0 + i` at round `i`'s challenge.
fn record_libra(claims: &mut ZkClaims, slot0: usize, raw_deg: usize, point: &[Ext5], mask_evals: &[Ext5]) {
    let ell = zk_degree_params(raw_deg).0;
    for (i, (&r, &value)) in point.iter().zip(mask_evals).enumerate() {
        claims.libra.push(ZkLibraClaim { slot: slot0 + i, ell, r, value });
    }
}

fn verify_zk_piop(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<PiopHalf, ZkVerifyError> {
    public.check_except(&[]).map_err(ZkVerifyError::PublicInputs)?;
    let desc = public.descriptor();
    let pub_cols = public.columns();
    let plan = Schedule::new(desc);
    protocol::bind_statement(desc, pub_cols, &[], t);

    if proof.zerochecks.len() != plan.zerochecks.len()
        || proof.inv_checks.len() != plan.gkrs.len()
        || proof.channel_check.is_some() != (!plan.gkrs.is_empty() || !plan.evals.is_empty())
        || proof.psi_commit.is_some() != psi_layout(desc, &plan).is_some()
    {
        return Err(ZkVerifyError::Shape);
    }

    let zc_rounds: usize = plan.zerochecks.iter().map(|zc| desc.tables()[zc.table].log_rows() + 2).sum();
    let inv_rounds: usize = plan.gkrs.iter().map(|g| desc.tables()[g.table].log_rows() + 2).sum();
    let n_max = desc.tables().iter().map(|tb| tb.log_rows()).max().unwrap_or(1);
    let bus_rounds = if plan.gkrs.is_empty() && plan.evals.is_empty() { 0 } else { n_max + 2 };
    let total_sc_rounds = zc_rounds + inv_rounds + bus_rounds;
    let slot_vars = total_sc_rounds.max(1).next_power_of_two().trailing_zeros() as usize;
    let (layout, col_block) = BatchLayout::for_descriptor(desc, total_sc_rounds);
    let libra_block = layout.blocks.len() - 1;
    let libra_wvars = layout.blocks[libra_block].0;
    let psi_lay = psi_layout(desc, &plan);
    let whir_plan = whir_plan(layout.vars, psi_lay.as_ref().map(|l| l.vars)).map_err(|_| ZkVerifyError::Shape)?;
    t.absorb(b"dsig-piop/zk/batch-commit", &proof.batch_commit.to_bytes());

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));

    let psi_info = match psi_lay {
        Some(lay) => {
            let params = whir_plan.psi().ok_or(ZkVerifyError::Shape)?;
            let comm = proof.psi_commit.as_ref().ok_or(ZkVerifyError::Shape)?;
            t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
            Some((params, lay))
        }
        None => None,
    };

    let mut per_column_claims: Vec<Vec<(Vec<Ext5>, Ext5)>> = vec![Vec::new(); layout.blocks.len() - 1];
    let mut libra_whir_claims: Vec<(Vec<Ext5>, Ext5)> = Vec::new();
    let mut psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)> = Vec::new();
    let mut slot_cursor = 0usize;
    let mut claims = ZkClaims::default();

    let eval_col_ext = |ti: usize,
                        c: usize,
                        pt: &[Ext5],
                        sent_iter: &mut core::slice::Iter<'_, Ext5>,
                        per_column_claims: &mut [Vec<(Vec<Ext5>, Ext5)>],
                        claims: &mut ZkClaims|
     -> Result<Ext5, ZkVerifyError> {
        let table = &desc.tables()[ti];
        let n_t = table.log_rows();
        let z01_scale = (Ext5::ONE - pt[n_t]) * (Ext5::ONE - pt[n_t + 1]);
        Ok(match table.columns()[c].kind() {
            ColumnKind::Committed => {
                let val = *sent_iter.next().ok_or(ZkVerifyError::Shape)?;
                per_column_claims[col_block[ti][c].ok_or(ZkVerifyError::Shape)?].push((pt.to_vec(), val));
                claims.columns.push(ZkColumnClaim { table: ti, column: c, point: pt.to_vec(), value: val });
                val
            }
            ColumnKind::Public => z01_scale * poly::mle_eval_base(&pub_cols[ti][c], &pt[..n_t]),
            ColumnKind::Preprocessed => z01_scale * table.preprocessed_eval(c, &pt[..n_t]).unwrap(),
        })
    };

    // 3. Replay zerochecks.
    for (zc, zp) in plan.zerochecks.iter().zip(&proof.zerochecks) {
        let table = &desc.tables()[zc.table];
        let n_t = table.log_rows();
        let m = n_t + 2;
        let gpows = protocol::powers(t.challenge_ext(), zc.gates.len());
        let tau = t.challenge_exts(m);
        let raw_deg = zc.degree + 1;
        let slot0 = slot_cursor;
        let (point, reduced_f) = replay_masked_sumcheck(
            m,
            raw_deg,
            &zp.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &point, &zp.sumcheck.mask_evals);
        let n_comm_refs = zc.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
        if zp.committed_evals.len() != n_comm_refs {
            return Err(ZkVerifyError::Shape);
        }
        let mut sent_iter = zp.committed_evals.iter();
        let mut vals = Vec::with_capacity(zc.refs.len());
        for &c in &zc.refs {
            vals.push(eval_col_ext(zc.table, c, &point, &mut sent_iter, &mut per_column_claims, &mut claims)?);
        }
        t.absorb_ext(b"dsig-piop/zk/zc-evals", &zp.committed_evals);

        let slot = protocol::slots(table, &zc.refs);
        let mask_val = (Ext5::ONE - point[n_t]) * (Ext5::ONE - point[n_t + 1]);
        let g = protocol::gate_combination(desc, &zc.gates, &gpows, |c| vals[slot[c]]);
        if reduced_f != poly::eq_eval(&tau, &point) * mask_val * g {
            return Err(ZkVerifyError::Zerocheck { table: table.name().into() });
        }
    }

    // 4. Replay inverse checks & global channel check.
    let mut term_offset = 0usize;
    for (g, ic) in plan.gkrs.iter().zip(&proof.inv_checks) {
        let table = &desc.tables()[g.table];
        let n_t = table.log_rows();
        let m = n_t + 2;
        let ipows = protocol::powers(t.challenge_ext(), g.terms.len());
        let tau = t.challenge_exts(m);
        let raw_deg = 4;
        let slot0 = slot_cursor;
        let (point, reduced_f) = replay_masked_sumcheck(
            m,
            raw_deg,
            &ic.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &point, &ic.sumcheck.mask_evals);
        let n_comm_refs = g.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
        if ic.committed_evals.len() != n_comm_refs || ic.psi_evals.len() != 5 * g.terms.len() {
            return Err(ZkVerifyError::Shape);
        }
        let mut sent_iter = ic.committed_evals.iter();
        let mut vals = Vec::with_capacity(g.refs.len());
        for &c in &g.refs {
            vals.push(eval_col_ext(g.table, c, &point, &mut sent_iter, &mut per_column_claims, &mut claims)?);
        }
        t.absorb_ext(b"dsig-piop/zk/inv-col-evals", &ic.committed_evals);
        t.absorb_ext(b"dsig-piop/zk/inv-psi-evals", &ic.psi_evals);

        let (_, lay) = psi_info.as_ref().ok_or(ZkVerifyError::Shape)?;
        let mut psi_combined = Vec::with_capacity(g.terms.len());
        for ti_local in 0..g.terms.len() {
            let col_base = 5 * (term_offset + ti_local);
            let mut lv = [Ext5::ZERO; 5];
            for limb in 0..5 {
                let v = ic.psi_evals[5 * ti_local + limb];
                lv[limb] = v;
                psi_whir_claims.push((col_base + limb, lay.point(col_base + limb, &point), v));
                claims.psi.push(ZkPsiClaim { term: term_offset + ti_local, limb, point: point.clone(), value: v });
            }
            psi_combined.push(combine_ext5_limbs(&lv));
        }

        let slot = protocol::slots(table, &g.refs);
        let mask_val = (Ext5::ONE - point[n_t]) * (Ext5::ONE - point[n_t + 1]);
        let mut sum_terms = Ext5::ZERO;
        for (ti_local, &(b, k)) in g.terms.iter().enumerate() {
            let term = &desc.buses()[b].terms()[k];
            let (_, den) = protocol::leaf(term, alpha, &bpows, |c| vals[slot[c]]);
            sum_terms += ipows[ti_local] * (den * psi_combined[ti_local] - Ext5::ONE);
        }
        if reduced_f != poly::eq_eval(&tau, &point) * mask_val * sum_terms {
            return Err(ZkVerifyError::InverseCheck { table: table.name().into() });
        }
        term_offset += g.terms.len();
    }

    if let Some(cc) = &proof.channel_check {
        let lpows = if plan.gkrs.is_empty() { Vec::new() } else { protocol::powers(t.challenge_ext(), desc.buses().len()) };
        let eval_w = eval_channel_weights(desc, pub_cols, &plan, t);
        let m_bus = n_max + 2;
        let raw_deg = 3;
        if cc.table_evals.len() != plan.gkrs.len() + plan.evals.len() {
            return Err(ZkVerifyError::Shape);
        }
        let slot0 = slot_cursor;
        let (pt_bus, reduced_f) = replay_masked_sumcheck(
            m_bus,
            raw_deg,
            &cc.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &pt_bus, &cc.sumcheck.mask_evals);
        let zeta = &pt_bus[n_max..n_max + 2];
        let mask_val = (Ext5::ONE - zeta[0]) * (Ext5::ONE - zeta[1]);

        let mut expected_sum = Ext5::ZERO;
        let mut t_off = 0usize;
        for (g, (comm_evals, psi_evals)) in plan.gkrs.iter().zip(&cc.table_evals) {
            let (_, lay) = psi_info.as_ref().ok_or(ZkVerifyError::Shape)?;
            let table = &desc.tables()[g.table];
            let n_t = table.log_rows();
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t) as u64).inverse());
            let mut sub_pt = pt_bus[..n_t].to_vec();
            sub_pt.extend_from_slice(zeta);

            let n_comm_refs = g.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
            if comm_evals.len() != n_comm_refs || psi_evals.len() != 5 * g.terms.len() {
                return Err(ZkVerifyError::Shape);
            }
            let mut sent_iter = comm_evals.iter();
            let mut vals = Vec::with_capacity(g.refs.len());
            for &c in &g.refs {
                vals.push(eval_col_ext(g.table, c, &sub_pt, &mut sent_iter, &mut per_column_claims, &mut claims)?);
            }
            t.absorb_ext(b"dsig-piop/zk/bus-col-evals", comm_evals);
            t.absorb_ext(b"dsig-piop/zk/bus-psi-evals", psi_evals);

            let slot = protocol::slots(table, &g.refs);
            for (ti_local, &(b, k)) in g.terms.iter().enumerate() {
                let col_base = 5 * (t_off + ti_local);
                let mut lv = [Ext5::ZERO; 5];
                for limb in 0..5 {
                    let v = psi_evals[5 * ti_local + limb];
                    lv[limb] = v;
                    psi_whir_claims.push((col_base + limb, lay.point(col_base + limb, &sub_pt), v));
                    claims.psi.push(ZkPsiClaim { term: t_off + ti_local, limb, point: sub_pt.clone(), value: v });
                }
                let psi_v = combine_ext5_limbs(&lv);
                let term = &desc.buses()[b].terms()[k];
                let num_v = term.numerator().eval(|c| vals[slot[c]]);
                expected_sum += lpows[b] * inv_rep * num_v * psi_v;
            }
            t_off += g.terms.len();
        }
        // Eval groups: `mask * value * W`, with `W~(x, zeta) = W~(x) (1 - zeta_0)(1 - zeta_1)`.
        for ((et, (comm_evals, psi_evals)), ws) in plan.evals.iter().zip(&cc.table_evals[plan.gkrs.len()..]).zip(&eval_w) {
            let table = &desc.tables()[et.table];
            let n_t = table.log_rows();
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t) as u64).inverse());
            let mut sub_pt = pt_bus[..n_t].to_vec();
            sub_pt.extend_from_slice(zeta);
            let n_comm_refs = et.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
            if comm_evals.len() != n_comm_refs || !psi_evals.is_empty() {
                return Err(ZkVerifyError::Shape);
            }
            let mut sent_iter = comm_evals.iter();
            let mut vals = Vec::with_capacity(et.refs.len());
            for &c in &et.refs {
                vals.push(eval_col_ext(et.table, c, &sub_pt, &mut sent_iter, &mut per_column_claims, &mut claims)?);
            }
            t.absorb_ext(b"dsig-piop/zk/eval-col-evals", comm_evals);
            let slot = protocol::slots(table, &et.refs);
            for (g, wg) in et.groups.iter().zip(ws) {
                let w_v = poly::mle_eval(wg, &pt_bus[..n_t]) * mask_val;
                let value_v = protocol::eval_value(desc, g[0]).eval(|c| vals[slot[c]]);
                expected_sum += inv_rep * value_v * w_v;
            }
        }
        if reduced_f != mask_val * expected_sum {
            return Err(ZkVerifyError::ChannelBalance);
        }
    }

    let psi_params = psi_info.map(|(params, _)| params);
    Ok(PiopHalf { claims, layout, whir_plan, psi_params, per_column_claims, libra_whir_claims, psi_whir_claims })
}

/// Hooks for the batched openings' teeth: commit a batch (or `psi` stack) whose block
/// `TAMPER_BLOCK` (`TAMPER_PSI_BLOCK`) differs from the one the sumchecks read in its first cell,
/// and run a weakened protocol that leaves block `DROP_BLOCK`'s (`DROP_PSI_BLOCK`'s) claims out
/// of the opening, prover and verifier both.
#[cfg(test)]
mod teeth {
    thread_local! {
        pub static TAMPER_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static DROP_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static TAMPER_PSI_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static DROP_PSI_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
    }

    /// Clears every hook when dropped, so a panicking test leaves none set on its thread.
    pub struct Reset;

    impl Drop for Reset {
        fn drop(&mut self) {
            for hook in [&TAMPER_BLOCK, &DROP_BLOCK, &TAMPER_PSI_BLOCK, &DROP_PSI_BLOCK] {
                hook.set(None);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    /// The pair is used exactly when the `psi` stack has the batch's variables and a pair plan
    /// is shipped for that size; otherwise both commitments get their own shipped schedule.
    #[test]
    fn whir_plan_pairs_equal_sizes_only() {
        assert!(matches!(whir_plan(25, Some(25)), Ok(WhirPlan::Pair(_))));
        let Ok(WhirPlan::Separate { batch, psi: Some(psi) }) = whir_plan(25, Some(24)) else { panic!("separate") };
        assert_eq!((batch, psi), (WhirParams::new(25, true).unwrap(), WhirParams::new(24, true).unwrap()));
        assert!(matches!(whir_plan(25, None), Ok(WhirPlan::Separate { psi: None, .. })));
        let Ok(WhirPlan::Pair(p)) = whir_plan(25, Some(25)) else { unreachable!() };
        assert_eq!(p, dsig_whir::pair::PairParams::shipped(25).unwrap());
        assert_eq!(whir_plan(64, None).err(), Some(64), "a size without a shipped schedule is refused");
        assert_eq!(whir_plan(64, Some(64)).err(), Some(64));
        assert_eq!(whir_plan(25, Some(64)).err(), Some(64));
        // Equal sizes return the pair or an error, never separate openings: with a pair lookup that
        // refuses, size 8 (which has single plans) is an error.
        assert!(WhirParams::new(8, true).is_ok());
        assert_eq!(whir_plan_with(8, Some(8), |_| Err::<PairParams, ()>(())).err(), Some(8));
    }

    use super::*;
    use crate::test_common as common;
    use dsig_whir::stack_columns;

    /// The batch layout packs largest first and pins the offsets `Dsig.Piop.Batch` computes for
    /// widths `[12, 10, 10, 4]` (`packFrom [12, 10, 10, 4] 0 = [0, 4096, 5120, 6144]`), here given
    /// out of order; the point of a block claim is the claim followed by its block bits.
    #[test]
    fn batch_layout_packs_largest_first() {
        let layout = BatchLayout::new(&[10, 12, 4, 10]);
        assert_eq!(layout.blocks, vec![(10, 4096), (12, 0), (4, 6144), (10, 5120)]);
        assert_eq!(layout.vars, 13);
        for &(w, off) in &layout.blocks {
            assert_eq!(off % (1 << w), 0, "aligned");
        }
        let mut rng = XofRng::from_seed([2; 32]);
        let batch: Vec<Fp> = (0..1 << layout.vars).map(|_| rng.fp()).collect();
        for b in 0..4 {
            let z: Vec<Ext5> = (0..layout.blocks[b].0).map(|_| rng.ext5()).collect();
            assert_eq!(poly::mle_eval_base(&batch, &layout.point(b, &z)), poly::mle_eval_base(&batch[layout.range(b)], &z), "block {b}");
        }
    }

    /// Tooth: the same for the `psi` commitment, on `detvpa_json` (32- and 64-row tables on
    /// LogUp buses, so its `psi` blocks have two sizes): a `psi` limb column committed with one
    /// cell off is rejected by the `psi` opening, for a block of each size, and accepted when that
    /// block's claims are left out.
    #[test]
    fn tooth_a_tampered_psi_block_is_caught_by_its_claims() {
        let desc = common::load(common::DETVPA_CBOR, common::DETVPA_PIN);
        let w = common::detvpa_witness(&desc, r#"{"a":"secret"}"#, 6..12);
        let lay = psi_layout(&desc, &Schedule::new(&desc)).expect("detvpa_json has bus terms");
        let widths: Vec<usize> = lay.blocks.iter().map(|b| b.0).collect();
        let small = (0..widths.len()).find(|&b| widths[b] < *widths.iter().max().unwrap()).expect("two psi block sizes");
        let large = (0..widths.len()).find(|&b| widths[b] == *widths.iter().max().unwrap()).unwrap();
        let run = |tamper: Option<usize>, drop: Option<usize>| {
            let _reset = teeth::Reset;
            teeth::TAMPER_PSI_BLOCK.set(tamper);
            teeth::DROP_PSI_BLOCK.set(drop);
            let (proof, _) = prove_zk(&w, &mut XofRng::from_seed([4; 32]), &mut Transcript::new(common::PROTOCOL)).unwrap();
            verify_zk(&w.public_inputs(), &proof, &mut Transcript::new(common::PROTOCOL))
        };
        run(None, None).expect("honest proof verifies");
        for b in [small, large] {
            assert!(matches!(run(Some(b), None), Err(ZkVerifyError::Whir(_))), "tampered psi block {b} is rejected");
            run(Some(b), Some(b)).unwrap_or_else(|e| panic!("without psi block {b}'s claims the tampering passes: {e:?}"));
        }
    }

    /// Tooth: the prover commits a batch in which one block's first cell differs from the column
    /// its sumchecks read. The batched opening rejects it, for every block (each committed column
    /// and the Libra masks), and a weakened protocol that leaves that block's claims out of the
    /// batch accepts the same tampering.
    #[test]
    fn tooth_a_tampered_block_is_caught_by_its_batched_claims() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        // The block count does not depend on the Libra slots (one block either way).
        let blocks = BatchLayout::for_descriptor(&desc, 1).0.blocks.len();
        assert!(blocks >= 3, "several committed columns and the Libra block");
        let run = |tamper: Option<usize>, drop: Option<usize>| {
            let _reset = teeth::Reset;
            teeth::TAMPER_BLOCK.set(tamper);
            teeth::DROP_BLOCK.set(drop);
            let (proof, _) = prove_zk(&w, &mut XofRng::from_seed([3; 32]), &mut Transcript::new(common::PROTOCOL)).unwrap();
            verify_zk(&w.public_inputs(), &proof, &mut Transcript::new(common::PROTOCOL))
        };
        run(None, None).expect("honest proof verifies");
        for b in 0..blocks {
            assert!(matches!(run(Some(b), None), Err(ZkVerifyError::Whir(_))), "tampered block {b} is rejected by the batched opening");
            run(Some(b), Some(b)).unwrap_or_else(|e| panic!("without block {b}'s claims the tampered block {b} passes: {e:?}"));
        }
    }
    use dsig_field::ext5::limb_kronecker_point;

    /// A lifted table runs the same sumcheck as its explicit replication: the same round
    /// messages, point, final values and Libra claims, for base cells, zero-extended base cells (a
    /// public column: raw rows only), `E` cells, and every replication factor down to one row.
    #[test]
    fn lifted_tables_sumcheck_as_their_replication() {
        let mut rng = XofRng::from_seed([11; 32]);
        let n_max = 4;
        let max_rows = 1usize << n_max;
        for n_t in [n_max, n_max - 1, n_max - 3, 0] {
            let (rows, rep) = (1usize << n_t, 1usize << (n_max - n_t));
            let base: Vec<Fp> = (0..4 * rows).map(|_| rng.fp()).collect();
            let public: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
            let ext: Vec<Ext5> = (0..4 * rows).map(|_| rng.ext5()).collect();
            let replicate = |cell: &dyn Fn(usize) -> Ext5| -> Vec<Ext5> {
                (0..4 * max_rows).map(|l| cell((l / max_rows) * rows + l % rows)).collect()
            };
            let explicit = [
                replicate(&|i| Ext5::from_base(base[i])),
                replicate(&|i| Ext5::from_base(public.get(i).copied().unwrap_or(Fp::ZERO))),
                replicate(&|i| ext[i]),
            ];
            let weight = rng.ext5();
            let run = |tables: Vec<SumTable<'_>>| {
                let mut pool = LibraPool::new(n_max + 2, &mut XofRng::from_seed([5; 32]));
                let mut claims = Vec::new();
                let (point, finals, sc) = prove_masked_sumcheck(
                    tables,
                    3,
                    |lo, step, degree, out, work| {
                        eval_line(lo, step, degree, |v| v.iter().fold(weight, |acc, x| acc * *x) + v.iter().copied().sum::<Ext5>(), out, work)
                    },
                    &mut pool,
                    MIN_WHIR_VARS,
                    &mut claims,
                    &mut Transcript::new(b"lifted-unit"),
                );
                (point, finals, sc.rounds, claims)
            };
            let got = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Owned(ext.clone()), rows, rep),
            ]);
            let want = run(explicit.iter().map(|v| SumTable::plain(Cells::Owned(v.clone()))).collect());
            // The same `E` cells read from five limb columns of a stack, as `psi` is.
            let limbs: Vec<Fp> = (0..5).flat_map(|l| ext.iter().map(move |e| e.0[l])).collect();
            let starts = core::array::from_fn(|l| l * ext.len());
            let from_limbs = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Limbs { stack: &limbs, starts, len: ext.len() }, rows, rep),
            ]);
            assert_eq!(from_limbs, want, "limbs, n_t = {n_t}");
            assert_eq!(got, want, "n_t = {n_t}");
            if rep == 1 || rows == 1 {
                continue;
            }
            // Tooth: the same cells lifted with the wrong split between `x` and the replicated
            // variables give other round messages, so the equality above pins the layout.
            let wrong = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows / 2, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Owned(ext.clone()), rows, rep),
            ]);
            assert_ne!(wrong.2, want.2, "n_t = {n_t}");
        }
    }

    /// The only Libra data a masked sumcheck sends is `g_i(r_i)` per round, and the WHIR claim
    /// derived from it is `(public point, c * g_i(r_i))`, which the committed stack satisfies.
    #[test]
    fn libra_opening_is_exactly_g_i_at_r_i() {
        let mut rng = XofRng::from_seed([7; 32]);
        let (_, c) = limb_kronecker_point();
        for raw_deg in [1, 3, 4, 15] {
            let (ell, _) = zk_degree_params(raw_deg);
            let m = 3;
            let mut pool = LibraPool::new(2 * m, &mut rng);
            pool.cursor = m;
            let slices: Vec<&[Fp]> = pool.bank.limbs.iter().map(|v| v.as_slice()).collect();
            let stack = stack_columns(&slices);
            let wvars = padded_whir_vars(stack.len().trailing_zeros() as usize);
            let mut stack = stack;
            stack.resize(1 << wvars, Fp::ZERO);

            let mut table: Vec<Ext5> = (0..1 << m).map(|_| rng.ext5()).collect();
            let rest: Ext5 = table[1..].iter().copied().sum();
            table[0] = -rest;

            let mut p_claims = Vec::new();
            let (point, finals, sc) = prove_masked_sumcheck(
                vec![SumTable::plain(Cells::Owned(table))],
                raw_deg,
                |lo, step, degree, out, work| eval_line(lo, step, degree, |v| v[0], out, work),
                &mut pool,
                wvars,
                &mut p_claims,
                &mut Transcript::new(b"libra-unit"),
            );
            assert_eq!(sc.mask_evals.len(), m);
            assert_eq!(p_claims.len(), m);
            for i in 0..m {
                let g_ri = pool.bank.eval(m + i, point[i], ell);
                assert_eq!(sc.mask_evals[i], g_ri);
                assert_eq!(p_claims[i].1, g_ri * *c);
                assert_eq!(poly::mle_eval_base(&stack, &p_claims[i].0), p_claims[i].1);
            }

            let mut v_claims = Vec::new();
            let mut slot = m;
            let (v_point, reduced) = replay_masked_sumcheck(
                m,
                raw_deg,
                &sc,
                &mut slot,
                pool.bank.slot_vars,
                wvars,
                &mut v_claims,
                &mut Transcript::new(b"libra-unit"),
            )
            .unwrap();
            assert_eq!(v_point, point);
            assert_eq!(reduced, finals[0]);
            assert_eq!(v_claims, p_claims);
            assert_eq!(slot, 2 * m);
        }
    }
}
