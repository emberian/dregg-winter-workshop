//! Shared-rounds opening of two commitments (`n_a >= n_b`, equal-size or staggered unequal-size)
//! plus an optional third split-batch remainder commitment (`rem`) into one combined WHIR oracle
//! `G(b, x) = (1 - b) f_A(x) + b g_B(x)`.
//!
//! # Protocol
//!
//! All statements are bound under `whir/pair`. Primary commitment `A` runs `prefix_rounds >= 1`
//! rounds (`A`'s round 0 plus `prefix_rounds - 1` ordinary WHIR rounds on `A` alone) down to
//! `m_merge` variables. Secondary commitment `B` (`n_b <= n_a`) runs round 0 down to the same
//! `m_merge` variables. The verifier draws `xi`; the running claim becomes `sigma_A + xi sigma_B`
//! against `w_G(b, x) = (1 - b) w_A(x) + b xi w_B(x)`. The prover commits the stacked oracle
//! `G(b, x) = (1 - b) f_A(x) + b g_B(x)` using 50-byte (`400`-bit) `TurboSHAKE256` Merkle trees, answers
//! `G`'s out-of-domain samples, and opens `A`'s last prefix tree and `B`'s round-0 tree under a
//! single PoW-ground query squeeze. At each unequal-degree merge the verifier batches the
//! smaller projection's excess coefficients as zero claims using the same combination challenge.
//!
//! When an optional third split-batch remainder commitment `rem` is configured at `merge_g_round`,
//! after `g_rounds[merge_g_round - 1]` folds `G` down to `m_rem` variables, `rem` runs its round 0
//! down to `m_rem` variables and stacks into `G_next(b, x) = (1 - b) fold(G)(x) + b g_rem(x)`
//! via a fresh challenge `xi_rem`, opening the previous `G` tree and `rem`'s round-0 tree together.
//! The final round of `G` uses leaf syndrome compression (`Fold(leaf) = final_poly(y)` omits 1 `Ext5`
//! = 40 B per queried leaf).

mod degree_cap;
use degree_cap::{DegreeCap, final_cap_sum};

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use dsig_field::poly::{eq_eval, fold, horner};
use dsig_field::sumcheck::quadratic_message;
use dsig_field::{Ext5, Fp, Transcript};

use crate::domain::{bit_reverse, fiber_point, pow_point};
use crate::merkle::{DIGEST_BYTES, Digest, TurboShake400};
use crate::params::WhirParams;
use crate::proof::{
    Commitment, Opening, Reader, RoundProof, WhirError, Writer, read_opening, read_round,
    read_sumcheck, write_opening, write_round, write_sumcheck,
};
use crate::prover::{Oracle, ProverState, Round0, Streamed, round0};
use crate::schedule::{Config, DEFAULT_GRIND_BITS, PairSchedule, RoundSpec, ScheduleError};
use crate::sumcheck::{
    Term, add_base_pow_terms, add_ext_term, final_weighted_sum, fold_coeffs, powers_from_one,
    sumcheck_step,
};
use crate::verifier::{
    bind_statement, check_grinding, claim_point, find_grinding_nonce, folded_values,
    folded_values_at, sample_queries, verify_compressed_final,
};

/// Test-only adversary and weakened verifier for the falsifiers: `WEAK` drops the constraints of the
/// shared round-0 queries on `G~(1, .)` (in prover and verifier alike), `FORGE` shifts `G`'s
/// `b = 1` half by a constant so the running claim balances whatever `B`'s claims say.
#[cfg(test)]
pub(crate) mod hooks {
    use std::cell::Cell;
    thread_local! {
        pub static WEAK: Cell<bool> = const { Cell::new(false) };
        pub static FORGE: Cell<bool> = const { Cell::new(false) };
    }
    pub fn weak() -> bool {
        WEAK.with(|c| c.get())
    }
    pub fn forge() -> bool {
        FORGE.with(|c| c.get())
    }
}

#[cfg(test)]
fn weak() -> bool {
    hooks::weak()
}
#[cfg(not(test))]
fn weak() -> bool {
    false
}

#[derive(Clone, Debug, PartialEq)]
pub struct PairParams {
    pub schedule: PairSchedule,
}

impl PairParams {
    /// Equal-size pair, no grinding ([`PairSchedule::new`]).
    pub fn new(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>) -> Result<Self, ScheduleError> {
        PairSchedule::new(config, d0, k0, g_folds).map(|schedule| Self { schedule })
    }

    /// Equal-size pair with grinding ([`PairSchedule::with_grinding`]).
    pub fn with_grinding(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>, grind: usize) -> Result<Self, ScheduleError> {
        PairSchedule::with_grinding(config, d0, k0, g_folds, grind).map(|schedule| Self { schedule })
    }

    /// Equal-size pair with explicit `g_log_domains` and grinding ([`PairSchedule::with_domains_grinding`]).
    pub fn with_domains_grinding(
        config: Config,
        d0: usize,
        k0: usize,
        g_log_domains: Vec<usize>,
        g_folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        PairSchedule::with_domains_grinding(config, d0, k0, g_log_domains, g_folds, grind).map(|schedule| Self { schedule })
    }

    /// The shipped equal-size pair of `num_vars` variables with zero knowledge ([`crate::plans`]).
    pub fn shipped(num_vars: usize) -> Result<Self, ScheduleError> {
        let p = crate::plans::pair_plan(num_vars).ok_or(ScheduleError::Size)?;
        let config = Config {
            num_vars,
            fold: crate::schedule::DEFAULT_FOLD,
            regime: p.regime,
            target_bits: crate::schedule::DEFAULT_TARGET_BITS,
            zk: true,
        };
        let params = Self::with_domains_grinding(
            config,
            p.log_domain0,
            p.k0,
            p.g_log_domains.to_vec(),
            p.g_folds.to_vec(),
            p.grind_bits,
        )?;
        if params.schedule.single.rounds[0].log_domain != p.log_domain0 {
            return Err(ScheduleError::Blinding);
        }
        Ok(params)
    }

    /// Cached canonical staggered single-tree parameters for `(n_a, n_b)` (`n_a >= n_b`, ZK mode)
    /// and optional split-batch remainder `n_rem`, with default 16-bit PoW grinding at `Standard128`.
    pub fn staggered(n_a: usize, n_b: usize, n_rem: Option<usize>) -> Result<Self, ScheduleError> {
        Self::staggered_for_tier(n_a, n_b, n_rem, crate::SecurityTier::Standard128)
    }

    /// Cached canonical staggered single-tree parameters for `(n_a, n_b)` at `tier`
    /// ([`crate::SecurityTier::Everyday80`] default or [`crate::SecurityTier::Standard128`] reference).
    pub fn staggered_for_tier(
        n_a: usize,
        n_b: usize,
        n_rem: Option<usize>,
        tier: crate::SecurityTier,
    ) -> Result<Self, ScheduleError> {
        Self::staggered_with_grinding_for_tier(n_a, n_b, n_rem, DEFAULT_GRIND_BITS, tier)
    }

    /// Cached canonical staggered single-tree parameters with explicit `grind` bits (`Standard128`).
    pub fn staggered_with_grinding(n_a: usize, n_b: usize, n_rem: Option<usize>, grind: usize) -> Result<Self, ScheduleError> {
        Self::staggered_with_grinding_for_tier(n_a, n_b, n_rem, grind, crate::SecurityTier::Standard128)
    }

    /// Cached canonical staggered single-tree parameters with explicit `grind` bits and `tier`.
    pub fn staggered_with_grinding_for_tier(
        n_a: usize,
        n_b: usize,
        n_rem: Option<usize>,
        grind: usize,
        tier: crate::SecurityTier,
    ) -> Result<Self, ScheduleError> {
        static CACHE: OnceLock<
            Mutex<HashMap<(usize, usize, Option<usize>, usize, crate::SecurityTier), Result<PairSchedule, ScheduleError>>>,
        > = OnceLock::new();
        let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
        let key = (n_a, n_b, n_rem, grind, tier);
        if let Some(res) = cache.lock().unwrap().get(&key) {
            return res.clone().map(|schedule| Self { schedule });
        }
        let res = PairSchedule::staggered_auto_for_tier(n_a, n_b, n_rem, grind, tier);
        cache.lock().unwrap().insert(key, res.clone());
        res.map(|schedule| Self { schedule })
    }

    /// Primary commitment `A`'s parameters ([`crate::commit`]).
    pub fn single(&self) -> WhirParams {
        WhirParams { schedule: self.schedule.single.clone() }
    }

    /// Secondary commitment `B`'s parameters ([`crate::commit`]).
    pub fn b_single(&self) -> WhirParams {
        WhirParams { schedule: self.schedule.b_single.clone() }
    }

    /// Optional third remainder commitment's parameters ([`crate::commit`]).
    pub fn rem_single(&self) -> Option<WhirParams> {
        self.schedule.rem.as_ref().map(|rm| WhirParams { schedule: rm.single.clone() })
    }
}

/// Round-0 transcript and opening data of an optional third split-batch remainder commitment
/// merged into `G` at `rem.merge_g_round`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RemOpening {
    pub ood: Vec<Ext5>,
    pub sumcheck0: Vec<[Ext5; 2]>,
    pub mask0: Option<Ext5>,
    pub opening0: Opening,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairProof {
    /// Out-of-domain answers of commitments `A` and `B`.
    pub ood: [Vec<Ext5>; 2],
    /// Round-0 sumcheck polynomials `(c0, c2)` of commitments `A` and `B`.
    pub sumcheck0: [Vec<[Ext5; 2]>; 2],
    /// Round-0 mask claim `mu` (zero knowledge) of commitments `A` and `B`.
    pub mask0: [Option<Ext5>; 2],
    /// Extra staggered prefix rounds on `A` (`1..prefix_rounds`) before merging with `B` (empty when `prefix_rounds == 1`).
    pub prefix_rounds: Vec<RoundProof>,
    /// Optional round-0 opening of a third split-batch remainder commitment merged into `G`.
    pub rem_opening: Option<RemOpening>,
    /// Root of the stacked oracle `G` and its out-of-domain answers.
    pub g_root: Digest,
    pub g_ood: Vec<Ext5>,
    /// Initial tree openings of commitments `A` and `B`.
    pub opening0: [Opening; 2],
    /// The rounds of `G`, as in [`crate::WhirProof`] (final round uses leaf syndrome compression).
    pub rounds: Vec<RoundProof>,
    pub final_poly: Vec<Ext5>,
    /// With grinding: one nonce per prefix round (merging round shares one nonce for `A + B`),
    /// then one per round of `G`; else empty.
    pub pow_nonces: Vec<u64>,
}

impl PairProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        for x in 0..2 {
            w.exts(&self.ood[x]);
            write_sumcheck(&mut w, &self.sumcheck0[x]);
            w.opt(&self.mask0[x], |w, m| w.0.extend_from_slice(&m.to_bytes()));
            write_opening(&mut w, &self.opening0[x]);
        }
        w.len(self.prefix_rounds.len());
        for r in &self.prefix_rounds {
            write_round(&mut w, r);
        }
        w.opt(&self.rem_opening, |w, rm| {
            w.exts(&rm.ood);
            write_sumcheck(w, &rm.sumcheck0);
            w.opt(&rm.mask0, |w, m| w.0.extend_from_slice(&m.to_bytes()));
            write_opening(w, &rm.opening0);
        });
        w.0.extend_from_slice(&self.g_root);
        w.exts(&self.g_ood);
        w.len(self.rounds.len());
        for r in &self.rounds {
            write_round(&mut w, r);
        }
        w.exts(&self.final_poly);
        crate::proof::write_nonces(&mut w, &self.pow_nonces);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let mut ood: [Vec<Ext5>; 2] = Default::default();
        let mut sumcheck0: [Vec<[Ext5; 2]>; 2] = Default::default();
        let mut mask0 = [None, None];
        let mut opening0: [Opening; 2] = Default::default();
        for x in 0..2 {
            ood[x] = r.exts()?;
            sumcheck0[x] = read_sumcheck(&mut r)?;
            mask0[x] = if r.flag()? { Some(r.ext()?) } else { None };
            opening0[x] = read_opening(&mut r)?;
        }
        let n_pre = r.len(1)?;
        let prefix_rounds = (0..n_pre).map(|_| read_round(&mut r)).collect::<Result<Vec<_>, _>>()?;
        let rem_opening = if r.flag()? {
            let r_ood = r.exts()?;
            let r_sc = read_sumcheck(&mut r)?;
            let r_mask = if r.flag()? { Some(r.ext()?) } else { None };
            let r_open = read_opening(&mut r)?;
            Some(RemOpening { ood: r_ood, sumcheck0: r_sc, mask0: r_mask, opening0: r_open })
        } else {
            None
        };
        let g_root = r.array::<DIGEST_BYTES>()?;
        let g_ood = r.exts()?;
        let n = r.len(1)?;
        let rounds = (0..n).map(|_| read_round(&mut r)).collect::<Result<Vec<_>, _>>()?;
        let final_poly = r.exts()?;
        let pow_nonces = crate::proof::read_nonces(&mut r)?;
        r.finish()?;
        Ok(Self {
            ood,
            sumcheck0,
            mask0,
            prefix_rounds,
            rem_opening,
            g_root,
            g_ood,
            opening0,
            rounds,
            final_poly,
            pow_nonces,
        })
    }

    /// Canonical 61-bit [`Fp`] / 305-bit [`Ext5`] packed encoding of [`PairProof`].
    pub fn to_packed_bytes(&self) -> Vec<u8> {
        use dsig_field::pack::BitWriter;
        let put_sc = |w: &mut BitWriter, msgs: &[[Ext5; 2]]| {
            w.put_u32(msgs.len());
            for &[a, b] in msgs {
                w.put_ext(a);
                w.put_ext(b);
            }
        };
        let put_open = |w: &mut BitWriter, o: &Opening| {
            w.put_fps(&o.base);
            w.put_exts(&o.ext);
            w.put_u32(o.salts.len());
            w.put_u32(o.siblings.len());
            if !o.salts.is_empty() || !o.siblings.is_empty() {
                w.put_aligned_bytes(&[]);
                for s in &o.salts {
                    w.put_aligned_bytes(s);
                }
                for s in &o.siblings {
                    w.put_aligned_bytes(s);
                }
            }
        };
        let put_round = |w: &mut BitWriter, r: &RoundProof| {
            put_sc(w, &r.sumcheck);
            w.put_flag(r.mask_claim.is_some());
            if let Some(m) = r.mask_claim {
                w.put_ext(m);
            }
            w.put_flag(r.next_root.is_some());
            if let Some(d) = &r.next_root {
                w.put_aligned_bytes(d);
            }
            w.put_exts(&r.next_ood);
            put_open(w, &r.opening);
        };

        let mut w = BitWriter::new();
        for x in 0..2 {
            w.put_exts(&self.ood[x]);
            put_sc(&mut w, &self.sumcheck0[x]);
            w.put_flag(self.mask0[x].is_some());
            if let Some(m) = self.mask0[x] {
                w.put_ext(m);
            }
            put_open(&mut w, &self.opening0[x]);
        }
        w.put_u32(self.prefix_rounds.len());
        for r in &self.prefix_rounds {
            put_round(&mut w, r);
        }
        w.put_flag(self.rem_opening.is_some());
        if let Some(rm) = &self.rem_opening {
            w.put_exts(&rm.ood);
            put_sc(&mut w, &rm.sumcheck0);
            w.put_flag(rm.mask0.is_some());
            if let Some(m) = rm.mask0 {
                w.put_ext(m);
            }
            put_open(&mut w, &rm.opening0);
        }
        w.put_aligned_bytes(&self.g_root);
        w.put_exts(&self.g_ood);
        w.put_u32(self.rounds.len());
        for r in &self.rounds {
            put_round(&mut w, r);
        }
        w.put_exts(&self.final_poly);
        w.put_u32(self.pow_nonces.len());
        for &n in &self.pow_nonces {
            w.put_u64(n);
        }
        w.finish()
    }

    /// Strict canonical decoder inverse to [`PairProof::to_packed_bytes`].
    pub fn from_packed_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        use dsig_field::pack::{BitReader, EXT5_BITS};
        use crate::proof::SALT_BYTES;
        let read_sc = |r: &mut BitReader<'_>| -> Option<Vec<[Ext5; 2]>> {
            let n = r.take_count(2 * u64::from(EXT5_BITS))?;
            (0..n).map(|_| Some([r.take_ext()?, r.take_ext()?])).collect()
        };
        let read_open = |r: &mut BitReader<'_>| -> Option<Opening> {
            let base = r.take_fps()?;
            let ext = r.take_exts()?;
            let n_salts = r.take_count((SALT_BYTES * 8) as u64)?;
            let n_sibs = r.take_count((DIGEST_BYTES * 8) as u64)?;
            let mut salts = Vec::with_capacity(n_salts);
            let mut siblings = Vec::with_capacity(n_sibs);
            if n_salts > 0 || n_sibs > 0 {
                r.align_zero()?;
                for _ in 0..n_salts {
                    salts.push(r.take_aligned_array::<SALT_BYTES>()?);
                }
                for _ in 0..n_sibs {
                    siblings.push(r.take_aligned_array::<DIGEST_BYTES>()?);
                }
            }
            Some(Opening { base, ext, salts, siblings })
        };
        let read_round = |r: &mut BitReader<'_>| -> Option<RoundProof> {
            let sumcheck = read_sc(r)?;
            let mask_claim = if r.take_flag()? { Some(r.take_ext()?) } else { None };
            let next_root = if r.take_flag()? { Some(r.take_aligned_array::<DIGEST_BYTES>()?) } else { None };
            let next_ood = r.take_exts()?;
            let opening = read_open(r)?;
            Some(RoundProof { sumcheck, mask_claim, next_root, next_ood, opening })
        };

        let mut r = BitReader::new(bytes);
        let parse = (|| -> Option<Self> {
            let mut ood: [Vec<Ext5>; 2] = Default::default();
            let mut sumcheck0: [Vec<[Ext5; 2]>; 2] = Default::default();
            let mut mask0 = [None, None];
            let mut opening0: [Opening; 2] = Default::default();
            for x in 0..2 {
                ood[x] = r.take_exts()?;
                sumcheck0[x] = read_sc(&mut r)?;
                mask0[x] = if r.take_flag()? { Some(r.take_ext()?) } else { None };
                opening0[x] = read_open(&mut r)?;
            }
            let n_pre = r.take_count(8)?;
            let prefix_rounds = (0..n_pre).map(|_| read_round(&mut r)).collect::<Option<Vec<_>>>()?;
            let rem_opening = if r.take_flag()? {
                let r_ood = r.take_exts()?;
                let r_sc = read_sc(&mut r)?;
                let r_mask = if r.take_flag()? { Some(r.take_ext()?) } else { None };
                let r_open = read_open(&mut r)?;
                Some(RemOpening { ood: r_ood, sumcheck0: r_sc, mask0: r_mask, opening0: r_open })
            } else {
                None
            };
            let g_root = r.take_aligned_array::<DIGEST_BYTES>()?;
            let g_ood = r.take_exts()?;
            let n = r.take_count(8)?;
            let rounds = (0..n).map(|_| read_round(&mut r)).collect::<Option<Vec<_>>>()?;
            let final_poly = r.take_exts()?;
            let n_pow = r.take_count(64)?;
            let pow_nonces = (0..n_pow).map(|_| r.take_u64()).collect::<Option<Vec<_>>>()?;
            r.finish()?;
            Some(Self {
                ood,
                sumcheck0,
                mask0,
                prefix_rounds,
                rem_opening,
                g_root,
                g_ood,
                opening0,
                rounds,
                final_poly,
                pow_nonces,
            })
        })();
        parse.ok_or(WhirError::Encoding)
    }
}

fn bind_pair_full(
    params: &PairParams,
    commitments: [&Commitment; 2],
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    rem: Option<(&Commitment, &[(Vec<Ext5>, Ext5)])>,
    t: &mut Transcript,
) -> Result<(WhirParams, WhirParams, Option<WhirParams>), WhirError> {
    let a_p = params.single();
    let b_p = params.b_single();
    let rem_p = params.rem_single();
    if rem.is_some() != rem_p.is_some() {
        return Err(WhirError::Shape);
    }
    t.absorb(b"whir/pair", &params.schedule.descriptor());
    bind_statement(&a_p, commitments[0], claims[0], t)?;
    bind_statement(&b_p, commitments[1], claims[1], t)?;
    if let (Some(rp), Some((rc, rcls))) = (&rem_p, rem) {
        bind_statement(rp, rc, rcls, t)?;
    }
    Ok((a_p, b_p, rem_p))
}

/// Add stacked shift terms: `cs_a` on `G~(0, pow(ys_a))` and `cs_b` on `G~(1, pow(ys_b))`.
fn add_stacked_shift_terms(w: &mut [Ext5], cs_a: &[Ext5], ys_a: &[Fp], cs_b: &[Ext5], ys_b: &[Fp]) {
    let half = w.len() / 2;
    if !cs_a.is_empty() {
        let mut part = vec![Ext5::ZERO; half];
        add_base_pow_terms(&mut part, cs_a, ys_a);
        for (x, v) in part.into_iter().enumerate() {
            w[2 * x] += v;
        }
    }
    if !cs_b.is_empty() {
        let mut part = vec![Ext5::ZERO; half];
        add_base_pow_terms(&mut part, cs_b, ys_b);
        for (x, v) in part.into_iter().enumerate() {
            w[2 * x + 1] += v;
        }
    }
}

/// Stack two equal-variable polynomials `(coef_a, hyp_a, w_a, sigma_a)` and `(coef_b, hyp_b, w_b, sigma_b)`
/// into `G(b, x) = (1 - b) A(x) + b B(x)` with batching challenge `xi`.
fn stack_pair(
    coef_a: &[Ext5],
    hyp_a: &[Ext5],
    w_a: &[Ext5],
    sigma_a: Ext5,
    coef_b: &[Ext5],
    hyp_b: &[Ext5],
    w_b: &[Ext5],
    sigma_b: Ext5,
    xi: Ext5,
) -> Result<(Vec<Ext5>, Vec<Ext5>, Vec<Ext5>, Ext5), WhirError> {
    if hyp_a.len() != hyp_b.len() || w_a.len() != hyp_a.len() || w_b.len() != hyp_b.len() {
        return Err(WhirError::Shape);
    }
    let d1 = coef_a.len().max(coef_b.len());
    let mut coef = vec![Ext5::ZERO; 2 * d1];
    for i in 0..d1 {
        let ca = coef_a.get(i).copied().unwrap_or(Ext5::ZERO);
        let cb = coef_b.get(i).copied().unwrap_or(Ext5::ZERO);
        coef[2 * i] = ca;
        coef[2 * i + 1] = cb - ca;
    }
    let half = hyp_a.len();
    let mut hyp = vec![Ext5::ZERO; 2 * half];
    let mut w = vec![Ext5::ZERO; 2 * half];
    for x in 0..half {
        hyp[2 * x] = hyp_a[x];
        hyp[2 * x + 1] = hyp_b[x];
        w[2 * x] = w_a[x];
        w[2 * x + 1] = xi * w_b[x];
    }
    Ok((coef, hyp, w, sigma_a + xi * sigma_b))
}

/// Open two commitments `a` and `b` in one shared-rounds proof (equal-size or staggered).
pub fn open_pair(
    params: &PairParams,
    a: ProverState,
    b: ProverState,
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    transcript: &mut Transcript,
) -> Result<PairProof, WhirError> {
    open_pair_with_rem(params, a, b, claims, None, transcript)
}

/// Open two commitments `a` and `b` plus an optional third split-batch remainder commitment `rem`
/// in one combined staggered WHIR proof.
pub fn open_pair_with_rem(
    params: &PairParams,
    mut sa: ProverState,
    mut sb: ProverState,
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    mut rem_in: Option<(ProverState, &[(Vec<Ext5>, Ext5)])>,
    transcript: &mut Transcript,
) -> Result<PairProof, WhirError> {
    let t = transcript;
    let ps = &params.schedule;
    let (a_params, b_params, rem_params) = bind_pair_full(
        params,
        [&sa.commitment, &sb.commitment],
        claims,
        rem_in.as_ref().map(|(st, cls)| (&st.commitment, *cls)),
        t,
    )?;
    if sa.params != a_params || sb.params != b_params {
        return Err(WhirError::Shape);
    }
    if let (Some(rp), Some((st, _))) = (&rem_params, &rem_in) {
        if st.params != *rp {
            return Err(WhirError::Shape);
        }
    }

    // 1. Commitment A: round 0 plus any staggered prefix rounds `1..prefix_rounds`.
    let ra: Round0 = round0(&a_params, &mut sa, claims[0], t);
    let mut a_coef = ra.coef;
    let mut a_hyp = ra.hyp;
    let mut a_w = ra.w;
    let mut a_sigma = ra.sigma;
    let mut a_r_last = ra.r;
    let mut a_beta_last = ra.beta;
    let mut a_streamed: Option<Streamed> = None;
    let mut opening0_a = Opening::default();
    let mut prefix_proofs: Vec<RoundProof> = Vec::with_capacity(ps.prefix_rounds.saturating_sub(1));
    let mut pow_nonces = Vec::new();
    let mut round_idx = 0usize;

    for p in 0..ps.prefix_rounds - 1 {
        let cur = ps.single.rounds[p];
        let next = ps.single.rounds[p + 1];
        let nstream = Streamed::<TurboShake400>::new(a_coef.clone(), next.log_domain, next.fold_vars);
        let root = nstream.tree.root();
        t.absorb_digest(b"whir/root", &root);
        let omegas = t.challenge_exts(cur.ood_next);
        let next_ood: Vec<Ext5> = omegas.iter().map(|x| horner(&a_coef, *x)).collect();
        t.absorb_ext(b"whir/ood", &next_ood);
        let nonce = find_grinding_nonce(t, &cur);
        check_grinding(t, &cur, nonce, round_idx).expect("nonce found from this state");
        pow_nonces.extend(nonce);
        round_idx += 1;
        let queries = sample_queries(t, &cur);
        let opening = if p == 0 {
            Oracle::Initial(&sa).open(&queries)
        } else {
            a_streamed.as_ref().unwrap().open_slice(&queries)
        };
        if p == 0 {
            opening0_a = opening;
        } else {
            prefix_proofs[p - 1].opening = opening;
        }
        let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(cur.log_domain, cur.fold_vars, q)).collect();
        let domain_shift = next.log_domain - (cur.log_domain - cur.fold_vars);
        let shift_at: Vec<usize> = queries.iter().map(|&q| bit_reverse(q << domain_shift, next.log_domain)).collect();
        let shift = nstream.cells(&shift_at);
        let gamma = t.challenge_ext();
        let cs = powers_from_one(gamma, omegas.len() + ys.len());
        a_sigma += cs.iter().zip(next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
        let rem_v = a_w.len().trailing_zeros() as usize;
        for (c, x) in cs.iter().zip(&omegas) {
            add_ext_term(&mut a_w, *c, &pow_point(*x, rem_v));
        }
        add_base_pow_terms(&mut a_w, &cs[omegas.len()..], &ys);
        a_streamed = Some(nstream);

        // Fold `next.fold_vars` sumcheck steps on `A`'s next oracle.
        let mut rp = RoundProof {
            sumcheck: Vec::with_capacity(next.fold_vars),
            mask_claim: None,
            next_root: Some(root),
            next_ood,
            opening: Opening::default(),
        };
        let mut r_next = Vec::with_capacity(next.fold_vars);
        for _ in 0..next.fold_vars {
            let msg = quadratic_message(&a_hyp, &a_w);
            let (r, next_s) = sumcheck_step(t, a_sigma, msg);
            rp.sumcheck.push(msg);
            a_sigma = next_s;
            r_next.push(r);
            a_hyp = fold(&a_hyp, r);
            a_w = fold(&a_w, r);
            a_coef = fold_coeffs(&a_coef, r);
        }
        a_r_last = r_next;
        a_beta_last = None;
        prefix_proofs.push(rp);
    }

    // 2. Commitment B: round 0, then stack `G(b, x) = (1 - b) f_A(x) + b g_B(x)`.
    let rb: Round0 = round0(&b_params, &mut sb, claims[1], t);
    let xi = t.challenge_ext();
    let (mut coef, mut hyp, mut w, mut sigma) = stack_pair(
        &a_coef, &a_hyp, &a_w, a_sigma, &rb.coef, &rb.hyp, &rb.w, rb.sigma, xi,
    )?;
    #[cfg(test)]
    if hooks::forge() {
        let half = a_hyp.len();
        let honest: Ext5 = hyp.iter().zip(&w).map(|(h, x)| *h * *x).sum();
        let odd: Ext5 = (0..half).map(|x| w[2 * x + 1]).sum();
        let delta = (sigma - honest) * { assert!(odd != Ext5::ZERO, "generic weights"); odd.inverse() };
        coef[1] += delta;
        for x in 0..half {
            hyp[2 * x + 1] += delta;
        }
    }

    // 3. Commit stacked oracle `G`, open `A`'s last prefix tree and `B`'s round-0 tree.
    let gs = &ps.g_rounds;
    let g0 = gs[0];
    let mut streamed = Streamed::<TurboShake400>::new(coef.clone(), g0.log_domain, g0.fold_vars);
    let g_root = streamed.tree.root();
    t.absorb_digest(b"whir/root", &g_root);
    let omegas = t.challenge_exts(ps.g_ood);
    let g_ood: Vec<Ext5> = omegas.iter().map(|x| horner(&coef, *x)).collect();
    t.absorb_ext(b"whir/ood", &g_ood);

    let a_last = ps.single.rounds[ps.prefix_rounds - 1];
    let b0 = ps.b_single.rounds[0];
    let nonce = find_grinding_nonce(t, &a_last);
    check_grinding(t, &a_last, nonce, round_idx).expect("nonce found from this state");
    pow_nonces.extend(nonce);
    round_idx += 1;

    let shared_queries = a_last.fibers() == b0.fibers() && a_last.queries == b0.queries;
    let q_a = sample_queries(t, &a_last);
    let q_b = if shared_queries { q_a.clone() } else { sample_queries(t, &b0) };

    let open_a_merge = if ps.prefix_rounds == 1 {
        Oracle::Initial(&sa).open(&q_a)
    } else {
        a_streamed.as_ref().unwrap().open_slice(&q_a)
    };
    if ps.prefix_rounds == 1 {
        opening0_a = open_a_merge;
    } else {
        prefix_proofs[ps.prefix_rounds - 2].opening = open_a_merge;
    }
    let opening0_b = Oracle::Initial(&sb).open(&q_b);

    let shift_a = if ps.prefix_rounds == 1 {
        folded_values(&a_params, 0, &sa.commitment.root, sa.commitment.tree_nonce.as_ref(), &opening0_a, &q_a, &a_r_last, a_beta_last)?
    } else {
        let st_a = a_streamed.as_ref().unwrap();
        let open_ref = &prefix_proofs[ps.prefix_rounds - 2].opening;
        folded_values_at(
            a_last,
            ps.prefix_rounds - 1,
            false,
            &st_a.tree.root(),
            None,
            open_ref,
            &q_a,
            &a_r_last,
            None,
        )?
    };
    let mut shift_b = folded_values(&b_params, 0, &sb.commitment.root, sb.commitment.tree_nonce.as_ref(), &opening0_b, &q_b, &rb.r, rb.beta)?;
    if weak() {
        shift_b.clear();
    }
    let gamma = t.challenge_ext();
    let cs = powers_from_one(gamma, omegas.len() + shift_a.len() + shift_b.len());
    if let Some(cap) = DegreeCap::new(a_last, b0, gamma, cs.len()) {
        cap.add_weights(&mut w);
    }
    sigma += cs
        .iter()
        .zip(g_ood.iter().chain(&shift_a).chain(&shift_b))
        .map(|(c, v)| *c * *v)
        .sum::<Ext5>();
    let rem_v = w.len().trailing_zeros() as usize;
    for (c, x) in cs.iter().zip(&omegas) {
        add_ext_term(&mut w, *c, &pow_point(*x, rem_v));
    }
    let ys_a: Vec<Fp> = q_a.iter().map(|&q| fiber_point(a_last.log_domain, a_last.fold_vars, q)).collect();
    let ys_b: Vec<Fp> = q_b.iter().map(|&q| fiber_point(b0.log_domain, b0.fold_vars, q)).collect();
    let cs_a = &cs[omegas.len()..omegas.len() + shift_a.len()];
    let cs_b = &cs[omegas.len() + shift_a.len()..];
    add_stacked_shift_terms(&mut w, cs_a, &ys_a, cs_b, if weak() { &[] } else { &ys_b });
    drop(sa);
    drop(sb);
    drop(a_streamed);

    // 4. Shared rounds of `G`, with optional `rem` merge and final-round leaf syndrome compression.
    let mut rem_opening: Option<RemOpening> = None;
    let mut rounds = Vec::with_capacity(gs.len());
    for (j, spec) in gs.iter().enumerate() {
        let mut rp = RoundProof {
            sumcheck: Vec::new(),
            mask_claim: None,
            next_root: None,
            next_ood: Vec::new(),
            opening: Opening::default(),
        };
        let mut r_round = Vec::with_capacity(spec.fold_vars);
        for _ in 0..spec.fold_vars {
            let msg = quadratic_message(&hyp, &w);
            let (r, next) = sumcheck_step(t, sigma, msg);
            rp.sumcheck.push(msg);
            sigma = next;
            r_round.push(r);
            hyp = fold(&hyp, r);
            w = fold(&w, r);
            coef = fold_coeffs(&coef, r);
        }
        if j + 1 < gs.len() {
            let next = gs[j + 1];
            let merging_rem = ps.rem.as_ref().is_some_and(|rm| rm.merge_g_round == j + 1);
            if merging_rem {
                let (mut s_rem, rem_claims) = rem_in.take().expect("rem checked");
                let r_params = rem_params.as_ref().expect("rem params");
                let r_rem = round0(r_params, &mut s_rem, rem_claims, t);
                let xi_rem = t.challenge_ext();
                let (new_coef, new_hyp, new_w, new_sigma) = stack_pair(
                    &coef, &hyp, &w, sigma, &r_rem.coef, &r_rem.hyp, &r_rem.w, r_rem.sigma, xi_rem,
                )?;
                coef = new_coef;
                hyp = new_hyp;
                w = new_w;
                sigma = new_sigma;

                let nstream = Streamed::<TurboShake400>::new(coef.clone(), next.log_domain, next.fold_vars);
                let root = nstream.tree.root();
                t.absorb_digest(b"whir/root", &root);
                rp.next_root = Some(root);
                let omegas = t.challenge_exts(spec.ood_next);
                rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
                t.absorb_ext(b"whir/ood", &rp.next_ood);
                let nonce = find_grinding_nonce(t, spec);
                check_grinding(t, spec, nonce, round_idx).expect("nonce found from this state");
                pow_nonces.extend(nonce);
                round_idx += 1;

                let rem0 = r_params.schedule.rounds[0];
                let q_g = sample_queries(t, spec);
                let q_r = sample_queries(t, &rem0);
                rp.opening = streamed.open_slice(&q_g);
                let open_r = Oracle::Initial(&s_rem).open(&q_r);

                let shift_g = folded_values_at(
                    *spec,
                    round_idx - 1,
                    false,
                    &streamed.tree.root(),
                    None,
                    &rp.opening,
                    &q_g,
                    &r_round,
                    None,
                )?;
                let shift_r = folded_values(r_params, 0, &s_rem.commitment.root, s_rem.commitment.tree_nonce.as_ref(), &open_r, &q_r, &r_rem.r, r_rem.beta)?;

                let gamma = t.challenge_ext();
                let cs = powers_from_one(gamma, omegas.len() + shift_g.len() + shift_r.len());
                if let Some(cap) = DegreeCap::new(*spec, rem0, gamma, cs.len()) {
                    cap.add_weights(&mut w);
                }
                sigma += cs
                    .iter()
                    .zip(rp.next_ood.iter().chain(&shift_g).chain(&shift_r))
                    .map(|(c, v)| *c * *v)
                    .sum::<Ext5>();
                let rem_v = w.len().trailing_zeros() as usize;
                for (c, x) in cs.iter().zip(&omegas) {
                    add_ext_term(&mut w, *c, &pow_point(*x, rem_v));
                }
                let ys_g: Vec<Fp> = q_g.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
                let ys_r: Vec<Fp> = q_r.iter().map(|&q| fiber_point(rem0.log_domain, rem0.fold_vars, q)).collect();
                add_stacked_shift_terms(
                    &mut w,
                    &cs[omegas.len()..omegas.len() + shift_g.len()],
                    &ys_g,
                    &cs[omegas.len() + shift_g.len()..],
                    &ys_r,
                );
                rem_opening = Some(RemOpening {
                    ood: r_rem.ood,
                    sumcheck0: r_rem.first.sumcheck,
                    mask0: r_rem.first.mask_claim,
                    opening0: open_r,
                });
                streamed = nstream;
            } else {
                let nstream = Streamed::<TurboShake400>::new(coef.clone(), next.log_domain, next.fold_vars);
                let root = nstream.tree.root();
                t.absorb_digest(b"whir/root", &root);
                rp.next_root = Some(root);
                let omegas = t.challenge_exts(spec.ood_next);
                rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
                t.absorb_ext(b"whir/ood", &rp.next_ood);
                let nonce = find_grinding_nonce(t, spec);
                check_grinding(t, spec, nonce, round_idx).expect("nonce found from this state");
                pow_nonces.extend(nonce);
                round_idx += 1;
                let queries = sample_queries(t, spec);
                rp.opening = streamed.open_slice(&queries);
                let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
                let domain_shift = next.log_domain - (spec.log_domain - spec.fold_vars);
                let shift_at: Vec<usize> = queries.iter().map(|&q| bit_reverse(q << domain_shift, next.log_domain)).collect();
                let shift = nstream.cells(&shift_at);
                let gamma = t.challenge_ext();
                let cs = powers_from_one(gamma, omegas.len() + ys.len());
                sigma += cs.iter().zip(rp.next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
                let rem_v = w.len().trailing_zeros() as usize;
                for (c, x) in cs.iter().zip(&omegas) {
                    add_ext_term(&mut w, *c, &pow_point(*x, rem_v));
                }
                add_base_pow_terms(&mut w, &cs[omegas.len()..], &ys);
                streamed = nstream;
            }
        } else {
            t.absorb_ext(b"whir/final", &coef);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, round_idx).expect("nonce found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = streamed.open_compressed(&queries, &r_round);
            rounds.push(rp);
            break;
        }
        rounds.push(rp);
    }
    debug_assert_eq!(coef.len(), ps.final_dim);
    Ok(PairProof {
        ood: [ra.ood, rb.ood],
        sumcheck0: [ra.first.sumcheck, rb.first.sumcheck],
        mask0: [ra.first.mask_claim, rb.first.mask_claim],
        prefix_rounds: prefix_proofs,
        rem_opening,
        g_root,
        g_ood,
        opening0: [opening0_a, opening0_b],
        rounds,
        final_poly: coef,
        pow_nonces,
    })
}

/// Replay a commitment's round-0 transcript steps on the verifier, returning `(terms, sigma, r, beta)`.
fn verify_round0_steps(
    s: &crate::schedule::Schedule,
    claims: &[(Vec<Ext5>, Ext5)],
    ood: &[Ext5],
    sumcheck0: &[[Ext5; 2]],
    mask0: Option<Ext5>,
    t: &mut Transcript,
) -> Result<(Vec<Term>, Ext5, Vec<Ext5>, Option<Ext5>), WhirError> {
    let m = s.vars;
    let zk = s.config.zk;
    let k0 = s.rounds[0].fold_vars;
    if ood.len() != s.ood0 || sumcheck0.len() != k0 || mask0.is_some() != zk {
        return Err(WhirError::Shape);
    }
    let omegas = t.challenge_exts(s.ood0);
    t.absorb_ext(b"whir/ood", ood);
    let gamma = t.challenge_ext();
    let mut points: Vec<Vec<Ext5>> = claims.iter().map(|(z, _)| claim_point(z, m)).collect();
    points.extend(omegas.iter().map(|w| pow_point(*w, m)));
    let values = claims.iter().map(|c| c.1).chain(ood.iter().copied());
    let mut coef = Ext5::ONE;
    let mut sigma = Ext5::ZERO;
    let mut terms = Vec::with_capacity(points.len());
    for (point, v) in points.into_iter().zip(values) {
        sigma += coef * v;
        terms.push(Term { coef, offset: 0, point });
        coef *= gamma;
    }
    let mut r = Vec::with_capacity(k0);
    for msg in sumcheck0 {
        let (ri, next) = sumcheck_step(t, sigma, *msg);
        sigma = next;
        r.push(ri);
    }
    let beta = mask0.map(|mu| {
        t.absorb_ext(b"whir/mask", &[mu]);
        let beta = t.challenge_ext();
        sigma += beta * mu;
        beta
    });
    Ok((terms, sigma, r, beta))
}

/// Verify a [`PairProof`] of `claims[0]` on `commitments[0]` and `claims[1]` on `commitments[1]`.
pub fn verify_pair(
    params: &PairParams,
    commitments: [&Commitment; 2],
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    proof: &PairProof,
    transcript: &mut Transcript,
) -> Result<(), WhirError> {
    verify_pair_with_rem(params, commitments, claims, None, proof, transcript)
}

/// Verify a [`PairProof`] with an optional third split-batch remainder commitment `rem`.
pub fn verify_pair_with_rem(
    params: &PairParams,
    commitments: [&Commitment; 2],
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    rem_in: Option<(&Commitment, &[(Vec<Ext5>, Ext5)])>,
    proof: &PairProof,
    transcript: &mut Transcript,
) -> Result<(), WhirError> {
    let ps = &params.schedule;
    if ps.prefix_rounds == 0 || ps.prefix_rounds > ps.single.rounds.len()
        || ps.single.rounds.len() > dsig_field::fp::TWO_ADICITY || ps.b_single.rounds.is_empty()
        || ps.g_rounds.len() > dsig_field::fp::TWO_ADICITY || ps.rem.as_ref().is_some_and(|rm| rm.single.rounds.is_empty())
    {
        return Err(WhirError::Shape);
    }
    let a_pre_doms: Vec<usize> = ps.single.rounds[..ps.prefix_rounds].iter().map(|r| r.log_domain).collect();
    let a_pre_folds: Vec<usize> = ps.single.rounds[..ps.prefix_rounds].iter().map(|r| r.fold_vars).collect();
    let b0 = ps.b_single.rounds[0];
    let g_doms: Vec<usize> = ps.g_rounds.iter().map(|r| r.log_domain).collect();
    let g_folds: Vec<usize> = ps.g_rounds.iter().map(|r| r.fold_vars).collect();
    let grind = ps.single.rounds[0].grind_bits;
    let rem_arg = ps.rem.as_ref().map(|rm| {
        let r0 = rm.single.rounds[0];
        (rm.single.config.num_vars, r0.log_domain, r0.fold_vars, rm.merge_g_round)
    });
    let canonical = PairSchedule::staggered(
        ps.config,
        a_pre_doms,
        a_pre_folds,
        ps.b_single.config.num_vars,
        b0.log_domain,
        b0.fold_vars,
        rem_arg,
        g_doms,
        g_folds,
        grind,
    )
    .map_err(|_| WhirError::Shape)?;
    if *ps != canonical {
        return Err(WhirError::Shape);
    }

    let t = transcript;
    let (a_params, b_params, rem_params) = bind_pair_full(params, commitments, claims, rem_in, t)?;
    let n_nonces = if grind > 0 { ps.prefix_rounds + ps.g_rounds.len() } else { 0 };
    if proof.prefix_rounds.len() != ps.prefix_rounds - 1
        || proof.rem_opening.is_some() != ps.rem.is_some()
        || proof.rounds.len() != ps.g_rounds.len()
        || proof.final_poly.len() != ps.final_dim
        || proof.g_ood.len() != ps.g_ood
        || proof.pow_nonces.len() != n_nonces
    {
        return Err(WhirError::Shape);
    }

    // 1. Verify A's round 0 and any staggered prefix rounds `1..prefix_rounds`.
    let (mut a_terms, mut a_sigma, mut a_r_all, mut a_beta_last) = verify_round0_steps(
        &ps.single,
        claims[0],
        &proof.ood[0],
        &proof.sumcheck0[0],
        proof.mask0[0],
        t,
    )?;
    let mut a_r_last = a_r_all.clone();
    let mut a_root = commitments[0].root;
    let a_nonce = commitments[0].tree_nonce.as_ref();
    let mut round_idx = 0usize;

    for (p, rp) in proof.prefix_rounds.iter().enumerate() {
        let cur = ps.single.rounds[p];
        let next = ps.single.rounds[p + 1];
        if rp.sumcheck.len() != next.fold_vars
            || rp.mask_claim.is_some()
            || rp.next_root.is_none()
            || rp.next_ood.len() != cur.ood_next
        {
            return Err(WhirError::Shape);
        }
        let next_root = rp.next_root.expect("checked");
        t.absorb_digest(b"whir/root", &next_root);
        let omegas = t.challenge_exts(cur.ood_next);
        t.absorb_ext(b"whir/ood", &rp.next_ood);
        check_grinding(t, &cur, proof.pow_nonces.get(round_idx).copied(), round_idx)?;
        round_idx += 1;
        let queries = sample_queries(t, &cur);
        let open_cur = if p == 0 { &proof.opening0[0] } else { &proof.prefix_rounds[p - 1].opening };
        let shift = if p == 0 {
            folded_values(&a_params, 0, &a_root, a_nonce, open_cur, &queries, &a_r_last, a_beta_last)?
        } else {
            folded_values_at(cur, p, false, &a_root, None, open_cur, &queries, &a_r_last, None)?
        };
        let gamma = t.challenge_ext();
        let cs = powers_from_one(gamma, omegas.len() + queries.len());
        let offset = a_r_all.len();
        let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(cur.log_domain, cur.fold_vars, q)));
        for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas.iter().copied().chain(ys)) {
            a_sigma += *c * *v;
            a_terms.push(Term { coef: *c, offset, point: pow_point(y, ps.single.vars - offset) });
        }
        a_root = next_root;

        let mut r_next = Vec::with_capacity(next.fold_vars);
        for msg in &rp.sumcheck {
            let (ri, next_s) = sumcheck_step(t, a_sigma, *msg);
            a_sigma = next_s;
            r_next.push(ri);
        }
        a_r_all.extend_from_slice(&r_next);
        a_r_last = r_next;
        a_beta_last = None;
    }

    // 2. Verify B's round 0, then combine into stacked oracle `G`.
    let (b_terms, b_sigma, b_r, b_beta) = verify_round0_steps(
        &ps.b_single,
        claims[1],
        &proof.ood[1],
        &proof.sumcheck0[1],
        proof.mask0[1],
        t,
    )?;
    let xi = t.challenge_ext();
    let mut sigma = a_sigma + xi * b_sigma;
    let mut terms = Vec::with_capacity(a_terms.len() + b_terms.len());
    let a_pre_folds = a_r_all.len();
    for term in &a_terms {
        let take = a_pre_folds - term.offset;
        let mut point = vec![Ext5::ZERO];
        point.extend_from_slice(&term.point[take..]);
        terms.push(Term {
            coef: term.coef * eq_eval(&term.point[..take], &a_r_all[term.offset..]),
            offset: 0,
            point,
        });
    }
    let b_k0 = b_r.len();
    for term in &b_terms {
        let mut point = vec![Ext5::ONE];
        point.extend_from_slice(&term.point[b_k0..]);
        terms.push(Term {
            coef: xi * term.coef * eq_eval(&term.point[..b_k0], &b_r),
            offset: 0,
            point,
        });
    }

    // 3. Verify `G` root/OOD and merge openings of `A` and `B`.
    let mut caps = Vec::with_capacity(2);
    let mut cur_vars = (ps.single.vars - a_pre_folds) + 1;
    t.absorb_digest(b"whir/root", &proof.g_root);
    let omegas = t.challenge_exts(ps.g_ood);
    t.absorb_ext(b"whir/ood", &proof.g_ood);

    let a_last = ps.single.rounds[ps.prefix_rounds - 1];
    check_grinding(t, &a_last, proof.pow_nonces.get(round_idx).copied(), round_idx)?;
    let merge_round_label = round_idx;
    round_idx += 1;

    let shared_queries = a_last.fibers() == b0.fibers() && a_last.queries == b0.queries;
    let q_a = sample_queries(t, &a_last);
    let q_b = if shared_queries { q_a.clone() } else { sample_queries(t, &b0) };

    let shift_a = if ps.prefix_rounds == 1 {
        folded_values(&a_params, 0, &a_root, a_nonce, &proof.opening0[0], &q_a, &a_r_last, a_beta_last)?
    } else {
        folded_values_at(
            a_last,
            merge_round_label,
            false,
            &a_root,
            None,
            &proof.prefix_rounds[ps.prefix_rounds - 2].opening,
            &q_a,
            &a_r_last,
            None,
        )?
    };
    let mut shift_b = folded_values(&b_params, 0, &commitments[1].root, commitments[1].tree_nonce.as_ref(), &proof.opening0[1], &q_b, &b_r, b_beta)?;
    if weak() {
        shift_b.clear();
    }

    let gamma = t.challenge_ext();
    let cs = powers_from_one(gamma, omegas.len() + shift_a.len() + shift_b.len());
    caps.extend(DegreeCap::new(a_last, b0, gamma, cs.len()));
    for ((c, v), w) in cs.iter().zip(proof.g_ood.iter()).zip(&omegas) {
        sigma += *c * *v;
        terms.push(Term { coef: *c, offset: 0, point: pow_point(*w, cur_vars) });
    }
    for (i, v) in shift_a.iter().enumerate() {
        let c = cs[omegas.len() + i];
        sigma += c * *v;
        let y = Ext5::from_base(fiber_point(a_last.log_domain, a_last.fold_vars, q_a[i]));
        let mut point = vec![Ext5::ZERO];
        point.extend(pow_point(y, cur_vars - 1));
        terms.push(Term { coef: c, offset: 0, point });
    }
    for (i, v) in shift_b.iter().enumerate() {
        let c = cs[omegas.len() + shift_a.len() + i];
        sigma += c * *v;
        let y = Ext5::from_base(fiber_point(b0.log_domain, b0.fold_vars, q_b[i]));
        let mut point = vec![Ext5::ONE];
        point.extend(pow_point(y, cur_vars - 1));
        terms.push(Term { coef: c, offset: 0, point });
    }

    // 4. Verify shared rounds of `G` (including optional `rem` merge and final-round leaf recovery).
    let mut r_all = Vec::new();
    let mut root = proof.g_root;
    let last = ps.g_rounds.len() - 1;
    for (j, (spec, rp)) in ps.g_rounds.iter().zip(&proof.rounds).enumerate() {
        if rp.sumcheck.len() != spec.fold_vars
            || rp.mask_claim.is_some()
            || rp.next_root.is_some() != (j < last)
            || rp.next_ood.len() != spec.ood_next
        {
            return Err(WhirError::Shape);
        }
        let mut r = Vec::with_capacity(spec.fold_vars);
        for msg in &rp.sumcheck {
            let (ri, next) = sumcheck_step(t, sigma, *msg);
            sigma = next;
            r.push(ri);
        }
        r_all.extend_from_slice(&r);
        if j < last {
            let merging_rem = ps.rem.as_ref().is_some_and(|rm| rm.merge_g_round == j + 1);
            if merging_rem {
                let (rc, rcls) = rem_in.expect("rem checked");
                let r_params = rem_params.as_ref().expect("rem params");
                let rm_open = proof.rem_opening.as_ref().expect("shape checked");
                let (rem_terms, rem_sigma, rem_r, rem_beta) = verify_round0_steps(
                    &r_params.schedule,
                    rcls,
                    &rm_open.ood,
                    &rm_open.sumcheck0,
                    rm_open.mask0,
                    t,
                )?;
                let xi_rem = t.challenge_ext();
                sigma += xi_rem * rem_sigma;
                // Fold existing `terms` over `r_all`, prepend selector bit `0`, reset `r_all`.
                let folded_len = r_all.len();
                let mut new_terms = Vec::with_capacity(terms.len() + rem_terms.len());
                for term in &terms {
                    let take = folded_len - term.offset;
                    let mut point = vec![Ext5::ZERO];
                    point.extend_from_slice(&term.point[take..]);
                    new_terms.push(Term {
                        coef: term.coef * eq_eval(&term.point[..take], &r_all[term.offset..]),
                        offset: 0,
                        point,
                    });
                }
                let rk0 = rem_r.len();
                for term in &rem_terms {
                    let mut point = vec![Ext5::ONE];
                    point.extend_from_slice(&term.point[rk0..]);
                    new_terms.push(Term {
                        coef: xi_rem * term.coef * eq_eval(&term.point[..rk0], &rem_r),
                        offset: 0,
                        point,
                    });
                }
                terms = new_terms;
                cur_vars = (cur_vars - folded_len) + 1;
                for cap in &mut caps {
                    cap.stack_on_left(&r_all);
                }
                r_all.clear();

                let next_root = rp.next_root.expect("shape checked");
                t.absorb_digest(b"whir/root", &next_root);
                let omegas = t.challenge_exts(spec.ood_next);
                t.absorb_ext(b"whir/ood", &rp.next_ood);
                check_grinding(t, spec, proof.pow_nonces.get(round_idx).copied(), round_idx)?;
                let cur_label = round_idx;
                round_idx += 1;

                let rem0 = r_params.schedule.rounds[0];
                let q_g = sample_queries(t, spec);
                let q_r = sample_queries(t, &rem0);
                let shift_g = folded_values_at(*spec, cur_label, false, &root, None, &rp.opening, &q_g, &r, None)?;
                let shift_r = folded_values(r_params, 0, &rc.root, rc.tree_nonce.as_ref(), &rm_open.opening0, &q_r, &rem_r, rem_beta)?;

                let gamma = t.challenge_ext();
                let cs = powers_from_one(gamma, omegas.len() + shift_g.len() + shift_r.len());
                caps.extend(DegreeCap::new(*spec, rem0, gamma, cs.len()));
                for ((c, v), w) in cs.iter().zip(rp.next_ood.iter()).zip(&omegas) {
                    sigma += *c * *v;
                    terms.push(Term { coef: *c, offset: 0, point: pow_point(*w, cur_vars) });
                }
                for (i, v) in shift_g.iter().enumerate() {
                    let c = cs[omegas.len() + i];
                    sigma += c * *v;
                    let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q_g[i]));
                    let mut point = vec![Ext5::ZERO];
                    point.extend(pow_point(y, cur_vars - 1));
                    terms.push(Term { coef: c, offset: 0, point });
                }
                for (i, v) in shift_r.iter().enumerate() {
                    let c = cs[omegas.len() + shift_g.len() + i];
                    sigma += c * *v;
                    let y = Ext5::from_base(fiber_point(rem0.log_domain, rem0.fold_vars, q_r[i]));
                    let mut point = vec![Ext5::ONE];
                    point.extend(pow_point(y, cur_vars - 1));
                    terms.push(Term { coef: c, offset: 0, point });
                }
                root = next_root;
            } else {
                let next_root = rp.next_root.expect("shape checked");
                t.absorb_digest(b"whir/root", &next_root);
                let omegas = t.challenge_exts(spec.ood_next);
                t.absorb_ext(b"whir/ood", &rp.next_ood);
                check_grinding(t, spec, proof.pow_nonces.get(round_idx).copied(), round_idx)?;
                let cur_label = round_idx;
                round_idx += 1;
                let queries = sample_queries(t, spec);
                let shift = folded_values_at(*spec, cur_label, false, &root, None, &rp.opening, &queries, &r, None)?;
                let gamma = t.challenge_ext();
                let cs = powers_from_one(gamma, omegas.len() + queries.len());
                let offset = r_all.len();
                let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q)));
                for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas.iter().copied().chain(ys)) {
                    sigma += *c * *v;
                    terms.push(Term { coef: *c, offset, point: pow_point(y, cur_vars - offset) });
                }
                root = next_root;
            }
        } else {
            t.absorb_ext(b"whir/final", &proof.final_poly);
            check_grinding(t, spec, proof.pow_nonces.get(round_idx).copied(), round_idx)?;
            let queries = sample_queries(t, spec);
            verify_compressed_final(*spec, round_idx, &root, &rp.opening, &queries, &r, &proof.final_poly)?;
        }
    }
    let cap_sum = final_cap_sum(&caps, &r_all, &proof.final_poly, ps.final_vars);
    if final_weighted_sum(&terms, &r_all, &proof.final_poly, ps.final_vars) + cap_sum != sigma {
        return Err(WhirError::FinalClaim);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedule::{DEFAULT_TARGET_BITS, Regime};
    use crate::{commit, open, verify};
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;

    fn params(n: usize, zk: bool) -> PairParams {
        let cfg = Config { num_vars: n, fold: crate::schedule::DEFAULT_FOLD, regime: Regime::UniqueDecoding, target_bits: DEFAULT_TARGET_BITS, zk };
        let single = WhirParams::with_config(cfg).unwrap();
        let s = &single.schedule;
        let mut g: Vec<usize> = s.rounds[1..].iter().map(|r| r.fold_vars).collect();
        *g.last_mut().unwrap() += 1;
        let cfg = Config { regime: Regime::UniqueDecoding, target_bits: DEFAULT_TARGET_BITS, ..s.config };
        PairParams::new(cfg, s.rounds[0].log_domain, s.rounds[0].fold_vars, g).expect("pair schedule")
    }

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    fn make_one(p: &WhirParams, rng: &mut XofRng) -> (Commitment, ProverState, Claims) {
        let n = p.num_vars();
        let evals: Vec<Fp> = (0..1 << n).map(|_| rng.fp()).collect();
        let (c, st) = commit(p, &evals, rng);
        let claims: Claims = (0..3)
            .map(|_| {
                let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                let v = mle_eval_base(&evals, &z);
                (z, v)
            })
            .collect();
        (c, st, claims)
    }

    fn instance(p: &PairParams, _n: usize, seed: u8) -> ([Commitment; 2], [ProverState; 2], [Claims; 2]) {
        let mut rng = XofRng::from_seed([seed; 32]);
        let a = make_one(&p.single(), &mut rng);
        let b = make_one(&p.b_single(), &mut rng);
        ([a.0, b.0], [a.1, b.1], [a.2, b.2])
    }

    fn prove(p: &PairParams, st: [ProverState; 2], claims: &[Claims; 2]) -> PairProof {
        let [a, b] = st;
        open_pair(p, a, b, [&claims[0], &claims[1]], &mut Transcript::new(b"pair")).unwrap()
    }

    fn check(p: &PairParams, c: &[Commitment; 2], claims: &[Claims; 2], proof: &PairProof) -> Result<(), WhirError> {
        verify_pair(p, [&c[0], &c[1]], [&claims[0], &claims[1]], proof, &mut Transcript::new(b"pair"))
    }

    #[test]
    fn honest_pair_verifies_and_bound_holds() {
        for zk in [false, true] {
            let n = 12;
            let p = params(n, zk);
            let (c, st, claims) = instance(&p, n, 1);
            let proof = prove(&p, st, &claims);
            assert_eq!(check(&p, &c, &claims, &proof), Ok(()), "zk={zk}");
            assert!(proof.to_bytes().len() <= p.schedule.proof_bytes_max, "zk={zk}");
        }
    }

    #[test]
    fn staggered_unequal_pairs_and_three_commitment_split_verify_and_reject_tampering() {
        // Unequal sizes with delta = 2 (single round-0 fold difference) and delta = 5 (multi-round prefix on A).
        for (na, nb, nrem) in [(14, 12, None), (16, 11, None), (15, 13, Some(12))] {
            let p = PairParams::staggered_with_grinding(na, nb, nrem, 8).expect("staggered schedule");
            let mut rng = XofRng::from_seed([(na + nb) as u8; 32]);
            let a = make_one(&p.single(), &mut rng);
            let b = make_one(&p.b_single(), &mut rng);
            let rem = p.rem_single().map(|rp| make_one(&rp, &mut rng));
            let (rem_c, rem_st, rem_cls) = match rem {
                Some((c, st, cls)) => (Some(c), Some(st), Some(cls)),
                None => (None, None, None),
            };
            let proof = open_pair_with_rem(
                &p,
                a.1,
                b.1,
                [&a.2, &b.2],
                rem_st.map(|st| (st, rem_cls.as_ref().unwrap().as_slice())),
                &mut Transcript::new(b"stagger"),
            )
            .unwrap();
            let rem_v = rem_c.as_ref().map(|c| (c, rem_cls.as_ref().unwrap().as_slice()));
            assert_eq!(
                verify_pair_with_rem(&p, [&a.0, &b.0], [&a.2, &b.2], rem_v, &proof, &mut Transcript::new(b"stagger")),
                Ok(()),
                "na={na} nb={nb} nrem={nrem:?}"
            );
            let bytes = proof.to_bytes();
            assert!(bytes.len() <= p.schedule.proof_bytes_max, "bytes {} > max {}", bytes.len(), p.schedule.proof_bytes_max);
            assert_eq!(PairProof::from_bytes(&bytes), Ok(proof.clone()));

            // Reject tampered A, B, and (if present) rem openings.
            let mut bad_a = proof.clone();
            bad_a.opening0[0].base[0] += Fp::ONE;
            assert!(verify_pair_with_rem(&p, [&a.0, &b.0], [&a.2, &b.2], rem_v, &bad_a, &mut Transcript::new(b"stagger")).is_err());

            let mut bad_b = proof.clone();
            bad_b.opening0[1].base[0] += Fp::ONE;
            assert!(verify_pair_with_rem(&p, [&a.0, &b.0], [&a.2, &b.2], rem_v, &bad_b, &mut Transcript::new(b"stagger")).is_err());

            if let Some(rm) = &proof.rem_opening {
                let mut bad_r = proof.clone();
                bad_r.rem_opening.as_mut().unwrap().opening0.base[0] += Fp::ONE;
                assert!(verify_pair_with_rem(&p, [&a.0, &b.0], [&a.2, &b.2], rem_v, &bad_r, &mut Transcript::new(b"stagger")).is_err());
                let _ = rm;
            }
        }
    }

    #[test]
    fn pair_is_smaller_than_two_single_openings() {
        let n = 14;
        let p = params(n, true);
        let single = p.single();
        let (c, st, claims) = instance(&p, n, 2);
        let proof = prove(&p, st, &claims);
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        let pair = proof.to_bytes().len();
        let (c2, st2, claims2) = instance(&p, n, 2);
        let mut two = 0;
        for (x, st) in st2.into_iter().enumerate() {
            let proof = open(&single, st, &claims2[x], &mut Transcript::new(b"one")).unwrap();
            verify(&single, &c2[x], &claims2[x], &proof, &mut Transcript::new(b"one")).unwrap();
            two += proof.to_bytes().len();
        }
        assert!(pair < two, "pair {pair} >= two singles {two}");
    }

    #[test]
    fn false_claim_on_either_commitment_is_rejected() {
        let n = 12;
        let p = params(n, true);
        for x in 0..2 {
            let (c, st, mut claims) = instance(&p, n, 3);
            claims[x][1].1 += Ext5::ONE;
            let proof = prove(&p, st, &claims);
            assert!(check(&p, &c, &claims, &proof).is_err(), "commitment {x}");
        }
    }

    #[test]
    fn swapped_commitments_and_tampered_openings_are_rejected() {
        let n = 12;
        let p = params(n, true);
        let (c, st, claims) = instance(&p, n, 4);
        let proof = prove(&p, st, &claims);
        assert!(check(&p, &[c[1], c[0]], &claims, &proof).is_err());
        let mut bad = proof.clone();
        bad.opening0[1].base[0] += Fp::ONE;
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Merkle { round: 0 }));
        let mut bad = proof.clone();
        bad.rounds[0].sumcheck[0][0] += Ext5::ONE;
        assert!(check(&p, &c, &claims, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds[0].opening.ext[0] += Ext5::ONE;
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Merkle { round: 1 }));
    }

    #[test]
    fn johnson_linear_pair_uses_and_checks_g_ood() {
        let n = 12;
        let p = PairParams::shipped(n).expect("shipped pair");
        assert_eq!(p.schedule.config.regime, Regime::JohnsonLinear);
        assert!(p.schedule.g_ood > 0);
        let (c, st, claims) = instance(&p, n, 6);
        let proof = prove(&p, st, &claims);
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        let mut bad = proof.clone();
        bad.g_ood[0] += Ext5::ONE;
        assert!(check(&p, &c, &claims, &bad).is_err());
    }

    #[test]
    fn encoding_round_trips_and_is_strict() {
        let n = 12;
        let p = params(n, true);
        let (c, st, claims) = instance(&p, n, 7);
        let proof = prove(&p, st, &claims);
        let bytes = proof.to_bytes();
        let back = PairProof::from_bytes(&bytes).unwrap();
        assert_eq!(back, proof);
        assert_eq!(check(&p, &c, &claims, &back), Ok(()));
        assert_eq!(PairProof::from_bytes(&bytes[..bytes.len() - 1]), Err(WhirError::Encoding));
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(PairProof::from_bytes(&long), Err(WhirError::Encoding));
        let flag = 4 + 40 * proof.ood[0].len() + 4 + 80 * proof.sumcheck0[0].len();
        assert_eq!(bytes[flag], 1);
        let mut bad = bytes.clone();
        bad[flag] = 2;
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
        let base = flag + 1 + 40 + 4;
        let mut bad = bytes.clone();
        bad[base..base + 8].copy_from_slice(&(dsig_field::fp::P).to_le_bytes());
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
        let ext = bytes.len() - 40 * proof.final_poly.len();
        let mut bad = bytes.clone();
        bad[ext..ext + 8].copy_from_slice(&(dsig_field::fp::P).to_le_bytes());
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
    }

    #[test]
    fn b_half_constraints_are_load_bearing() {
        let n = 12;
        let p = params(n, true);
        let (c, st, mut claims) = instance(&p, n, 5);
        claims[1][0].1 += Ext5::ONE;
        hooks::FORGE.with(|f| f.set(true));
        hooks::WEAK.with(|f| f.set(true));
        let forged = prove(&p, st, &claims);
        let weak = check(&p, &c, &claims, &forged);
        hooks::WEAK.with(|f| f.set(false));
        hooks::FORGE.with(|f| f.set(false));
        assert_eq!(weak, Ok(()), "the weakened verifier accepts the forgery");
        assert!(check(&p, &c, &claims, &forged).is_err(), "the real verifier rejects it");
    }

    #[test]
    fn ground_pair_verifies_and_refuses_changed_or_unground_nonces() {
        use crate::verifier::grind_hooks::{UNCHECKED, UNGROUND};
        let n = 12;
        let pp = crate::plans::pair_plan(n).unwrap();
        let cfg = Config { num_vars: n, fold: crate::schedule::DEFAULT_FOLD, regime: pp.regime, target_bits: DEFAULT_TARGET_BITS, zk: true };
        let p = PairParams::with_domains_grinding(cfg, pp.log_domain0, pp.k0, pp.g_log_domains.to_vec(), pp.g_folds.to_vec(), 10).unwrap();
        let plain = PairParams::with_domains_grinding(cfg, pp.log_domain0, pp.k0, pp.g_log_domains.to_vec(), pp.g_folds.to_vec(), 0).unwrap();
        assert!(p.schedule.proof_bytes_max < plain.schedule.proof_bytes_max);
        let (c, st, claims) = instance(&p, n, 9);
        let proof = prove(&p, st, &claims);
        assert_eq!(proof.pow_nonces.len(), 1 + p.schedule.g_rounds.len());
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        assert!(proof.to_bytes().len() <= p.schedule.proof_bytes_max);
        assert_eq!(PairProof::from_bytes(&proof.to_bytes()).as_ref(), Ok(&proof));
        for i in 0..proof.pow_nonces.len() {
            let mut bad = proof.clone();
            bad.pow_nonces[i] ^= 1;
            assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::ProofOfWork { round: i }), "nonce {i}");
        }
        let mut bad = proof.clone();
        bad.pow_nonces.clear();
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Shape));

        let mut g_changed = p.clone();
        let last = g_changed.schedule.g_rounds.len() - 1;
        g_changed.schedule.g_rounds[last].grind_bits += 1;
        assert_ne!(g_changed.schedule.descriptor(), p.schedule.descriptor());
        assert_eq!(check(&g_changed, &c, &claims, &proof), Err(WhirError::Shape), "not a canonical pair schedule");

        UNGROUND.with(|x| x.set(true));
        UNCHECKED.with(|x| x.set(true));
        let (c, st, claims) = instance(&p, n, 10);
        let lazy = prove(&p, st, &claims);
        UNGROUND.with(|x| x.set(false));
        assert_eq!(check(&p, &c, &claims, &lazy), Ok(()), "a verifier without proof of work accepts it");
        UNCHECKED.with(|x| x.set(false));
        assert!(matches!(check(&p, &c, &claims, &lazy), Err(WhirError::ProofOfWork { .. })));
    }
}
