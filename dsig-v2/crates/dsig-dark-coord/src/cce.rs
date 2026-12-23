//! Dark Coarse Correlated Equilibrium (`CCE`) mediator with exact rational LP + integer Farkas
//! certificate verification and 3-custodian actively-secure private action delivery.
//!
//! A finite $N$-player game with per-player action counts $A_0, \dots, A_{N-1}$ admits a coarse
//! correlated equilibrium $\sigma \in \Delta(\prod_i A_i)$ whenever:
//! 1. $\sigma_s \ge 0$ and $\sum_s \sigma_s = 1$ (valid probability distribution on the simplex),
//! 2. for every player $i$ and fixed deviation $a'_i \in A_i$,
//!    $\sum_s \sigma_s (u_i(a'_i, s_{-i}) - u_i(s)) \le 0$ (zero coarse regret).
//!
//! [`CceCert`] locks $\sigma$ with:
//! - exact integer simplex and zero-regret checks over the support (mirroring
//!   `Dsig.DarkCoord.CceSound.checkCceCert`),
//! - an exact rational primal-dual [`LpCertificate`] over the support, and
//! - an integer Farkas optimality lock verified by `dsig_certs::lrat_farkas::check_farkas_unsat`.
//!
//! [`CceMediator`] samples one joint profile $s \sim \sigma$ inside 3-custodian actively-secure
//! replicated MPC ([`Checked`]): uniform randomness, oblivious CDF prefix comparisons, and
//! one-hot action selection run completely under sacrificed-triple verification before opening
//! only each player's one-time-padded action `a_i ^ pad_i`.

use crate::active::Checked;
use crate::circuit::{Bits, Replicated, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::optcert::cce::{Commit, Polymatrix};
use crate::optcert::lp::{CertError, GapBound, Lp, LpCertificate, Q, Row, Sense, q, q_frac};
use crate::optcert::simplex::{self, SimplexError};
use crate::{Digest, Error};
use dsig_certs::lrat_farkas::{Inequality, check_farkas_unsat};
use dsig_field::keccak::hash_leaf;
use dsig_field::rng::XofRng;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// Common interface for finite $N$-player normal-form games and polymatrix games.
pub trait PayoffGame {
    fn players(&self) -> usize;
    fn player_actions(&self, player: usize) -> usize;
    fn is_valid_profile(&self, profile: &[u16]) -> bool;
    fn payoff(&self, player: usize, profile: &[u16]) -> i128;
    fn deviation_payoff(&self, player: usize, alt_action: u16, profile: &[u16]) -> i128;

    fn joint_welfare(&self, profile: &[u16]) -> i128 {
        (0..self.players()).map(|i| self.payoff(i, profile)).sum()
    }
}

impl PayoffGame for Polymatrix {
    fn players(&self) -> usize {
        self.agents()
    }

    fn player_actions(&self, _player: usize) -> usize {
        self.actions()
    }

    fn is_valid_profile(&self, profile: &[u16]) -> bool {
        self.is_profile(profile)
    }

    fn payoff(&self, player: usize, profile: &[u16]) -> i128 {
        self.util(player, profile)
    }

    fn deviation_payoff(&self, player: usize, alt_action: u16, profile: &[u16]) -> i128 {
        self.dev_pay(player, alt_action, profile)
    }
}

/// General $N$-player finite game with arbitrary per-player action counts $A_0, \dots, A_{N-1}$.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteGame {
    actions: Vec<usize>,
    strides: Vec<usize>,
    payoffs: Vec<Vec<i64>>,
}

impl FiniteGame {
    /// Build an $N$-player game from per-player action counts `actions` and payoff tables
    /// `payoffs[player][profile_idx]` indexed in row-major mixed-radix order.
    pub fn new(actions: Vec<usize>, payoffs: Vec<Vec<i64>>) -> Option<Self> {
        let n = actions.len();
        if n == 0 || payoffs.len() != n || actions.iter().any(|&a| a == 0 || a > u16::MAX as usize) {
            return None;
        }
        let mut total = 1usize;
        let mut strides = vec![1usize; n];
        for i in (0..n).rev() {
            strides[i] = total;
            total = total.checked_mul(actions[i])?;
        }
        if payoffs.iter().any(|p| p.len() != total) {
            return None;
        }
        Some(Self { actions, strides, payoffs })
    }

    /// Convert a small [`Polymatrix`] game into an explicit [`FiniteGame`] table.
    pub fn from_polymatrix(g: &Polymatrix) -> Option<Self> {
        let n = g.agents();
        let m = g.actions();
        let actions = vec![m; n];
        let mut total = 1usize;
        for _ in 0..n {
            total = total.checked_mul(m)?;
        }
        let profiles = g.all_profiles();
        if profiles.len() != total {
            return None;
        }
        let mut payoffs = vec![Vec::with_capacity(total); n];
        for s in &profiles {
            for i in 0..n {
                payoffs[i].push(i64::try_from(g.util(i, s)).ok()?);
            }
        }
        Self::new(actions, payoffs)
    }

    fn profile_index(&self, profile: &[u16]) -> Option<usize> {
        if !self.is_valid_profile(profile) {
            return None;
        }
        let mut idx = 0usize;
        for (i, &a) in profile.iter().enumerate() {
            idx += (a as usize) * self.strides[i];
        }
        Some(idx)
    }

    /// Enumerate all $\prod_i |A_i|$ pure joint profiles in lexicographic order.
    pub fn all_profiles(&self) -> Vec<Vec<u16>> {
        let total = self.payoffs[0].len();
        (0..total)
            .map(|mut k| {
                let mut s = vec![0u16; self.actions.len()];
                for i in (0..self.actions.len()).rev() {
                    let a = self.actions[i];
                    s[i] = (k % a) as u16;
                    k /= a;
                }
                s
            })
            .collect()
    }
}

impl PayoffGame for FiniteGame {
    fn players(&self) -> usize {
        self.actions.len()
    }

    fn player_actions(&self, player: usize) -> usize {
        self.actions[player]
    }

    fn is_valid_profile(&self, profile: &[u16]) -> bool {
        profile.len() == self.actions.len()
            && profile.iter().zip(&self.actions).all(|(&a, &m)| (a as usize) < m)
    }

    fn payoff(&self, player: usize, profile: &[u16]) -> i128 {
        let idx = self.profile_index(profile).expect("valid profile");
        self.payoffs[player][idx] as i128
    }

    fn deviation_payoff(&self, player: usize, alt_action: u16, profile: &[u16]) -> i128 {
        let mut dev = profile.to_vec();
        dev[player] = alt_action;
        self.payoff(player, &dev)
    }
}

/// Integer Farkas dual optimality certificate verified by `dsig_certs::lrat_farkas`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FarkasDualLock {
    /// Strict objective cutoff `level < D(y)` (minimization of `-welfare`).
    pub level: Q,
    /// Exact integer inequalities `{A x <= b, box, c^T x <= level}`.
    pub rows: Vec<Inequality>,
    /// Nonnegative integer multipliers proving `0 <= -k < 0`.
    pub multipliers: Vec<i128>,
}

/// Exact CCE certificate over a finite support of joint profiles.
#[derive(Clone, Debug)]
pub struct CceCert {
    pub support: Vec<Vec<u16>>,
    /// Scaled nonnegative integer weights (`sum > 0`) for exact sampling.
    pub weights: Vec<u64>,
    /// If `Some(k)`, `sum(weights) == 2^k` (bias-free `k`-bit MPC uniform draw).
    pub log_scale: Option<u32>,
    /// Exact rational primal-dual LP certificate over `support`.
    pub lp_cert: Option<LpCertificate>,
    /// Integer Farkas certificate proving no CCE on `support` achieves strictly better welfare
    /// than `-farkas_lock.level`.
    pub farkas_lock: Option<FarkasDualLock>,
}

/// Summary returned upon successful [`CceCert::verify`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CceVerified {
    pub total_weight: u128,
    pub expected_welfare: Q,
    pub dual_welfare_bound: Option<Q>,
    pub farkas_checked: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CceMediatorError {
    EmptySupport,
    ShapeMismatch,
    InvalidProfile(usize),
    ZeroTotalWeight,
    WeightScaleMismatch { expected: u128, got: u128 },
    PositiveRegret { player: usize, alt_action: u16, regret: BigInt },
    NegativeMargin,
    MarginOnZeroRow { player: usize, alt_action: u16 },
    Infeasible,
    Simplex(SimplexError),
    LpCert(CertError),
    FarkasRejected,
    /// The dual certificate, scaled to integers, does not fit `i128`.
    FarkasOutOfRange,
    WeightsOverflowU64,
    NotAllCommitted,
    InvalidCommitment { player: usize },
}

/// Build the exact rational welfare-maximizing CCE LP over `support`:
/// `min -sum_k W(s_k) sigma_k` subject to `0 <= sigma_k <= 1`, `sum_k sigma_k = 1`, and
/// `sum_k (u_i(a', s_{k,-i}) - u_i(s_k)) sigma_k <= -margin` for every player `i` and action `a'`.
pub fn build_cce_lp<G: PayoffGame>(game: &G, support: &[Vec<u16>], margin: &Q) -> Result<Lp, CceMediatorError> {
    if support.is_empty() {
        return Err(CceMediatorError::EmptySupport);
    }
    if margin.is_negative() {
        return Err(CceMediatorError::NegativeMargin);
    }
    for (k, s) in support.iter().enumerate() {
        if !game.is_valid_profile(s) {
            return Err(CceMediatorError::InvalidProfile(k));
        }
    }
    let mut rows = vec![Row {
        coeffs: (0..support.len()).map(|k| (k, q(1))).collect(),
        sense: Sense::Eq,
        rhs: q(1),
    }];
    for player in 0..game.players() {
        for alt in 0..game.player_actions(player) as u16 {
            let coeffs: Vec<(usize, Q)> = support
                .iter()
                .enumerate()
                .filter_map(|(k, s)| {
                    let gain = game.deviation_payoff(player, alt, s) - game.payoff(player, s);
                    (gain != 0).then(|| (k, Q::from_integer(BigInt::from(gain))))
                })
                .collect();
            if coeffs.is_empty() {
                if margin.is_positive() {
                    return Err(CceMediatorError::MarginOnZeroRow { player, alt_action: alt });
                }
                continue;
            }
            rows.push(Row { coeffs, sense: Sense::Le, rhs: -margin.clone() });
        }
    }
    let c: Vec<Q> = support
        .iter()
        .map(|s| Q::from_integer(BigInt::from(-game.joint_welfare(s))))
        .collect();
    Ok(Lp {
        c,
        lo: vec![q(0); support.len()],
        hi: vec![q(1); support.len()],
        rows,
    })
}

fn check_scaled_regret<G: PayoffGame>(
    game: &G,
    support: &[Vec<u16>],
    weights: &[u64],
) -> Result<(u128, Q), CceMediatorError> {
    if support.is_empty() {
        return Err(CceMediatorError::EmptySupport);
    }
    if support.len() != weights.len() {
        return Err(CceMediatorError::ShapeMismatch);
    }
    let mut total: u128 = 0;
    for (k, (s, &w)) in support.iter().zip(weights).enumerate() {
        if !game.is_valid_profile(s) {
            return Err(CceMediatorError::InvalidProfile(k));
        }
        total = total.checked_add(w as u128).ok_or(CceMediatorError::WeightsOverflowU64)?;
    }
    if total == 0 {
        return Err(CceMediatorError::ZeroTotalWeight);
    }
    for player in 0..game.players() {
        let mut follow = BigInt::zero();
        for (s, &w) in support.iter().zip(weights) {
            if w != 0 {
                follow += BigInt::from(w) * BigInt::from(game.payoff(player, s));
            }
        }
        for alt in 0..game.player_actions(player) as u16 {
            let mut dev = BigInt::zero();
            for (s, &w) in support.iter().zip(weights) {
                if w != 0 {
                    dev += BigInt::from(w) * BigInt::from(game.deviation_payoff(player, alt, s));
                }
            }
            if dev > follow {
                return Err(CceMediatorError::PositiveRegret {
                    player,
                    alt_action: alt,
                    regret: dev - follow,
                });
            }
        }
    }
    let mut w_sum = BigInt::zero();
    for (s, &w) in support.iter().zip(weights) {
        if w != 0 {
            w_sum += BigInt::from(w) * BigInt::from(game.joint_welfare(s));
        }
    }
    Ok((total, Q::new(w_sum, BigInt::from(total))))
}

fn dyadic_u64_weights(x: &[Q], k: u32) -> Option<Vec<u64>> {
    if k > 62 {
        return None;
    }
    let scale = Q::from_integer(BigInt::one() << k);
    let mut w: Vec<BigInt> = x.iter().map(|v| (v * &scale).floor().to_integer()).collect();
    let total: BigInt = w.iter().sum();
    let top = (0..x.len()).max_by(|&a, &b| x[a].cmp(&x[b]).then(b.cmp(&a)))?;
    w[top] += (BigInt::one() << k) - total;
    w.into_iter().map(|v| u64::try_from(v).ok()).collect()
}

fn exact_u64_weights(x: &[Q]) -> Option<Vec<u64>> {
    let den = x.iter().fold(BigInt::one(), |l, v| l.lcm(v.denom()));
    let dq = Q::from_integer(den);
    let mut out = Vec::with_capacity(x.len());
    for v in x {
        let bi = (v * &dq).to_integer();
        out.push(u64::try_from(bi).ok()?);
    }
    Some(out)
}

/// Synthesize a verified [`CceCert`] over `support` using exact rational dual simplex + Farkas
/// optimality lock. When `dyadic_kmax > 0`, attempts dyadic rounding to `2^k` total weight for
/// rejection-free MPC sampling; otherwise uses exact scaled integer weights.
pub fn synthesize_cce_cert<G: PayoffGame>(
    game: &G,
    support: &[Vec<u16>],
    margin: &Q,
    dyadic_kmax: u32,
    pivot_cap: usize,
) -> Result<CceCert, CceMediatorError> {
    let lp_margin = build_cce_lp(game, support, margin)?;
    let solved = simplex::solve(&lp_margin, None, pivot_cap).map_err(|e| match e {
        SimplexError::Infeasible | SimplexError::RowInfeasibleOnBox(_) => CceMediatorError::Infeasible,
        other => CceMediatorError::Simplex(other),
    })?;
    let lp_exact = build_cce_lp(game, support, &q(0))?;
    // Solve the zero-margin LP too when `margin > 0` so the dual Farkas lock bounds all exact CCEs.
    let lp_cert_exact = if margin.is_positive() {
        let s0 = simplex::solve(&lp_exact, None, pivot_cap).map_err(|e| match e {
            SimplexError::Infeasible | SimplexError::RowInfeasibleOnBox(_) => CceMediatorError::Infeasible,
            other => CceMediatorError::Simplex(other),
        })?;
        s0.certificate
    } else {
        solved.certificate.clone()
    };
    let verified_lp = lp_cert_exact
        .check(&lp_exact, &GapBound::Absolute(q(0)))
        .map_err(CceMediatorError::LpCert)?;
    let cutoff = verified_lp.dual - q_frac(1, 1000);
    let (rows, multipliers) =
        lp_cert_exact.farkas_rows(&lp_exact, &cutoff).ok_or(CceMediatorError::FarkasOutOfRange)?;
    if !check_farkas_unsat(&rows, &multipliers) {
        return Err(CceMediatorError::FarkasRejected);
    }
    let farkas_lock = Some(FarkasDualLock { level: cutoff, rows, multipliers });

    let (weights, log_scale) = if dyadic_kmax > 0 {
        if let Some((k, ws)) = (0..=dyadic_kmax.min(62)).find_map(|k| {
            let ws = dyadic_u64_weights(&solved.certificate.x, k)?;
            check_scaled_regret(game, support, &ws).ok().map(|_| (k, ws))
        }) {
            (ws, Some(k))
        } else {
            let ws = exact_u64_weights(&solved.certificate.x).ok_or(CceMediatorError::WeightsOverflowU64)?;
            let tot: u128 = ws.iter().map(|&w| w as u128).sum();
            let ls = (tot.is_power_of_two()).then(|| tot.trailing_zeros());
            (ws, ls)
        }
    } else {
        let ws = exact_u64_weights(&solved.certificate.x).ok_or(CceMediatorError::WeightsOverflowU64)?;
        let tot: u128 = ws.iter().map(|&w| w as u128).sum();
        let ls = (tot.is_power_of_two()).then(|| tot.trailing_zeros());
        (ws, ls)
    };

    let cert = CceCert {
        support: support.to_vec(),
        weights,
        log_scale,
        lp_cert: Some(lp_cert_exact),
        farkas_lock,
    };
    cert.verify(game, &GapBound::Absolute(q(0)))?;
    Ok(cert)
}

impl CceCert {
    /// Verify simplex validity, exact zero coarse regret for every player and deviation, optional
    /// rational primal-dual LP certificate, and optional integer Farkas optimality lock against
    /// `dsig_certs::lrat_farkas::check_farkas_unsat`.
    pub fn verify<G: PayoffGame>(&self, game: &G, gap: &GapBound) -> Result<CceVerified, CceMediatorError> {
        let (total_weight, expected_welfare) = check_scaled_regret(game, &self.support, &self.weights)?;
        if let Some(k) = self.log_scale {
            if k > 62 {
                return Err(CceMediatorError::WeightsOverflowU64);
            }
            let expected = 1u128 << k;
            if total_weight != expected {
                return Err(CceMediatorError::WeightScaleMismatch { expected, got: total_weight });
            }
        }
        let mut dual_welfare_bound = None;
        let mut farkas_checked = false;
        if let Some(lp_cert) = &self.lp_cert {
            let lp = build_cce_lp(game, &self.support, &q(0))?;
            let ver = lp_cert.check(&lp, gap).map_err(CceMediatorError::LpCert)?;
            dual_welfare_bound = Some(-ver.dual.clone());
            if let Some(fl) = &self.farkas_lock {
                if fl.level >= ver.dual {
                    return Err(CceMediatorError::FarkasRejected);
                }
                let Some((expected_rows, _)) = lp_cert.farkas_rows(&lp, &fl.level) else {
                    return Err(CceMediatorError::FarkasRejected);
                };
                if fl.rows != expected_rows || !check_farkas_unsat(&fl.rows, &fl.multipliers) {
                    return Err(CceMediatorError::FarkasRejected);
                }
                farkas_checked = true;
            }
        } else if self.farkas_lock.is_some() {
            // Never accept a Farkas lock unbound to a verified primal-dual LP certificate over
            // `build_cce_lp(game, &self.support, &q(0))`.
            return Err(CceMediatorError::FarkasRejected);
        }
        Ok(CceVerified {
            total_weight,
            expected_welfare,
            dual_welfare_bound,
            farkas_checked,
        })
    }

    /// Canonical digest binding the verified support and scaled weights across all custodians.
    pub fn digest(&self) -> Digest {
        let mut data = b"dsig-dark-coord/cce-cert/v1".to_vec();
        data.extend_from_slice(&(self.support.len() as u64).to_le_bytes());
        for (s, &w) in self.support.iter().zip(&self.weights) {
            data.extend_from_slice(&(s.len() as u64).to_le_bytes());
            for &a in s {
                data.extend_from_slice(&a.to_le_bytes());
            }
            data.extend_from_slice(&w.to_le_bytes());
        }
        hash_leaf(&data)
    }

    /// Scaled integer distribution as `BigUint` weights matching [`crate::optcert::cce::Weights`].
    pub fn big_weights(&self) -> Vec<(Vec<u16>, BigUint)> {
        self.support
            .iter()
            .zip(&self.weights)
            .filter(|&(_, &w)| w > 0)
            .map(|(s, &w)| (s.clone(), BigUint::from(w)))
            .collect()
    }
}

/// Private one-time pad held only by player `i` to unmask their own recommended action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlayerKey(pub u64);

impl PlayerKey {
    /// Unmask player `i`'s sealed recommendation ciphertext into their private action `a_i`.
    pub fn open(self, ciphertext: u64) -> u16 {
        (ciphertext ^ self.0) as u16
    }
}

/// One player's replicated pad share delivered to custodian `party`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PadPacket {
    pub own_share: u64,
    pub next_share: u64,
}

/// Player-side key generation: returns the private [`PlayerKey`] and three custodian [`PadPacket`]s
/// (each custodian learns two of three XOR shares, completely hiding the pad).
pub fn submit_player_key(rng: &mut XofRng) -> (PlayerKey, [PadPacket; 3]) {
    let pad = rng.next_u64();
    let sh = share_word(pad, rng);
    let packets = core::array::from_fn(|p| PadPacket {
        own_share: sh.0[p],
        next_share: sh.0[(p + 1) % 3],
    });
    (PlayerKey(pad), packets)
}

fn packets_to_shares(packets: &[PadPacket; 3]) -> Result<Shares<u64>, Error> {
    for p in 0..3 {
        if packets[p].next_share != packets[(p + 1) % 3].own_share {
            return Err(Error::Deviation);
        }
    }
    Ok(Shares([
        packets[0].own_share,
        packets[1].own_share,
        packets[2].own_share,
    ]))
}

/// Actively-secure dark CCE mediator over a verified [`CceCert`].
pub struct CceMediator<G: PayoffGame> {
    game: G,
    cert: CceCert,
    verified: CceVerified,
    commits: Vec<Option<Commit>>,
}

impl<G: PayoffGame> CceMediator<G> {
    /// Construct a dark CCE mediator only if `cert` passes full simplex, zero-regret, LP, and
    /// Farkas verification.
    pub fn new(game: G, cert: CceCert, gap: &GapBound) -> Result<Self, CceMediatorError> {
        let verified = cert.verify(&game, gap)?;
        let n = game.players();
        Ok(Self {
            game,
            cert,
            verified,
            commits: vec![None; n],
        })
    }

    pub fn game(&self) -> &G {
        &self.game
    }

    pub fn cert(&self) -> &CceCert {
        &self.cert
    }

    pub fn verified(&self) -> &CceVerified {
        &self.verified
    }

    /// Record a player's ex-ante CCE commitment (must be fixed before any draw).
    pub fn commit(&mut self, player: usize, c: Commit) -> Result<(), CceMediatorError> {
        let slot = self
            .commits
            .get_mut(player)
            .ok_or(CceMediatorError::InvalidCommitment { player })?;
        if let Commit::Fixed(a) = c
            && (a as usize) >= self.game.player_actions(player)
        {
            return Err(CceMediatorError::InvalidCommitment { player });
        }
        if slot.is_some() {
            return Err(CceMediatorError::InvalidCommitment { player });
        }
        *slot = Some(c);
        Ok(())
    }

    /// Commit every player to follow their recommendation.
    pub fn commit_all_follow(&mut self) -> Result<(), CceMediatorError> {
        for p in 0..self.game.players() {
            self.commit(p, Commit::Follow)?;
        }
        Ok(())
    }

    fn resolved_commits(&self) -> Result<Vec<Commit>, Error> {
        self.commits
            .iter()
            .map(|c| c.ok_or(Error::Admission))
            .collect()
    }

    fn commits_digest(commits: &[Commit]) -> Digest {
        let mut data = b"dsig-dark-coord/cce-commits/v1".to_vec();
        data.extend_from_slice(&(commits.len() as u64).to_le_bytes());
        for c in commits {
            match c {
                Commit::Follow => data.push(0),
                Commit::Fixed(a) => {
                    data.push(1);
                    data.extend_from_slice(&a.to_le_bytes());
                }
            }
        }
        hash_leaf(&data)
    }

    /// Run one actively-secure 3-custodian private draw over a live [`Role<L>`] (`UnixRing`).
    ///
    /// Returns one masked ciphertext `ct_i = a_i ^ pad_i` per player; every `AND` gate in uniform
    /// sampling, oblivious CDF prefix comparisons, and action selection is verified by [`Checked`]
    /// sacrificed triples before `ct_0..ct_{N-1}` are opened.
    pub fn sample_dark_role<L: Channels>(
        &self,
        player_pads: &[PadPacket],
        role: &mut Role<L>,
    ) -> Result<Vec<u64>, Error> {
        let commits = self.resolved_commits()?;
        if player_pads.len() != self.game.players() {
            return Err(Error::Shape);
        }
        let cert_words = crate::proof::to_words(&self.cert.digest());
        role.agree(&cert_words)?;
        let commit_words = crate::proof::to_words(&Self::commits_digest(&commits));
        role.agree(&commit_words)?;
        let digest = |share: fn(&PadPacket) -> u64| {
            let mut bytes = b"dsig-dark-coord/cce-pads/v1".to_vec();
            for packet in player_pads {
                bytes.extend_from_slice(&share(packet).to_le_bytes());
            }
            hash_leaf(&bytes)
        };
        role.check_replicas(&digest(|p| p.own_share), &digest(|p| p.next_share))?;
        let mut pad_shares = Vec::with_capacity(player_pads.len());
        let i = role.index;
        let j = (i + 1) % 3;
        for pkt in player_pads {
            let mut s = Shares::default();
            s.0[i] = pkt.own_share;
            s.0[j] = pkt.next_share;
            pad_shares.push(s);
        }
        let mut checked = Checked::new(role);
        sample_dark_inner(&self.cert, &pad_shares, &commits, &mut checked)
    }

    /// Run one actively-secure 3-custodian private draw in-process using [`Replicated`] + [`Checked`].
    pub fn sample_dark_sim(
        &self,
        player_pads: &[[PadPacket; 3]],
        rng: &mut XofRng,
    ) -> Result<Vec<u64>, Error> {
        let commits = self.resolved_commits()?;
        if player_pads.len() != self.game.players() {
            return Err(Error::Shape);
        }
        let shares: Vec<Shares<u64>> = player_pads
            .iter()
            .map(packets_to_shares)
            .collect::<Result<_, _>>()?;
        let mut engine = Replicated::new(rng);
        let mut checked = Checked::new(&mut engine);
        sample_dark_inner(&self.cert, &shares, &commits, &mut checked)
    }
}

/// Core oblivious CDF sampling + one-time-pad sealing inside a verified [`Physical`] engine.
///
/// Prefix sums `P_j = sum_{t <= j} w_t` partition `[0, T)` into disjoint intervals `[P_{j-1}, P_j)`
/// of exact width `w_j`. Given a secret-shared uniform `r in [0, T)`, the indicator bit
/// `ind_j = (r < P_j) ^ (r < P_{j-1})` is one-hot at the unique `j*` owning `r`, and
/// `ct_i = (XOR_j select(ind_j, s_j[i], 0)) ^ pad_i` reveals zero bits about `a_i` or `a_{-i}` to
/// any single custodian.
pub(crate) fn sample_dark_inner<C: Physical>(
    cert: &CceCert,
    player_pads: &[Shares<u64>],
    commits: &[Commit],
    c: &mut C,
) -> Result<Vec<u64>, Error> {
    let mut active_support: Vec<(&[u16], u64)> = Vec::new();
    let mut prefix: Vec<u64> = Vec::new();
    let mut running: u64 = 0;
    for (s, &w) in cert.support.iter().zip(&cert.weights) {
        if w == 0 {
            continue;
        }
        running = running.checked_add(w).ok_or(Error::Shape)?;
        active_support.push((s.as_slice(), w));
        prefix.push(running);
    }
    if active_support.is_empty() || running == 0 {
        return Err(Error::Certificate);
    }
    let total = running;

    // Sample secret-shared uniform `r` in `[0, total)`.
    let r = if total == 1 {
        Shares::public(0)
    } else if total.is_power_of_two() {
        let mask = total - 1;
        c.coin_word().mask(mask)
    } else {
        let bits = 64 - (total - 1).leading_zeros();
        let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        let mut chosen = None;
        for _ in 0..128 {
            let cand = c.coin_word().mask(mask);
            let ok_bit = c.lt(cand, Shares::public(total));
            if c.reveal(ok_bit)? == 1 {
                chosen = Some(cand);
                break;
            }
        }
        chosen.ok_or(Error::Entropy)?
    };

    // Oblivious CDF prefix indicators `ind_j = (r < P_j) ^ (r < P_{j-1})`, all verified before reveal.
    let k_len = active_support.len();
    let mut indicators = Vec::with_capacity(k_len);
    let mut lt_prev = Shares::public(0);
    for (j, &pj) in prefix.iter().enumerate() {
        let lt_cur = if j + 1 == k_len {
            Shares::public(1)
        } else {
            c.lt(r, Shares::public(pj))
        };
        indicators.push(lt_cur.xor(lt_prev));
        lt_prev = lt_cur;
    }

    // Oblivious per-player action extraction + one-time-pad sealing.
    let n = player_pads.len();
    let mut sealed = Vec::with_capacity(n);
    for player in 0..n {
        let action_sh = match commits[player] {
            Commit::Fixed(a) => Shares::public(a as u64),
            Commit::Follow => {
                let mut acc = Shares::public(0);
                for (j, &(prof, _)) in active_support.iter().enumerate() {
                    let chosen = c.select(indicators[j], Shares::public(prof[player] as u64), Shares::public(0));
                    acc = acc.xor(chosen);
                }
                acc
            }
        };
        sealed.push(action_sh.xor(player_pads[player]));
    }

    c.reveal_vec(&sealed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::active::Skip;
    use crate::circuit::Deviation;
    use crate::committee::UnixRing;
    use crate::optcert::cce::{GameKind, make_game};
    use std::os::unix::net::UnixStream;
    use std::thread;

    /// Asymmetric 3-player coordination / congestion game:
    /// Player 0 has 2 actions, Player 1 has 3 actions, Player 2 has 2 actions (12 profiles).
    fn three_player_congestion_game() -> FiniteGame {
        let actions = vec![2, 3, 2];
        // Profile order: (a0, a1, a2) with a0 in 0..2, a1 in 0..3, a2 in 0..2.
        // Payoff: base preference + bonus when players pick distinct lanes, heavy penalty on collision.
        let mut p0 = Vec::with_capacity(12);
        let mut p1 = Vec::with_capacity(12);
        let mut p2 = Vec::with_capacity(12);
        for a0 in 0..2i64 {
            for a1 in 0..3i64 {
                for a2 in 0..2i64 {
                    let c01 = if a0 == a1 { 8 } else { 0 };
                    let c02 = if a0 == a2 { 9 } else { 0 };
                    let c12 = if a1 == a2 { 7 } else { 0 };
                    p0.push(10 + 2 * a0 - c01 - c02);
                    p1.push(11 + a1 - c01 - c12);
                    p2.push(9 + 3 * a2 - c02 - c12);
                }
            }
        }
        FiniteGame::new(actions, vec![p0, p1, p2]).unwrap()
    }

    #[test]
    fn cce_cert_verifies_simplex_zero_regret_and_farkas_lock_and_rejects_forgeries() {
        let g = three_player_congestion_game();
        let support = g.all_profiles();
        let cert = synthesize_cce_cert(&g, &support, &q(0), 10, 10_000).unwrap();
        let ver = cert.verify(&g, &GapBound::Absolute(q(0))).unwrap();
        assert!(ver.farkas_checked);
        assert!(ver.total_weight > 0);
        assert!(ver.dual_welfare_bound.is_some());

        // Positive-regret joint law (putting all mass on colliding profile `[0, 0, 0]`) must be rejected.
        let bad_regret = CceCert {
            support: vec![vec![0, 0, 0]],
            weights: vec![1],
            log_scale: Some(0),
            lp_cert: None,
            farkas_lock: None,
        };
        assert!(matches!(
            bad_regret.verify(&g, &GapBound::Absolute(q(0))),
            Err(CceMediatorError::PositiveRegret { .. })
        ));
        assert!(CceMediator::new(g.clone(), bad_regret, &GapBound::Absolute(q(0))).is_err());

        // Zero-total weights must be rejected despite every regret row being `0 <= 0`.
        let zero_cert = CceCert {
            support: support.clone(),
            weights: vec![0; support.len()],
            log_scale: None,
            lp_cert: None,
            farkas_lock: None,
        };
        assert_eq!(zero_cert.verify(&g, &GapBound::Absolute(q(0))), Err(CceMediatorError::ZeroTotalWeight));

        // Tampering with Farkas multiplier must be rejected.
        let mut bad_farkas = cert.clone();
        bad_farkas.farkas_lock.as_mut().unwrap().multipliers[0] = -1;
        assert_eq!(bad_farkas.verify(&g, &GapBound::Absolute(q(0))), Err(CceMediatorError::FarkasRejected));

        // Raising Farkas cutoff level to or above the dual bound must be rejected.
        let mut bad_level = cert.clone();
        bad_level.farkas_lock.as_mut().unwrap().level = -ver.dual_welfare_bound.unwrap();
        assert_eq!(bad_level.verify(&g, &GapBound::Absolute(q(0))), Err(CceMediatorError::FarkasRejected));

        // Unbound Farkas lock with `lp_cert: None` (even trivially UNSAT `0 <= -1`) must be rejected.
        let mut unbound_farkas = cert.clone();
        unbound_farkas.lp_cert = None;
        unbound_farkas.farkas_lock = Some(FarkasDualLock {
            level: q(-1000),
            rows: vec![Inequality { coeff: vec![0; support.len()], bound: -1 }],
            multipliers: vec![1],
        });
        assert_eq!(
            unbound_farkas.verify(&g, &GapBound::Absolute(q(0))),
            Err(CceMediatorError::FarkasRejected)
        );
    }

    #[test]
    fn a_certificate_too_large_for_the_farkas_lock_is_an_error() {
        // Nearly zero-sum, so the equilibrium is mixed: the exact duals' common denominator is then a
        // determinant of 24-bit payoffs, past i128.
        let mut rng = XofRng::from_seed([1; 32]);
        let mut table = || (0..64).map(|_| (rng.next_u64() >> 40) as i64).collect::<Vec<_>>();
        let (row, noise) = (table(), table());
        let column = row.iter().zip(&noise).map(|(r, n)| n / 2 - r).collect();
        let g = FiniteGame::new(vec![8, 8], vec![row, column]).unwrap();
        assert_eq!(
            synthesize_cce_cert(&g, &g.all_profiles(), &q(0), 10, 10_000).err(),
            Some(CceMediatorError::FarkasOutOfRange)
        );
    }

    #[test]
    fn dark_cce_role_rejects_mismatched_commits() {
        reject_inconsistent_inputs(false);
    }

    #[test]
    fn dark_cce_role_checks_pads_before_sampling() {
        reject_inconsistent_inputs(true);
    }

    fn reject_inconsistent_inputs(bad_pad: bool) {
        let g = make_game(1, GameKind::General, 3, 3);
        let support = g.all_profiles();
        let cert = synthesize_cce_cert(&g, &support, &q(0), 12, 10_000).unwrap();
        let mut rng = XofRng::from_seed([0xDD; 32]);
        let mut packets_by_party: [Vec<PadPacket>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        for _ in 0..g.players() {
            let (_, pkts) = submit_player_key(&mut rng);
            for p in 0..3 {
                packets_by_party[p].push(pkts[p]);
            }
        }
        if bad_pad {
            packets_by_party[1][0].own_share ^= 1;
        }
        let (s0_next, s1_prev) = UnixStream::pair().unwrap();
        let (s1_next, s2_prev) = UnixStream::pair().unwrap();
        let (s2_next, s0_prev) = UnixStream::pair().unwrap();
        let handles: Vec<_> = [s0_prev, s1_prev, s2_prev]
            .into_iter()
            .zip([s0_next, s1_next, s2_next])
            .zip(packets_by_party)
            .enumerate()
            .map(|(party, ((prev, next), pkts))| {
                let g_c = g.clone();
                let cert_c = cert.clone();
                thread::spawn(move || {
                    let ring = UnixRing::new(party, prev, next).unwrap();
                    let mut role = Role::new(party, ring).unwrap();
                    let mut med = CceMediator::new(g_c, cert_c, &GapBound::Absolute(q(0))).unwrap();
                    if !bad_pad && party == 2 {
                        med.commit(0, Commit::Fixed(0)).unwrap();
                        for p in 1..3 {
                            med.commit(p, Commit::Follow).unwrap();
                        }
                    } else {
                        med.commit_all_follow().unwrap();
                    }
                    let result = med.sample_dark_role(&pkts, &mut role);
                    assert_eq!(role.count(), 0, "input agreement precedes sampling gates");
                    result
                })
            })
            .collect();
        let results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(results.iter().all(|r| *r == Err(Error::Share)));
    }

    #[test]
    fn dark_cce_three_custodian_unix_ring_private_delivery_and_zero_leakage() {
        let g = make_game(1, GameKind::General, 3, 3);
        let support = g.all_profiles();
        let cert = synthesize_cce_cert(&g, &support, &q(0), 12, 10_000).unwrap();
        assert!(cert.verify(&g, &GapBound::Absolute(q(0))).unwrap().farkas_checked);

        let mut rng = XofRng::from_seed([0xCC; 32]);
        let mut keys = Vec::new();
        let mut packets_by_party: [Vec<PadPacket>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut full_pad_shares = Vec::new();
        for _ in 0..g.players() {
            let (k, pkts) = submit_player_key(&mut rng);
            keys.push(k);
            for p in 0..3 {
                packets_by_party[p].push(pkts[p]);
            }
            full_pad_shares.push(packets_to_shares(&pkts).unwrap());
        }

        // Wire 3 real UnixStream pairs in ring order `0 -> 1 -> 2 -> 0`.
        let (s0_next, s1_prev) = UnixStream::pair().unwrap();
        let (s1_next, s2_prev) = UnixStream::pair().unwrap();
        let (s2_next, s0_prev) = UnixStream::pair().unwrap();
        let prevs = [s0_prev, s1_prev, s2_prev];
        let nexts = [s0_next, s1_next, s2_next];

        let handles: Vec<_> = prevs
            .into_iter()
            .zip(nexts)
            .zip(packets_by_party)
            .enumerate()
            .map(|(party, ((prev, next), pkts))| {
                let g_c = g.clone();
                let cert_c = cert.clone();
                thread::spawn(move || {
                    let ring = UnixRing::new(party, prev, next).unwrap();
                    let mut role = Role::new(party, ring).unwrap();
                    let mut med = CceMediator::new(g_c, cert_c, &GapBound::Absolute(q(0))).unwrap();
                    med.commit_all_follow().unwrap();
                    med.sample_dark_role(&pkts, &mut role).unwrap()
                })
            })
            .collect();

        let outputs: Vec<Vec<u64>> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert_eq!(outputs[0], outputs[1]);
        assert_eq!(outputs[1], outputs[2]);
        let cts = &outputs[0];
        let recovered: Vec<u16> = keys.iter().zip(cts).map(|(k, &ct)| k.open(ct)).collect();
        // Recovered profile lies in the positive-weight support of `cert`.
        assert!(
            cert.support
                .iter()
                .zip(&cert.weights)
                .any(|(s, &w)| w > 0 && s == &recovered),
            "recovered profile {recovered:?} not in positive support"
        );

        // Zero-leakage check: for EVERY custodian `p` and EVERY candidate profile `s'` in the support,
        // there exist third pad shares `pad_i.0[(p+2)%3]` that yield the EXACT same opened ciphertexts
        // `cts` while keeping custodian `p`'s two observed shares `(own, next)` completely unchanged.
        for party in 0..3 {
            let hidden = (party + 2) % 3;
            for (alt_prof, &wt) in cert.support.iter().zip(&cert.weights) {
                if wt == 0 {
                    continue;
                }
                for player in 0..g.players() {
                    let sh = full_pad_shares[player].0;
                    let alt_third = cts[player] ^ (alt_prof[player] as u64) ^ sh[party] ^ sh[(party + 1) % 3];
                    let mut forged_sh = sh;
                    forged_sh[hidden] = alt_third;
                    let forged_pad = forged_sh[0] ^ forged_sh[1] ^ forged_sh[2];
                    assert_eq!(forged_sh[party], sh[party]);
                    assert_eq!(forged_sh[(party + 1) % 3], sh[(party + 1) % 3]);
                    assert_eq!((alt_prof[player] as u64) ^ forged_pad, cts[player]);
                }
            }
        }
    }

    #[test]
    fn dark_cce_active_tamper_aborts_before_opening_ciphertexts() {
        let g = three_player_congestion_game();
        let support = g.all_profiles();
        let cert = synthesize_cce_cert(&g, &support, &q(0), 10, 10_000).unwrap();
        let commits = vec![Commit::Follow; g.players()];

        let run = |dev: Option<Deviation>, skip: Skip| -> (Result<Vec<u64>, Error>, u64) {
            let mut rng = XofRng::from_seed([0x55; 32]);
            let pads: Vec<Shares<u64>> = (0..g.players())
                .map(|_| packets_to_shares(&submit_player_key(&mut rng).1).unwrap())
                .collect();
            let mut engine = Replicated::new(&mut rng);
            engine.deviation = dev;
            let res = {
                let mut checked = Checked::with_skip(&mut engine, skip);
                sample_dark_inner(&cert, &pads, &commits, &mut checked)
            };
            (res, engine.opens)
        };

        let (honest_res, honest_opens) = run(None, Skip::None);
        let honest_cts = honest_res.unwrap();
        assert!(honest_opens >= 4);

        // 1. Active 1-bit tamper in an oblivious CDF / selection AND gate:
        //    Checked MUST abort with `Error::Deviation` BEFORE the final ciphertext reveal.
        let gate_dev = Some(Deviation::And { index: 3, party: 1, delta: 1 });
        let (checked_res, checked_opens) = run(gate_dev, Skip::None);
        assert_eq!(checked_res, Err(Error::Deviation));
        assert!(
            checked_opens < honest_opens,
            "checked must abort before the final ciphertext reveal ({checked_opens} vs {honest_opens})"
        );
        // Without product verification, the run completes silently with a tampered result.
        let (unchecked_res, _) = run(gate_dev, Skip::Products);
        assert!(unchecked_res.is_ok());

        // 2. Active tamper in the final ciphertext opening (`Deviation::Open` from party 1 to party 0):
        //    Caught by `compare_views` (`Error::Deviation`), whereas dropping `Skip::Views` delivers a forged action.
        let open_dev = Some(Deviation::Open { index: honest_opens - 1, party: 1, delta: 1 });
        assert_eq!(run(open_dev, Skip::None).0, Err(Error::Deviation));
        let (unviewed_cts, _) = run(open_dev, Skip::Views);
        assert_ne!(unviewed_cts.unwrap(), honest_cts);
    }
}
