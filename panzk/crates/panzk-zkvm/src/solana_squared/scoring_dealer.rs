// SPDX-License-Identifier: AGPL-3.0-or-later
//! SolanaSquared keyless `ScoringDealer` integration:
//! - Re-exports the single-source zero-float Q62 Base-2 LMSR, NURBS (`deg 0..=3`), Carathéodory
//!   `check_hull_price_cert`, and wash-invariant `κG + κ'R` risk-dispersion fee core from
//!   `panzk_unimodular_clearing::scoring_dealer` (matching Lean `PanZk.Zkvm.ScoringDealer`).
//! - Couples directly to Hint-MLWE [`AggregateExcessDemand`] batches from [`super::flow_curve`].
//! - Computes canonical `"SSQMOSVK1"` Mosaic VK digests and public-I/O witnesses matching Lean
//!   `PanZk.Zkvm.ScoringDealer.scoringDealerCircuit` / `scoringDealerMosaicVk`.

use super::flow_curve::{AggregateExcessDemand, FLOW_TICKS};
use super::step::Root;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use dsig_field::keccak::TurboShake256;

pub use panzk_unimodular_clearing::scoring_dealer::*;

/// Domain-separation tag (`10` bytes) matching Lean `PanZk.Zkvm.ScoringDealer.scoringDealerCommitTag`.
pub const SCORING_DEALER_COMMIT_TAG: &[u8] = b"DRGDEALER1";

/// Canonical 32-byte `TurboSHAKE256("DRGDEALER1" || LE(cash, cost, inv...), 0x1F, 32)` state
/// commitment as 4 little-endian `u64` words (matching Lean `turboShake1Block32
/// scoringDealerCommitTag` bit-for-bit for 3-leg dealers).
pub fn scoring_dealer_state_commit(cash: u64, cost: u64, inv: &[u64]) -> [u64; 4] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(SCORING_DEALER_COMMIT_TAG);
    ts.absorb(&cash.to_le_bytes());
    ts.absorb(&cost.to_le_bytes());
    for &v in inv {
        ts.absorb(&v.to_le_bytes());
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[i * 8..(i + 1) * 8].try_into().unwrap()))
}

/// Public I/O word layout (`15` `u64` words) of Lean `PanZk.Zkvm.ScoringDealer.scoringDealerCircuit`:
/// `[state_before_commit[0..4], state_after_commit[0..4], b, kappa, kappa_prime, bps_denom,
///   debit_out, cash_in, fee]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScoringClearPublicInputs {
    pub state_before_commit: [u64; 4],
    pub state_after_commit: [u64; 4],
    pub b: u64,
    pub kappa: u64,
    pub kappa_prime: u64,
    pub bps_denom: u64,
    pub debit_out: u64,
    pub cash_in: u64,
    pub fee: u64,
}

impl ScoringClearPublicInputs {
    /// Serialize to the exact 15-word public I/O vector checked by `scoringDealerCircuit`.
    pub fn to_words(&self) -> [u64; 15] {
        [
            self.state_before_commit[0],
            self.state_before_commit[1],
            self.state_before_commit[2],
            self.state_before_commit[3],
            self.state_after_commit[0],
            self.state_after_commit[1],
            self.state_after_commit[2],
            self.state_after_commit[3],
            self.b,
            self.kappa,
            self.kappa_prime,
            self.bps_denom,
            self.debit_out,
            self.cash_in,
            self.fee,
        ]
    }

    /// Check the accounting part of the committed relation in Lean
    /// `PanZk.Zkvm.ScoringDealer.scoringDealerCircuit_sat_sound` against before/after state
    /// witnesses `(cash_before, cost_before, inv_before)` and `(cash_after, cost_after, inv_after)`:
    /// state commitments, domain bounds (`1 <= b <= Q62_ONE`, `1 <= bps_denom`), solvency,
    /// potential monotonicity, cash conservation, fee coverage, normalized post-inventory, and
    /// wash-invariant `κG + κ'R` `dispersion_fee <= fee`.
    pub fn verify_committed_sound_relation(
        &self,
        cash_before: u64,
        cost_before: u64,
        inv_before: &[u64],
        cash_after: u64,
        cost_after: u64,
        inv_after: &[u64],
    ) -> bool {
        if inv_before.is_empty() || inv_before.len() != inv_after.len() {
            return false;
        }
        if self.state_before_commit
            != scoring_dealer_state_commit(cash_before, cost_before, inv_before)
            || self.state_after_commit
                != scoring_dealer_state_commit(cash_after, cost_after, inv_after)
        {
            return false;
        }
        if self.b == 0 || self.b > Q62_ONE || self.bps_denom == 0 {
            return false;
        }
        if inv_after.iter().copied().min() != Some(0) {
            return false;
        }
        let cb = u128::from(cash_before);
        let kb = u128::from(cost_before);
        let ca = u128::from(cash_after);
        let ka = u128::from(cost_after);
        let dout = u128::from(self.debit_out);
        let cin = u128::from(self.cash_in);
        let fee = u128::from(self.fee);
        let accounting_ok = kb <= cb
            && ka <= ca
            && cb + ka <= ca + kb
            && cb + cin == ca + dout
            && fee <= cin;
        if !accounting_ok {
            return false;
        }
        let deltas: Vec<i128> = inv_after
            .iter()
            .zip(inv_before.iter())
            .map(|(&a, &b)| i128::from(a) - i128::from(b))
            .collect();
        matches!(
            dispersion_fee(self.kappa, self.kappa_prime, self.bps_denom, &deltas),
            Ok(min_fee) if min_fee <= self.fee
        )
    }
}

/// Deterministic Mosaic Boolean subcube descriptor matching Lean
/// `PanZk.Zkvm.ScoringDealer.scoringDealerSubcubeDesc` bit-for-bit:
/// `"scoring_dealer_clear_v1" || le64(numWords=1109) || le64(pubIo=15) || le64(andRows=1131) ||
///  le64(mulRows=44) || le64(shoutReads=0) || le64(defs=980)`.
pub fn scoring_dealer_subcube_desc() -> Vec<u8> {
    let mut out = b"scoring_dealer_clear_v1".to_vec();
    for &w in &[1109u64, 15, 1131, 44, 0, 980] {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Canonical 32-byte `Π_GBF2` structure root committing to length-framed `(SLBC, SLRN)`:
/// `TurboSHAKE256(le64(slbc.len()) || slbc || le64(slrn.len()) || slrn, 0x1F, 32)`,
/// matching Lean `scoringDealerGbfRoot` / `darkLadderGbfRoot` bit-for-bit.
pub fn gbf_structure_root(slbc: &[u8], slrn: &[u8]) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(&(slbc.len() as u64).to_le_bytes());
    ts.absorb(slbc);
    ts.absorb(&(slrn.len() as u64).to_le_bytes());
    ts.absorb(slrn);
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Canonical `"SSQMOSVK1"` Mosaic VK digest for `scoringDealerCircuit` (`50` bytes):
/// `TurboSHAKE256("SSQMOSVK1" || scoring_dealer_subcube_desc || gbf_structure_root(slbc, slrn))`.
pub fn scoring_dealer_mosaic_vk(slbc: &[u8], slrn: &[u8]) -> [u8; 50] {
    let desc = scoring_dealer_subcube_desc();
    let root = gbf_structure_root(slbc, slrn);
    mosaic_vk_digest(&desc, &root)
}

/// Quote a keyless hull-backed `ScoringDealer` fill absorbing the net residual excess demand
/// `D(clearing_tick) - S(clearing_tick)` from a decrypted Hint-MLWE [`AggregateExcessDemand`] batch
/// on claim leg `leg`.
///
/// - If `net > 0` (excess buy demand for `leg`): dealer mints complete sets as needed to deliver
///   `net` of `leg` (normalized to keep `min(next_inv) == 0`).
/// - If `net < 0` (excess sell supply of `leg`): dealer absorbs `|net|` of `leg` and burns idle
///   complete sets to maintain normalization (`min(next_inv) == 0`).
/// - If `net == 0`: returns `Ok(None)`.
pub fn quote_dealer_against_flow_curve(
    dealer: &ScoringDealerState,
    curve: &AggregateExcessDemand,
    leg: usize,
    clearing_tick: usize,
) -> Result<Option<ScoringDealerFill>, ScoringDealerError> {
    let k = dealer.leg_count();
    if leg >= k || clearing_tick >= FLOW_TICKS {
        return Err(ScoringDealerError::InvalidParameters);
    }
    let net = curve.excess_demand_at(clearing_tick);
    if net == 0 {
        return Ok(None);
    }
    let qty = u64::try_from(net.unsigned_abs())
        .map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)?;

    // Target post-trade raw inventory before complete-set normalization:
    // - Excess buy (`net > 0`): trader receives `qty` of `leg` -> dealer inventory of `leg` drops by `qty`.
    //   Equivalently, dealer receives `qty` on all legs != `leg` (minting `qty` complete sets) so no
    //   coordinate goes negative, then normalizes by subtracting `min`.
    // - Excess sell (`net < 0`): trader delivers `qty` of `leg` -> dealer inventory of `leg` rises by `qty`,
    //   then normalizes by subtracting `min`.
    let mut raw: Vec<u128> = dealer.inventory.iter().map(|&v| u128::from(v)).collect();
    if net > 0 {
        for (i, cell) in raw.iter_mut().enumerate() {
            if i != leg {
                *cell = cell
                    .checked_add(u128::from(qty))
                    .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
            }
        }
    } else {
        raw[leg] = raw[leg]
            .checked_add(u128::from(qty))
            .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    }
    let min_raw = raw.iter().copied().min().unwrap_or(0);
    let mut receive = vec![0u64; k];
    let mut deliver = vec![0u64; k];
    for i in 0..k {
        let target = u64::try_from(raw[i] - min_raw)
            .map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)?;
        if target >= dealer.inventory[i] {
            receive[i] = target - dealer.inventory[i];
        } else {
            deliver[i] = dealer.inventory[i] - target;
        }
    }
    dealer.quote_fill(receive, deliver).map(Some)
}

// ============================================================================
// Keyless On-Ledger `ScoringDealer` Account Transition & Wire Encoding
// ============================================================================

/// Maximum explicit states or legs accepted in a serialized keyless `ScoringDealer` account.
pub const MAX_DEALER_LEGS: usize = 64;
pub const MAX_DEALER_STATES: usize = 512;

/// Immutable parameters identifying a keyless `ScoringDealer` account (`VkDesc::ScoringDealer`).
/// Zero operator signing key: every state transition is admitted solely by Q62 hull solvency,
/// potential monotonicity, and wash-invariant `κG + κ'R` fee enforcement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DealerKey {
    /// The claims market this keyless dealer quotes for.
    pub market: Root,
    /// Base-2 LMSR liquidity depth parameter `b` (`0 < b <= 2^62`).
    pub b: u64,
    /// Directional dispersion fee `κ` (bps).
    pub kappa_bps: u64,
    /// Strand residual span fee `κ'` (bps).
    pub kappa_prime_bps: u64,
    /// Digest of the explicit Q62 state payoff matrix (`states_digest`).
    pub states_digest: Digest,
    /// Distinguishes multiple keyless dealers on the same market.
    pub number: u64,
}

/// Canonical digest committing to an explicit Q62 state payoff matrix (`M` rows of `K` legs).
pub fn states_digest(states: &[Vec<u64>]) -> Digest {
    let mut raw = Vec::new();
    raw.extend_from_slice(&(states.len() as u32).to_le_bytes());
    let legs = states.first().map_or(0, Vec::len);
    raw.extend_from_slice(&(legs as u32).to_le_bytes());
    for row in states {
        for &v in row {
            raw.extend_from_slice(&v.to_le_bytes());
        }
    }
    digest50(b"solana-squared.scoring-dealer.states/v1", &[&raw])
}

impl DealerKey {
    pub fn of(market: Root, state: &ScoringDealerState, number: u64) -> Self {
        Self {
            market,
            b: state.b,
            kappa_bps: state.kappa_bps,
            kappa_prime_bps: state.kappa_prime_bps,
            states_digest: states_digest(&state.states),
            number,
        }
    }

    pub fn digest(&self) -> Digest {
        let mut buf = Vec::with_capacity(32 + 32);
        for w in self.market {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        for w in [self.b, self.kappa_bps, self.kappa_prime_bps, self.number] {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        digest50(b"solana-squared.vk.scoring-dealer/v1", &[&buf, &self.states_digest])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 * 8 + 4 * 8 + 50);
        for w in self.market {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for w in [self.b, self.kappa_bps, self.kappa_prime_bps, self.number] {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.states_digest);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 114 {
            return None;
        }
        let u64_at = |i: usize| -> Option<u64> { Some(u64::from_le_bytes(b[i..i + 8].try_into().ok()?)) };
        let market = [u64_at(0)?, u64_at(8)?, u64_at(16)?, u64_at(24)?];
        let b_param = u64_at(32)?;
        let kappa_bps = u64_at(40)?;
        let kappa_prime_bps = u64_at(48)?;
        let number = u64_at(56)?;
        let states_digest: Digest = b[64..114].try_into().ok()?;
        Some(Self { market, b: b_param, kappa_bps, kappa_prime_bps, states_digest, number })
    }
}

/// Canonical commitment of a [`ScoringDealerState`] stored in its ledger account.
pub fn dealer_commitment(state: &ScoringDealerState) -> Digest {
    let mut raw = Vec::new();
    raw.extend_from_slice(&state.b.to_le_bytes());
    raw.extend_from_slice(&state.cash.to_le_bytes());
    raw.extend_from_slice(&state.kappa_bps.to_le_bytes());
    raw.extend_from_slice(&state.kappa_prime_bps.to_le_bytes());
    raw.extend_from_slice(&(state.inventory.len() as u32).to_le_bytes());
    for &v in &state.inventory {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    let sd = states_digest(&state.states);
    digest50(b"solana-squared.scoring-dealer.state/v1", &[&raw, &sd])
}

/// A keyless transition of a [`ScoringDealerState`] account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DealerMove {
    /// Permissionless liquidity/subsidy top-up adding `amount` lamports to dealer cash.
    Fund { amount: u64 },
    /// Permissionless Q62 hull-backed trade verified by `ScoringDealerState::apply_fill` and `ScoringClearPublicInputs`.
    Trade { fill: ScoringDealerFill },
}

/// A ledger leg of a keyless [`ScoringDealerState`] account (`Proof::ScoringDealer`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoringDealerLeg {
    pub key: DealerKey,
    pub before: ScoringDealerState,
    pub action: DealerMove,
}

/// Separate the signed number of whole sets retired from the inventory
/// change. Each set pays one in every state. A negative minimum therefore
/// locks that much cash behind the newly issued claims. The Q62 verifier
/// still runs on nonnegative inventory with a zero coordinate.
fn normalized(
    state: &ScoringDealerState, receive: &[u64], deliver: &[u64],
) -> Result<(Vec<u64>, Vec<u64>, i128), String> {
    if receive.len() != state.inventory.len() || deliver.len() != receive.len() {
        return Err("wrong number of dealer legs".into());
    }
    let raw: Vec<_> = state.inventory.iter().zip(receive).zip(deliver)
        .map(|((&n, &r), &d)| i128::from(n) + i128::from(r) - i128::from(d)).collect();
    let retired = *raw.iter().min().ok_or("empty dealer inventory")?;
    let (mut take, mut give) = (Vec::new(), Vec::new());
    for (n, &old) in raw.into_iter().zip(&state.inventory) {
        let next = u64::try_from(n - retired).map_err(|_| "dealer inventory overflow")?;
        take.push(next.saturating_sub(old));
        give.push(old.saturating_sub(next));
    }
    Ok((take, give, retired))
}

/// Quote physical bearer quantities. The debit includes any sets retired
/// (or, with the opposite sign, the reserve for sets created).
pub fn quote_bearer_fill(
    state: &ScoringDealerState, receive: Vec<u64>, deliver: Vec<u64>,
) -> Result<ScoringDealerFill, String> {
    let (take, give, retired) = normalized(state, &receive, &deliver)?;
    let mut fill = state.quote_fill(take, give).map_err(|e| format!("scoring dealer quote refused: {e:?}"))?;
    fill.debit = fill.debit.checked_add(retired).ok_or("dealer debit overflow")?;
    Ok(ScoringDealerFill { receive, deliver, ..fill })
}

impl ScoringDealerLeg {
    /// Apply `action` to `before` and return `(after, lamport_gain_into_dealer)`.
    pub fn step(&self) -> Result<(ScoringDealerState, i128), String> {
        let b = &self.before;
        if b.b != self.key.b
            || b.kappa_bps != self.key.kappa_bps
            || b.kappa_prime_bps != self.key.kappa_prime_bps
            || states_digest(&b.states) != self.key.states_digest
        {
            return Err("scoring dealer state does not match its key".into());
        }
        match &self.action {
            DealerMove::Fund { amount } => {
                if *amount == 0 {
                    return Err("zero dealer funding".into());
                }
                let next_cash = b.cash.checked_add(i128::from(*amount)).ok_or("dealer cash overflow")?;
                let after = ScoringDealerState { cash: next_cash, ..b.clone() };
                if after.potential().map_err(|e| format!("{e:?}"))? < 0 {
                    return Err("dealer remains insolvent after funding".into());
                }
                Ok((after, i128::from(*amount)))
            }
            DealerMove::Trade { fill } => {
                let w_before = hull_lmsr_value(b.b, &b.states, &b.inventory).map_err(|e| format!("{e:?}"))?;
                let physical = fill;
                let (receive, deliver, retired) = normalized(b, &fill.receive, &fill.deliver)?;
                let debit = fill.debit.checked_sub(retired).ok_or("dealer debit overflow")?;
                let fill = ScoringDealerFill { receive, deliver, debit, fee: fill.fee };
                let after = b.apply_fill(&fill).map_err(|e| format!("scoring dealer refused fill: {e:?}"))?;
                let w_after = hull_lmsr_value(after.b, &after.states, &after.inventory).map_err(|e| format!("{e:?}"))?;
                let gain = after.cash.checked_sub(b.cash).and_then(|n| n.checked_sub(retired)).ok_or("dealer cash delta overflow")?;
                // Check native accounting and the full matrix in the emitted state book.
                let shift = w_before.max(w_after).max(0);
                let cash_before = u64::try_from(b.cash.checked_add(shift).ok_or("dealer shift")?).map_err(|_| "dealer cash out of u64")?;
                let cash_after = u64::try_from(after.cash.checked_add(shift).ok_or("dealer shift")?).map_err(|_| "dealer cash out of u64")?;
                let cost_before = u64::try_from(shift.checked_sub(w_before).ok_or("dealer cost")?).map_err(|_| "dealer cost out of u64")?;
                let cost_after = u64::try_from(shift.checked_sub(w_after).ok_or("dealer cost")?).map_err(|_| "dealer cost out of u64")?;
                let (debit_out, cash_in) = if fill.debit >= 0 {
                    (u64::try_from(fill.debit).map_err(|_| "debit out of u64")?, fill.fee)
                } else {
                    let abs_d = u64::try_from(fill.debit.unsigned_abs()).map_err(|_| "debit out of u64")?;
                    (0, abs_d.checked_add(fill.fee).ok_or("cash_in overflow")?)
                };
                let pub_in = ScoringClearPublicInputs {
                    state_before_commit: scoring_dealer_state_commit(cash_before, cost_before, &b.inventory),
                    state_after_commit: scoring_dealer_state_commit(cash_after, cost_after, &after.inventory),
                    b: b.b,
                    kappa: b.kappa_bps,
                    kappa_prime: b.kappa_prime_bps,
                    bps_denom: FEE_BPS_DENOM,
                    debit_out,
                    cash_in,
                    fee: fill.fee,
                };
                if !pub_in.verify_committed_sound_relation(
                    cash_before,
                    cost_before,
                    &b.inventory,
                    cash_after,
                    cost_after,
                    &after.inventory,
                ) {
                    return Err("scoring dealer public inputs failed soundness relation".into());
                }
                // Local replay has no transaction context. A closing must repeat
                // this on the claim's actual place and match the rights digest.
                let parties = super::venue_circuit::general::Parties { holder: [2; 4], number: 0 };
                let mut place = [1; 14];
                place[..4].copy_from_slice(&parties.transaction([1; 4], physical)?);
                super::venue_circuit::general::trade(&self.key, b, &after, physical, parties, place)?.execute()?;
                Ok((after, gain))
            }
        }
    }

    /// The claims that a trade moves into the dealer at `home`, each an asset that the dealer issues ([`dealer_leg_sub_asset`]): those that it gives are below zero.
    pub fn claims_moved(&self, home: &Digest) -> Vec<(u64, i128)> {
        let DealerMove::Trade { fill } = &self.action else { return vec![] };
        let of = |(i, (r, d)): (usize, (&u64, &u64))| (dealer_leg_sub_asset(home, i as u64), i128::from(*r) - i128::from(*d));
        fill.receive.iter().zip(&fill.deliver).enumerate().map(of).filter(|m| m.1 != 0).collect()
    }

    /// Check that ledger leg `st` matches this keyless `ScoringDealer` transition: its lamports, and the claims of the fill beside them.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement) -> Result<(), String> {
        if name(&dealer_commitment(&self.before)) != st.before {
            return Err("not the scoring dealer as it is now".into());
        }
        let (after, gain) = self.step()?;
        if name(&dealer_commitment(&after)) != st.after {
            return Err("the scoring dealer after it is another".into());
        }
        let mut moved = self.claims_moved(&st.key);
        moved.push((NATIVE, gain));
        let stated: Vec<_> = st.deltas.iter().map(|d| (d.asset, i128::from(d.delta))).collect();
        if stated.iter().chain(&moved).any(|(a, _)| super::net(&stated, *a) != super::net(&moved, *a)) {
            return Err("the leg does not move what the scoring dealer does".into());
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.key.to_bytes());
        write_dealer_state(&mut out, &self.before);
        match &self.action {
            DealerMove::Fund { amount } => {
                out.push(0);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            DealerMove::Trade { fill } => {
                out.push(1);
                write_dealer_fill(&mut out, fill);
            }
        }
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        if b.len() < 114 {
            return None;
        }
        let key = DealerKey::from_bytes(&b[..114])?;
        b = &b[114..];
        let before = read_dealer_state(&mut b)?;
        let tag = take_u8(&mut b)?;
        let action = match tag {
            0 => DealerMove::Fund { amount: take_u64(&mut b)? },
            1 => DealerMove::Trade { fill: read_dealer_fill(&mut b)? },
            _ => return None,
        };
        b.is_empty().then_some(Self { key, before, action })
    }
}

pub fn write_dealer_state(out: &mut Vec<u8>, s: &ScoringDealerState) {
    out.extend_from_slice(&s.b.to_le_bytes());
    out.extend_from_slice(&s.cash.to_le_bytes());
    out.extend_from_slice(&s.kappa_bps.to_le_bytes());
    out.extend_from_slice(&s.kappa_prime_bps.to_le_bytes());
    out.extend_from_slice(&(s.inventory.len() as u32).to_le_bytes());
    for &v in &s.inventory {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&(s.states.len() as u32).to_le_bytes());
    for row in &s.states {
        out.extend_from_slice(&(row.len() as u32).to_le_bytes());
        for &v in row {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
}

pub fn read_dealer_state(b: &mut &[u8]) -> Option<ScoringDealerState> {
    let b_param = take_u64(b)?;
    let cash = take_i128(b)?;
    let kappa_bps = take_u64(b)?;
    let kappa_prime_bps = take_u64(b)?;
    let k = take_u32(b)? as usize;
    if k == 0 || k > MAX_DEALER_LEGS {
        return None;
    }
    let inventory = (0..k).map(|_| take_u64(b)).collect::<Option<Vec<_>>>()?;
    let m = take_u32(b)? as usize;
    if m == 0 || m > MAX_DEALER_STATES {
        return None;
    }
    let mut states = Vec::with_capacity(m);
    for _ in 0..m {
        let row_len = take_u32(b)? as usize;
        if row_len != k {
            return None;
        }
        states.push((0..k).map(|_| take_u64(b)).collect::<Option<Vec<_>>>()?);
    }
    Some(ScoringDealerState { b: b_param, cash, inventory, states, kappa_bps, kappa_prime_bps })
}

pub fn write_dealer_fill(out: &mut Vec<u8>, f: &ScoringDealerFill) {
    out.extend_from_slice(&(f.receive.len() as u32).to_le_bytes());
    for &v in &f.receive {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&(f.deliver.len() as u32).to_le_bytes());
    for &v in &f.deliver {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&f.debit.to_le_bytes());
    out.extend_from_slice(&f.fee.to_le_bytes());
}

pub fn read_dealer_fill(b: &mut &[u8]) -> Option<ScoringDealerFill> {
    let nr = take_u32(b)? as usize;
    if nr == 0 || nr > MAX_DEALER_LEGS {
        return None;
    }
    let receive = (0..nr).map(|_| take_u64(b)).collect::<Option<Vec<_>>>()?;
    let nd = take_u32(b)? as usize;
    if nd != nr {
        return None;
    }
    let deliver = (0..nd).map(|_| take_u64(b)).collect::<Option<Vec<_>>>()?;
    let debit = take_i128(b)?;
    let fee = take_u64(b)?;
    Some(ScoringDealerFill { receive, deliver, debit, fee })
}

fn take_u8(b: &mut &[u8]) -> Option<u8> {
    let (&v, rest) = b.split_first()?;
    *b = rest;
    Some(v)
}

fn take_u32(b: &mut &[u8]) -> Option<u32> {
    let (h, rest) = b.split_first_chunk::<4>()?;
    *b = rest;
    Some(u32::from_le_bytes(*h))
}

fn take_u64(b: &mut &[u8]) -> Option<u64> {
    let (h, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(u64::from_le_bytes(*h))
}

fn take_i128(b: &mut &[u8]) -> Option<i128> {
    let (h, rest) = b.split_first_chunk::<16>()?;
    *b = rest;
    Some(i128::from_le_bytes(*h))
}

#[cfg(test)]
mod tests {
    use super::super::Delta;
    use super::*;

    #[test]
    fn scoring_dealer_leg_checks_sound_transitions_and_roundtrips() {
        let spec = NurbsSpec::clamped(0, 100, &[50], 2, None);
        let b = 1u64 << 20;
        let grid = [0, 25, 50, 75, 100];
        let states = nurbs_states_q62(&spec, &grid, true).unwrap();
        let sub = subsidy_of(b, states.len()).unwrap();
        let dealer = ScoringDealerState::founded_nurbs(&spec, b, i128::from(sub), &grid, true, 12, 18).unwrap();
        let key = DealerKey::of([1, 2, 3, 4], &dealer, 0);
        assert_eq!(DealerKey::from_bytes(&key.to_bytes()), Some(key));

        let k = dealer.leg_count();
        let mut receive = vec![1_000u64; k];
        receive[1] = 0;
        let fill = dealer.quote_fill(receive, vec![0; k]).unwrap();
        let leg = ScoringDealerLeg { key, before: dealer.clone(), action: DealerMove::Trade { fill: fill.clone() } };
        assert_eq!(ScoringDealerLeg::from_bytes(&leg.to_bytes()), Some(leg.clone()));

        // The dealer pays for the claims that it takes.
        let (after, gain) = leg.step().unwrap();
        assert!(gain < 0);
        let st = LegStatement {
            tx: [0; 50],
            key: [0; 50],
            nonce: 0,
            slot: 1,
            before: dealer_commitment(&dealer),
            after: dealer_commitment(&after),
            deltas: std::iter::once((NATIVE, gain)).chain(leg.claims_moved(&[0; 50])).map(|(asset, n)| Delta { asset, delta: n as i64 }).collect(),
        };
        leg.check(&|d| *d, &st).unwrap();
        assert_eq!(st.deltas.len(), k);

        // A leg of lamports alone, one that leaves out a claim, and one with another dealer's claims are refused: the dealer pays for nothing that it does not get.
        for deltas in [
            vec![st.deltas[0]],
            st.deltas[..k - 1].to_vec(),
            std::iter::once(st.deltas[0]).chain(leg.claims_moved(&[1; 50]).into_iter().map(|(asset, n)| Delta { asset, delta: n as i64 })).collect(),
        ] {
            assert!(leg.check(&|d| *d, &LegStatement { deltas, ..st.clone() }).unwrap_err().contains("does not move"));
        }

        // Tampering fee below wash-invariant floor is refused.
        let mut bad_fill = fill;
        bad_fill.fee = 0;
        let bad_leg = ScoringDealerLeg { action: DealerMove::Trade { fill: bad_fill }, ..leg };
        assert!(bad_leg.step().is_err());
    }

    #[test]
    fn scoring_clear_public_inputs_and_mosaic_vk_match_spec() {
        let inv_b = [0u64, 0, 0];
        let inv_a = [0u64, 1_000, 0];
        let pub_in = ScoringClearPublicInputs {
            state_before_commit: scoring_dealer_state_commit(2_000_000, 1_661_954, &inv_b),
            state_after_commit: scoring_dealer_state_commit(2_000_500, 1_662_200, &inv_a),
            b: 1u64 << 20,
            kappa: 12,
            kappa_prime: 18,
            bps_denom: FEE_BPS_DENOM,
            debit_out: 0,
            cash_in: 500,
            fee: 12,
        };
        assert!(pub_in.verify_committed_sound_relation(
            2_000_000, 1_661_954, &inv_b, 2_000_500, 1_662_200, &inv_a
        ));
        assert_eq!(pub_in.to_words().len(), 15);

        // Violating potential monotonicity or tampering state commitment fails verification
        assert!(!pub_in.verify_committed_sound_relation(
            2_000_000, 1_661_954, &inv_b, 2_000_500, 1_662_500, &inv_a
        ));
        let mut bad_fee = pub_in;
        bad_fee.fee = 0;
        assert!(!bad_fee.verify_committed_sound_relation(
            2_000_000, 1_661_954, &inv_b, 2_000_500, 1_662_200, &inv_a
        ));

        // Subcube descriptor & Mosaic VK are deterministic and sensitive to SLBC/SLRN bytes
        let vk_a = scoring_dealer_mosaic_vk(b"SLBC_DEMO", b"SLRN_DEMO");
        let vk_b = scoring_dealer_mosaic_vk(b"SLBC_DEMO", b"SLRN_DEMO");
        let vk_c = scoring_dealer_mosaic_vk(b"SLBC_ALT", b"SLRN_DEMO");
        assert_eq!(vk_a, vk_b);
        assert_ne!(vk_a, vk_c);
        assert_eq!(scoring_dealer_subcube_desc().len(), b"scoring_dealer_clear_v1".len() + 6 * 8);
    }

    #[test]
    fn quote_dealer_against_flow_curve_absorbs_excess_demand_and_stays_solvent() {
        let spec = NurbsSpec::clamped(0, 100, &[50], 2, None);
        let b = 1u64 << 20;
        let grid = [0, 25, 50, 75, 100];
        let states = nurbs_states_q62(&spec, &grid, true).unwrap();
        let sub = subsidy_of(b, states.len()).unwrap();
        let dealer = ScoringDealerState::founded_nurbs(&spec, b, i128::from(sub), &grid, true, 12, 18)
            .unwrap();

        let mut buy_demand_by_tick = [0u64; FLOW_TICKS];
        let mut sell_supply_by_tick = [0u64; FLOW_TICKS];
        for t in 0..=40 {
            buy_demand_by_tick[t] = 500;
        }
        for t in 20..FLOW_TICKS {
            sell_supply_by_tick[t] = 100;
        }
        let curve = AggregateExcessDemand {
            venue_id: [7u8; 32],
            log_seq: 1,
            buy_demand_by_tick,
            sell_supply_by_tick,
        };
        let fill = quote_dealer_against_flow_curve(&dealer, &curve, 1, 30)
            .unwrap()
            .expect("net excess demand +400 produces a quote");
        let next = dealer.apply_fill(&fill).unwrap();
        assert!(next.potential().unwrap() >= dealer.potential().unwrap());
        for m in 0..next.state_count() {
            assert!(next.wealth_at_state(m).unwrap() >= 0);
        }
    }
}
