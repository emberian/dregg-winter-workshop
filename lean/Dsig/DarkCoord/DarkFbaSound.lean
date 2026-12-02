import Dsig.CertCheckers.LratAndFarkas
import Dsig.DarkCoord.CollabProverPrivacy
import Dsig.DarkCoord.FbaBatchSound
import Dsig.Tactics.AxiomAudit

/-!
# `Dsig.DarkCoord.DarkFbaSound` — Farkas / Complementary-Slackness Clearing Optimality & `Ext5` Active-Malicious SPDZ Integrity

Mechanizes the sealed Frequent Batch Auction clearing engine (`crates/dsig-dark-coord/src/dark_fba.rs`)
and byte-exact on-chain clearing verifier (`dreggference-darkfba`):

1. **Primal-Dual LP & Complementary-Slackness Optimality**:
   - `fba_dual_nonneg`, `fba_dual_feasibility_identity`: closed-form non-negative box multipliers
     `λ_i(d) = max(0, s_i (tick_i - d)) ≥ 0` and `μ_i(d) = max(0, s_i (d - tick_i)) ≥ 0` satisfy
     `λ_i - μ_i + s_i d = s_i tick_i` for every order `i`.
   - `fba_weak_duality_rat`: every rational (hence every integer) feasible fill vector `f'`
     (`0 ≤ f'_i ≤ Q_i` and `∑_{buy} f'_i = ∑_{sell} f'_i`) obeys
     `primalSurplusRat orders f' ≤ dualUpperBound d orders`.
   - `fba_complementary_slackness_strong_duality`: complementary slackness at `d` (strictly
     in-the-money orders fully filled `f_i = Q_i`, strictly out-of-the-money orders unfilled
     `f_i = 0`) achieves exact zero duality gap and global LP optimality over all rational fills
     — making MEV underfill surplus extraction mathematically impossible.
   - `fba_farkas_refutes_strictly_better_surplus`: materializes the `2N + 3` integer Farkas
     inequality system and nonnegative multipliers (mirroring `DarkFbaClearingCert::farkas_unsat_proof`)
     and invokes `Dsig.CertCheckers.FarkasCombination.infeasible_rat` to refute surplus `≥ S* + 1`.
   - `checkDarkFbaCert_sound`: executable verifier mirroring `dreggference-darkfba::verify` and
     `DarkFbaClearingCert::verify` implies exact volume conservation, individual rationality at
     `price`, strict ITM full fill + marginal slot-priority, global rational LP surplus optimality,
     maximum clearable volume across ticks `0..64`, and ties-low clearing price optimality.

2. **`Ext5` (`304`-Bit) SPDZ-MAC Algebra & Unattributed Single-Share Tamper Detection**:
   - **Scope note**: `clear_ext5_fba` in `dark_fba.rs` is a single-process `Ext5` SPDZ reference
     simulator that checks replicated key/wire overlap, a single masked global MAC residual sum,
     and aggregate triple sacrifice, returning unattributed `AuthenticationFailed { phase }` with
     no pair-voting blame or dispute opening (while networked 3-process execution uses `evaluate_role`).
   - `spdz_mac_linear_hom`, `spdz_beaver_mul_exact`: local linear ops and Beaver multiplications
     preserve the `Ext5` SPDZ MAC invariant `m = α * x` with exact additive error propagation.
   - `spdz_mac_forgery_bound`: over `Ext5` (`|Ext5| = p61^5 > 2^304`), any nonzero value tamper
     `e_x ≠ 0` passes for at most `1` MAC key `α ∈ S` (`≤ 1 / |Ext5| < 2^-304`).
   - `spdz_batch_mac_check_sound`: tight degree-`k - 1` bound — batched `Ext5` SPDZ MAC check
     `∑_{j < k} χ^j e_j = 0` passes for at most `errs.length - 1` challenges `χ ∈ S` whenever any
     residual `e_j ≠ 0` (zero roots when `k = 1`).
   - `beaver_triple_sacrifice_exact_residual` & `beaver_triple_sacrifice_sound`: `304`-bit `Ext5`
     batched Beaver-triple sacrifice check reveals zero bits of honest triples and catches any
     nonzero triple error `e_j ≠ 0` for all but at most `M` challenges `χ ∈ S`.
   - `ext5_integrity_honest_passes`, `single_key_share_tamper_aborts`,
     `single_wire_share_tamper_aborts`: exact unattributed detection/abort theorems matching Rust's
     `AuthenticationFailed { phase }` for ANY single-share key (`alphaOwn` OR `alphaNext`) or wire
     (`valOwn`, `valNext`, `macOwn`, `macNext`) tamper.
   - `replicated_pair_identifies_corrupt_custodian`, `replicated_overlap_tamper_accuses_corrupt`,
     & `single_key_tamper_unattributable_when_batch_sum_zero`: honest single-share analysis of
     pair-checking (`pairCheckReplicated` + `pairMacCheckLoop`) proving single-share key tamper
     uniquely attributes `corrupt` iff the weighted opened value sum `batchValEval ≠ 0`, and
     exhibiting the exact zero-batch counterexample showing why pair-voting attribution fails on
     single-share faults while unattributed `ext5IntegrityCheck` always aborts.
   - `spdz_triple_batch_mac_check_sound`: disjoint consecutive powers `(χ^{3k+1}, χ^{3k+2}, χ^{3k+3})`
     for `(a_k, b_k, c_k)` in `Ext5Session::refill_triples` prevent adjacent-triple MAC cancellation.
   - `fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero` & `fp61_three_share_reduction_exact`:
     canonicality check `< p61` on 61-bit share decompositions and exactness of two-subtraction
     `Fp61` 3-share bit reduction over `p61 = 2^61 - 2^54 + 1`.
-/

namespace Dsig.DarkCoord.DarkFbaSound

set_option autoImplicit false

open Dsig.CertCheckers
open Dsig.Piop Dsig.Piop.Ext5Field Dsig.Crypto.OuterWrap Dsig.DarkCoord.CollabProverPrivacy
open CommRingOps LawfulCommRing

/-! ## 1. Order Books, Primal-Dual LP & Complementary Slackness -/

/-- Number of discrete price ticks (`0..63`); `64` is the no-trade sentinel tick. -/
def numTicks : Nat := 64

/-- A single-good bounded limit order matching `dark_fba::Order` and `dreggference-darkfba`. -/
structure FbaOrder where
  buy : Bool
  tick : Nat
  qty : Nat
  deriving DecidableEq, Repr

/-- Canonical order validity: `tick < 64` and zero-quantity padding has `buy = false ∧ tick = 0`. -/
def orderValid (o : FbaOrder) : Bool :=
  decide (o.tick < numTicks ∧ o.qty ≤ 65535) && (!(decide (o.qty = 0)) || (!o.buy && decide (o.tick = 0)))

/-- Compact clearing certificate matching `DarkFbaClearingCert` / `dreggference-darkfba`. -/
structure DarkFbaCert where
  orders : List FbaOrder
  fills : List Nat
  price : Nat
  dual : Nat
  volume : Nat
  deriving DecidableEq, Repr

/-- Signed order direction (`+1` for buy, `-1` for sell). -/
def sideSign (o : FbaOrder) : Int :=
  if o.buy then 1 else -1

/-- Signed order limit valuation (`+tick` for buy, `-tick` for sell). -/
def signedTick (o : FbaOrder) : Int :=
  if o.buy then (o.tick : Int) else -(o.tick : Int)

/-- Non-negative Farkas dual multiplier `λ_i(d) ≥ 0` on box upper bound `f_i ≤ Q_i`. -/
def dualLambda (d : Nat) (o : FbaOrder) : Int :=
  if o.buy then
    if o.tick ≥ d then ((o.tick - d : Nat) : Int) else 0
  else
    if d ≥ o.tick then ((d - o.tick : Nat) : Int) else 0

/-- Non-negative Farkas dual multiplier `μ_i(d) ≥ 0` on box lower bound `-f_i ≤ 0`. -/
def dualMu (d : Nat) (o : FbaOrder) : Int :=
  if o.buy then
    if d ≥ o.tick then ((d - o.tick : Nat) : Int) else 0
  else
    if o.tick ≥ d then ((o.tick - d : Nat) : Int) else 0

/-- Dual multipliers `λ_i(d)` and `μ_i(d)` are unconditionally non-negative. -/
theorem fba_dual_nonneg (d : Nat) (o : FbaOrder) :
    0 ≤ dualLambda d o ∧ 0 ≤ dualMu d o := by
  unfold dualLambda dualMu
  cases o.buy <;> split <;> constructor <;> try split <;> omega

/-- **Exact Dual Feasibility Identity**:
`λ_i(d) - μ_i(d) + sideSign(o) * d = signedTick(o)` holds identically for every order `o` and dual `d`. -/
theorem fba_dual_feasibility_identity (d : Nat) (o : FbaOrder) :
    dualLambda d o - dualMu d o + sideSign o * (d : Int) = signedTick o := by
  unfold dualLambda dualMu sideSign signedTick
  cases o.buy
  · by_cases h1 : d ≥ o.tick <;> by_cases h2 : o.tick ≥ d <;> simp [h1, h2] <;> omega
  · by_cases h1 : o.tick ≥ d <;> by_cases h2 : d ≥ o.tick <;> simp [h1, h2] <;> omega

/-- Total filled buy volume (`Nat`). -/
def buyFilled : List FbaOrder → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | o :: os, f :: fs => (if o.buy then f else 0) + buyFilled os fs

/-- Total filled sell volume (`Nat`). -/
def sellFilled : List FbaOrder → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | o :: os, f :: fs => (if o.buy then 0 else f) + sellFilled os fs

/-- Realized integer primal trade surplus `∑_{buy} tick_i f_i - ∑_{sell} tick_i f_i`. -/
def primalSurplus : List FbaOrder → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | o :: os, f :: fs => signedTick o * (f : Int) + primalSurplus os fs

/-- Dual LP upper bound `D(d) = ∑_i λ_i(d) Q_i`. -/
def dualUpperBound (d : Nat) : List FbaOrder → Int
  | [] => 0
  | o :: os => dualLambda d o * (o.qty : Int) + dualUpperBound d os

/-- Rational primal surplus `∑_i signedTick(o_i) * f_i`. -/
def primalSurplusRat : List FbaOrder → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | o :: os, f :: fs => (signedTick o : Rat) * f + primalSurplusRat os fs

/-- Rational net volume imbalance `∑_{buy} f_i - ∑_{sell} f_i`. -/
def netBalanceRat : List FbaOrder → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | o :: os, f :: fs => (sideSign o : Rat) * f + netBalanceRat os fs

/-- Rational feasibility of a fractional fill vector `f'` for order book `orders`:
box bounds `0 ≤ f'_i ≤ Q_i` and exact volume conservation `∑_{buy} f'_i = ∑_{sell} f'_i`. -/
def FeasibleRat (orders : List FbaOrder) (fills : List Rat) : Prop :=
  fills.length = orders.length ∧
    (∀ i (hi : i < orders.length) (hf : i < fills.length),
      (0 : Rat) ≤ fills[i]'hf ∧ fills[i]'hf ≤ ((orders[i]'hi).qty : Rat)) ∧
    netBalanceRat orders fills = 0

private theorem rat_intCast_ofNat (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl

/-- Exact rational weak-duality gap decomposition:
`PrimalSurplus(f') - d * NetBalance(f') ≤ D(d)`. -/
private theorem weak_duality_rat_aux (d : Nat) :
    ∀ (orders : List FbaOrder) (fills : List Rat),
      fills.length = orders.length →
      (∀ i (hi : i < orders.length) (hf : i < fills.length),
        (0 : Rat) ≤ fills[i]'hf ∧ fills[i]'hf ≤ ((orders[i]'hi).qty : Rat)) →
      primalSurplusRat orders fills - (d : Rat) * netBalanceRat orders fills ≤
        (dualUpperBound d orders : Rat)
  | [], [], _, _ => by
      simp only [primalSurplusRat, netBalanceRat, dualUpperBound]
      grind
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | o :: os, f :: fs, hlen, hbounds => by
      have h0 := hbounds 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hrest : ∀ i (hi : i < os.length) (hf : i < fs.length),
          (0 : Rat) ≤ fs[i]'hf ∧ fs[i]'hf ≤ ((os[i]'hi).qty : Rat) := by
        intro i hi hf
        have h := hbounds (i + 1) (by simp; omega) (by simp; omega)
        simpa using h
      have ih := weak_duality_rat_aux d os fs (Nat.succ.inj hlen) hrest
      have hnn := fba_dual_nonneg d o
      have hid := fba_dual_feasibility_identity d o
      have hidR : ((dualLambda d o : Rat) - (dualMu d o : Rat) + (sideSign o : Rat) * (d : Rat))
          = (signedTick o : Rat) := by
        have hcast : ((dualLambda d o - dualMu d o + sideSign o * (d : Int) : Int) : Rat)
            = (signedTick o : Rat) := by exact_mod_cast hid
        rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, rat_intCast_ofNat] at hcast
        exact hcast
      have hlam : (0 : Rat) ≤ (dualLambda d o : Rat) := by exact_mod_cast hnn.1
      have hmu : (0 : Rat) ≤ (dualMu d o : Rat) := by exact_mod_cast hnn.2
      have hterm1 : (dualLambda d o : Rat) * f ≤ (dualLambda d o : Rat) * (o.qty : Rat) :=
        Rat.mul_le_mul_of_nonneg_left h0.2 hlam
      have hterm2 : (0 : Rat) ≤ (dualMu d o : Rat) * f := by
        have := Rat.mul_le_mul_of_nonneg_left h0.1 hmu
        simpa using this
      have hhead : (signedTick o : Rat) * f - (d : Rat) * ((sideSign o : Rat) * f)
          ≤ (dualLambda d o : Rat) * (o.qty : Rat) := by
        rw [← hidR]
        grind
      simp only [primalSurplusRat, netBalanceRat, dualUpperBound, Rat.intCast_add, Rat.intCast_mul,
        rat_intCast_ofNat]
      grind

/-- **Rational Weak Duality (`fba_weak_duality_rat`)**:
Every feasible fractional or integer fill vector `f'` has trade surplus at most `dualUpperBound d orders`. -/
theorem fba_weak_duality_rat (d : Nat) (orders : List FbaOrder) (fills : List Rat)
    (hfeas : FeasibleRat orders fills) :
    primalSurplusRat orders fills ≤ (dualUpperBound d orders : Rat) := by
  have h := weak_duality_rat_aux d orders fills hfeas.1 hfeas.2.1
  rw [hfeas.2.2] at h
  grind

/-- Complementary slackness of integer fills `fills` at Farkas dual price `d`:
every fill obeys `0 ≤ f_i ≤ Q_i`, strictly in-the-money orders fill 100% (`f_i = Q_i`),
and strictly out-of-the-money orders fill 0% (`f_i = 0`). -/
def ComplementarySlackness (d : Nat) (orders : List FbaOrder) (fills : List Nat) : Prop :=
  fills.length = orders.length ∧
    ∀ i (hi : i < orders.length) (hf : i < fills.length),
      let o := orders[i]'hi
      let f := fills[i]'hf
      f ≤ o.qty ∧
        (o.tick ≠ d → f = if decide (o.tick > d) = o.buy then o.qty else 0)

/-- Exact strong-duality arithmetic identity under complementary slackness:
`primalSurplus - d * (buyFilled - sellFilled) = dualUpperBound d orders`. -/
theorem cs_surplus_identity (d : Nat) :
    ∀ (orders : List FbaOrder) (fills : List Nat),
      ComplementarySlackness d orders fills →
      primalSurplus orders fills - (d : Int) * ((buyFilled orders fills : Int) - (sellFilled orders fills : Int))
        = dualUpperBound d orders
  | [], [], _ => by simp [primalSurplus, buyFilled, sellFilled, dualUpperBound]
  | [], _ :: _, hcs => by have := hcs.1; simp at this
  | _ :: _, [], hcs => by have := hcs.1; simp at this
  | o :: os, f :: fs, hcs => by
      have h0 := hcs.2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hcsTail : ComplementarySlackness d os fs := by
        refine ⟨Nat.succ.inj hcs.1, fun i hi hf => ?_⟩
        have h := hcs.2 (i + 1) (by simp; omega) (by simp; omega)
        simpa using h
      have ih := cs_surplus_identity d os fs hcsTail
      have hhead : signedTick o * (f : Int) - (d : Int) * (sideSign o * (f : Int))
          = dualLambda d o * (o.qty : Int) := by
        unfold signedTick sideSign dualLambda
        by_cases htick : o.tick = d
        · subst htick
          cases o.buy
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_refl, Nat.sub_self, Int.ofNat_zero]
            rw [Int.zero_mul, Int.neg_mul, Int.neg_mul, Int.one_mul, Int.mul_neg]
            omega
          · simp only [↓reduceIte, Nat.le_refl, Nat.sub_self, Int.ofNat_zero, Int.one_mul]
            rw [Int.zero_mul]
            omega
        · have hf := h0.2 htick
          cases hb : o.buy <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          · by_cases hgt : o.tick > d
            · simp only [hgt, decide_true, Bool.true_eq_false, ↓reduceIte] at hf
              subst hf
              have hle : ¬ d ≥ o.tick := by omega
              simp [hle]
            · simp only [hgt, decide_false, ↓reduceIte] at hf
              subst hf
              have hle : d ≥ o.tick := by omega
              simp only [hle, ↓reduceIte]
              have hcast : ((d - o.tick : Nat) : Int) = (d : Int) - (o.tick : Int) := by omega
              rw [hcast, Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.one_mul, Int.mul_neg]
              omega
          · by_cases hgt : o.tick > d
            · simp only [hgt, decide_true, ↓reduceIte] at hf
              subst hf
              have hge : o.tick ≥ d := by omega
              simp only [hge, ↓reduceIte]
              have hcast : ((o.tick - d : Nat) : Int) = (o.tick : Int) - (d : Int) := by omega
              rw [hcast, Int.sub_mul, Int.one_mul]
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at hf
              subst hf
              have hge : ¬ o.tick ≥ d := by omega
              simp [hge]
      have hbal : ((buyFilled (o :: os) (f :: fs) : Int) - (sellFilled (o :: os) (f :: fs) : Int))
          = sideSign o * (f : Int) + ((buyFilled os fs : Int) - (sellFilled os fs : Int)) := by
        simp only [buyFilled, sellFilled, sideSign]
        cases o.buy <;> simp <;> omega
      simp only [primalSurplus, dualUpperBound]
      rw [hbal]
      have hmul : (d : Int) * (sideSign o * (f : Int) + ((buyFilled os fs : Int) - (sellFilled os fs : Int)))
          = (d : Int) * (sideSign o * (f : Int)) + (d : Int) * ((buyFilled os fs : Int) - (sellFilled os fs : Int)) :=
        Int.mul_add ..
      omega

/-- **Strong Duality & Global LP Optimality (`fba_complementary_slackness_strong_duality`)**:
If an integer fill vector `fills` satisfies volume conservation (`buyFilled = sellFilled`) and
complementary slackness at dual `d`, then:
1. Its realized surplus equals `dualUpperBound d orders` with **zero duality gap**, and
2. NO feasible fill vector `f'` (even fractional over `Rat`) can achieve strictly higher surplus! -/
theorem fba_complementary_slackness_strong_duality (d : Nat)
    (orders : List FbaOrder) (fills : List Nat)
    (hbal : buyFilled orders fills = sellFilled orders fills)
    (hcs : ComplementarySlackness d orders fills) :
    primalSurplus orders fills = dualUpperBound d orders ∧
      ∀ f' : List Rat, FeasibleRat orders f' →
        primalSurplusRat orders f' ≤ (primalSurplus orders fills : Rat) := by
  have hid := cs_surplus_identity d orders fills hcs
  have hzero : (buyFilled orders fills : Int) - (sellFilled orders fills : Int) = 0 := by omega
  rw [hzero, Int.mul_zero, Int.sub_zero] at hid
  refine ⟨hid, fun f' hf' => ?_⟩
  rw [hid]
  exact fba_weak_duality_rat d orders f' hf'

/-! ## 2. Explicit Integer Farkas Refutation (`Dsig.CertCheckers.FarkasCombination`) -/

/-- Unit vector `e_i` of length `n` with value `v` at index `i` and `0` elsewhere. -/
def basisVec (n i : Nat) (v : Int) : List Int :=
  (List.range n).map fun j => if j = i then v else 0

/-- Exact `2N + 3` integer LP inequalities encoding:
- `0..N`: `f_i ≤ Q_i`
- `N..2N`: `-f_i ≤ 0`
- `2N`: `∑_{buy} f_i - ∑_{sell} f_i ≤ 0`
- `2N + 1`: `-∑_{buy} f_i + ∑_{sell} f_i ≤ 0`
- `2N + 2`: `-Surplus(f) ≤ -cutoff` (mirrors `DarkFbaClearingCert::farkas_unsat_proof`). -/
def fbaFarkasRows (orders : List FbaOrder) (cutoff : Int) : List Inequality :=
  let n := orders.length
  let upper := (List.range n).map fun i =>
    ⟨basisVec n i 1, ((orders.getD i ⟨false, 0, 0⟩).qty : Int)⟩
  let lower := (List.range n).map fun i =>
    ⟨basisVec n i (-1), 0⟩
  let balPos : Inequality := ⟨orders.map sideSign, 0⟩
  let balNeg : Inequality := ⟨orders.map fun o => -(sideSign o), 0⟩
  let objRow : Inequality := ⟨orders.map fun o => -(signedTick o), -cutoff⟩
  upper ++ lower ++ [balPos, balNeg, objRow]

/-- Explicit non-negative Farkas multiplier function `y : Nat → Int` for `fbaFarkasRows`:
`λ_i(d)` on `f_i ≤ Q_i`, `μ_i(d)` on `-f_i ≤ 0`, `d` on `∑_{buy} f_i - ∑_{sell} f_i ≤ 0`,
`0` on the reversed balance row, and `1` on `-Surplus(f) ≤ -cutoff`. -/
def fbaFarkasMult (orders : List FbaOrder) (d : Nat) (i : Nat) : Int :=
  let n := orders.length
  if i < n then
    dualLambda d (orders.getD i ⟨false, 0, 0⟩)
  else if i < 2 * n then
    dualMu d (orders.getD (i - n) ⟨false, 0, 0⟩)
  else if i = 2 * n then
    (d : Int)
  else if i = 2 * n + 1 then
    0
  else if i = 2 * n + 2 then
    1
  else
    0

private theorem basisVec_getD (n i j : Nat) (v : Int) :
    (basisVec n i v).getD j 0 = if j < n ∧ j = i then v else 0 := by
  unfold basisVec
  by_cases hj : j < n
  · simp [List.getD_eq_getElem?_getD, hj]
  · have hnone : ((List.range n).map fun k => if k = i then v else 0)[j]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [List.getD_eq_getElem?_getD, hnone]
    simp [hj]

private theorem list_sum_range_add (a b : Nat) (f : Nat → Int) :
    ((List.range (a + b)).map f).sum =
      ((List.range a).map f).sum + ((List.range b).map fun k => f (a + k)).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.range_succ]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      omega

private theorem list_sum_range_single (n j : Nat) (f : Nat → Int)
    (hz : ∀ i < n, i ≠ j → f i = 0) :
    ((List.range n).map f).sum = if j < n then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [ih (fun i hi hne => hz i (by omega) hne)]
      by_cases hlt : j < n
      · have hne : n ≠ j := by omega
        have hfn : f n = 0 := hz n (by omega) hne
        have hj' : j < n + 1 := by omega
        simp [hlt, hj', hfn]
      · by_cases heq : j = n
        · subst heq
          simp
        · have hfn : f n = 0 := hz n (by omega) (by omega)
          have hj' : ¬ j < n + 1 := by omega
          simp [hlt, hj', hfn]

private theorem dualUpperBound_eq_range (d : Nat) (orders : List FbaOrder) :
    dualUpperBound d orders =
      ((List.range orders.length).map fun i =>
        dualLambda d (orders.getD i ⟨false, 0, 0⟩) * ((orders.getD i ⟨false, 0, 0⟩).qty : Int)).sum := by
  induction orders with
  | nil => rfl
  | cons o os ih =>
      simp only [dualUpperBound, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.sum_cons, List.getD_cons_zero]
      rw [ih]
      rfl

/-- **Explicit Integer Farkas Optimality Lock (`fba_farkas_combination_valid`)**:
Whenever `dualUpperBound d orders < cutoff` (in particular `cutoff = S* + 1` where `S* = dualUpperBound d orders`),
`fbaFarkasMult orders d` is a valid `FarkasCombination` refuting `fbaFarkasRows orders cutoff`! -/
theorem fba_farkas_combination_valid (orders : List FbaOrder) (d : Nat) (cutoff : Int)
    (hcut : dualUpperBound d orders < cutoff) :
    FarkasCombination (fbaFarkasRows orders cutoff) (fbaFarkasMult orders d) := by
  have hlen : (fbaFarkasRows orders cutoff).length = 2 * orders.length + 3 := by
    simp [fbaFarkasRows]
    omega
  have hrow_upper : ∀ i < orders.length,
      rowAt (fbaFarkasRows orders cutoff) i =
        ⟨basisVec orders.length i 1, ((orders.getD i ⟨false, 0, 0⟩).qty : Int)⟩ := by
    intro i hi
    unfold rowAt fbaFarkasRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega)]
    simp [hi]
  have hrow_lower : ∀ k < orders.length,
      rowAt (fbaFarkasRows orders cutoff) (orders.length + k) = ⟨basisVec orders.length k (-1), 0⟩ := by
    intro k hk
    unfold rowAt fbaFarkasRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp [hk]
  have hrow_balPos :
      rowAt (fbaFarkasRows orders cutoff) (2 * orders.length) = ⟨orders.map sideSign, 0⟩ := by
    unfold rowAt fbaFarkasRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    have hsub : 2 * orders.length - (orders.length + orders.length) = 0 := by omega
    simp [hsub]
  have hrow_balNeg :
      rowAt (fbaFarkasRows orders cutoff) (2 * orders.length + 1) = ⟨orders.map (fun o => -(sideSign o)), 0⟩ := by
    unfold rowAt fbaFarkasRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    have hsub : 2 * orders.length + 1 - (orders.length + orders.length) = 1 := by omega
    simp [hsub]
  have hrow_obj :
      rowAt (fbaFarkasRows orders cutoff) (2 * orders.length + 2) = ⟨orders.map (fun o => -(signedTick o)), -cutoff⟩ := by
    unfold rowAt fbaFarkasRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    have hsub : 2 * orders.length + 2 - (orders.length + orders.length) = 2 := by omega
    simp [hsub]
  refine ⟨?_, ?_, ?_⟩
  · -- Non-negativity of every multiplier.
    intro i hi
    unfold fbaFarkasMult
    dsimp only
    split
    · exact (fba_dual_nonneg d _).1
    · split
      · exact (fba_dual_nonneg d _).2
      · split
        · omega
        · split
          · omega
          · split <;> omega
  · -- Column cancellation: `colCombination = 0` for every coordinate `j`.
    intro j
    unfold colCombination
    rw [hlen, show 2 * orders.length + 3 = (orders.length + orders.length) + 3 by omega,
      list_sum_range_add (orders.length + orders.length) 3,
      list_sum_range_add orders.length orders.length]
    have hS1 : ((List.range orders.length).map fun i =>
        fbaFarkasMult orders d i * (rowAt (fbaFarkasRows orders cutoff) i).coeff.getD j 0).sum
        = if j < orders.length then dualLambda d (orders.getD j ⟨false, 0, 0⟩) else 0 := by
      have hcongr : ((List.range orders.length).map fun i =>
          fbaFarkasMult orders d i * (rowAt (fbaFarkasRows orders cutoff) i).coeff.getD j 0)
        = (List.range orders.length).map fun i =>
          if j < orders.length ∧ j = i then dualLambda d (orders.getD i ⟨false, 0, 0⟩) else 0 := by
        apply List.map_congr_left
        intro i hi
        have hin : i < orders.length := List.mem_range.mp hi
        rw [hrow_upper i hin, basisVec_getD]
        simp only [fbaFarkasMult, hin, ↓reduceIte]
        split <;> simp
      rw [hcongr, list_sum_range_single orders.length j _ (fun i _ hne => by simp [Ne.symm hne])]
      split <;> simp_all
    have hS2 : ((List.range orders.length).map fun k =>
        fbaFarkasMult orders d (orders.length + k) *
          (rowAt (fbaFarkasRows orders cutoff) (orders.length + k)).coeff.getD j 0).sum
        = if j < orders.length then -(dualMu d (orders.getD j ⟨false, 0, 0⟩)) else 0 := by
      have hcongr : ((List.range orders.length).map fun k =>
          fbaFarkasMult orders d (orders.length + k) *
            (rowAt (fbaFarkasRows orders cutoff) (orders.length + k)).coeff.getD j 0)
        = (List.range orders.length).map fun k =>
          if j < orders.length ∧ j = k then -(dualMu d (orders.getD k ⟨false, 0, 0⟩)) else 0 := by
        apply List.map_congr_left
        intro k hk
        have hkn : k < orders.length := List.mem_range.mp hk
        rw [hrow_lower k hkn, basisVec_getD]
        have h1 : ¬ (orders.length + k < orders.length) := by omega
        have h2 : orders.length + k < 2 * orders.length := by omega
        have hsub : orders.length + k - orders.length = k := by omega
        simp only [fbaFarkasMult, h1, h2, hsub, ↓reduceIte]
        split <;> simp
      rw [hcongr, list_sum_range_single orders.length j _ (fun k _ hne => by simp [Ne.symm hne])]
      split <;> simp_all
    have hS3 : ((List.range 3).map fun k =>
        fbaFarkasMult orders d (orders.length + orders.length + k) *
          (rowAt (fbaFarkasRows orders cutoff) (orders.length + orders.length + k)).coeff.getD j 0).sum
        = (d : Int) * (orders.map sideSign).getD j 0 + -(orders.map signedTick).getD j 0 := by
      have hr3 : List.range 3 = [0, 1, 2] := rfl
      rw [hr3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      have h2n0 : orders.length + orders.length + 0 = 2 * orders.length := by omega
      have h2n1 : orders.length + orders.length + 1 = 2 * orders.length + 1 := by omega
      have h2n2 : orders.length + orders.length + 2 = 2 * orders.length + 2 := by omega
      rw [h2n0, h2n1, h2n2, hrow_balPos, hrow_balNeg, hrow_obj]
      have hm0 : fbaFarkasMult orders d (2 * orders.length) = (d : Int) := by
        unfold fbaFarkasMult; dsimp only
        have h1 : ¬ (2 * orders.length < orders.length) := by omega
        have h2 : ¬ (2 * orders.length < 2 * orders.length) := by omega
        simp only [h1, h2, ↓reduceIte]
      have hm1 : fbaFarkasMult orders d (2 * orders.length + 1) = 0 := by
        unfold fbaFarkasMult; dsimp only
        have h1 : ¬ (2 * orders.length + 1 < orders.length) := by omega
        have h2 : ¬ (2 * orders.length + 1 < 2 * orders.length) := by omega
        have h3 : ¬ (2 * orders.length + 1 = 2 * orders.length) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      have hm2 : fbaFarkasMult orders d (2 * orders.length + 2) = 1 := by
        unfold fbaFarkasMult; dsimp only
        have h1 : ¬ (2 * orders.length + 2 < orders.length) := by omega
        have h2 : ¬ (2 * orders.length + 2 < 2 * orders.length) := by omega
        have h3 : ¬ (2 * orders.length + 2 = 2 * orders.length) := by omega
        have h4 : ¬ (2 * orders.length + 2 = 2 * orders.length + 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [hm0, hm1, hm2, Int.zero_mul, Int.one_mul]
      have hneg : (orders.map fun o => -(signedTick o)).getD j 0 = -((orders.map signedTick).getD j 0) := by
        by_cases hj : j < orders.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        · have hnone : orders[j]? = none := List.getElem?_eq_none (by omega)
          simp [List.getD_eq_getElem?_getD, hnone]
      simp only [hneg]
      omega
    rw [hS1, hS2, hS3]
    by_cases hj : j < orders.length
    · simp only [hj, ↓reduceIte]
      have hget : orders.getD j ⟨false, 0, 0⟩ = orders[j]'hj := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hside : (orders.map sideSign).getD j 0 = sideSign (orders[j]'hj) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have htick : (orders.map signedTick).getD j 0 = signedTick (orders[j]'hj) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hget, hside, htick]
      have hid := fba_dual_feasibility_identity d (orders[j]'hj)
      have hcomm : (d : Int) * sideSign (orders[j]'hj) = sideSign (orders[j]'hj) * (d : Int) := Int.mul_comm ..
      omega
    · simp only [hj, ↓reduceIte]
      have hnone : orders[j]? = none := List.getElem?_eq_none (by omega)
      have hside : (orders.map sideSign).getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hnone]
      have htick : (orders.map signedTick).getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hnone]
      rw [hside, htick]; omega
  · -- Strictly negative combined bound: `dualUpperBound d orders - cutoff < 0`.
    unfold boundCombination
    rw [hlen, show 2 * orders.length + 3 = (orders.length + orders.length) + 3 by omega,
      list_sum_range_add (orders.length + orders.length) 3,
      list_sum_range_add orders.length orders.length]
    have hB1 : ((List.range orders.length).map fun i =>
        fbaFarkasMult orders d i * (rowAt (fbaFarkasRows orders cutoff) i).bound).sum
        = dualUpperBound d orders := by
      rw [dualUpperBound_eq_range]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have hin : i < orders.length := List.mem_range.mp hi
      rw [hrow_upper i hin]
      simp only [fbaFarkasMult, hin, ↓reduceIte]
    have hB2 : ((List.range orders.length).map fun k =>
        fbaFarkasMult orders d (orders.length + k) *
          (rowAt (fbaFarkasRows orders cutoff) (orders.length + k)).bound).sum = 0 := by
      have hcongr : ((List.range orders.length).map fun k =>
          fbaFarkasMult orders d (orders.length + k) *
            (rowAt (fbaFarkasRows orders cutoff) (orders.length + k)).bound)
        = (List.range orders.length).map fun _ => (0 : Int) := by
        apply List.map_congr_left
        intro k hk
        rw [hrow_lower k (List.mem_range.mp hk)]
        simp
      rw [hcongr]
      clear hcongr
      have hzero : ∀ m, ((List.range m).map fun _ => (0 : Int)).sum = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp
      exact hzero orders.length
    have hB3 : ((List.range 3).map fun k =>
        fbaFarkasMult orders d (orders.length + orders.length + k) *
          (rowAt (fbaFarkasRows orders cutoff) (orders.length + orders.length + k)).bound).sum
        = -cutoff := by
      have hr3 : List.range 3 = [0, 1, 2] := rfl
      rw [hr3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      have h2n0 : orders.length + orders.length + 0 = 2 * orders.length := by omega
      have h2n1 : orders.length + orders.length + 1 = 2 * orders.length + 1 := by omega
      have h2n2 : orders.length + orders.length + 2 = 2 * orders.length + 2 := by omega
      rw [h2n0, h2n1, h2n2, hrow_balPos, hrow_balNeg, hrow_obj]
      have hm2 : fbaFarkasMult orders d (2 * orders.length + 2) = 1 := by
        unfold fbaFarkasMult; dsimp only
        have h1 : ¬ (2 * orders.length + 2 < orders.length) := by omega
        have h2 : ¬ (2 * orders.length + 2 < 2 * orders.length) := by omega
        have h3 : ¬ (2 * orders.length + 2 = 2 * orders.length) := by omega
        have h4 : ¬ (2 * orders.length + 2 = 2 * orders.length + 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [hm2]; simp
    rw [hB1, hB2, hB3]
    omega

/-- **Farkas Refutation of Strictly Higher Surplus (`fba_farkas_refutes_strictly_better_surplus`)**:
Composes `fba_farkas_combination_valid` with `Dsig.CertCheckers.FarkasCombination.infeasible_rat`,
certifying that NO rational (or integer) solution to `fbaFarkasRows orders (S* + 1)` exists! -/
theorem fba_farkas_refutes_strictly_better_surplus (orders : List FbaOrder) (d : Nat) :
    ¬ ∃ x : List Rat, ∀ r ∈ fbaFarkasRows orders (dualUpperBound d orders + 1),
      dotRat r.coeff x ≤ r.bound :=
  (fba_farkas_combination_valid orders d (dualUpperBound d orders + 1) (by omega)).infeasible_rat

/-! ## 3. Executable Verifier (`checkDarkFbaCert`) & Clearing Soundness -/

/-- Total bid quantity at or above tick `t`. -/
def demandAt (orders : List FbaOrder) (t : Nat) : Nat :=
  (orders.map fun o => if o.buy && decide (t ≤ o.tick) then o.qty else 0).sum

/-- Total bid quantity strictly above tick `t`. -/
def strictDemandAt (orders : List FbaOrder) (t : Nat) : Nat :=
  (orders.map fun o => if o.buy && decide (t < o.tick) then o.qty else 0).sum

/-- Total ask quantity at or below tick `t`. -/
def supplyAt (orders : List FbaOrder) (t : Nat) : Nat :=
  (orders.map fun o => if !o.buy && decide (o.tick ≤ t) then o.qty else 0).sum

/-- Clearable volume at tick `t`: `min(supply(t), demand(t))`. -/
def volumeAt (orders : List FbaOrder) (t : Nat) : Nat :=
  min (supplyAt orders t) (demandAt orders t)

/-- Scan ticks `0..k-1` computing `(bestVolume, firstBestPrice, firstCrossDual)` matching
`dreggference-darkfba/src/lib.rs::verify` and `dark_fba.rs::DarkFbaClearingCert::verify`. -/
def scanTicks (orders : List FbaOrder) : Nat → Nat × Nat × Nat
  | 0 => (0, numTicks, numTicks)
  | k + 1 =>
      let (bestVol, firstBest, firstCross) := scanTicks orders k
      let v := volumeAt orders k
      let (bestVol', firstBest') := if v > bestVol then (v, k) else (bestVol, firstBest)
      let firstCross' :=
        if firstCross = numTicks && decide (supplyAt orders k ≥ strictDemandAt orders k) then
          k
        else
          firstCross
      (bestVol', firstBest', firstCross')

private theorem scanTicks_spec (orders : List FbaOrder) :
    ∀ k,
      let r := scanTicks orders k
      (∀ t < k, volumeAt orders t ≤ r.1) ∧
      (r.1 = 0 → r.2.1 = numTicks) ∧
      (0 < r.1 → r.2.1 < k ∧ volumeAt orders r.2.1 = r.1 ∧
        ∀ t < r.2.1, volumeAt orders t < r.1)
  | 0 => by
      simp [scanTicks]
  | k + 1 => by
      have ih := scanTicks_spec orders k
      dsimp only at ih
      simp only [scanTicks]
      by_cases hgt : volumeAt orders k > (scanTicks orders k).1
      · simp only [hgt, ↓reduceIte]
        refine ⟨?_, fun hz => by omega, ?_⟩
        · intro t ht
          by_cases htk : t < k
          · exact Nat.le_trans (ih.1 t htk) (Nat.le_of_lt hgt)
          · have : t = k := by omega
            subst this; exact Nat.le_refl _
        · intro _
          refine ⟨by omega, trivial, fun t ht => ?_⟩
          exact Nat.lt_of_le_of_lt (ih.1 t ht) hgt
      · simp only [hgt, ↓reduceIte]
        refine ⟨?_, ih.2.1, ?_⟩
        · intro t ht
          by_cases htk : t < k
          · exact ih.1 t htk
          · have : t = k := by omega
            subst this; omega
        · intro hpos
          have ⟨h1, h2, h3⟩ := ih.2.2 hpos
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

/-- Per-order check loop carrying `marginalClosedBuy`, `marginalClosedSell`, mirrors
`dreggference-darkfba/src/lib.rs::verify` lines 36-66. -/
def checkOrdersLoop (price dual : Nat) (closedSell closedBuy : Bool) :
    List FbaOrder → List Nat → Bool
  | [], [] => true
  | o :: os, f :: fs =>
      let irOk :=
        if f = 0 then true
        else decide (price < numTicks) &&
          (if o.buy then decide (price ≤ o.tick) else decide (o.tick ≤ price))
      let csOk :=
        if o.tick = dual then
          let closed := if o.buy then closedBuy else closedSell
          !closed || decide (f = 0)
        else
          decide (f = if decide (o.tick > dual) = o.buy then o.qty else 0)
      let closedBuy' := if o.tick = dual && o.buy then closedBuy || decide (f < o.qty) else closedBuy
      let closedSell' := if o.tick = dual && !o.buy then closedSell || decide (f < o.qty) else closedSell
      orderValid o && decide (f ≤ o.qty) && irOk && csOk &&
        checkOrdersLoop price dual closedSell' closedBuy' os fs
  | _, _ => false

/-- Economic checks on decoded FBA1 orders, including the wire quantity and book-size limits.
The caller separately authenticates the frozen book and checks the wire commitments. -/
def checkDarkFbaCert (cert : DarkFbaCert) : Bool :=
  let (bestVol, firstBest, firstCross) := scanTicks cert.orders numTicks
  decide (0 < cert.orders.length ∧ cert.orders.length ≤ 2000) &&
    decide (cert.orders.length = cert.fills.length) &&
    decide (cert.price ≤ numTicks) &&
    decide (cert.dual < numTicks) &&
    checkOrdersLoop cert.price cert.dual false false cert.orders cert.fills &&
    decide (buyFilled cert.orders cert.fills = sellFilled cert.orders cert.fills) &&
    decide (firstBest = cert.price) &&
    decide (firstCross = cert.dual) &&
    decide (bestVol = buyFilled cert.orders cert.fills) &&
    decide (bestVol = cert.volume)

/-- Individual rationality at uniform clearing price `price`. -/
def IndividuallyRational (price : Nat) (orders : List FbaOrder) (fills : List Nat) : Prop :=
  ∀ i (hi : i < orders.length) (hf : i < fills.length),
    0 < fills[i]'hf →
      price < numTicks ∧
        (if (orders[i]'hi).buy then price ≤ (orders[i]'hi).tick else (orders[i]'hi).tick ≤ price)

private theorem checkOrdersLoop_sound (price dual : Nat) :
    ∀ (orders : List FbaOrder) (fills : List Nat) (cs cb : Bool),
      checkOrdersLoop price dual cs cb orders fills = true →
      IndividuallyRational price orders fills ∧
        ComplementarySlackness dual orders fills
  | [], [], _, _, _ => by
      refine ⟨fun i hi _ => by simp at hi, ⟨rfl, fun i hi _ => by simp at hi⟩⟩
  | [], _ :: _, _, _, h => by simp [checkOrdersLoop] at h
  | _ :: _, [], _, _, h => by simp [checkOrdersLoop] at h
  | o :: os, f :: fs, cs, cb, h => by
      simp only [checkOrdersLoop, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨_, hle⟩, hir⟩, hcs⟩, hrest⟩ := h
      have ⟨hirTail, hcsTail⟩ := checkOrdersLoop_sound price dual os fs _ _ hrest
      refine ⟨?_, ⟨by simp [hcsTail.1], ?_⟩⟩
      · intro i hi hf hpos
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero] at hpos ⊢
            have hne : f ≠ 0 := by omega
            simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hir
            cases hb : o.buy <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hir ⊢ <;> exact hir
        | succ i =>
            exact hirTail i (by simp at hi; omega) (by simp at hf; omega) hpos
      · intro i hi hf
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero]
            refine ⟨hle, fun hne => ?_⟩
            simp only [hne, ↓reduceIte, decide_eq_true_eq] at hcs
            exact hcs
        | succ i =>
            exact hcsTail.2 i (by simp at hi; omega) (by simp at hf; omega)

/-- **Apex Theorem 1 (`checkDarkFbaCert_sound`)**:
Any certificate accepted by `checkDarkFbaCert` simultaneously guarantees:
1. **Exact volume conservation**: `buyFilled = sellFilled = cert.volume`.
2. **Individual rationality**: no filled buyer pays above limit and no filled seller receives below limit.
3. **Complementary slackness**: every strictly in-the-money order fills 100% and every strictly out-of-the-money order fills 0%.
4. **Global Farkas / LP surplus optimality**: exact zero duality gap and no feasible fractional/integer allocation achieves higher surplus.
5. **Clearing volume & ties-low price optimality**: `cert.volume` maximizes `min(supply(t), demand(t))` over all `t < 64`, and when `cert.volume > 0`, `cert.price` is the lowest tick achieving it. -/
theorem checkDarkFbaCert_sound (cert : DarkFbaCert)
    (h : checkDarkFbaCert cert = true) :
    buyFilled cert.orders cert.fills = cert.volume ∧
      sellFilled cert.orders cert.fills = cert.volume ∧
      IndividuallyRational cert.price cert.orders cert.fills ∧
      ComplementarySlackness cert.dual cert.orders cert.fills ∧
      primalSurplus cert.orders cert.fills = dualUpperBound cert.dual cert.orders ∧
      (∀ f' : List Rat, FeasibleRat cert.orders f' →
        primalSurplusRat cert.orders f' ≤ (primalSurplus cert.orders cert.fills : Rat)) ∧
      (∀ t < numTicks, volumeAt cert.orders t ≤ cert.volume) ∧
      (0 < cert.volume → cert.price < numTicks ∧ volumeAt cert.orders cert.price = cert.volume ∧
        ∀ t < cert.price, volumeAt cert.orders t < cert.volume) := by
  unfold checkDarkFbaCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hloop⟩, hbal⟩, hprice⟩, _⟩, hvolBuy⟩, hvolEq⟩ := h
  have ⟨hir, hcs⟩ := checkOrdersLoop_sound cert.price cert.dual cert.orders cert.fills false false hloop
  have ⟨hstrong, hopt⟩ := fba_complementary_slackness_strong_duality cert.dual cert.orders cert.fills hbal hcs
  have hscan := scanTicks_spec cert.orders numTicks
  dsimp only at hscan
  have hbf : buyFilled cert.orders cert.fills = cert.volume := by omega
  have hsf : sellFilled cert.orders cert.fills = cert.volume := by omega
  refine ⟨hbf, hsf, hir, hcs, hstrong, hopt, ?_, ?_⟩
  · intro t ht
    rw [← hvolEq]
    exact hscan.1 t ht
  · intro hpos
    have hpos' : 0 < (scanTicks cert.orders numTicks).1 := by omega
    have ⟨hp1, hp2, hp3⟩ := hscan.2.2 hpos'
    rw [hprice] at hp1 hp2 hp3
    rw [hvolEq] at hp2 hp3
    exact ⟨hp1, hp2, hp3⟩

/-- Earlier partially filled orders at the dual tick precede only zero fills on the same side. -/
def MarginalPriority (dual : Nat) (entries : List (FbaOrder × Nat)) : Prop :=
  entries.Pairwise fun a b =>
    a.1.tick = dual → b.1.tick = dual → a.1.buy = b.1.buy → a.2 < a.1.qty → b.2 = 0

private theorem checkOrdersLoop_priority (price dual : Nat) :
    ∀ (os : List FbaOrder) (fs : List Nat) (cs cb : Bool),
      checkOrdersLoop price dual cs cb os fs = true →
      MarginalPriority dual (os.zip fs) ∧
      (∀ x ∈ os.zip fs, x.1.tick = dual → (if x.1.buy then cb else cs) = true → x.2 = 0)
  | [], _, _, _, _ => by simp [MarginalPriority]
  | _ :: _, [], _, _, _ => by simp [MarginalPriority]
  | o :: os, f :: fs, cs, cb, h => by
    simp only [checkOrdersLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hslot⟩, htail⟩ := h
    obtain ⟨hp, hz⟩ := checkOrdersLoop_priority price dual os fs _ _ htail
    simp only [List.zip_cons_cons, MarginalPriority, List.pairwise_cons, List.mem_cons]
    constructor
    · refine ⟨?_, hp⟩
      intro x hx ho hxTick hside hpartial
      apply hz x hx hxTick
      cases hb : o.buy <;> simp [ho, ← hside, hb, hpartial]
    · intro x hx hxTick closed
      rcases hx with rfl | hx
      · simp only at hxTick closed ⊢
        simpa [hxTick, closed] using hslot
      · apply hz x hx hxTick
        cases hb : x.1.buy <;> simp [hb] at closed ⊢ <;> simp [closed]

theorem checkDarkFbaCert_marginal_priority (cert : DarkFbaCert)
    (h : checkDarkFbaCert cert = true) :
    MarginalPriority cert.dual (cert.orders.zip cert.fills) := by
  simp only [checkDarkFbaCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (checkOrdersLoop_priority cert.price cert.dual _ _ false false h.1.1.1.1.1.2).1

theorem oversized_wire_quantity_rejected :
    checkDarkFbaCert ⟨[⟨true, 0, 65536⟩], [0], 64, 0, 0⟩ = false := by decide +kernel

/-! ## 4. `Ext5` (`304`-Bit) Active-Malicious 3PC SPDZ-MAC Soundness & Identifiable Abort -/

section SpdzAlgebra

variable {R : Type} [LawfulCommRing R]
local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩
local instance : Std.Associative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_assoc⟩
local instance : Std.Commutative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_comm⟩

/-- **SPDZ MAC linear homomorphism (`spdz_mac_linear_hom`)**:
Local addition, subtraction, public scaling, and public constant addition preserve `m = α * x`. -/
theorem spdz_mac_linear_hom (α x y c : R) :
    add (mul α x) (mul α y) = mul α (add x y) ∧
      sub (mul α x) (mul α y) = mul α (sub x y) ∧
      mul c (mul α x) = mul α (mul c x) ∧
      add (mul α x) (mul α c) = mul α (add x c) := by
  refine ⟨(left_distrib α x y).symm, ?_, ?_, (left_distrib α x c).symm⟩
  · rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  · ac_rfl

/-- **Exact Beaver multiplication & SPDZ MAC residual (`spdz_beaver_mul_exact`)**:
Given authenticated Beaver triple `(a, b, c = a*b + e_c)` with MAC `(αa, αb, αc + e_mc)` and
public differences `ε = x - a`, `δ = y - b`, the local Beaver output `z = c + ε b + δ a + ε δ`
satisfies `z = x * y + e_c` and its MAC residual `m_z - α * z` equals `e_mc` identically! -/
theorem spdz_beaver_mul_exact (α x y a b e_c e_mc : R) :
    let ε := sub x a
    let δ := sub y b
    let c := add (mul a b) e_c
    let z := add (add c (mul ε b)) (add (mul δ a) (mul ε δ))
    let m_z := add (add (add (mul α c) e_mc) (mul ε (mul α b)))
      (add (mul δ (mul α a)) (mul (mul ε δ) α))
    z = add (mul x y) e_c ∧ sub m_z (mul α z) = e_mc := by
  dsimp only
  have hval :
      add (add (add (mul a b) e_c) (mul (sub x a) b))
        (add (mul (sub y b) a) (mul (sub x a) (sub y b))) = add (mul x y) e_c := by
    rw [sub_mul, sub_mul, mul_sub, sub_mul, sub_mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have h1 :
        add (add (add (mul a b) e_c) (add (mul x b) (neg (mul a b))))
          (add (add (mul y a) (neg (mul b a)))
            (add (add (mul x y) (neg (mul a y))) (add (neg (mul x b)) (mul a b))))
      = add (add (mul a b) (neg (mul a b)))
          (add (add (mul x b) (neg (mul x b)))
            (add (add (mul y a) (neg (mul a y)))
              (add (add (mul a b) (neg (mul b a))) (add (mul x y) e_c)))) := by ac_rfl
    rw [h1, add_right_neg, add_right_neg, mul_comm a y, add_right_neg, mul_comm b a, add_right_neg,
      zero_add, zero_add, zero_add, zero_add]
  refine ⟨hval, ?_⟩
  let c := add (mul a b) e_c
  let ε := sub x a
  let δ := sub y b
  have hlin :
      add (add (mul α c) (mul ε (mul α b))) (add (mul δ (mul α a)) (mul (mul ε δ) α))
      = mul α (add (add c (mul ε b)) (add (mul δ a) (mul ε δ))) := by
    have h1 : mul ε (mul α b) = mul α (mul ε b) := by ac_rfl
    have h2 : mul δ (mul α a) = mul α (mul δ a) := by ac_rfl
    have h3 : mul (mul ε δ) α = mul α (mul ε δ) := by ac_rfl
    rw [h1, h2, h3, ← left_distrib α c (mul ε b), ← left_distrib α (mul δ a) (mul ε δ),
      ← left_distrib α (add c (mul ε b)) (add (mul δ a) (mul ε δ))]
  show sub
      (add (add (add (mul α c) e_mc) (mul ε (mul α b))) (add (mul δ (mul α a)) (mul (mul ε δ) α)))
      (mul α (add (add c (mul ε b)) (add (mul δ a) (mul ε δ)))) = e_mc
  rw [sub_eq_add_neg]
  have hre :
      add (add (add (add (mul α c) e_mc) (mul ε (mul α b)))
        (add (mul δ (mul α a)) (mul (mul ε δ) α)))
        (neg (mul α (add (add c (mul ε b)) (add (mul δ a) (mul ε δ)))))
    = add (add (add (add (mul α c) (mul ε (mul α b)))
          (add (mul δ (mul α a)) (mul (mul ε δ) α)))
        (neg (mul α (add (add c (mul ε b)) (add (mul δ a) (mul ε δ)))))) e_mc := by ac_rfl
  rw [hre, hlin, add_right_neg, zero_add]

/-- Exact weighted-power triple sacrifice:
`∑_k p χ^k (a_k b_k + e_k) + ∑_k u_k b_k - ∑_k (p χ^k a_k + u_k) b_k`. -/
def weightedSacrifice (p χ : R) : List R → List R → List R → List R → R
  | a :: as, b :: bs, e :: es, u :: us =>
      let c := add (mul a b) e
      let d := add (mul p a) u
      add (sub (add (mul p c) (mul u b)) (mul d b))
        (weightedSacrifice (mul p χ) χ as bs es us)
  | _, _, _, _ => zero

private theorem weightedSacrifice_eq_err (p χ : R) :
    ∀ (as bs es us : List R),
      as.length = bs.length → bs.length = es.length → es.length = us.length →
      weightedSacrifice p χ as bs es us = mul p (UniPoly.eval ⟨es⟩ χ)
  | [], [], [], [], _, _, _ => by
      simp [weightedSacrifice, UniPoly.eval, UniPoly.evalCoeffs, mul_zero]
  | a :: as, b :: bs, e :: es, u :: us, h1, h2, h3 => by
      simp only [weightedSacrifice, UniPoly.eval, UniPoly.evalCoeffs]
      have hhead : sub (add (mul p (add (mul a b) e)) (mul u b)) (mul (add (mul p a) u) b) = mul p e := by
        rw [left_distrib, right_distrib, sub_eq_add_neg, neg_add]
        have hre :
            add (add (add (mul p (mul a b)) (mul p e)) (mul u b))
              (add (neg (mul (mul p a) b)) (neg (mul u b)))
          = add (add (mul p (mul a b)) (neg (mul (mul p a) b)))
              (add (add (mul u b) (neg (mul u b))) (mul p e)) := by ac_rfl
        rw [hre, mul_assoc p a b, add_right_neg, add_right_neg, zero_add, zero_add]
      rw [hhead, weightedSacrifice_eq_err (mul p χ) χ as bs es us
        (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)]
      rw [left_distrib, mul_assoc]
      rfl
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

/-- **Exact Residual Identity of Batched Beaver-Triple Sacrifice (`beaver_triple_sacrifice_exact_residual`)**:
The opened sacrifice check `e_w + ∑_k χ^{k+1} (a_k b_k + e_k) + ∑_k u_k b_k - ∑_k (χ^{k+1} a_k + u_k) b_k`
equals `e_w + χ * (∑_k χ^k e_k)` identically — completely independent of honest triples `(a, b)`! -/
theorem beaver_triple_sacrifice_exact_residual (χ e_w : R)
    (as bs es us : List R)
    (h1 : as.length = bs.length) (h2 : bs.length = es.length) (h3 : es.length = us.length) :
    add e_w (weightedSacrifice χ χ as bs es us) = UniPoly.eval ⟨e_w :: es⟩ χ := by
  rw [weightedSacrifice_eq_err χ χ as bs es us h1 h2 h3]
  rfl

end SpdzAlgebra

/-- **Apex Theorem 2 (`spdz_mac_forgery_bound`) — 304-Bit `Ext5` SPDZ MAC Forgery Bound**:
Over `Ext5` (`|Ext5| = p61^5 > 2^304`), if an actively malicious custodian injects ANY nonzero
value error `e_x ≠ 0` together with ANY guessed MAC error `e_m`, then at most `1` MAC key
`α ∈ S` (`S.Nodup`) satisfies `e_m = α * e_x` (escape probability `≤ 1 / |Ext5| < 2^-304`). -/
theorem spdz_mac_forgery_bound
    (e_x e_m : Ext5) (hne : e_x ≠ zero)
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun α => decide (sub e_m (mul α e_x) = zero)).length ≤ 1 := by
  let q : UniPoly Ext5 := ⟨[e_m, neg e_x]⟩
  have hfilt :
      (S.filter fun α => decide (sub e_m (mul α e_x) = zero))
      = S.filter fun α => decide (q.eval α = zero) := by
    apply List.filter_congr
    intro α _
    apply decide_eq_decide.mpr
    show sub e_m (mul α e_x) = zero ↔ add e_m (mul α (add (neg e_x) (mul α zero))) = zero
    rw [mul_zero, add_zero, mul_neg, sub_eq_add_neg]
  rw [hfilt]
  have hneg : neg e_x ≠ zero := by
    intro h
    apply hne
    have := congrArg neg h
    rw [neg_neg, neg_zero] at this
    exact this
  exact schwartzZippel_roots_le_deg 1 q S hS (by simp [q]) ⟨neg e_x, by simp [q], hneg⟩

/-- **Apex Theorem 3 (`spdz_batch_mac_check_sound`) — Tight Batched `Ext5` SPDZ MAC Soundness**:
If a batch of `k` opened values carries errors `errs : List Ext5` with at least one nonzero
MAC residual `e ∈ errs, e ≠ 0`, then `⟨errs⟩` has degree at most `errs.length - 1`, so over ANY
`Nodup` challenge set `S ⊆ Ext5`, at most `errs.length - 1` challenges `χ ∈ S` satisfy the batched
check `∑_{j<k} χ^j e_j = 0` (tight: `0` roots for a single nonzero error `k = 1`). -/
theorem spdz_batch_mac_check_sound
    (errs : List Ext5) (hbad : ∃ e ∈ errs, e ≠ zero)
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun χ => decide (UniPoly.eval ⟨errs⟩ χ = zero)).length ≤ errs.length - 1 := by
  have hlen : errs.length ≤ (errs.length - 1) + 1 := by
    cases errs with
    | nil => rcases hbad with ⟨_, hm, _⟩; cases hm
    | cons _ _ => simp
  exact schwartzZippel_roots_le_deg (errs.length - 1) ⟨errs⟩ S hS hlen hbad

/-- Tightness check on `spdz_batch_mac_check_sound`: a single nonzero error `[e_0]` (`k = 1`)
has strictly `0` passing challenges `χ ∈ S` (confirming the tight `errs.length - 1` degree bound). -/
theorem spdz_batch_mac_check_single_nonzero_zero_roots
    (e0 : Ext5) (hne : e0 ≠ zero) (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun χ => decide (UniPoly.eval ⟨[e0]⟩ χ = zero)).length = 0 := by
  have hle := spdz_batch_mac_check_sound [e0] ⟨e0, List.mem_cons_self, hne⟩ S hS
  simp only [List.length_singleton, Nat.sub_self] at hle
  omega

/-- **Apex Theorem 4 (`beaver_triple_sacrifice_sound`) — 304-Bit Batched Triple Sacrifice Soundness**:
If ANY Beaver triple among `M` triples carries a nonzero error `e ∈ es, e ≠ 0`, then for ANY
companion error `e_w` and ANY `Nodup` challenge set `S ⊆ Ext5`, at most `M` challenges `χ ∈ S`
pass the batched `Ext5` sacrifice check (probability `≤ M / |Ext5| < M · 2^-304`). -/
theorem beaver_triple_sacrifice_sound
    (e_w : Ext5) (as bs es us : List Ext5)
    (h1 : as.length = bs.length) (h2 : bs.length = es.length) (h3 : es.length = us.length)
    (hbad : ∃ e ∈ es, e ≠ zero)
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun χ => decide (add e_w (weightedSacrifice χ χ as bs es us) = zero)).length ≤ es.length := by
  have hfilt :
      (S.filter fun χ => decide (add e_w (weightedSacrifice χ χ as bs es us) = zero))
      = S.filter fun χ => decide (UniPoly.eval ⟨e_w :: es⟩ χ = zero) := by
    apply List.filter_congr
    intro χ _
    apply decide_eq_decide.mpr
    rw [beaver_triple_sacrifice_exact_residual χ e_w as bs es us h1 h2 h3]
  rw [hfilt]
  obtain ⟨e, heMem, heNe⟩ := hbad
  exact schwartzZippel_roots_le_deg es.length ⟨e_w :: es⟩ S hS
    (by simp) ⟨e, List.mem_cons_of_mem e_w heMem, heNe⟩

/-- Clean recursive flattening of `M` triple MAC residuals `(ea_k, eb_k, ec_k)` into `3 * M`
consecutive powers `χ^{3k+1}, χ^{3k+2}, χ^{3k+3}`. -/
def flattenTripleErrs {R : Type} : List (R × R × R) → List R
  | [] => []
  | (ea, eb, ec) :: rest => ea :: eb :: ec :: flattenTripleErrs rest

theorem flattenTripleErrs_length {R : Type} (ts : List (R × R × R)) :
    (flattenTripleErrs ts).length = 3 * ts.length := by
  induction ts with
  | nil => simp [flattenTripleErrs]
  | cons t rest ih =>
    rcases t with ⟨ea, eb, ec⟩
    simp [flattenTripleErrs, ih]
    omega

/-- **Batched Beaver-Triple MAC Soundness (`spdz_triple_batch_mac_check_sound`)**:
With strictly disjoint consecutive powers `(1, χ^{3k+1}, χ^{3k+2}, χ^{3k+3})` on `(mask, a_k, b_k, c_k)`,
any nonzero MAC residual on ANY component of ANY triple (including opposite-sign `(c_k, b_{k+1})`
injections `(+Δ, -Δ)`) passes for at most `3 * ts.length` challenges `χ ∈ S`. -/
theorem spdz_triple_batch_mac_check_sound
    (e_mask : Ext5) (ts : List (Ext5 × Ext5 × Ext5))
    (hbad : ∃ t ∈ ts, t.1 ≠ zero ∨ t.2.1 ≠ zero ∨ t.2.2 ≠ zero)
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun χ => decide (UniPoly.eval ⟨e_mask :: flattenTripleErrs ts⟩ χ = zero)).length
      ≤ 3 * ts.length := by
  have hmem : ∃ e ∈ e_mask :: flattenTripleErrs ts, e ≠ zero := by
    obtain ⟨⟨ea, eb, ec⟩, ht, hne⟩ := hbad
    have hflat : ∀ l : List (Ext5 × Ext5 × Ext5), (ea, eb, ec) ∈ l →
        ea ∈ flattenTripleErrs l ∧ eb ∈ flattenTripleErrs l ∧ ec ∈ flattenTripleErrs l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        rcases x with ⟨xa, xb, xc⟩
        rcases List.mem_cons.mp hl with hEq | hTail
        · cases hEq
          simp [flattenTripleErrs]
        · obtain ⟨h1, h2, h3⟩ := ih hTail
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))⟩
    obtain ⟨ha, hb, hc⟩ := hflat ts ht
    rcases hne with h1 | h2 | h3
    · exact ⟨ea, List.mem_cons_of_mem _ ha, h1⟩
    · exact ⟨eb, List.mem_cons_of_mem _ hb, h2⟩
    · exact ⟨ec, List.mem_cons_of_mem _ hc, h3⟩
  exact schwartzZippel_roots_le_deg (3 * ts.length) ⟨e_mask :: flattenTripleErrs ts⟩ S hS
    (by simp [flattenTripleErrs_length]) hmem

/-! ### Concrete 3-Custodian Replicated Share Verification & Identifiable Abort -/

/-- Next custodian `(p + 1) mod 3` in the 3-party replicated ring. -/
def nextParty (p : Fin 3) : Fin 3 :=
  ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- One custodian's replicated shares `(α_i, α_{i+1})` of the global `Ext5` MAC key. -/
structure ReplicatedKey (R : Type) where
  alphaOwn : R
  alphaNext : R

/-- One custodian's replicated authenticated wire share `(v_i, v_{i+1}, m_i, m_{i+1})`. -/
structure ReplicatedShare (R : Type) where
  valOwn : R
  valNext : R
  macOwn : R
  macNext : R

/-- Honest replicated MAC key view from additive shares `α : Fin 3 → R`. -/
def honestKey {R : Type} (α : Fin 3 → R) (p : Fin 3) : ReplicatedKey R :=
  ⟨α p, α (nextParty p)⟩

/-- Honest replicated wire view from additive value shares `v` and MAC shares `m`. -/
def honestShare {R : Type} (v m : Fin 3 → R) (p : Fin 3) : ReplicatedShare R :=
  ⟨v p, v (nextParty p), m p, m (nextParty p)⟩

/-- Concrete recursive MAC residual accumulator for the pair `{p1, p2} = {0, 1, 2} \ {excluded}`,
mirroring `Ext5Session::open_batch_and_verify` without reading custodian `excluded` or reconstructing `α`. -/
def pairMacCheckLoop {R : Type} [CommRingOps R] [DecidableEq R]
    (k1 k2 : ReplicatedKey R) (p1 p2 : Fin 3) (χ pow : R)
    (chk1Own chk1Next chk2Own chk2Next : R) :
    List (Fin 3 → ReplicatedShare R) → Bool
  | [] => decide (chk1Next = chk2Own) && decide (add (add chk1Own chk2Own) chk2Next = zero)
  | w :: ws =>
    let v := add (add (w p1).valOwn (w p2).valOwn) (w p2).valNext
    let d1Own := sub (w p1).macOwn (mul k1.alphaOwn v)
    let d1Next := sub (w p1).macNext (mul k1.alphaNext v)
    let d2Own := sub (w p2).macOwn (mul k2.alphaOwn v)
    let d2Next := sub (w p2).macNext (mul k2.alphaNext v)
    pairMacCheckLoop k1 k2 p1 p2 χ (mul pow χ)
      (add chk1Own (mul pow d1Own))
      (add chk1Next (mul pow d1Next))
      (add chk2Own (mul pow d2Own))
      (add chk2Next (mul pow d2Next))
      ws

/-- Concrete pair-consistency & batched SPDZ MAC check for candidate honest pair `{0, 1, 2} \ {excluded}`
(never reads `key excluded` or `w excluded`). -/
def pairCheckReplicated {R : Type} [CommRingOps R] [DecidableEq R]
    (key : Fin 3 → ReplicatedKey R)
    (wires : List (Fin 3 → ReplicatedShare R))
    (χ : R) (excluded : Fin 3) : Bool :=
  let p1 := nextParty excluded
  let p2 := nextParty p1
  decide ((key p1).alphaNext = (key p2).alphaOwn)
    && (wires.all fun w =>
      decide ((w p1).valNext = (w p2).valOwn) && decide ((w p1).macNext = (w p2).macOwn))
    && pairMacCheckLoop (key p1) (key p2) p1 p2 χ one zero zero zero zero wires

/-- All-party replicated overlap check matching the single-process `Ext5` reference simulator:
every adjacent custodian pair `(p, p + 1)` must agree on its replicated MAC key share `α_{p+1}`
and on every wire's replicated `(val_{p+1}, mac_{p+1})` shares. Returns `false` (`AuthenticationFailed`)
without assigning custodian identity whenever any single replicated share is tampered. -/
def replicatedOverlapCheck {R : Type} [DecidableEq R]
    (key : Fin 3 → ReplicatedKey R)
    (wires : List (Fin 3 → ReplicatedShare R)) : Bool :=
  (List.finRange 3).all fun p =>
    let q := nextParty p
    decide ((key p).alphaNext = (key q).alphaOwn) &&
      wires.all fun w =>
        decide ((w p).valNext = (w q).valOwn) && decide ((w p).macNext = (w q).macOwn)

/-- Single masked global SPDZ MAC residual accumulator across all 3 parties (matching Rust's
single-process `Ext5` simulator: one global masked residual sum, zero pair-voting and zero
custodian attribution). -/
def globalMaskedMacLoop {R : Type} [CommRingOps R] [DecidableEq R]
    (key : Fin 3 → ReplicatedKey R) (χ pow accVal accMac : R) :
    List (Fin 3 → ReplicatedShare R) → Bool
  | [] =>
    let alphaGlobal := add (add (key 0).alphaOwn (key 1).alphaOwn) (key 2).alphaOwn
    decide (sub accMac (mul alphaGlobal accVal) = zero)
  | w :: ws =>
    let v := add (add (w 0).valOwn (w 1).valOwn) (w 2).valOwn
    let m := add (add (w 0).macOwn (w 1).macOwn) (w 2).macOwn
    globalMaskedMacLoop key χ (mul pow χ) (add accVal (mul pow v)) (add accMac (mul pow m)) ws

/-- Combined unattributed `Ext5` simulator integrity check (`replicatedOverlapCheck` +
one masked global SPDZ MAC residual check on `mask :: wires`). Returns `false` on any failure
(`AuthenticationFailed { phase }`), with no custodian attribution. -/
def ext5IntegrityCheck {R : Type} [CommRingOps R] [DecidableEq R]
    (key : Fin 3 → ReplicatedKey R)
    (mask : Fin 3 → ReplicatedShare R)
    (wires : List (Fin 3 → ReplicatedShare R))
    (χ : R) : Bool :=
  replicatedOverlapCheck key (mask :: wires) &&
    globalMaskedMacLoop key χ one zero zero (mask :: wires)

/-- Concrete unique-passing custodian attribution rule for replicated pair-checking. -/
def identifyCorrupt (ok : Fin 3 → Bool) : Option (Fin 3) :=
  match (List.finRange 3).filter ok with
  | [c] => some c
  | _ => none

section ReplicatedProofs

variable {R : Type} [LawfulCommRing R] [DecidableEq R]
local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩
local instance : Std.Associative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_assoc⟩
local instance : Std.Commutative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_comm⟩

private theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem nextParty_ne (p : Fin 3) : nextParty p ≠ p := by
  revert p; decide

private theorem nextParty_next_ne (p : Fin 3) : nextParty (nextParty p) ≠ p := by
  revert p; decide

omit [DecidableEq R] in
private theorem fin3_sum_perm (f : Fin 3 → R) (c : Fin 3) :
    add (add (f (nextParty c)) (f (nextParty (nextParty c)))) (f (nextParty (nextParty (nextParty c))))
      = add (add (f 0) (f 1)) (f 2) := by
  refine fin3_cases (fun c =>
    add (add (f (nextParty c)) (f (nextParty (nextParty c)))) (f (nextParty (nextParty (nextParty c))))
      = add (add (f 0) (f 1)) (f 2)) ?_ ?_ ?_ c
  · change add (add (f 1) (f 2)) (f 0) = add (add (f 0) (f 1)) (f 2); ac_rfl
  · change add (add (f 2) (f 0)) (f 1) = add (add (f 0) (f 1)) (f 2); ac_rfl
  · change add (add (f 0) (f 1)) (f 2) = add (add (f 0) (f 1)) (f 2); rfl

private theorem pairMacCheckLoop_honest
    (α : Fin 3 → R) (corrupt : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (hkey : ∀ p, p ≠ corrupt → key' p = honestKey α p)
    (χ : R) :
    ∀ (pow chk1Own chk1Next chk2Own chk2Next : R)
      (wires' : List (Fin 3 → ReplicatedShare R)),
      chk1Next = chk2Own →
      add (add chk1Own chk2Own) chk2Next = zero →
      (∀ w ∈ wires', ∃ (v m : Fin 3 → R),
        add (add (m 0) (m 1)) (m 2) =
          mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
        ∀ p, p ≠ corrupt → w p = honestShare v m p) →
      pairMacCheckLoop (key' (nextParty corrupt)) (key' (nextParty (nextParty corrupt)))
        (nextParty corrupt) (nextParty (nextParty corrupt)) χ pow
        chk1Own chk1Next chk2Own chk2Next wires' = true
  | _, chk1Own, chk1Next, chk2Own, chk2Next, [], hEq, hSum, _ => by
      simp [pairMacCheckLoop, hEq, hSum]
  | pow, chk1Own, chk1Next, chk2Own, chk2Next, w :: ws, hEq, hSum, hw => by
      have hp1 : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
      have hp2 : nextParty (nextParty corrupt) ≠ corrupt := nextParty_next_ne corrupt
      obtain ⟨v, m, hmac, hview⟩ := hw w (List.mem_cons_self ..)
      have hk1 : key' (nextParty corrupt) = honestKey α (nextParty corrupt) := hkey _ hp1
      have hk2 : key' (nextParty (nextParty corrupt)) = honestKey α (nextParty (nextParty corrupt)) := hkey _ hp2
      have hw1 : w (nextParty corrupt) = honestShare v m (nextParty corrupt) := hview _ hp1
      have hw2 : w (nextParty (nextParty corrupt)) = honestShare v m (nextParty (nextParty corrupt)) := hview _ hp2
      simp only [pairMacCheckLoop]
      apply pairMacCheckLoop_honest α corrupt key' hkey χ (mul pow χ) _ _ _ _ ws
      · rw [hk1, hk2, hw1, hw2, hEq]
        simp [honestKey, honestShare]
      · rw [hk1, hk2, hw1, hw2]
        simp only [honestKey, honestShare]
        let p1 := nextParty corrupt
        let p2 := nextParty p1
        let p3 := nextParty p2
        let V := add (add (v p1) (v p2)) (v p3)
        have hV : V = add (add (v 0) (v 1)) (v 2) := fin3_sum_perm v corrupt
        have hM : add (add (m p1) (m p2)) (m p3) = add (add (m 0) (m 1)) (m 2) := fin3_sum_perm m corrupt
        have hA : add (add (α p1) (α p2)) (α p3) = add (add (α 0) (α 1)) (α 2) := fin3_sum_perm α corrupt
        have hd_sum :
            add (add (sub (m p1) (mul (α p1) V)) (sub (m p2) (mul (α p2) V)))
                (sub (m p3) (mul (α p3) V)) = zero := by
          simp only [sub_eq_add_neg]
          have hre :
              add (add (add (m p1) (neg (mul (α p1) V))) (add (m p2) (neg (mul (α p2) V))))
                  (add (m p3) (neg (mul (α p3) V)))
            = add (add (add (m p1) (m p2)) (m p3))
                  (neg (add (add (mul (α p1) V) (mul (α p2) V)) (mul (α p3) V))) := by
            rw [neg_add, neg_add]; ac_rfl
          rw [hre, ← right_distrib (α p1) (α p2) V, ← right_distrib (add (α p1) (α p2)) (α p3) V,
            hM, hA, hV, hmac, add_right_neg]
        have hre2 :
            add (add (add chk1Own (mul pow (sub (m p1) (mul (α p1) V))))
                     (add chk2Own (mul pow (sub (m p2) (mul (α p2) V)))))
                (add chk2Next (mul pow (sub (m p3) (mul (α p3) V))))
          = add (add (add chk1Own chk2Own) chk2Next)
                (mul pow (add (add (sub (m p1) (mul (α p1) V)) (sub (m p2) (mul (α p2) V)))
                              (sub (m p3) (mul (α p3) V)))) := by
          rw [left_distrib pow, left_distrib pow]; ac_rfl
        change add (add (add chk1Own (mul pow (sub (m p1) (mul (α p1) V))))
                        (add chk2Own (mul pow (sub (m p2) (mul (α p2) V)))))
                   (add chk2Next (mul pow (sub (m p3) (mul (α p3) V)))) = zero
        rw [hre2, hSum, hd_sum, mul_zero, zero_add]
      · intro w' hw'
        exact hw w' (List.mem_cons_of_mem w hw')

/-- **Honest-Pair Completeness (`honest_pair_passes_under_single_corrupt`)**:
Given any honest additive MAC key `α` and authenticated wires satisfying `∑ m_i = (∑ α_i)(∑ v_i)`,
regardless of how corrupt custodian `corrupt : Fin 3` mutates `key' corrupt` and `w' corrupt`,
the complementary honest pair ALWAYS passes `pairCheckReplicated`. -/
theorem honest_pair_passes_under_single_corrupt
    (α : Fin 3 → R) (corrupt : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (wires' : List (Fin 3 → ReplicatedShare R))
    (hkey : ∀ p, p ≠ corrupt → key' p = honestKey α p)
    (hwires : ∀ w ∈ wires', ∃ (v m : Fin 3 → R),
      add (add (m 0) (m 1)) (m 2) =
        mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
      ∀ p, p ≠ corrupt → w p = honestShare v m p)
    (χ : R) :
    pairCheckReplicated key' wires' χ corrupt = true := by
  have hp1 : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
  have hp2 : nextParty (nextParty corrupt) ≠ corrupt := nextParty_next_ne corrupt
  simp only [pairCheckReplicated, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hkey _ hp1, hkey _ hp2]
    rfl
  · intro w hw
    obtain ⟨v, m, _, hview⟩ := hwires w hw
    rw [hview _ hp1, hview _ hp2]
    simp [honestShare]
  · exact pairMacCheckLoop_honest α corrupt key' hkey χ one zero zero zero zero wires'
      rfl (by rw [zero_add, zero_add]) hwires

/-- **Apex Theorem 5 (`replicated_pair_identifies_corrupt_custodian`) — Zero False Accusation**:
Over concrete 3-custodian replicated shares with honest additive MAC key `α` and authenticated
wires (`∑ m_i = (∑ α_i)(∑ v_i)`), if at most one custodian `corrupt : Fin 3` deviates arbitrarily
on its own shares/key, then whenever the unique-passing attribution rule `identifyCorrupt`
accuses custodian `accused`, necessarily `accused = corrupt` (an honest custodian is NEVER blamed). -/
theorem replicated_pair_identifies_corrupt_custodian
    (α : Fin 3 → R) (corrupt accused : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (wires' : List (Fin 3 → ReplicatedShare R))
    (hkey : ∀ p, p ≠ corrupt → key' p = honestKey α p)
    (hwires : ∀ w ∈ wires', ∃ (v m : Fin 3 → R),
      add (add (m 0) (m 1)) (m 2) =
        mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
      ∀ p, p ≠ corrupt → w p = honestShare v m p)
    (χ : R)
    (hAccused : identifyCorrupt (pairCheckReplicated key' wires' χ) = some accused) :
    accused = corrupt := by
  have hPass : pairCheckReplicated key' wires' χ corrupt = true :=
    honest_pair_passes_under_single_corrupt α corrupt key' wires' hkey hwires χ
  have hMem : corrupt ∈ (List.finRange 3).filter (pairCheckReplicated key' wires' χ) := by
    exact List.mem_filter.mpr ⟨List.mem_finRange corrupt, hPass⟩
  unfold identifyCorrupt at hAccused
  split at hAccused
  · rename_i c hEq
    cases hAccused
    rw [hEq] at hMem
    exact (List.mem_singleton.mp hMem).symm
  · cases hAccused

private theorem fin3_other_is_next (corrupt e : Fin 3) (he : e ≠ corrupt) :
    nextParty e = corrupt ∨ nextParty (nextParty e) = corrupt := by
  revert corrupt e he; decide

private theorem fin3_next_ne_of_next_next (corrupt e : Fin 3) (h2 : nextParty (nextParty e) = corrupt) :
    nextParty e ≠ corrupt := by
  revert corrupt e h2; decide

private theorem fin3_filter_unique (f : Fin 3 → Bool) (c : Fin 3)
    (hc : f c = true) (ho : ∀ e : Fin 3, e ≠ c → f e = false) :
    (List.finRange 3).filter f = [c] := by
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin]
  revert hc ho
  refine fin3_cases (fun c => f c = true → (∀ e : Fin 3, e ≠ c → f e = false) →
      List.filter f [0, 1, 2] = [c]) ?_ ?_ ?_ c <;> intro hc ho
  · simp [hc, ho 1 (by decide), ho 2 (by decide)]
  · simp [hc, ho 0 (by decide), ho 2 (by decide)]
  · simp [hc, ho 0 (by decide), ho 1 (by decide)]

private theorem list_all_false_of_mem {α : Type} {l : List α} {f : α → Bool} {a : α}
    (hm : a ∈ l) (hf : f a = false) : l.all f = false := by
  rw [List.all_eq_false]
  exact ⟨a, hm, by rw [hf]; decide⟩

private theorem prevParty_next (p : Fin 3) : nextParty (nextParty (nextParty p)) = p := by
  revert p; decide

private theorem globalMaskedMacLoop_honest
    (α : Fin 3 → R) (χ : R) :
    ∀ (pow accVal accMac : R) (wires : List (Fin 3 → ReplicatedShare R)),
      accMac = mul (add (add (α 0) (α 1)) (α 2)) accVal →
      (∀ w ∈ wires, ∃ (v m : Fin 3 → R),
        add (add (m 0) (m 1)) (m 2) =
          mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
        ∀ p, w p = honestShare v m p) →
      globalMaskedMacLoop (honestKey α) χ pow accVal accMac wires = true
  | _, accVal, accMac, [], hAcc, _ => by
      unfold globalMaskedMacLoop
      rw [decide_eq_true_eq]
      change sub accMac (mul (add (add (α 0) (α 1)) (α 2)) accVal) = zero
      rw [hAcc, sub_self]
  | pow, accVal, accMac, w :: ws, hAcc, hw => by
      obtain ⟨v, m, hmac, hview⟩ := hw w List.mem_cons_self
      simp only [globalMaskedMacLoop]
      apply globalMaskedMacLoop_honest α χ (mul pow χ) _ _ ws
      · simp only [hview, honestShare]
        rw [hAcc, hmac,
          left_distrib (add (add (α 0) (α 1)) (α 2)) accVal (mul pow (add (add (v 0) (v 1)) (v 2)))]
        congr 1
        ac_rfl
      · intro w' hw'
        exact hw w' (List.mem_cons_of_mem w hw')

/-- **Honest Completeness of Unattributed `Ext5` Simulator Integrity Check (`ext5_integrity_honest_passes`)**:
When all 3 custodians hold consistent replicated MAC key shares `honestKey α` and authenticated wires
satisfying `∑ m_i = (∑ α_i)(∑ v_i)`, `ext5IntegrityCheck` returns `true` for every challenge `χ`. -/
theorem ext5_integrity_honest_passes
    (α : Fin 3 → R) (mask : Fin 3 → ReplicatedShare R) (wires : List (Fin 3 → ReplicatedShare R))
    (hwires : ∀ w ∈ mask :: wires, ∃ (v m : Fin 3 → R),
      add (add (m 0) (m 1)) (m 2) =
        mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
      ∀ p, w p = honestShare v m p)
    (χ : R) :
    ext5IntegrityCheck (honestKey α) mask wires χ = true := by
  simp only [ext5IntegrityCheck, Bool.and_eq_true]
  constructor
  · simp only [replicatedOverlapCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro p _
    refine ⟨rfl, fun w hw => ?_⟩
    obtain ⟨v, m, _, hview⟩ := hwires w hw
    simp [hview, honestShare]
  · exact globalMaskedMacLoop_honest α χ one zero zero (mask :: wires) (by rw [mul_zero]) hwires

/-- **Single-Share Key Tamper Unattributed Detection (`single_key_share_tamper_aborts`)**:
Matching Rust's single-share key fault injector (`tamper_mac_key` mutating ONLY `alphaOwn`, or a
corrupt custodian mutating ONLY `alphaNext`), if corrupt custodian `corrupt` tampers EITHER
`alphaOwn ≠ α corrupt` OR `alphaNext ≠ α (nextParty corrupt)`, then `replicatedOverlapCheck` (and
hence `ext5IntegrityCheck`) unconditionally returns `false` (`AuthenticationFailed`, no attribution). -/
theorem single_key_share_tamper_aborts
    (α : Fin 3 → R) (corrupt : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (mask : Fin 3 → ReplicatedShare R)
    (wires : List (Fin 3 → ReplicatedShare R))
    (hkey : ∀ p, p ≠ corrupt → key' p = honestKey α p)
    (hBad : (key' corrupt).alphaOwn ≠ α corrupt ∨ (key' corrupt).alphaNext ≠ α (nextParty corrupt))
    (χ : R) :
    replicatedOverlapCheck key' (mask :: wires) = false ∧
      ext5IntegrityCheck key' mask wires χ = false := by
  have hov : replicatedOverlapCheck key' (mask :: wires) = false := by
    unfold replicatedOverlapCheck
    rcases hBad with hOwn | hNext
    · apply list_all_false_of_mem (a := nextParty (nextParty corrupt)) (List.mem_finRange _)
      have hne : nextParty (nextParty corrupt) ≠ corrupt := nextParty_next_ne corrupt
      have hkeyNe : (key' (nextParty (nextParty corrupt))).alphaNext ≠
          (key' (nextParty (nextParty (nextParty corrupt)))).alphaOwn := by
        rw [hkey _ hne, prevParty_next]
        simp only [honestKey, prevParty_next]
        exact fun hEq => hOwn hEq.symm
      simp [decide_eq_false hkeyNe]
    · apply list_all_false_of_mem (a := corrupt) (List.mem_finRange _)
      have hne : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
      have hkeyNe : (key' corrupt).alphaNext ≠ (key' (nextParty corrupt)).alphaOwn := by
        rw [hkey _ hne]
        exact hNext
      simp [decide_eq_false hkeyNe]
  exact ⟨hov, by simp [ext5IntegrityCheck, hov]⟩

/-- **Single-Share Wire Tamper Unattributed Detection (`single_wire_share_tamper_aborts`)**:
Matching Rust's single-share wire fault injectors (`tamper_order_mac`, `tamper_order_value_and_mac`,
`tamper_cell_mac`), if corrupt custodian `corrupt` tampers ANY ONE of its four replicated shares
(`valOwn`, `valNext`, `macOwn`, or `macNext`) on ANY wire `w ∈ mask :: wires`, then
`replicatedOverlapCheck` (and hence `ext5IntegrityCheck`) unconditionally returns `false`
(`AuthenticationFailed`, no attribution). -/
theorem single_wire_share_tamper_aborts
    (corrupt : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (mask : Fin 3 → ReplicatedShare R)
    (wires : List (Fin 3 → ReplicatedShare R))
    (w : Fin 3 → ReplicatedShare R) (hwMem : w ∈ mask :: wires)
    (v m : Fin 3 → R)
    (hwHonest : ∀ p, p ≠ corrupt → w p = honestShare v m p)
    (hBad : (w corrupt).valOwn ≠ v corrupt ∨ (w corrupt).valNext ≠ v (nextParty corrupt) ∨
      (w corrupt).macOwn ≠ m corrupt ∨ (w corrupt).macNext ≠ m (nextParty corrupt))
    (χ : R) :
    replicatedOverlapCheck key' (mask :: wires) = false ∧
      ext5IntegrityCheck key' mask wires χ = false := by
  have hov : replicatedOverlapCheck key' (mask :: wires) = false := by
    unfold replicatedOverlapCheck
    rcases hBad with hVO | hVN | hMO | hMN
    · apply list_all_false_of_mem (a := nextParty (nextParty corrupt)) (List.mem_finRange _)
      have hne : nextParty (nextParty corrupt) ≠ corrupt := nextParty_next_ne corrupt
      have hwBad : (w (nextParty (nextParty corrupt))).valNext ≠
          (w (nextParty (nextParty (nextParty corrupt)))).valOwn := by
        rw [hwHonest _ hne, prevParty_next]
        simp only [honestShare, prevParty_next]
        exact fun hEq => hVO hEq.symm
      have hwAll : ((mask :: wires).all fun u =>
          decide ((u (nextParty (nextParty corrupt))).valNext =
              (u (nextParty (nextParty (nextParty corrupt)))).valOwn) &&
          decide ((u (nextParty (nextParty corrupt))).macNext =
              (u (nextParty (nextParty (nextParty corrupt)))).macOwn)) = false :=
        list_all_false_of_mem hwMem (by simp [decide_eq_false hwBad])
      simp [hwAll]
    · apply list_all_false_of_mem (a := corrupt) (List.mem_finRange _)
      have hne : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
      have hwBad : (w corrupt).valNext ≠ (w (nextParty corrupt)).valOwn := by
        rw [hwHonest _ hne]; exact hVN
      have hwAll : ((mask :: wires).all fun u =>
          decide ((u corrupt).valNext = (u (nextParty corrupt)).valOwn) &&
          decide ((u corrupt).macNext = (u (nextParty corrupt)).macOwn)) = false :=
        list_all_false_of_mem hwMem (by simp [decide_eq_false hwBad])
      simp [hwAll]
    · apply list_all_false_of_mem (a := nextParty (nextParty corrupt)) (List.mem_finRange _)
      have hne : nextParty (nextParty corrupt) ≠ corrupt := nextParty_next_ne corrupt
      have hwBad : (w (nextParty (nextParty corrupt))).macNext ≠
          (w (nextParty (nextParty (nextParty corrupt)))).macOwn := by
        rw [hwHonest _ hne, prevParty_next]
        simp only [honestShare, prevParty_next]
        exact fun hEq => hMO hEq.symm
      have hwAll : ((mask :: wires).all fun u =>
          decide ((u (nextParty (nextParty corrupt))).valNext =
              (u (nextParty (nextParty (nextParty corrupt)))).valOwn) &&
          decide ((u (nextParty (nextParty corrupt))).macNext =
              (u (nextParty (nextParty (nextParty corrupt)))).macOwn)) = false :=
        list_all_false_of_mem hwMem (by simp [decide_eq_false hwBad])
      simp [hwAll]
    · apply list_all_false_of_mem (a := corrupt) (List.mem_finRange _)
      have hne : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
      have hwBad : (w corrupt).macNext ≠ (w (nextParty corrupt)).macOwn := by
        rw [hwHonest _ hne]; exact hMN
      have hwAll : ((mask :: wires).all fun u =>
          decide ((u corrupt).valNext = (u (nextParty corrupt)).valOwn) &&
          decide ((u corrupt).macNext = (u (nextParty corrupt)).macOwn)) = false :=
        list_all_false_of_mem hwMem (by simp [decide_eq_false hwBad])
      simp [hwAll]
  exact ⟨hov, by simp [ext5IntegrityCheck, hov]⟩

/-- Weighted sum `∑_{k} χ^k * (v_0(w_k) + v_1(w_k) + v_2(w_k))` of opened wire values across a
batch (evaluated via `UniPoly.eval`). -/
def batchValEval (wires : List (Fin 3 → ReplicatedShare R)) (χ : R) : R :=
  UniPoly.eval ⟨wires.map fun w => add (add (w 0).valOwn (w 1).valOwn) (w 2).valOwn⟩ χ

private theorem pairMacCheckLoop_tampered_key_sum
    (α : Fin 3 → R) (p1 : Fin 3) (k1 k2 : ReplicatedKey R) (χ : R) :
    let p2 := nextParty p1
    let p3 := nextParty p2
    let δ := sub (add (add (α p1) (α p2)) (α p3)) (add (add k1.alphaOwn k2.alphaOwn) k2.alphaNext)
    ∀ (pow chk1Own chk1Next chk2Own chk2Next : R)
      (wires' : List (Fin 3 → ReplicatedShare R)),
      (∀ w ∈ wires', ∃ (v m : Fin 3 → R),
        add (add (m 0) (m 1)) (m 2) =
          mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
        ∀ p, w p = honestShare v m p) →
      pairMacCheckLoop k1 k2 p1 p2 χ pow chk1Own chk1Next chk2Own chk2Next wires' = true →
      add (add (add chk1Own chk2Own) chk2Next) (mul pow (mul δ (batchValEval wires' χ))) = zero := by
  intro p2 p3 δ pow chk1Own chk1Next chk2Own chk2Next wires'
  induction wires' generalizing pow chk1Own chk1Next chk2Own chk2Next with
  | nil =>
      intro _ hloop
      simp only [pairMacCheckLoop, Bool.and_eq_true, decide_eq_true_eq] at hloop
      simp only [batchValEval, List.map_nil, UniPoly.eval, UniPoly.evalCoeffs]
      rw [mul_zero, mul_zero, add_zero]
      exact hloop.2
  | cons w ws ih =>
      intro hw hloop
      obtain ⟨v, m, hmac, hview⟩ := hw w List.mem_cons_self
      simp only [pairMacCheckLoop] at hloop
      have hih := ih (mul pow χ) _ _ _ _ (fun w' hw' => hw w' (List.mem_cons_of_mem w hw')) hloop
      have hp1p2p3 : p1 = nextParty p3 := by
        dsimp only [p3, p2]; exact (prevParty_next p1).symm
      let V : R := add (add (v p1) (v p2)) (v p3)
      have hVeq : V = add (add (v 0) (v 1)) (v 2) := by
        have h := fin3_sum_perm v p3
        rw [← hp1p2p3] at h
        exact h
      have hMeq : add (add (m p1) (m p2)) (m p3) = add (add (m 0) (m 1)) (m 2) := by
        have h := fin3_sum_perm m p3
        rw [← hp1p2p3] at h
        exact h
      have hAeq : add (add (α p1) (α p2)) (α p3) = add (add (α 0) (α 1)) (α 2) := by
        have h := fin3_sum_perm α p3
        rw [← hp1p2p3] at h
        exact h
      have hval_step : add (add (w p1).valOwn (w p2).valOwn) (w p2).valNext = V := by
        simp only [hview, honestShare, V, p3, p2]
      have hd_sum :
          add (add (sub (w p1).macOwn (mul k1.alphaOwn V))
                   (sub (w p2).macOwn (mul k2.alphaOwn V)))
              (sub (w p2).macNext (mul k2.alphaNext V)) = mul δ V := by
        simp only [hview, honestShare]
        change add (add (sub (m p1) (mul k1.alphaOwn V))
                        (sub (m p2) (mul k2.alphaOwn V)))
                   (sub (m p3) (mul k2.alphaNext V)) = mul δ V
        simp only [sub_eq_add_neg]
        have hre :
            add (add (add (m p1) (neg (mul k1.alphaOwn V))) (add (m p2) (neg (mul k2.alphaOwn V))))
                (add (m p3) (neg (mul k2.alphaNext V)))
          = add (add (add (m p1) (m p2)) (m p3))
                (neg (add (add (mul k1.alphaOwn V) (mul k2.alphaOwn V)) (mul k2.alphaNext V))) := by
          rw [neg_add, neg_add]; ac_rfl
        rw [hre, ← right_distrib k1.alphaOwn k2.alphaOwn V,
          ← right_distrib (add k1.alphaOwn k2.alphaOwn) k2.alphaNext V,
          hMeq, hmac, ← hAeq, ← hVeq]
        dsimp only [δ]
        rw [sub_eq_add_neg,
          right_distrib (add (add (α p1) (α p2)) (α p3)) (neg (add (add k1.alphaOwn k2.alphaOwn) k2.alphaNext)) V,
          neg_mul]
      have hval_poly : batchValEval (w :: ws) χ = add V (mul χ (batchValEval ws χ)) := by
        simp only [batchValEval, List.map_cons, UniPoly.eval, UniPoly.evalCoeffs]
        simp only [hview, honestShare, hVeq]
      rw [hval_step] at hih
      have hre_acc :
          add (add (add chk1Own (mul pow (sub (w p1).macOwn (mul k1.alphaOwn V))))
                   (add chk2Own (mul pow (sub (w p2).macOwn (mul k2.alphaOwn V)))))
              (add chk2Next (mul pow (sub (w p2).macNext (mul k2.alphaNext V))))
        = add (add (add chk1Own chk2Own) chk2Next)
              (mul pow (add (add (sub (w p1).macOwn (mul k1.alphaOwn V))
                                 (sub (w p2).macOwn (mul k2.alphaOwn V)))
                            (sub (w p2).macNext (mul k2.alphaNext V)))) := by
        rw [left_distrib pow, left_distrib pow]; ac_rfl
      rw [hre_acc, hd_sum] at hih
      rw [hval_poly, left_distrib δ, left_distrib pow]
      have hmul_assoc : mul pow (mul δ (mul χ (batchValEval ws χ)))
          = mul (mul pow χ) (mul δ (batchValEval ws χ)) := by ac_rfl
      rw [hmul_assoc, ← add_assoc]
      exact hih

/-- **Necessity Falsifier (`single_key_tamper_unattributable_when_batch_sum_zero`)**:
When `corrupt = 0` tampers ONLY `alphaOwn` (matching Rust `tamper_mac_key`, leaving `alphaNext`
honest) and the wire batch is empty (`batchValEval [] χ = 0`), BOTH pair `{1, 2}` (`excluded = 0`)
AND pair `{0, 1}` (`excluded = 2`) pass `pairCheckReplicated`, so `identifyCorrupt` returns `none`
— whereas unattributed `replicatedOverlapCheck` STILL returns `false` unconditionally! This proves
why `batchValEval ≠ 0` is essential for single-share attribution and why Rust's single-process
`Ext5` simulator uses unattributed `AuthenticationFailed { phase }`. -/
theorem single_key_tamper_unattributable_when_batch_sum_zero
    (α : Fin 3 → R) (badOwn : R) (hBad : badOwn ≠ α 0) (χ : R) :
    let key' : Fin 3 → ReplicatedKey R := fun p =>
      if p = 0 then ⟨badOwn, α 1⟩ else honestKey α p
    pairCheckReplicated key' ([] : List (Fin 3 → ReplicatedShare R)) χ 0 = true ∧
      pairCheckReplicated key' ([] : List (Fin 3 → ReplicatedShare R)) χ 2 = true ∧
      identifyCorrupt (pairCheckReplicated key' ([] : List (Fin 3 → ReplicatedShare R)) χ) = none ∧
      replicatedOverlapCheck key' ([] : List (Fin 3 → ReplicatedShare R)) = false := by
  intro key'
  have h0 : pairCheckReplicated key' [] χ 0 = true := by
    simp [pairCheckReplicated, pairMacCheckLoop, key', honestKey, nextParty, zero_add]
  have h2 : pairCheckReplicated key' [] χ 2 = true := by
    simp [pairCheckReplicated, pairMacCheckLoop, key', honestKey, nextParty, zero_add]
  have h1 : pairCheckReplicated key' [] χ 1 = false := by
    simp [pairCheckReplicated, key', honestKey, nextParty, hBad.symm]
  have hid : identifyCorrupt (pairCheckReplicated key' [] χ) = none := by
    unfold identifyCorrupt
    have hfin : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfin]
    simp [h0, h1, h2]
  have hov : replicatedOverlapCheck key' [] = false := by
    unfold replicatedOverlapCheck
    apply list_all_false_of_mem (a := 2) (List.mem_finRange _)
    have hkeyNe : (key' 2).alphaNext ≠ (key' (nextParty 2)).alphaOwn := by
      simp [key', honestKey, nextParty, hBad.symm]
    simp [decide_eq_false hkeyNe]
  exact ⟨h0, h2, hid, hov⟩

end ReplicatedProofs

section ReplicatedDomain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Single-Share Key Tamper Pair Attribution (`replicated_overlap_tamper_accuses_corrupt`)**:
Over an integral domain (`LawfulIntegralDomain R`, e.g. `Ext5`), if corrupt custodian `corrupt`
tampers with **EITHER** a single key share `(key' corrupt).alphaOwn ≠ α corrupt` (matching Rust
`tamper_mac_key`) **OR** `(key' corrupt).alphaNext ≠ α (nextParty corrupt)` (or both) while wires
are honest with nonzero weighted opened sum `batchValEval wires' χ ≠ zero`, then:
- the honest pair (`excluded = corrupt`) passes `pairCheckReplicated`;
- one other pair fails the key-overlap check;
- the remaining pair fails either key-overlap (if both key shares were tampered) or
  **`pairMacCheckLoop`** (via the nonzero residual `δ * batchValEval wires' χ ≠ 0`);
so `identifyCorrupt` returns `some corrupt`. -/
theorem replicated_overlap_tamper_accuses_corrupt
    (α : Fin 3 → R) (corrupt : Fin 3)
    (key' : Fin 3 → ReplicatedKey R)
    (wires' : List (Fin 3 → ReplicatedShare R))
    (hkey : ∀ p, p ≠ corrupt → key' p = honestKey α p)
    (hwires : ∀ w ∈ wires', ∃ (v m : Fin 3 → R),
      add (add (m 0) (m 1)) (m 2) =
        mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
      ∀ p, w p = honestShare v m p)
    (hBadKey : (key' corrupt).alphaOwn ≠ α corrupt ∨
      (key' corrupt).alphaNext ≠ α (nextParty corrupt))
    (χ : R)
    (hBatchNz : batchValEval wires' χ ≠ zero) :
    identifyCorrupt (pairCheckReplicated key' wires' χ) = some corrupt := by
  have hwires_excl : ∀ w ∈ wires', ∃ (v m : Fin 3 → R),
      add (add (m 0) (m 1)) (m 2) =
        mul (add (add (α 0) (α 1)) (α 2)) (add (add (v 0) (v 1)) (v 2)) ∧
      ∀ p, p ≠ corrupt → w p = honestShare v m p := by
    intro w hw
    obtain ⟨v, m, hmac, hall⟩ := hwires w hw
    exact ⟨v, m, hmac, fun p _ => hall p⟩
  have hPass : pairCheckReplicated key' wires' χ corrupt = true :=
    honest_pair_passes_under_single_corrupt α corrupt key' wires' hkey hwires_excl χ
  have hFailOther : ∀ e : Fin 3, e ≠ corrupt → pairCheckReplicated key' wires' χ e = false := by
    intro e he
    cases hEqBool : pairCheckReplicated key' wires' χ e with
    | false => rfl
    | true =>
      exfalso
      simp only [pairCheckReplicated, Bool.and_eq_true, decide_eq_true_eq] at hEqBool
      obtain ⟨⟨hKeyOv, _⟩, hLoop⟩ := hEqBool
      have hp1_cases := fin3_other_is_next corrupt e he
      rcases hp1_cases with h1 | h2
      · -- `nextParty e = corrupt`, so pair is `(corrupt, nextParty corrupt)`.
        rw [h1] at hKeyOv hLoop
        have hne2 : nextParty corrupt ≠ corrupt := nextParty_ne corrupt
        rw [hkey (nextParty corrupt) hne2] at hKeyOv hLoop
        have hNextEq : (key' corrupt).alphaNext = α (nextParty corrupt) := hKeyOv
        have hOwnNe : (key' corrupt).alphaOwn ≠ α corrupt := by
          rcases hBadKey with hO | hN
          · exact hO
          · exact absurd hNextEq hN
        have hSum := pairMacCheckLoop_tampered_key_sum α corrupt (key' corrupt)
          (honestKey α (nextParty corrupt)) χ one zero zero zero zero wires' hwires hLoop
        simp only [zero_add, one_mul, honestKey] at hSum
        rcases LawfulIntegralDomain.mul_eq_zero _ _ hSum with hδ | hB
        · have hEqSum := eq_of_sub_eq_zero hδ
          have hOwnEq : α corrupt = (key' corrupt).alphaOwn := by
            have h1' : add (α corrupt) (add (α (nextParty corrupt)) (α (nextParty (nextParty corrupt))))
                = add ((key' corrupt).alphaOwn) (add (α (nextParty corrupt)) (α (nextParty (nextParty corrupt)))) := by
              rw [← add_assoc, ← add_assoc]; exact hEqSum
            exact add_right_cancel h1'
          exact hOwnNe hOwnEq.symm
        · exact hBatchNz hB
      · -- `nextParty (nextParty e) = corrupt`, so pair is `(nextParty e, corrupt)`.
        have hne1 : nextParty e ≠ corrupt := fin3_next_ne_of_next_next corrupt e h2
        rw [hkey (nextParty e) hne1] at hKeyOv hLoop
        have hKeyOv' : α corrupt = (key' corrupt).alphaOwn := by
          simpa only [honestKey, h2] using hKeyOv
        have hOwnEq : (key' corrupt).alphaOwn = α corrupt := hKeyOv'.symm
        have hNextNe : (key' corrupt).alphaNext ≠ α (nextParty corrupt) := by
          rcases hBadKey with hO | hN
          · exact absurd hOwnEq hO
          · exact hN
        have hLoop' : pairMacCheckLoop (honestKey α (nextParty e)) (key' corrupt)
            (nextParty e) (nextParty (nextParty e)) χ one zero zero zero zero wires' = true := by
          simpa only [h2] using hLoop
        have hSum := pairMacCheckLoop_tampered_key_sum α (nextParty e)
          (honestKey α (nextParty e)) (key' corrupt) χ one zero zero zero zero wires' hwires hLoop'
        simp only [zero_add, one_mul, honestKey, h2, hOwnEq] at hSum
        rcases LawfulIntegralDomain.mul_eq_zero _ _ hSum with hδ | hB
        · have hEqSum := eq_of_sub_eq_zero hδ
          have hNextEq : α (nextParty corrupt) = (key' corrupt).alphaNext :=
            add_left_cancel hEqSum
          exact hNextNe hNextEq.symm
        · exact hBatchNz hB
  unfold identifyCorrupt
  rw [fin3_filter_unique _ corrupt hPass hFailOther]

end ReplicatedDomain

/-! ### Canonical `< p61` Share-Bit Verification & 3-Share Reduction -/

/-- Weighted integer value `∑_{j < n} 2^j * b_j` of a bit vector `b`. -/
def bitsVal (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsVal b n + 2 ^ n * b n

/-- Unweighted bit count `∑_{j < n} b_j` of the low `n` bits. -/
def bitsSum (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsSum b n + b n

/-- Product of bits `54..=60`: `1` iff all seven top bits are `1`. -/
def top7Prod (b : Nat → Nat) : Nat :=
  b 54 * b 55 * b 56 * b 57 * b 58 * b 59 * b 60

private theorem bitsVal_lt_pow (b : Nat → Nat) (hb : ∀ j, b j = 0 ∨ b j = 1) :
    ∀ n, bitsVal b n < 2 ^ n
  | 0 => by simp [bitsVal]
  | n + 1 => by
      have ih := bitsVal_lt_pow b hb n
      rcases hb n with h0 | h1
      · simp [bitsVal, h0, Nat.pow_succ]; omega
      · simp [bitsVal, h1, Nat.pow_succ]; omega

private theorem bitsSum_le (b : Nat → Nat) (hb : ∀ j, b j = 0 ∨ b j = 1) :
    ∀ n, bitsSum b n ≤ n
  | 0 => by simp [bitsSum]
  | n + 1 => by
      have ih := bitsSum_le b hb n
      rcases hb n with h0 | h1
      · simp [bitsSum, h0]; omega
      · simp [bitsSum, h1]; omega

private theorem bitsSum_eq_zero_iff (b : Nat → Nat) (hb : ∀ j, b j = 0 ∨ b j = 1) :
    ∀ n, bitsSum b n = 0 ↔ bitsVal b n = 0
  | 0 => by simp [bitsSum, bitsVal]
  | n + 1 => by
      have ih := bitsSum_eq_zero_iff b hb n
      have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
      rcases hb n with h0 | h1
      · simp [bitsSum, bitsVal, h0, ih]
      · simp only [bitsSum, bitsVal, h1, Nat.mul_one]
        constructor <;> intro h <;> omega

private theorem bitsVal_61_split (b : Nat → Nat) :
    bitsVal b 61 = bitsVal b 54 +
      2 ^ 54 * (b 54 + 2 * b 55 + 4 * b 56 + 8 * b 57 + 16 * b 58 + 32 * b 59 + 64 * b 60) := by
  simp only [bitsVal]
  omega

/-- **Canonical `< p61` Bit-Decomposition Check (`fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero`)**:
For any 61-bit boolean vector `b` (`∀ j, b j ∈ {0, 1}`), its integer value satisfies
`bitsVal b 61 < p61` (`p61 = 2^61 - 2^54 + 1`) IF AND ONLY IF `(top7Prod b * bitsSum b 54) % p61 = 0`.
Mechanizes the 7-multiplication zero-leakage canonicality check in `Ext5Session::fp61_to_bits_batch`. -/
theorem fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero (b : Nat → Nat)
    (hb : ∀ j, b j = 0 ∨ b j = 1) :
    bitsVal b 61 < p61 ↔ (top7Prod b * bitsSum b 54) % p61 = 0 := by
  have hloLt : bitsVal b 54 < 2 ^ 54 := bitsVal_lt_pow b hb 54
  have hsumLe : bitsSum b 54 ≤ 54 := bitsSum_le b hb 54
  have hzeroIff := bitsSum_eq_zero_iff b hb 54
  have hsplit := bitsVal_61_split b
  have htop : top7Prod b = 0 ∨ top7Prod b = 1 := by
    unfold top7Prod
    rcases hb 54 with h54 | h54 <;> rcases hb 55 with h55 | h55 <;>
    rcases hb 56 with h56 | h56 <;> rcases hb 57 with h57 | h57 <;>
    rcases hb 58 with h58 | h58 <;> rcases hb 59 with h59 | h59 <;>
    rcases hb 60 with h60 | h60 <;> simp [h54, h55, h56, h57, h58, h59, h60]
  have hprodLt : top7Prod b * bitsSum b 54 < p61 := by
    have hp61 : p61 = 2 ^ 61 - 2 ^ 54 + 1 := rfl
    rcases htop with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  rw [Nat.mod_eq_of_lt hprodLt]
  have hp61 : p61 = 2 ^ 61 - 2 ^ 54 + 1 := rfl
  rcases hb 54 with h54 | h54 <;> rcases hb 55 with h55 | h55 <;>
  rcases hb 56 with h56 | h56 <;> rcases hb 57 with h57 | h57 <;>
  rcases hb 58 with h58 | h58 <;> rcases hb 59 with h59 | h59 <;>
  rcases hb 60 with h60 | h60
  all_goals
    simp only [top7Prod, h54, h55, h56, h57, h58, h59, h60] at hsplit ⊢
    first
    | (constructor <;> intro _ <;> omega)
    | (constructor
       · intro hlt
         have hv0 : bitsVal b 54 = 0 := by omega
         have hs0 : bitsSum b 54 = 0 := hzeroIff.mpr hv0
         omega
       · intro hz
         have hs0 : bitsSum b 54 = 0 := by omega
         have hv0 : bitsVal b 54 = 0 := hzeroIff.mp hs0
         omega)

/-- **Apex Theorem 6 (`fp61_three_share_reduction_exact`)**:
For any three canonical `Fp61` additive shares `x0, x1, x2 < p61` (`p61 = 2^61 - 2^54 + 1`),
two conditional subtractions of `p61` from `s = x0 + x1 + x2` compute `(x0 + x1 + x2) % p61`
exactly (mechanizing `Ext5Session::fp61_to_bits_batch` and `dark_fba::field_value`). -/
theorem fp61_three_share_reduction_exact (x0 x1 x2 : Nat)
    (h0 : x0 < p61) (h1 : x1 < p61) (h2 : x2 < p61) :
    let s := x0 + x1 + x2
    let s1 := if s < p61 then s else s - p61
    let s2 := if s1 < p61 then s1 else s1 - p61
    s2 = s % p61 := by
  dsimp only
  by_cases c1 : x0 + x1 + x2 < p61
  · simp only [c1, ↓reduceIte]
    exact (Nat.mod_eq_of_lt c1).symm
  · by_cases c2 : x0 + x1 + x2 - p61 < p61
    · simp only [c1, c2, ↓reduceIte]
      have hdecomp : x0 + x1 + x2 = (x0 + x1 + x2 - p61) + p61 := by omega
      have hrem : ((x0 + x1 + x2 - p61) + p61) % p61 = x0 + x1 + x2 - p61 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt c2]
      rw [← hdecomp] at hrem
      exact hrem.symm
    · simp only [c1, c2, ↓reduceIte]
      have hlt : x0 + x1 + x2 - p61 - p61 < p61 := by omega
      have hdecomp : x0 + x1 + x2 = (x0 + x1 + x2 - p61 - p61) + 2 * p61 := by omega
      have hrem : ((x0 + x1 + x2 - p61 - p61) + 2 * p61) % p61 = x0 + x1 + x2 - p61 - p61 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [← hdecomp] at hrem
      exact hrem.symm

/-! ## 5. Descriptive Falsifiers -/

/-- **Falsifier (`mev_underfill_of_in_the_money_order_rejected`)**:
Underfilling a strictly in-the-money buy (and matching sell) by 1 lot keeps fills balanced and
individually rational, yet creates a strictly positive duality gap (`360 < 400`) and is rejected
by `checkDarkFbaCert`. -/
theorem mev_underfill_of_in_the_money_order_rejected :
    let orders : List FbaOrder := [
      ⟨true, 50, 10⟩, ⟨true, 30, 5⟩, ⟨false, 10, 10⟩, ⟨false, 30, 5⟩
    ]
    let honest : DarkFbaCert := ⟨orders, [10, 5, 10, 5], 30, 30, 15⟩
    let mevUnderfill : DarkFbaCert := ⟨orders, [9, 5, 9, 5], 30, 30, 14⟩
    checkDarkFbaCert honest = true ∧
      checkDarkFbaCert mevUnderfill = false ∧
      primalSurplus orders mevUnderfill.fills < dualUpperBound 30 orders := by
  decide +kernel

/-- **Falsifier (`unbalanced_fills_rejected`)**:
Violating exact volume conservation (`buyFilled = 17 ≠ 16 = sellFilled`) while obeying every
box bound and individual-rationality limit is rejected by `checkDarkFbaCert`. -/
theorem unbalanced_fills_rejected :
    let orders : List FbaOrder := [
      ⟨true, 40, 10⟩, ⟨true, 25, 8⟩, ⟨false, 15, 10⟩, ⟨false, 25, 6⟩
    ]
    let honest : DarkFbaCert := ⟨orders, [10, 6, 10, 6], 25, 25, 16⟩
    let unbalanced : DarkFbaCert := ⟨orders, [10, 7, 10, 6], 25, 25, 16⟩
    checkDarkFbaCert honest = true ∧
      buyFilled orders unbalanced.fills ≠ sellFilled orders unbalanced.fills ∧
      checkDarkFbaCert unbalanced = false := by
  decide +kernel

/-- **Falsifier (`individual_rationality_violation_rejected`)**:
Setting the uniform clearing price strictly above a filled buyer's limit (`price = 21 > 20`)
is rejected by `checkDarkFbaCert`. -/
theorem individual_rationality_violation_rejected :
    let orders : List FbaOrder := [
      ⟨true, 20, 3⟩, ⟨false, 20, 2⟩, ⟨false, 20, 2⟩
    ]
    let honest : DarkFbaCert := ⟨orders, [3, 2, 1], 20, 20, 3⟩
    let badIr : DarkFbaCert := ⟨orders, [3, 2, 1], 21, 20, 3⟩
    checkDarkFbaCert honest = true ∧ checkDarkFbaCert badIr = false := by
  decide +kernel

/-- **Falsifier (`zero_mac_error_fails_on_nonzero_value_tamper`)**:
Over the integral domain `Ext5`, tampering with any value share (`e_x ≠ 0`) without guessing a
matching MAC shift (`e_m = 0`) NEVER passes for any nonzero key `α ≠ 0`. -/
theorem zero_mac_error_fails_on_nonzero_value_tamper (α e_x : Ext5)
    (hα : α ≠ zero) (hex : e_x ≠ zero) :
    sub (zero : Ext5) (mul α e_x) ≠ zero := by
  intro h
  have hm : mul α e_x = zero := by
    have h1 := eq_of_sub_eq_zero h
    exact h1.symm
  rcases LawfulIntegralDomain.mul_eq_zero α e_x hm with h1 | h2
  · exact hα h1
  · exact hex h2

/-! ## 6. Pinned Axiom Checks -/

/-- info: 'Dsig.DarkCoord.DarkFbaSound.checkDarkFbaCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkDarkFbaCert_sound

/--
info: 'Dsig.DarkCoord.DarkFbaSound.fba_complementary_slackness_strong_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fba_complementary_slackness_strong_duality

/--
info: 'Dsig.DarkCoord.DarkFbaSound.fba_farkas_refutes_strictly_better_surplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fba_farkas_refutes_strictly_better_surplus

/-- info: 'Dsig.DarkCoord.DarkFbaSound.spdz_mac_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spdz_mac_forgery_bound

/-- info: 'Dsig.DarkCoord.DarkFbaSound.spdz_batch_mac_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spdz_batch_mac_check_sound

/-- info: 'Dsig.DarkCoord.DarkFbaSound.beaver_triple_sacrifice_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beaver_triple_sacrifice_sound

/-- info: 'Dsig.DarkCoord.DarkFbaSound.replicated_pair_identifies_corrupt_custodian' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replicated_pair_identifies_corrupt_custodian

/-- info: 'Dsig.DarkCoord.DarkFbaSound.replicated_overlap_tamper_accuses_corrupt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replicated_overlap_tamper_accuses_corrupt

/--
info: 'Dsig.DarkCoord.DarkFbaSound.spdz_triple_batch_mac_check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spdz_triple_batch_mac_check_sound

/--
info: 'Dsig.DarkCoord.DarkFbaSound.fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero

/-- info: 'Dsig.DarkCoord.DarkFbaSound.fp61_three_share_reduction_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fp61_three_share_reduction_exact

/--
info: [IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.checkDarkFbaCert_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.checkDarkFbaCert]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.fba_complementary_slackness_strong_duality | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.ComplementarySlackness, Dsig.DarkCoord.DarkFbaSound.buyFilled, Dsig.DarkCoord.DarkFbaSound.sellFilled]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.fba_farkas_refutes_strictly_better_surplus | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.spdz_mac_forgery_bound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.spdz_batch_mac_check_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.spdz_batch_mac_check_single_nonzero_zero_roots | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.beaver_triple_sacrifice_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.ext5_integrity_honest_passes | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.honestShare, param:α]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.single_key_share_tamper_aborts | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.honestKey, Dsig.DarkCoord.DarkFbaSound.nextParty, param:key', param:α]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.single_wire_share_tamper_aborts | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.honestShare, Dsig.DarkCoord.DarkFbaSound.nextParty, param:m, param:v, param:w]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.replicated_pair_identifies_corrupt_custodian | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.honestKey, Dsig.DarkCoord.DarkFbaSound.honestShare, Dsig.DarkCoord.DarkFbaSound.identifyCorrupt, Dsig.DarkCoord.DarkFbaSound.pairCheckReplicated, param:key', param:α]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.replicated_overlap_tamper_accuses_corrupt | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.DarkCoord.DarkFbaSound.batchValEval, Dsig.DarkCoord.DarkFbaSound.honestKey, Dsig.DarkCoord.DarkFbaSound.honestShare, Dsig.DarkCoord.DarkFbaSound.nextParty, param:key', param:α]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.single_key_tamper_unattributable_when_batch_sum_zero | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [param:α]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.spdz_triple_batch_mac_check_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [param:b]
[IACR-AUDIT PASS] Dsig.DarkCoord.DarkFbaSound.fp61_three_share_reduction_exact | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  checkDarkFbaCert_sound,
  fba_complementary_slackness_strong_duality,
  fba_farkas_refutes_strictly_better_surplus,
  spdz_mac_forgery_bound,
  spdz_batch_mac_check_sound,
  spdz_batch_mac_check_single_nonzero_zero_roots,
  beaver_triple_sacrifice_sound,
  ext5_integrity_honest_passes,
  single_key_share_tamper_aborts,
  single_wire_share_tamper_aborts,
  replicated_pair_identifies_corrupt_custodian,
  replicated_overlap_tamper_accuses_corrupt,
  single_key_tamper_unattributable_when_batch_sum_zero,
  spdz_triple_batch_mac_check_sound,
  fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero,
  fp61_three_share_reduction_exact
]

end Dsig.DarkCoord.DarkFbaSound
