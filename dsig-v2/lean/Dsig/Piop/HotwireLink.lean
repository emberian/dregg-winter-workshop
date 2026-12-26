-- SPDX-License-Identifier: AGPL-3.0-or-later
/-
# Public cycle coverage for unordered execution tables

Hotwire §5.3 (ePrint 2026/3226), specialized to a single shared state table.
A row at cycle σ reads state σ and state σ+1. There is consequently no
independent successor tuple to reconcile. The count component of the state
link checks that the cycle table equals the indicator of the public prefix
[0,T). The rows are the disjoint union of the active rows of all regions,
enumerated in any order. Padding is absent and T is fixed before challenges.

The sum is in the challenge field, so in characteristic two it only measures
parity. Coverage nevertheless forces a permutation. There are exactly T rows
and every one of the T required cycles must occur at least once. A single
multilinear identity test costs W / |S| for T ≤ 2^W, independently of region
count. This is the coverage error alone. The chunk and opening checks must
authenticate the row contributions separately.
-/
import Dsig.Piop.PointerLinkBatch
import Dsig.Piop.HotwireCarry
import Dsig.Prelude.CountingGame
import Dsig.Tooth

namespace Dsig.Piop.HotwireLink

set_option autoImplicit false

open Dsig.Piop.Twist Dsig.Piop.PointerLink Dsig.Prelude.CountingGame
open CommRingOps LawfulCommRing

variable {T : Nat}

/-- A permutation with a witness in execution order. A cycle pointer
can initially be out of range, so its codomain is deliberately Nat. -/
def Permutes (σ : Fin T → Nat) : Prop :=
  ∃ row : Fin T → Fin T, (∀ j, σ (row j) = j.val) ∧ (∀ g, ∃ j, row j = g)

/-- Extend for use in sumTo. Only indices below T contribute. -/
def active (σ : Fin T → Nat) (g : Nat) : Nat :=
  if h : g < T then σ ⟨g, h⟩ else 0

section Coverage

variable {R : Type} [LawfulCommRing R]

/-- N(j) in the challenge field, a parity bit in characteristic two. -/
def countAt (σ : Fin T → Nat) (j : Nat) : R :=
  sumTo (fun g => ind (active σ g) j) T

def Coverage (σ : Fin T → Nat) : Prop :=
  ∀ j : Fin T, countAt σ j.val = (one : R)

/-- The public target, with the padded suffix set to zero. -/
def prefixTable (T j : Nat) : R := bitVal (decide (j < T))

/-- Check the two sums at one common random index point. -/
def cycleCheck (σ : Fin T → Nat) (r : List R) : R :=
  sub (sumTo (fun g => mle (ind (active σ g)) r) T) (mle (prefixTable T) r)

theorem cycleCheck_mle (σ : Fin T → Nat) (r : List R) :
    cycleCheck σ r = mle (fun j => sub (countAt σ j) (prefixTable T j)) r := by
  unfold cycleCheck countAt
  rw [mle_sub, mle_sumTo]

/-- The verifier can evaluate the public side in O(W) even for a
non-power-of-two active row count. -/
theorem prefix_closed (T : Nat) (r : List R) (hT : T ≤ 2 ^ r.length) :
    mle (prefixTable T) r =
      if T = 2 ^ r.length then one else ltPoints r ((bitsOf r.length T).map bitVal) := by
  split
  · rename_i h
    rw [mle_congr (w := fun _ => one) r (fun j hj => by
      simp [prefixTable, bitVal, h, hj]), mle_const]
  · have hlt : T < 2 ^ r.length := by omega
    rw [← mle_ltTab r _ (by simp [bitsOf_length])]
    apply mle_congr
    intro j hj
    rw [ltPoints_bits _ _ (by simp [bitsOf_length]),
      bitIndex_bitsOf _ j hj, bitIndex_bitsOf _ T hlt]
    rfl

/-- An honest permutation gives the entire target table, including its
zero suffix. -/
theorem countAt_permutes (σ : Fin T → Nat) (hp : Permutes σ) (j : Nat) :
    countAt σ j = (prefixTable T j : R) := by
  obtain ⟨row, order, allRows⟩ := hp
  by_cases hj : j < T
  · let k : Fin T := ⟨j, hj⟩
    have single : ∀ g, g < T → ind (active σ g) j =
        if g = (row k).val then (one : R) else zero := by
      intro g hg
      have iff : j = active σ g ↔ g = (row k).val := by
        simp only [active, dite_eq_left hg]
        constructor
        · intro e
          obtain ⟨i, hi⟩ := allRows ⟨g, hg⟩
          have ik : i = k := Fin.ext ((order i).symm.trans (by rw [hi, ← e]))
          exact congrArg Fin.val (hi.symm.trans (congrArg row ik))
        · intro e
          have eg : (⟨g, hg⟩ : Fin T) = row k := Fin.ext e
          rw [eg, order]
      simp only [ind, bitVal, decide_eq_true_eq, iff]
    unfold countAt
    rw [sumTo_congr T single, sumTo_indicator, ite_eq_left (row k).isLt]
    simp [prefixTable, bitVal, hj]
  · unfold countAt
    have hz : ∀ g, g < T → ind (active σ g) j = (zero : R) := by
      intro g hg
      obtain ⟨i, hi⟩ := allRows ⟨g, hg⟩
      have e : active σ g = i.val := by
        simp only [active, dite_eq_left hg]
        rw [← hi, order]
      simp [ind, bitVal, e, show j ≠ i.val from by omega]
    rw [sumTo_eq_zero T hz]
    simp [prefixTable, bitVal, hj]

theorem cycleCheck_complete (σ : Fin T → Nat) (hp : Permutes σ) (r : List R) :
    cycleCheck σ r = zero := by
  rw [cycleCheck_mle, mle_sub, funext (countAt_permutes (R := R) σ hp), sub_self]

end Coverage

section Sound

variable {R : Type} [LawfulIntegralDomain R]

/-- Construct the inverse order by finite search. Injectivity of this
selection exhausts the finite set of rows, excluding duplicates and
out-of-range pointers without dividing by multiplicities. -/
theorem coverage_permutation (σ : Fin T → Nat) (h : Coverage (R := R) σ) :
    ∃ row : Fin T → Fin T, (∀ j, σ (row j) = j.val) ∧ (∀ g, ∃ j, row j = g) := by
  let find := fun j : Fin T => findFin? T (fun g => decide (σ g = j.val))
  let row := fun j : Fin T => (find j).getD j
  have order : ∀ j : Fin T, σ (row j) = j.val := by
    intro j
    unfold row
    cases he : find j with
    | some g => exact of_decide_eq_true (findFin?_some he)
    | none =>
      have hz : countAt σ j.val = (zero : R) := by
        apply sumTo_eq_zero
        intro g hg
        have hn : σ ⟨g, hg⟩ ≠ j.val := of_decide_eq_false (findFin?_none he ⟨g, hg⟩)
        simp [active, hg, ind, bitVal, Ne.symm hn]
      exact absurd (hz.symm.trans (h j)) LawfulIntegralDomain.zero_ne_one
  have inj : Function.Injective row := fun i j e =>
    Fin.ext ((order i).symm.trans ((congrArg σ e).trans (order j)))
  exact ⟨row, order, fin_surjective_of_injective row inj⟩

theorem coverage_iff (σ : Fin T → Nat) : Coverage (R := R) σ ↔ Permutes σ := by
  refine ⟨coverage_permutation σ, fun hp j => ?_⟩
  rw [countAt_permutes σ hp]
  simp [prefixTable, bitVal, j.isLt]

/-- A failed permutation test passes on at most W / |S| of uniform
challenges in S^W. W may be the minimal cycle width. -/
theorem cycleCheck_rejects [DecidableEq R] (S : List R) (hS : S.Nodup)
    (σ : Fin T → Nat) (W : Nat) (hT : T ≤ 2 ^ W) (hbad : ¬ Permutes σ) :
    ((tuples S W).filter (fun r => decide (cycleCheck σ r = zero))).length * S.length
      ≤ W * S.length ^ W := by
  have witness : ∃ j, j < 2 ^ W ∧ sub (countAt σ j) (prefixTable T j) ≠ (zero : R) := by
    apply Classical.byContradiction
    intro hn
    apply hbad
    apply coverage_permutation (R := R)
    intro j
    apply Decidable.byContradiction
    intro hne
    apply hn
    refine ⟨j.val, Nat.lt_of_lt_of_le j.isLt hT, ?_⟩
    rw [Ne, LawfulIntegralDomain.sub_eq_zero_iff]
    simpa [prefixTable, bitVal, j.isLt] using hne
  simp only [cycleCheck_mle]
  exact mle_zero_count S hS _ W witness

end Sound

#assert_std_axioms coverage_permutation coverage_iff cycleCheck_complete cycleCheck_rejects prefix_closed

section Pointers

open Dsig.Piop.HotwireCarry
variable {R : Type} [LawfulIntegralDomain R]

/-- Each active row stores one vector per chunk. Offsets zero and one
address the entry and exit in the same state table. -/
def pointerCheck (ws : List Nat) (e : Fin T → Nat → Nat → R) (r : List R) : R :=
  sub (sumTo (fun g => if h : g < T then phi ws (e ⟨g, h⟩) 0 r else zero) T)
    (if T = 2 ^ r.length then one else ltPoints r ((bitsOf r.length T).map bitVal))

/-- The verifier's chunk expression equals the test on the decoded cycle
numbers whenever the one-hot checks hold. -/
theorem pointerCheck_eq (ws : List Nat) (e : Fin T → Nat → Nat → R) (a : Fin T → Nat → Nat)
    (hot : ∀ g, Base ws (e g) (a g)) (hT : T ≤ 2 ^ ws.sum)
    (r : List R) (hr : r.length = ws.sum) :
    pointerCheck ws e r = cycleCheck (fun g => Shared.baseOf ws (a g)) r := by
  unfold pointerCheck cycleCheck
  rw [prefix_closed T r (by rwa [hr])]
  congr 1
  apply sumTo_congr
  intro g hg
  have fit := Shared.baseOf_lt ws (a ⟨g, hg⟩) (fun i hi => (hot ⟨g, hg⟩ i hi).1)
  simp only [active, dite_eq_left hg, phi_eq _ _ _ (hot ⟨g, hg⟩) 0 (Nat.two_pow_pos _) r hr,
    Nat.add_zero, ite_eq_left fit]
  exact (Shared.mle_ind r _ (by rwa [hr])).symm

theorem pointerCheck_rejects [DecidableEq R] (S : List R) (hS : S.Nodup)
    (ws : List Nat) (e : Fin T → Nat → Nat → R) (a : Fin T → Nat → Nat)
    (hot : ∀ g, Base ws (e g) (a g)) (hT : T ≤ 2 ^ ws.sum)
    (hbad : ¬ Permutes (fun g => Shared.baseOf ws (a g))) :
    ((tuples S ws.sum).filter (fun r => decide (pointerCheck ws e r = zero))).length * S.length
      ≤ ws.sum * S.length ^ ws.sum := by
  have h := cycleCheck_rejects S hS _ _ hT hbad
  have heq : (tuples S ws.sum).filter (fun r => decide (pointerCheck ws e r = zero)) =
      (tuples S ws.sum).filter (fun r =>
        decide (cycleCheck (fun g => Shared.baseOf ws (a g)) r = zero)) := by
    apply List.filter_congr
    intro r hr
    rw [pointerCheck_eq ws e a hot hT r (tuples_length S _ _ hr)]
  rwa [heq]

/-- If the address space fits all T+1 boundary states, coverage ensures
both virtual reads are in bounds and the two corresponding weights link
consecutive states, including a carry between any two digits. -/
theorem boundary_weights (ws : List Nat) (e : Fin T → Nat → Nat → R) (a : Fin T → Nat → Nat)
    (hot : ∀ g, Base ws (e g) (a g)) (hT : T < 2 ^ ws.sum)
    (h : Coverage (R := R) (fun g => Shared.baseOf ws (a g))) :
    ∃ row : Fin T → Fin T, (∀ g, ∃ j, row j = g) ∧
      ∀ j, Shared.baseOf ws (a (row j)) = j.val ∧ overflow ws (e (row j)) 1 = zero ∧
        ∀ r : List R, r.length = ws.sum →
          phi ws (e (row j)) 0 r = eqTab r j.val ∧
          phi ws (e (row j)) 1 r = eqTab r (j.val + 1) := by
  obtain ⟨row, order, allRows⟩ := coverage_permutation _ h
  refine ⟨row, allRows, fun j => ⟨order j, ?_, ?_⟩⟩
  · rw [overflow_eq _ _ _ (hot (row j)), order j, ite_eq_left (by omega)]
  · intro r hr
    have hj := j.isLt
    rw [phi_eq _ _ _ (hot (row j)) 0 (Nat.two_pow_pos _) r hr,
      phi_eq _ _ _ (hot (row j)) 1 (by omega) r hr, order j,
      Nat.add_zero, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩

end Pointers

#assert_std_axioms pointerCheck_eq pointerCheck_rejects boundary_weights

section Tiers

/-- The active rows in tier k contribute to a separate count. -/
def tierCount {R : Type} [LawfulCommRing R] (σ tier : Fin T → Nat) (k j : Nat) : R :=
  sumTo (fun g => if active tier g = k then ind (active σ g) j else zero) T

/-- The rank-k target is [bounds k, bounds (k+1)). Empty tiers between two
occupied ones may have equal bounds. -/
def interval {R : Type} [LawfulCommRing R] (bounds : Nat → Nat) (k j : Nat) : R :=
  sub (prefixTable (bounds (k + 1)) j) (prefixTable (bounds k) j)

/-- Only the ranks present in the public row layout need weights. -/
def TierCoverage {R : Type} [LawfulCommRing R] (σ tier : Fin T → Nat) (bounds : Nat → Nat) : Prop :=
  ∀ g j : Fin T, tierCount σ tier (tier g) j.val = (interval bounds (tier g) j.val : R)

variable {R : Type} [LawfulIntegralDomain R]

/-- Once the global count forces a permutation, the count at a row's
cycle in its own tier is one. Thus this cycle lies in the public interval. -/
theorem tier_interval (σ tier : Fin T → Nat) (bounds : Nat → Nat)
    (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j)
    (cover : Coverage (R := R) σ) (tiers : TierCoverage (R := R) σ tier bounds)
    (g : Fin T) : bounds (tier g) ≤ σ g ∧ σ g < bounds (tier g + 1) := by
  obtain ⟨row, order, allRows⟩ := coverage_permutation σ cover
  obtain ⟨j, rfl⟩ := allRows g
  have same : tierCount σ tier (tier (row j)) j.val = (countAt σ j.val : R) := by
    apply sumTo_congr
    intro i hi
    simp only [active, dite_eq_left hi]
    obtain ⟨k, hk⟩ := allRows ⟨i, hi⟩
    rw [← hk, order]
    by_cases he : j = k
    · simp [he]
    · simp [ind, bitVal, show j.val ≠ k.val from fun h => he (Fin.ext h)]
  have hit := (tiers (row j) j).symm.trans (same.trans (cover j))
  have le := mono (tier (row j)) (tier (row j) + 1) (Nat.le_succ _)
  rw [order]
  unfold interval prefixTable bitVal at hit
  by_cases low : j.val < bounds (tier (row j))
  · have high := Nat.lt_of_lt_of_le low le
    simp only [low, high, decide_true, ite_true, sub_self] at hit
    exact absurd hit LawfulIntegralDomain.zero_ne_one
  refine ⟨Nat.le_of_not_lt low, ?_⟩
  apply Decidable.byContradiction
  intro high
  simp only [low, high, decide_false, Bool.false_eq_true, ite_false, sub_self] at hit
  exact absurd hit LawfulIntegralDomain.zero_ne_one

/-- A step can stay in its tier or advance to a larger rank. No separate
monotonicity hypothesis on the private execution order is needed. -/
theorem tier_order (σ tier : Fin T → Nat) (bounds : Nat → Nat)
    (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j)
    (cover : Coverage (R := R) σ) (tiers : TierCoverage (R := R) σ tier bounds)
    (g h : Fin T) (step : σ h = σ g + 1) : tier g ≤ tier h := by
  have lo := (tier_interval σ tier bounds mono cover tiers g).1
  have hi := (tier_interval σ tier bounds mono cover tiers h).2
  apply Nat.le_of_not_gt
  intro back
  have := mono (tier h + 1) (tier g) back
  omega

/-- Residual of a tier at the index challenge, prior to batching. -/
def tierCheck (σ tier : Fin T → Nat) (bounds : Nat → Nat) (k : Nat) (r : List R) : R :=
  mle (fun j => sub (tierCount σ tier k j) (interval bounds k j)) r

theorem tierCheck_eq (σ tier : Fin T → Nat) (bounds : Nat → Nat) (k : Nat) (r : List R) :
    tierCheck σ tier bounds k r =
      sub (sumTo (fun g => if active tier g = k then mle (ind (active σ g)) r else zero) T)
        (sub (mle (prefixTable (bounds (k + 1))) r) (mle (prefixTable (bounds k)) r)) := by
  unfold tierCheck tierCount interval
  rw [mle_sub, mle_sub, mle_sumTo]
  congr 1
  apply sumTo_congr
  intro i _
  by_cases h : active tier i = k
  · simp only [h, ite_true]
  · simp only [h, ite_false, mle_const]

/-- A bad tier identity costs at most W/|S| at the shared index point and
1/|S| when the verifier draws one fresh weight per occupied tier. The
other residuals may depend on the point but must be fixed before those
weights. This bound does not grow with the number of tiers. -/
theorem tier_batch_rejects [DecidableEq R] (S : List R) (hS : S.Nodup)
    (σ tier : Fin T → Nat) (bounds : Nat → Nat) (keys : List Nat)
    (present : ∀ g, tier g ∈ keys) (W : Nat) (hT : T ≤ 2 ^ W)
    (bad : ¬ TierCoverage (R := R) σ tier bounds) (other : List R → R) :
    ((tuples S (W + keys.length)).filter (fun z => decide
      (linComb (other (z.take W)) (keys.map fun k => tierCheck σ tier bounds k (z.take W))
        (z.drop W) = zero))).length * S.length ≤ (W + 1) * S.length ^ (W + keys.length) := by
  have witness : ∃ g j : Fin T, tierCount σ tier (tier g) j.val ≠
      (interval bounds (tier g) j.val : R) := by
    apply Classical.byContradiction
    intro hn
    exact bad (fun g j => Decidable.byContradiction (fun ne => hn ⟨g, j, ne⟩))
  obtain ⟨g, j, hj⟩ := witness
  have defect : sub (tierCount σ tier (tier g) j.val) (interval bounds (tier g) j.val) ≠ (zero : R) :=
    fun he => hj (eq_of_sub_eq_zero he)
  refine count_compose S W keys.length W 1
    (fun r => decide (tierCheck σ tier bounds (tier g) r = zero)) _ ?_ ?_
  · exact mle_zero_count S hS _ _ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hT, defect⟩
  · intro r hr hn
    have len := tuples_length S _ _ hr
    have hc := Shared.affine_zero_count S hS
      (keys.map fun k => tierCheck σ tier bounds k r) (other r)
      ⟨_, List.mem_map.mpr ⟨tier g, present g, rfl⟩, of_decide_eq_false hn⟩
    rw [List.length_map] at hc
    simp only [← len, List.take_left, List.drop_left, Nat.one_mul]
    exact hc

end Tiers

#assert_std_axioms tier_interval tier_order tierCheck_eq tier_batch_rejects

section Examples

attribute [local instance] boolRing

/-- Three copies of cycle zero have the expected parity there, but
the public prefix exposes the absent cycle one. -/
#tooth triple_at_zero :
    countAt (T := 3) (fun _ => 0) 0 = (one : Bool) ∧
    cycleCheck (T := 3) (fun _ => 0) [true, false] ≠ zero := by decide

/-- A pointer into the padded part of a non-power-of-two table leaves a gap. -/
#tooth padding_instead_of_two :
    cycleCheck (T := 3) (fun g => if g.val = 2 then 3 else g.val) [false, true] ≠ zero := by decide

/-- The same unordered rows are valid when cycle two is restored. -/
#tooth unordered_three :
    ∀ r ∈ tuples [false, true] 2, cycleCheck (T := 3) (fun g => 2 - g.val) r = zero := by decide

/-- Reversing two distinct ranks passes global parity but fails the tier check. -/
#tooth reversed_tiers :
    cycleCheck (T := 2) (fun g => 1 - g.val) [false] = zero ∧
    tierCount (T := 2) (fun g => 1 - g.val) Fin.val 0 0 ≠ (interval id 0 0 : Bool) := by decide

end Examples

#assert_std_axioms triple_at_zero padding_instead_of_two unordered_three reversed_tiers

end Dsig.Piop.HotwireLink
