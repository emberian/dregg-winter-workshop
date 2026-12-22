-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedMem

/-!
# `Dsig.Piop.TwistSharedKeys` — a consumer's address words tied to Twist's digits through tables

A consumer whose addresses are 64-bit words, not Twist's indices, names them by one table a digit:
the address of the index with digits `a_c` is `⊕_c W c a_c` (`tabAddr`), for any words `W c v`. An
aligned range of cells is the tables `v ↦ v · 2^(3 + off_c)`; a page table is an arbitrary table at
the digit that holds the page number.

Bit `y` of that word is linear in the digits' indicators, `Σ_c Σ_v bit_y(W c v) · full_c(v)`
(`keyOfRow`), and the prover sends every indicator at `r_6` with the row. So the tie is one claim at
`r_6`, no sent value: with `z` drawn after everything else,

  `Σ_j eq(r_6, j) K_j~(z) = Σ_c Σ_v full_c(v) (W c v)~(z)`   (`KeyOk`),

`K_j` the bits of cycle `j`'s address word. `key_count`: if some bit of some cycle's word is not
its row's, the row claim and `KeyOk` both hold on at most a `(τ + rv + 6) / |S|` share of the
challenges. `keyOfRow_unit`: on one-hot digits the row's word is `tabAddr` of the cycle's base.

A whole execution whose addresses are tied this way runs Twist with `links := false`: nothing is
sent about the index's bits.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

/-- The word the tables give the index `k` of digits of widths `ws`, low first. -/
def tabAddr : List Nat → (Nat → Nat → BitVec 64) → Nat → BitVec 64
  | [], _, _ => 0#64
  | w :: ws, W, k => W 0 (k % 2 ^ w) ^^^ tabAddr ws (fun c => W (c + 1)) (k / 2 ^ w)

namespace SInst

section Lin

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-- Bit `y` of the word a row's digits name. -/
def keyOfRow (W : Nat → Nat → BitVec 64) (r : Nat → R) (y : Nat) : R :=
  sumTo (fun c => I.facOf r c (fun v => bitVal ((W c v).getLsbD y))) I.d

/-- The verifier's `Σ_c Σ_v full_c(v) (W c v)~(z)` from a row. -/
def keyAt (W : Nat → Nat → BitVec 64) (r : Nat → R) (z : List R) : R :=
  sumTo (fun c => I.facOf r c (fun v => mle (fun y => bitVal ((W c v).getLsbD y)) z)) I.d

theorem mle_keyOfRow (W : Nat → Nat → BitVec 64) (r : Nat → R) (z : List R) :
    mle (I.keyOfRow W r) z = I.keyAt W r z := by
  unfold keyOfRow keyAt facOf
  rw [show (fun y => sumTo (fun c => sumTo (fun v => mul (bitVal ((W c v).getLsbD y)) (I.fullOf r c v)) (2 ^ I.wd c)) I.d)
    = fun y => sumTo (fun c => (fun c y => sumTo (fun v => mul (bitVal ((W c v).getLsbD y)) (I.fullOf r c v)) (2 ^ I.wd c)) c y) I.d
    from rfl, mle_sumTo]
  apply sumTo_congr
  intro c _
  show mle (fun y => sumTo (fun v => (fun v y => mul (bitVal ((W c v).getLsbD y)) (I.fullOf r c v)) v y) (2 ^ I.wd c)) z = _
  rw [mle_sumTo]
  exact sumTo_congr _ (fun v _ => mle_scale_right _ _ _)

theorem mle_keyOfRow_rows (W : Nat → Nat → BitVec 64) (rs : List R) (y : Nat) :
    mle (fun j => I.keyOfRow W (fun e => I.row e j) y) rs = I.keyOfRow W (I.trueRow rs) y := by
  unfold keyOfRow
  rw [show (fun j => sumTo (fun c => I.facOf (fun e => I.row e j) c (fun v => bitVal ((W c v).getLsbD y))) I.d)
    = fun j => sumTo (fun c => (fun c j => I.facOf (fun e => I.row e j) c (fun v => bitVal ((W c v).getLsbD y))) c j) I.d
    from rfl, mle_sumTo]
  exact sumTo_congr _ (fun c _ => I.mle_facOf rs c _)

theorem keyAt_congr (W : Nat → Nat → BitVec 64) (r r' : Nat → R) (h : ∀ e, e < I.rowUsed → r e = r' e) (z : List R) :
    I.keyAt W r z = I.keyAt W r' z :=
  sumTo_congr _ (fun c hc => I.facOf_congr r r' h c hc _)

end Lin

section Unit

variable {R : Type} [LawfulCommRing R] [DecidableEq R] (I : SInst R)

theorem tabAddr_digits (h2 : Char2 R) : ∀ (ws : List Nat) (W : Nat → Nat → BitVec 64) (as : Nat → Nat) (y : Nat),
    (∀ i, i < ws.length → as i < 2 ^ ws.getD i 0) →
    (bitVal ((tabAddr ws W (baseOf ws as)).getLsbD y) : R)
      = sumTo (fun c => bitVal ((W c (as c)).getLsbD y)) ws.length
  | [], _, _, _, _ => by simp [tabAddr, bitVal, sumTo]
  | w :: ws, W, as, y, h => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ih := tabAddr_digits h2 ws (fun c => W (c + 1)) (fun i => as (i + 1)) y (fun i hi => h (i + 1) (by simp; omega))
    have e1 : baseOf (w :: ws) as % 2 ^ w = as 0 := by
      show (as 0 + 2 ^ w * _) % 2 ^ w = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have e2 : baseOf (w :: ws) as / 2 ^ w = baseOf ws (fun i => as (i + 1)) := by
      show (as 0 + 2 ^ w * _) / 2 ^ w = _
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add]
    show bitVal ((W 0 (baseOf (w :: ws) as % 2 ^ w) ^^^ tabAddr ws (fun c => W (c + 1)) (baseOf (w :: ws) as / 2 ^ w)).getLsbD y) = _
    rw [e1, e2, BitVec.getLsbD_xor, bitVal_xor h2, ih, List.length_cons, Nat.add_comm ws.length 1, sumTo_split]
    congr 1
    · show _ = add zero _; rw [zero_add]
    · exact sumTo_congr _ (fun c _ => by rw [Nat.add_comm 1 c])

/-- **On one-hot digits the row names the address of the cycle's base.** -/
theorem keyOfRow_unit (h2 : Char2 R) (hne : (one : R) ≠ zero) (hU : I.TU) (W : Nat → Nat → BitVec 64) (j : Nat)
    (hj : j < 2 ^ I.τ) (y : Nat) :
    I.keyOfRow W (fun e => I.row e j) y = bitVal ((tabAddr I.cs W (I.base j)).getLsbD y) := by
  unfold base
  rw [tabAddr_digits h2 I.cs W _ y (I.dig_lt hne hU j hj)]
  unfold keyOfRow
  apply sumTo_congr
  intro c hc
  obtain ⟨hl, hu⟩ := I.unit_at hne hU c hc j hj
  unfold facOf
  rw [sumTo_single_lt _ (I.dig c j) _ hl (fun v hv hvd => by
    show mul _ (I.fullV c v j) = zero
    rw [hu v hv]; unfold ind; rw [ite_eq_right hvd, LawfulCommRing.mul_zero])]
  show mul _ (I.fullV c _ j) = _
  rw [hu _ hl]; unfold ind; rw [ite_eq_left rfl, mul_one]

end Unit

end SInst

/-! ## The claim -/

namespace V

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R)

/-- **The key claim** at `z`: the consumer's words `K j` at `(z, r_6)` are the sent row's. -/
abbrev KeyOk (K : Nat → Nat → R) (W : Nat → Nat → BitVec 64) (u z : List R) : Prop :=
  sumTo (fun j => mul (eqTab (r6 I u) j) (mle (K j) z)) (2 ^ I.τ) = I.keyAt W (rowM I P u) z

/-- **A row with a false word is caught.** If bit `y₀` of cycle `j₀`'s word is not the one its row
names, the tuples on which the row claim and the key claim both hold number at most
`(τ + rv + 6) · |S|^(n - 1)`: `τ` for `r_6`, `rv` for the row point, `6` for `z`. -/
theorem key_count (S : List R) (hS : S.Nodup) (hrv : I.rowUsed ≤ 2 ^ I.rv) (K : Nat → Nat → R)
    (W : Nat → Nat → BitVec 64) (j₀ y₀ : Nat) (hj : j₀ < 2 ^ I.τ) (hy : y₀ < 2 ^ 6)
    (hne : K j₀ y₀ ≠ I.keyOfRow W (fun e => I.row e j₀) y₀) :
    ((tuples S (I.a7 + 6)).filter (fun t => decide (RowOk I P (t.take I.a7) ∧ KeyOk I P K W (t.take I.a7) (t.drop I.a7)))).length
        * S.length ≤ (I.τ + I.rv + 6) * S.length ^ (I.a7 + 6) := by
  let Δ : Nat → R := fun j => sub (K j y₀) (I.keyOfRow W (fun e => I.row e j) y₀)
  let Row (u : List R) : Prop := ∀ e, e < I.rowUsed → rowM I P u e = I.trueRow (r6 I u) e
  -- `r_6` hides the false bit, or the row is false and its claim holds.
  let Bad (u : List R) : Bool := decide (mle Δ (r6 I u) = zero) || decide (RowOk I P u ∧ ¬ Row u)
  have h1 : ((tuples S I.a7).filter Bad).length * S.length ≤ (I.τ + I.rv) * S.length ^ I.a7 := by
    have ha : I.a7 = I.a4 + (I.rv + (1 + I.L)) := by soffs
    rw [ha]
    refine count_compose S I.a4 (I.rv + (1 + I.L)) I.τ I.rv (fun p => decide (mle Δ (r6 I p) = zero)) Bad ?_ ?_
    · refine count_pad_left S I.a3 I.τ I.τ _ (fun s => decide (mle Δ s = zero)) (fun p hp s hs => ?_)
        (mle_zero_count S hS Δ I.τ ⟨j₀, hj, fun h => hne ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)⟩)
      have hr6 : r6 I (p ++ s) = s := seg_right p s (tuples_length S _ p hp) (tuples_length S _ s hs)
      simp only [hr6]
    · intro p hp hA
      have hpl : p.length = I.a4 := tuples_length S _ p hp
      by_cases hR : Row p
      · have : (tuples S (I.rv + (1 + I.L))).filter (fun s => Bad (p ++ s)) = [] :=
          List.filter_eq_nil_iff.mpr (fun s _ h => by
            simp only [Bad, Bool.or_eq_true, decide_eq_true_eq] at h
            rw [r6_app I p s (by soffs)] at h
            rcases h with h | ⟨_, h⟩
            · exact of_decide_eq_false hA h
            · exact h (fun e he => by rw [rowM_app I P p s (by soffs), r6_app I p s (by soffs)]; exact hR e he))
        rw [this]; simp
      · obtain ⟨e0, he0, hne0⟩ : ∃ e, e < I.rowUsed ∧ rowM I P p e ≠ I.trueRow (r6 I p) e :=
          Classical.byContradiction (fun hno => hR (fun e he => Classical.byContradiction (fun h => hno ⟨e, he, h⟩)))
        let D := rowDiff I P p
        have hz := mle_zero_count S hS D I.rv ⟨e0, by omega, rowDiff_ne I P p e0 he0 hne0⟩
        refine count_mono S _ _ _ (fun s => decide (mle D (s.take I.rv) = zero)) (fun s hs hb => ?_)
          (count_pad_right S I.rv (1 + I.L) I.rv (fun s => decide (mle D s = zero)) _ (fun s1 h1 s2 _ => by
            simp only [List.take_left' (tuples_length S _ s1 h1)]) hz)
        have hsl := tuples_length S _ s hs
        simp only [Bad, Bool.or_eq_true, decide_eq_true_eq] at hb
        rw [r6_app I p s (by soffs)] at hb
        rcases hb with hb | ⟨hrow, _⟩
        · exact absurd hb (of_decide_eq_false hA)
        · have hrp : rowPt I (p ++ s) = s.take I.rv := by
            have := seg_app_left p s 0 I.rv
            rw [hpl] at this
            exact this
          apply decide_eq_true
          have := rowDiff_zero I P hrv (p ++ s) (by rw [hrp, List.length_take]; omega) hrow
          rw [hrp] at this
          rwa [rowDiff_app I P p s (by soffs)] at this
  refine count_compose S I.a7 6 (I.τ + I.rv) 6 Bad _ h1 (fun p hp hb => ?_)
  have hpl : p.length = I.a7 := tuples_length S _ p hp
  simp only [Bad, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hr6l : (r6 I p).length = I.τ := seg_length _ _ _ (by rw [hpl]; soffs)
  let δ : Nat → R := fun y => sub (mle (fun j => K j y) (r6 I p)) (I.keyOfRow W (I.trueRow (r6 I p)) y)
  have hδ : δ y₀ ≠ zero := by
    show sub _ _ ≠ zero
    rw [← I.mle_keyOfRow_rows W (r6 I p) y₀, ← mle_sub]
    exact hb1
  refine count_mono S _ _ _ (fun z => decide (mle δ z = zero)) (fun z _ h => ?_) (mle_zero_count S hS δ 6 ⟨y₀, hy, hδ⟩)
  obtain ⟨hrow, hkey⟩ := of_decide_eq_true h
  rw [List.take_left' hpl] at hrow hkey
  rw [List.drop_left' hpl] at hkey
  have hR : Row p := Classical.byContradiction (fun hn => hb2 ⟨hrow, hn⟩)
  apply decide_eq_true
  show mle (fun y => sub _ _) z = zero
  rw [mle_sub, mle_swap (fun y j => K j y) z (r6 I p), I.mle_keyOfRow, ← I.keyAt_congr W _ _ hR z, ← hkey, mle_eq_sum,
    hr6l, LawfulCommRing.sub_self]

end V

#assert_std_axioms SInst.mle_keyOfRow SInst.keyOfRow_unit V.key_count

end Shared

end Dsig.Piop.Twist
