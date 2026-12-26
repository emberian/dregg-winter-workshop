-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxLinear
import Dsig.Spine.LinearWiring

/-!
# From the wiring verifier to the equations of the certificate table

For `2^m` instances, `bind_calls` draws 11 low coordinates, m instance
coordinates and one side coordinate. The two quadratic sumchecks have m+1
and 11 rounds, with one gamma between them. For G public families the error
numerator is therefore (11+m+1) + 2(m+1) + (G-1) + 22.

The verifier sees only public equations, the layout and the transcript.
`callsEqsHold_of_verify` uses the opening at lo ++ hi and excludes explicit
polynomial root events. `callsEqsHold_or_wiring_bound` counts acceptance
with a true opening on any fixed table that violates an equation. As for
`keccakRows_or_gkr_bound`, authentication of the opening and the Fiat-Shamir
step are separate. The theorem is parametric in a public factorization of
the incidence matrix, with `Layout.dense_agrees` as a reference instance.
-/

namespace Solana.QAx

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine
open Wiring

set_option autoImplicit false

namespace Wiring

def width (m : Nat) := 11 + (m+1)
def coins (m : Nat) := width m + ((m+1) + (11+1))
def err (m G : Nat) := width m + (2 * (m+1) + ((G-1) + 2 * 11))

variable {F : Type} [LawfulIntegralDomain F]

def boundary (m : Nat) (tin tout : Table Bool) : Table F :=
  embed (stacked (2^m) tin tout)

def defects (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool) : Nat → F :=
  defect (equations dom cs (2^m)) (stacked (2^m) tin tout)

/-- The bit sums behind `ConstWeights::of_perm`, weighted by the instance
coordinates. At 11 low coordinates an input row begins at 2048*i and an
output row at 2048*(i+N). The side factor has yet to be applied. -/
def sideSum (es : Nat → Equation) (lo inst : List F) (side : Nat) : F :=
  sumTo (fun i => mul (eqTab inst i)
    (sumTo (fun j => mul (eqTab lo j)
      (bitVal (es (j + 2^lo.length * (i + 2^inst.length * side))).rhs))
      (2^lo.length))) (2^inst.length)

/-- The public target of the verifier is the two sums combined by
`ConstWeights::total`. The top coordinate selects the side. -/
theorem target_sides (h2 : Char2 F) (es : Nat → Equation) (lo inst : List F) (b : F) :
    target es (lo ++ (inst ++ [b])) =
      add (mul (add one b) (sideSum es lo inst 0)) (mul b (sideSum es lo inst 1)) := by
  let v := fun h => mle (fun j => (bitVal (es (j + 2^lo.length * h)).rhs : F)) lo
  have he : ∀ side, mle (fun i => v (i + 2^inst.length * side)) inst = sideSum es lo inst side := by
    intro side
    rw [← sum_eq_mul_eq_mle]
    apply sumTo_congr
    intro i _
    unfold v
    rw [← sum_eq_mul_eq_mle]
  rw [target, mle_append]
  change mle v (inst ++ [b]) = _
  rw [mle_append, ← he 0, ← he 1]
  have single (f : Nat → F) : mle f [b] = add (mul (add one b) (f 0)) (mul b (f 1)) := by
    change add (f 0) (mul b (sub (f 1) (f 0))) = _
    rw [sub_char2 h2, left_distrib, right_distrib, one_mul, add_assoc, add_comm (mul b (f 1))]
  exact single _

theorem weighted_sum (h2 : Char2 F) (dom : UInt8) (cs : List Call) (m : Nat)
    (tin tout : Table Bool) (L : Layout F) (s : List F)
    (hf : fits dom cs (2^m) = true) (hl : L.Agrees dom cs m s) :
    mle (defects dom cs m tin tout) s =
    sub (LinearWiring.total (m+1) 11 L.count (L.X s) (L.Y s) (boundary m tin tout))
      (target (equations dom cs (2^m)) s) := by
  unfold defects
  rw [rearrange h2 _ _ _ _ (terms_bound dom cs (2^m) hf)]
  have hdim : 2 * 2^m = 2^(m+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hd : ∀ t : Table F, dot (2^(m+1)) (weight (equations dom cs (2^m)) s) t =
      dot (2^(m+1)) (L.entry s) t := by
    intro t
    unfold dot
    refine sumTo_congr _ fun i hi => sumTo_congr _ fun j hj => ?_
    exact congrArg (fun z => mul z (t i j)) (hl i hi j hj).symm
  rw [hdim, hd]
  rfl

variable [DecidableEq F]

/-- The public receiver after the call layout is determined. -/
def verify (dom : UInt8) (cs : List Call) (m : Nat) (L : Layout F)
    (s : List F) (p : LinearWiring.Proof F) (c : LinearWiring.Coins F) : Bool :=
  fits dom cs (2^m) && decide (s.length = width m) &&
    LinearWiring.verify (m+1) 11 L.count (L.X s) (L.Y s) (target (equations dom cs (2^m)) s) p c

/-- Analysis only. A nonzero defect table vanishes at s, or one of the two
sumchecks or the batching polynomial hits an exceptional root. -/
def exceptional (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool)
    (L : Layout F) (s : List F) (p : LinearWiring.Proof F) (c : LinearWiring.Coins F) : Bool :=
  let d : Nat → F := defects dom cs m tin tout
  (!allZero d (width m) && decide (mle d s = zero)) ||
    LinearWiring.badCoins (m+1) 11 L.count (L.X s) (L.Y s) (boundary m tin tout)
      (target (equations dom cs (2^m)) s) p c

/-- For every wiring assignment and every draw there is an accepting proof
with a true opening and none of the exceptional events. -/
theorem complete (h2 : Char2 F) (dom : UInt8) (cs : List Call) (m : Nat)
    (tin tout : Table Bool) (L : Layout F) (s : List F) (c : LinearWiring.Coins F)
    (hs : s.length = width m) (hi : c.hi.length = m+1) (lo : c.lo.length = 11)
    (hf : fits dom cs (2^m) = true) (hl : L.Agrees dom cs m s)
    (hh : CallsEqsHold dom cs tin tout) :
    ∃ p, verify dom cs m L s p c = true ∧
      p.tableEval = LinearWiring.opening (boundary m tin tout) c ∧
      exceptional dom cs m tin tout L s p c = false := by
  have hd : (defects dom cs m tin tout : Nat → F) = fun _ => zero := by
    funext a
    rw [defects, defect, no_failures_of_calls _ _ _ _ _ hf hh]
    rfl
  have hz : allZero (defects dom cs m tin tout : Nat → F) (width m) = true := by
    rw [hd, allZero_iff]
    exact fun _ _ => rfl
  have ht := weighted_sum h2 dom cs m tin tout L s hf hl
  rw [hd, mle_const] at ht
  obtain ⟨p, hv, ho, hg⟩ := LinearWiring.complete h2 _ _ _ _ _ _ _ c hi lo
    (eq_of_sub_eq_zero ht.symm)
  refine ⟨p, by simp [verify, hf, hs, hv], ho, ?_⟩
  simp only [exceptional, hz, Bool.not_true, Bool.false_and, Bool.false_or]
  exact Bool.eq_false_iff.mpr hg

end Wiring

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The wiring conjunct of `CertTableSound`, at the table whose opening
the caller authenticates. The escape condition is counted below. -/
theorem callsEqsHold_of_verify (h2 : Char2 F) (dom : UInt8) (cs : List Call) (m : Nat)
    (tin tout : Table Bool) (L : Layout F) (s : List F) (p : LinearWiring.Proof F)
    (c : LinearWiring.Coins F) (hl : L.Agrees dom cs m s)
    (hv : Wiring.verify dom cs m L s p c = true)
    (ho : p.tableEval = LinearWiring.opening (boundary m tin tout) c)
    (hg : exceptional dom cs m tin tout L s p c = false) :
    CallsEqsHold dom cs tin tout := by
  obtain ⟨⟨hf, _⟩, hv'⟩ := (show (fits dom cs (2^m) = true ∧ s.length = width m) ∧
      LinearWiring.verify (m+1) 11 L.count (L.X s) (L.Y s)
        (target (equations dom cs (2^m)) s) p c = true by
    simpa only [Wiring.verify, Bool.and_eq_true, decide_eq_true_eq] using hv)
  simp only [exceptional, Bool.or_eq_false_iff] at hg
  have ht := LinearWiring.sound h2 _ _ _ _ _ _ _ p c hv' ho (Bool.eq_false_iff.mp hg.2)
  have hz := weighted_sum h2 dom cs m tin tout L s hf hl
  rw [ht, sub_self] at hz
  have ha := hg.1
  simp only [hz, decide_true, Bool.and_true, Bool.not_eq_false'] at ha
  exact calls_of_zero (F := F) dom cs m tin tout hf ((allZero_iff _ _).mp ha)


namespace Wiring

/-- The prover can adapt to s before choosing its strategy for the rest. -/
def accepts (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool)
    (L : Layout F) (P : List F → LinearWiring.Strategy F) (rs : List F) : Bool :=
  let s := rs.take (width m)
  let c := LinearWiring.unpack (m+1) (rs.drop (width m))
  let p := LinearWiring.play (P s) c
  verify dom cs m L s p c && decide (p.tableEval = LinearWiring.opening (boundary m tin tout) c)

def hits (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool)
    (L : Layout F) (P : List F → LinearWiring.Strategy F) (rs : List F) : Bool :=
  let s := rs.take (width m)
  let c := LinearWiring.unpack (m+1) (rs.drop (width m))
  exceptional dom cs m tin tout L s (LinearWiring.play (P s) c) c

/-- Count the entire escape set, even for a table that satisfies every equation. -/
theorem exceptional_bound (S : List F) (hS : S.Nodup) (dom : UInt8) (cs : List Call) (m : Nat)
    (tin tout : Table Bool) (L : Layout F) (P : List F → LinearWiring.Strategy F) :
    ((tuples S (coins m)).filter (hits dom cs m tin tout L P)).length * S.length ≤
      err m L.count * S.length ^ coins m := by
  let d : Nat → F := defects dom cs m tin tout
  let z := fun s => !allZero d (width m) && decide (mle d s = zero)
  have hz : ((tuples S (width m)).filter z).length * S.length ≤
      width m * S.length ^ width m := by
    by_cases h : allZero d (width m) = true
    · rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [z, h])]
      simp
    · simp only [z, Bool.eq_false_iff.mpr h, Bool.not_false, Bool.true_and]
      apply mle_zero_count S hS
      exact Classical.byContradiction fun he => h ((allZero_iff _ _).mpr
        fun a ha => Classical.byContradiction fun hne => he ⟨a, ha, hne⟩)
  refine count_compose S (width m) ((m+1) + (11+1)) _ _ _ _ hz ?_
  intro s hs hgood
  have len := tuples_length S _ _ hs
  have he : (fun rs => hits dom cs m tin tout L P (s ++ rs)) =
      LinearWiring.hits (m+1) 11 L.count (L.X s) (L.Y s) (boundary m tin tout)
        (target (equations dom cs (2^m)) s) (P s) := by
    funext rs
    have ht : (s ++ rs).take (width m) = s := by rw [← len, List.take_left]
    have hd : (s ++ rs).drop (width m) = rs := by rw [← len, List.drop_left]
    unfold z d at hgood
    simp only [hits, ht, hd, exceptional, hgood, Bool.false_or]
    rfl
  rw [he]
  exact LinearWiring.bad_count S hS _ _ _ _ _ _ _ _

end Wiring

/-- For a fixed table violating a block equation, the fraction of public coin
tuples which verify and open to that table is at most `err m L.count / |S|`.
The agreement premise is entirely public and holds for the dense factorization
on every call list. -/
theorem callsEqsHold_or_wiring_bound (h2 : Char2 F) (S : List F) (hS : S.Nodup)
    (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool) (L : Layout F)
    (hl : ∀ s, s.length = width m → L.Agrees dom cs m s)
    (P : List F → LinearWiring.Strategy F) (hno : ¬ CallsEqsHold dom cs tin tout) :
    ((tuples S (coins m)).filter (Wiring.accepts dom cs m tin tout L P)).length * S.length ≤
      err m L.count * S.length ^ coins m := by
  refine Shared.count_mono _ _ _ _ _ ?_ (exceptional_bound S hS dom cs m tin tout L P)
  intro rs hrs ha
  have len := tuples_length S _ _ hrs
  have hs : (rs.take (width m)).length = width m := by
    rw [List.length_take, len, Nat.min_eq_left (by unfold coins; omega)]
  obtain ⟨hv, ho⟩ := Bool.and_eq_true_iff.mp ha
  apply Decidable.byContradiction
  intro he
  exact hno (callsEqsHold_of_verify h2 dom cs m tin tout L _ _ _ (hl _ hs)
    hv (of_decide_eq_true ho) (Bool.eq_false_iff.mpr he))

/-- A concrete accepting transcript exists on the three-term example for every
draw, with no exceptional event. -/
theorem chained_verified (h2 : Char2 F) (s : List F) (c : LinearWiring.Coins F)
    (hs : s.length = 14) (hi : c.hi.length = 3) (lo : c.lo.length = 11) :
    ∃ p, Wiring.verify 1 chained 2 (Layout.dense 1 chained 2) s p c = true ∧
      p.tableEval = LinearWiring.opening (boundary 2 (fill 1 chained exampleOut) exampleOut) c ∧
      exceptional 1 chained 2 (fill 1 chained exampleOut) exampleOut
        (Layout.dense 1 chained 2) s p c = false :=
  Wiring.complete h2 _ _ _ _ _ _ s c hs hi lo chained_fits
    (Layout.dense_agrees _ _ _ s) chained_holds

/-- The single changed bit exercises the failure premise, at a Boolean point
where the weighted test really is nonzero. -/
theorem chained_zero_test_nonzero (F : Type) [LawfulIntegralDomain F] :
    let pt := (List.replicate 12 false ++ [true, false]).map (bitVal (R := F))
    pt.length = width 2 ∧ mle (defects 1 chained 2 changed exampleOut) pt ≠ zero := by
  refine ⟨rfl, ?_⟩
  rw [mle_bits]
  change (bitVal ((equations 1 chained 4 4096).failed (stacked 4 changed exampleOut)) : F) ≠ zero
  rw [chained_changed.2]
  exact LawfulIntegralDomain.zero_ne_one.symm

end Solana.QAx

#assert_std_axioms Solana.QAx.Wiring.target_sides Solana.QAx.Wiring.complete Solana.QAx.Wiring.weighted_sum
  Solana.QAx.callsEqsHold_of_verify Solana.QAx.Wiring.exceptional_bound
  Solana.QAx.callsEqsHold_or_wiring_bound Solana.QAx.chained_verified Solana.QAx.chained_zero_test_nonzero
