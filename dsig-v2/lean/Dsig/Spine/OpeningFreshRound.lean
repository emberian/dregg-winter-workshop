-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningQueryDraw

/-!
# A fresh permutation input can start any opening round

A field round takes five or ten lanes. The last round uses the grinding
word and every query index jointly. Its entire deterministic continuation
is evaluated in each permutation world. It does not need to be contiguous
in the strategy log. The parser sees the past and the input only.
-/
namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.BinPcsVerify Dsig.Spine.OpeningIop Dsig.Piop.Twist
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option exponentiation.threshold 2048

private theorem cancel_tape (a w i d u c N m : Nat) (e : Frac) (hd : 0 < d) (hu : 0 < u)
    (h₁ : a * u * N ≤ (i * N + m * u) * w)
    (h₂ : i * d ≤ c * u) (h₃ : c * e.den ≤ e.num * d) :
    a * (e.den * N) ≤ (e.num * N + m * e.den) * w := by
  have he : i * e.den ≤ e.num * u := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = i * d * e.den := by ac_rfl
      _ ≤ c * u * e.den := Nat.mul_le_mul_right _ h₂
      _ = c * e.den * u := by ac_rfl
      _ ≤ e.num * d * u := Nat.mul_le_mul_right _ h₃
      _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    _ = a * u * N * e.den := by ac_rfl
    _ ≤ (i * N + m * u) * w * e.den := Nat.mul_le_mul_right _ h₁
    _ = (i * e.den * N + m * e.den * u) * w := by
      simp only [Nat.add_mul]; ac_rfl
    _ ≤ (e.num * u * N + m * e.den * u) * w :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)
    _ = _ := by simp only [Nat.add_mul]; ac_rfl

/-- Number of states charged per terminal start for collisions during the
squeeze, in units of one out of `allStates.length`. -/
def refillCost (r : Row) (T : Nat) := 2 * blocks r.queries * (T + blocks r.queries)

/-- Conditional on a fixed prior log of at most `T` calls, an arbitrary
joint terminal test of interactive weight `e` has weight at most
`e + refillCost r T / 2^1600` at a fresh input. -/
theorem terminal_count (r : Row) (hb : bits r ≤ 64) (T : Nat)
    (l : Log) (hl : l.length ≤ T) (x : S) (hx : ¬ Seen l false x)
    (f : OpCoin → Bool) (e : Frac)
    (he : Frac.ofDiv ((coinSet r (wordVars r + 1)).filter f).length
      (coinSet r (wordVars r + 1)).length ≤ e) :
    (worlds l).countP (fun σ => f (terminal r (ofOrdering σ) x)) * (e.den * allStates.length) ≤
      (e.num * allStates.length + refillCost r T * e.den) * (worlds l).length := by
  let k := blocks r.queries
  have hd : 0 < (coinSet r (wordVars r + 1)).length := by
    have h : totalFolds r ≤ wordVars r := Nat.sub_le _ _
    unfold coinSet
    rw [ite_eq_right (by omega), ite_eq_right (by omega), List.length_map,
      Dsig.Spine.length_coinPairs, List.length_range, Dsig.ConcreteSecurity.length_words]
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have hu : 0 < allStates.length ^ k := by rw [allStates_length]; exact Nat.pow_pos (Nat.two_pow_pos _)
  rw [Frac.ofDiv, dite_eq_left hd, ← List.countP_eq_length_filter] at he
  have hs := stream_count padEmpty padEmpty_inj (T+k) k l x hx (by omega) (fun xs => f (coin r xs))
  exact cancel_tape _ _ _ _ _ _ _ _ e hd hu hs (coin_count r hb k (enough _) f) he

/-- The routed trial reads the whole query coin on the last round. -/
def reply (r : Row) (i : Nat) (p : S → S) (x : S) : OpCoin :=
  if i ≤ wordVars r then fieldCoin r i (p x) else terminal r p x

open Classical in
noncomputable def flip (r : Row) (St : StateFn) (t : FieldTrial) (p : S → S) (x : S) : Bool :=
  if FalseFor r t.x0 t.claims ∧ t.pref.length < openRounds r ∧ St t.x0 t.claims t.pref = false then
    St t.x0 t.claims (t.pref ++ [(t.msg, reply r t.pref.length p x)])
  else false

private theorem max_at (err : Nat → Frac) (n i : Nat) (h : i < n) : err i ≤ maxErr err n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxErr]
    have both := Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mp
      (Frac.le_refl (Frac.max (maxErr err n) (err n)))
    by_cases e : i = n
    · rw [e]; exact both.2
    · exact Frac.le_trans (ih (by omega)) both.1

/-- The same per-attempt budget for either kind of round. -/
theorem flip_count (r : Row) (hb : bits r ≤ 64) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (T : Nat) (l : Log) (hl : l.length ≤ T)
    (x : S) (hx : ¬ Seen l false x) (t : FieldTrial) :
    let e := maxErr err (openRounds r)
    (worlds l).countP (fun σ => flip r St t (ofOrdering σ) x) * (e.den * allStates.length) ≤
      (e.num * allStates.length + refillCost r T * e.den) * (worlds l).length := by
  intro e
  by_cases good : FalseFor r t.x0 t.claims ∧ t.pref.length < openRounds r ∧
      St t.x0 t.claims t.pref = false
  · let f := fun c => St t.x0 t.claims (t.pref ++ [(t.msg,c)])
    by_cases short : t.pref.length ≤ wordVars r
    · let g := fun s => f (fieldCoin r t.pref.length s)
      have eq : fieldTest r St (fun _ _ => some t) l false x = g := by
        funext s
        simp [fieldTest, good.1, good.2.2, short, g, f]
      have hc := fieldTest_count r St err hr (fun _ _ => some t) l false x
      rw [eq, ← allStates_length] at hc
      have localBound : allStates.countP g * e.den ≤ e.num * allStates.length :=
        (Nat.le_div_iff_mul_le e.pos).mp hc
      have cost : l.length ≤ refillCost r T := by
        have pos : 0 < 2 * blocks r.queries := by unfold blocks; omega
        exact Nat.le_trans (Nat.le_trans hl (Nat.le_add_right T _)) (Nat.le_mul_of_pos_left _ pos)
      have ev : (fun σ => flip r St t (ofOrdering σ) x) =
          (fun σ => g (answer false σ x)) := by
        funext σ
        simp [flip, good, g, f, reply, short, answer]
      rw [ev, Nat.mul_comm e.den, ← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right e.den (fresh_count l false x hx g))
      rw [Nat.mul_right_comm, Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add localBound (Nat.mul_le_mul_right _ cost))
    · have last : t.pref.length = wordVars r + 1 := by
        have := good.2.1
        unfold openRounds at this
        omega
      have bound := Frac.le_trans (hr.2.2 _ _ good.1 t.pref good.2.1 good.2.2 t.msg)
        (max_at err _ _ good.2.1)
      rw [last] at bound
      have ev : (fun σ => flip r St t (ofOrdering σ) x) =
          (fun σ => f (terminal r (ofOrdering σ) x)) := by
        funext σ
        simp [flip, good, f, reply, short]
      rw [ev]
      exact terminal_count r hb T l hl x hx f e bound
  · simp [flip, good]

#assert_std_axioms terminal_count flip_count
end Dsig.Spine.OpeningFs.Query
