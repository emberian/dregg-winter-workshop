-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningFreshRound

/-!
# Charge attempts separately from raw permutation calls

The strategy may include the verifier's continuation. Every call updates
the log. Only forward inputs assigned a round spend an attempt. The final
trial is evaluated against the same permutation throughout its refills,
even when the strategy later chooses a different continuation.
-/

namespace Dsig.Spine.OpeningFs.Query
open Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity (Frac countP_or_le)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option exponentiation.threshold 2048

def cost : Option FieldTrial → Nat
  | none => 0
  | some _ => 1

/-- Maximum number of selected forward starts on any path. -/
def Fits (route : Route) : Strategy Output → Log → Nat → Prop
  | .done _, _, _ => True
  | .inv y k, l, a => ∀ x, Fits route (k x) ((x,y)::l) a
  | .fwd x k, l, a =>
    cost (route l x) ≤ a ∧ ∀ y, Fits route (k y) ((x,y)::l) (a - cost (route l x))

theorem fits_within (route : Route) (A : Strategy Output) (l : Log) (q a : Nat)
    (ha : A.Within q) (hle : q ≤ a) : Fits route A l a := by
  induction q generalizing A l a with
  | zero =>
    cases A with
    | done => trivial
    | inv => exact False.elim ha
    | fwd => exact False.elim ha
  | succ q ih =>
    cases A with
    | done => trivial
    | inv y k => exact fun x => ih _ _ _ (ha x) (by omega)
    | fwd x k =>
      have hc : cost (route l x) ≤ 1 := by cases route l x <;> simp [cost]
      exact ⟨by omega, fun y => ih _ _ _ (ha y) (by omega)⟩

open Classical in
noncomputable def start (r : Row) (St : StateFn) (route : Route)
    (p : S → S) (l : Log) (x : S) : Bool :=
  if Seen l false x then false else
    match route l x with
    | none => false
    | some t => flip r St t p x

noncomputable def charged (r : Row) (St : StateFn) (route : Route)
    (p pinv : S → S) : Strategy Output → Log → Bool
  | .done _, _ => false
  | .inv y k, l => charged r St route p pinv (k (pinv y)) ((pinv y,y)::l)
  | .fwd x k, l => start r St route p l x ||
    charged r St route p pinv (k (p x)) ((x,p x)::l)

private def amount (r : Row) (T : Nat) (e : Frac) :=
  e.num * allStates.length + refillCost r T * e.den

theorem adaptive_rounds (r : Row) (hb : bits r ≤ 64) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (T q a : Nat) (A : Strategy Output) (l : Log)
    (ha : A.Within q) (hl : l.length + q ≤ T) (hf : Fits route A l a) :
    let e := maxErr err (openRounds r)
    (worlds l).countP (fun σ => charged r St route (ofOrdering σ) (ofOrderingInv σ) A l) *
      (e.den * allStates.length) ≤ a * amount r T e * (worlds l).length := by
  intro e
  induction q generalizing A l a with
  | zero =>
    cases A with
    | done => simp [charged]
    | inv => exact False.elim ha
    | fwd => exact False.elim ha
  | succ q ih =>
    have tail (b : Bool) (x : S) (k : S → Strategy Output) (j : Nat)
        (hk : ∀ y, (k y).Within q)
        (hj : ∀ y, Fits route (k y) (edge b x y :: l) j) :
        (worlds l).countP (fun σ => charged r St route (ofOrdering σ) (ofOrderingInv σ)
            (k (answer b σ x)) (edge b x (answer b σ x) :: l)) * (e.den * allStates.length) ≤
          j * amount r T e * (worlds l).length := by
      apply continuations l b x
      intro y
      apply Nat.le_trans _ (ih j (k y) _ (hk y) (by rw [List.length_cons]; omega) (hj y))
      apply Nat.mul_le_mul_right
      apply List.countP_mono_left
      intro σ hσ
      have eq := (edge_iff (mem_worlds.mp hσ).1 b x y).mp ((mem_worlds.mp hσ).2 _ List.mem_cons_self)
      rw [eq]
      exact id
    cases A with
    | done => simp [charged]
    | inv x k => exact tail true x k a ha hf
    | fwd x k =>
      let now := fun σ => start r St route (ofOrdering σ) l x
      let later := fun σ => charged r St route (ofOrdering σ) (ofOrderingInv σ)
        (k (ofOrdering σ x)) ((x,ofOrdering σ x)::l)
      let c := cost (route l x)
      have first : (worlds l).countP now * (e.den * allStates.length) ≤
          c * amount r T e * (worlds l).length := by
        by_cases seen : Seen l false x
        · simp [now, start, seen]
        cases h : route l x with
        | none => simp [now, start, seen, h]
        | some t =>
          simp only [now, start, seen, ↓reduceIte, c, h, cost, Nat.one_mul]
          exact flip_count r hb St err hr T l (by omega) x seen t
      have rest := tail false x k (a-c) ha hf.2
      apply Nat.le_trans (Nat.mul_le_mul_right _ (countP_or_le (worlds l) now later))
      rw [Nat.add_mul]
      apply Nat.le_trans (Nat.add_le_add first rest)
      rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le (show c ≤ a from hf.1)]
      exact Nat.le_refl _

/-- The unconditional eager fraction, with an explicit without-replacement
term and a single round error per selected input. -/
theorem charged_bound (r : Row) (hb : bits r ≤ 64) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (T a : Nat) (A : Strategy Output)
    (ha : A.Within T) (hf : Fits route A [] a) :
    let e := maxErr err (openRounds r)
    permFrac (fun p pinv => charged r St route p pinv A [] = true) ≤
      ⟨a * (e.num * 2^1600 + refillCost r T * e.den), e.den * 2^1600,
        Nat.mul_pos e.pos (Nat.two_pow_pos _)⟩ := by
  intro e
  have h := adaptive_rounds r hb St err hr route T T a A [] ha (by simp) hf
  unfold amount at h
  rw [worlds_nil, allStates_length] at h
  have lift (xs : List World) (hp : 0 < xs.length) (f g : World → Bool)
      (same : ∀ σ, f σ = true ↔ g σ = true) (k d : Nat) (hd : 0 < d)
      (le : xs.countP g * d ≤ k * xs.length) :
      Frac.ofDiv (xs.countP f) xs.length ≤ ⟨k,d,hd⟩ := by
    rw [Frac.ofDiv, dite_eq_left hp, List.countP_congr (fun σ _ => same σ)]
    exact le
  unfold permFrac
  exact lift _ (orderings_pos allStates) _
    (fun σ => charged r St route (ofOrdering σ) (ofOrderingInv σ) A [])
    (fun _ => iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))) _ _ _ h

/-- An inverse lookup can feed a forward trial. This path has two calls
and exactly one start, including when the second query is cached. -/
theorem mixed_path (t : FieldTrial) (o : Output) (x : S) :
    let A := Strategy.inv x (fun y => .fwd y (fun _ => .done o))
    A.Within 2 ∧ Fits (fun _ _ => some t) A [] 1 ∧ ¬ Fits (fun _ _ => some t) A [] 0 := by
  dsimp only
  simp [Strategy.Within, Fits, cost]
  exact ⟨x, trivial⟩

private theorem cost_fits (a k T H N : Nat) (ha : a ≤ T) (hk : k ≤ T)
    (ht : T < H) (hN : H * H ≤ N) :
    a * (2*k*(T+k)) * H ≤ 4 * T^2 * N := by
  calc
    _ ≤ T * (2*k*(T+T)) * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)))
    _ = 4 * T^2 * (k*H) := by
      rw [← Nat.two_mul, Nat.pow_two, show 4 = 2*2 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_trans hk (Nat.le_of_lt ht))) hN)

private theorem charge_le (a m T N H : Nat) (e : Frac) (hn : 0 < N) (hh : 0 < H)
    (h : a * m * H ≤ 4 * T^2 * N) :
    (⟨a * (e.num * N + m * e.den), e.den * N, Nat.mul_pos e.pos hn⟩ : Frac) ≤
      (⟨a,1,Nat.one_pos⟩ : Frac) * e + ⟨4 * T^2,H,hh⟩ := by
  change a * (e.num * N + m * e.den) * (1 * e.den * H) ≤
    (a * e.num * H + 4 * T^2 * (1 * e.den)) * (e.den * N)
  rw [Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  · calc
      _ = a * m * H * (e.den * e.den) := by ac_rfl
      _ ≤ 4 * T^2 * N * (e.den * e.den) := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl

/-- The original public budget suffices for all selected attempts.
`B` may include verifier completion, with raw calls bounded separately
from the number of routed starts. -/
theorem charged_fsBound (r : Row) (shape : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (hr : RbrPremises r St err) (route : Route)
    (Q pre : Nat) (B : Strategy Output)
    (within : B.Within (Q + verifierCalls r + pre))
    (fit : Fits route B [] (Q + openRounds r)) :
    permFrac (fun p pinv => charged r St route p pinv B [] = true) ≤ fsBound r Q err pre := by
  let T := Q + verifierCalls r + pre
  let H := 2 ^ (8*r.target.digestBytes)
  have digits : H * H ≤ 2^1600 := by
    unfold H
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    cases r.target <;> decide
  by_cases small : T < H
  · have ha : Q + openRounds r ≤ T := by
      have hl : Dsig.Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
      unfold Row.shapeOk at shape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
      unfold T openRounds verifierCalls
      omega
    have hk : blocks r.queries ≤ T := by unfold T blocks verifierCalls; omega
    apply Frac.le_trans (charged_bound r (bits_le r shape) St err hr route T _ B within fit)
    exact charge_le _ _ _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (cost_fits _ _ _ _ _ ha hk small digits)
  · apply Frac.le_trans (b := (1 : Frac)) (by unfold permFrac; exact ofDiv_le_one _ _ List.countP_le_length)
    apply Frac.le_trans _ (Dsig.Spine.frac_le_add_right _ _)
    change 1 * H ≤ 4 * T^2 * 1
    have ht : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_of_not_lt small)
    have hsq : T ≤ T^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ ht
    omega

/-- With one earlier call and seventeen indices, the nonce and last
index use different replies and the conditional refill cost is twelve
states. This fixture only changes the row in the theorem. -/
theorem seventeen (r : Row) (s t : S) :
    let r' := { r with queries := 17 }
    refillCost r' 1 = 12 ∧
    (coin r' [s,t]).powWord = (Dsig.Emit.getLaneKs s 0).toNat ∧
    (coin r' [s,t]).qIdx[16]? =
      some ((Dsig.Emit.getLaneKs t 0).toNat % 2^bits r') := by
  dsimp only
  refine ⟨by change 2 * (17 / 17 + 1) * (1 + (17 / 17 + 1)) = 12; decide, rfl, ?_⟩
  let r' := { r with queries := 17 }
  change (((rates [s,t]).tail.take 17).map (· % 2^bits r'))[16]? = _
  rw [List.getElem?_map, List.getElem?_take_of_lt (by decide), List.getElem?_tail]
  rw [(refill_boundary s t).2.2] <;> rfl

#assert_std_axioms fits_within adaptive_rounds charged_bound mixed_path charged_fsBound seventeen
end Dsig.Spine.OpeningFs.Query
