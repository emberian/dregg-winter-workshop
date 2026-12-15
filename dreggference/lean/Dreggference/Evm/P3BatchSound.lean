-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.NativePaymentSound

/-!
Interactive soundness for the weighted child-axis reduction. The table of
two answers per row is fixed before beta and the index challenges. All
polynomial messages may depend on all those weights and earlier folds.
The endpoint function includes the answer interpolation in the residual.
-/
namespace Dreggference.Evm.P3BatchSound
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

-- Combine the answer dimension first (beta), then low to high index bits.
def collapse : List R → (List R → R) → R
  | [], f => f []
  | w::ws, f => collapse ws (fun s => add (f (zero::s)) (mul w (f (one::s))))

omit [DecidableEq R] in
theorem linear (ws : List R) (a : R) (f g : List R → R) :
    collapse ws (fun s => add (f s) (mul a (g s))) =
    add (collapse ws f) (mul a (collapse ws g)) := by
  induction ws generalizing f g with
  | nil => rfl
  | cons w ws ih =>
    simp only [collapse]
    rw [← ih]
    congr 1
    funext s
    simp only [left_distrib]
    rw [add_add_add_comm, ← mul_assoc w a, mul_comm w a, mul_assoc a w]

theorem projection_bound (S : List R) (hs : S.Nodup) (bs : List Bool)
    (f : List R → R) (bad : f (bs.map bitVal) ≠ zero) :
    Bound S bs.length bs.length (fun w => decide (collapse w f = zero)) := by
  induction bs generalizing f with
  | nil =>
    change f [] ≠ zero at bad
    simp [Bound,tuples,collapse,bad]
  | cons b bs ih =>
    let a := f (zero :: bs.map bitVal)
    let d := f (one :: bs.map bitVal)
    have nz : ∃ x ∈ ([a,d] : List R), x ≠ zero := by
      cases b
      · exact ⟨a,by simp,bad⟩
      · exact ⟨d,by simp,bad⟩
    have hp : Bound S 1 1 (fun w => decide (add a (mul (w.headD zero) d) = zero)) := by
      apply single (p := fun w => decide (add a (mul w d) = zero))
      simpa only [UniPoly.eval,UniPoly.evalCoeffs,mul_zero,add_zero] using
        schwartzZippel_roots_le_deg 1 (⟨[a,d]⟩ : UniPoly R) S hs (by exact Nat.le_refl _) nz
    rw [List.length_cons, Nat.add_comm bs.length 1]
    refine count_compose S 1 bs.length 1 bs.length _ _ hp ?_
    intro p h hb
    have len := tuples_length S 1 p h
    match p with
    | [] => contradiction
    | [w] =>
      exact ih (fun s => add (f (zero::s)) (mul w (f (one::s)))) (of_decide_eq_false hb)
    | _::_::_ => simp at len

def check : List R → (List R → R) → R → (List R → UniPoly R) → List R → Bool
  | [], f, c, _, _ => decide (f [] = c)
  | w::ws, f, c, p, rs =>
    if (p []).coeffs.length ≤ 47 ∧ add ((p []).eval zero) (mul w ((p []).eval one)) = c
    then check ws (fun s => f (rs.headD zero::s)) ((p []).eval (rs.headD zero))
      (fun s => p (rs.headD zero::s)) rs.tail
    else false

omit [DecidableEq R] in
theorem collapse_degree (ws : List R) (F : R → List R → R)
    (d : ∀ s, s.length = ws.length → Deg 46 (fun x => F x s)) :
    Deg 46 (fun x => collapse ws (F x)) := by
  induction ws generalizing F with
  | nil => exact d [] rfl
  | cons w ws ih =>
    apply ih (fun x s => add (F x (zero::s)) (mul w (F x (one::s))))
    intro s h
    exact (d (zero::s) (by simp [h])).plus ((dc w).times (d (one::s) (by simp [h])))

theorem fold_bound (S : List R) (hs : S.Nodup) (ws : List R)
    (f : List R → R) (c : R) (p : List R → UniPoly R)
    (deg : ∀ a s : List R, a.length+1+s.length = ws.length →
      Deg 46 (fun x => f (a ++ x::s))) (bad : collapse ws f ≠ c) :
    Bound S ws.length (46 * ws.length) (check ws f c p) := by
  induction ws generalizing f c p with
  | nil => simp [Bound,tuples,check,collapse] at bad ⊢; simp [bad]
  | cons w ws ih =>
    let F := fun (x : R) (s : List R) => f (x::s)
    obtain ⟨g,hg,eg⟩ := collapse_degree ws F (fun s h => deg [] s (by simp [h, Nat.add_comm]))
    by_cases h : (p []).coeffs.length ≤ 47 ∧ add ((p []).eval zero) (mul w ((p []).eval one)) = c
    · have hn : ∃ x ∈ ((p []).sub g).coeffs, x ≠ zero := by
        cases hb : ((p []).sub g).coeffs.all (fun x => decide (x = zero)) with
        | false => exact exists_ne_zero_of_all_false _ hb
        | true =>
          exfalso
          have eq : ∀ x, (p []).eval x = g.eval x := fun x => by
            apply LawfulCommRing.eq_of_sub_eq_zero
            rw [← UniPoly.eval_sub]
            exact UniPoly.evalCoeffs_eq_zero_of_all_zero x _
              (fun z hz => of_decide_eq_true (List.all_eq_true.mp hb z hz))
          apply bad
          rw [collapse,linear,← h.2,eq,eq,eg,eg]
      have hl : ((p []).sub g).coeffs.length ≤ 47 := by
        exact Nat.le_trans (UniPoly.subCoeffs_length_le _ _) (by omega)
      have first : Bound S 1 46 (fun t => decide ((p []).eval (t.headD zero) = g.eval (t.headD zero))) := by
        apply single (p := fun x => decide ((p []).eval x = g.eval x))
        simpa only [UniPoly.eval_sub,LawfulIntegralDomain.sub_eq_zero_iff] using
          schwartzZippel_roots_le_deg 46 ((p []).sub g) S hs hl hn
      rw [List.length_cons,Nat.add_comm ws.length 1,Nat.mul_add,Nat.mul_one]
      refine count_compose S 1 ws.length 46 (46*ws.length) _ _ first ?_
      intro t ht hb
      have len := tuples_length S 1 t ht
      match t with
      | [] => contradiction
      | [r] =>
        have hr : (p []).eval r ≠ g.eval r := of_decide_eq_false hb
        rw [eg] at hr
        simp only [List.singleton_append,check,ite_eq_left h,List.headD_cons,List.tail_cons]
        apply ih
        · intro a s ha
          exact deg (r::a) s (by simp only [List.length_cons] at *; omega)
        · exact Ne.symm hr
      | _::_::_ => simp at len
    · unfold Bound
      rw [List.filter_eq_nil_iff.mpr (by intro r _; simp [check,h])]
      simp

-- First coordinate chooses M (zero) or C (one), the remaining bits
-- choose an ordered child. Each residual is the actual map evaluated
-- on the interpolated input plus its interpolated claimed answer.
def residualAt (errors : List R → R) (beta : R) (s : List R) :=
  add (errors (zero::s)) (mul beta (errors (one::s)))

def accepts (layers : Nat) (errors : List R → R)
    (messages : List R → List R → UniPoly R) :=
  stage (layers+1) (fun w => check w.tail (residualAt errors (w.headD zero)) zero (messages w))

/-- Count accepting interactive transcripts for a fixed table with at
least one incorrect answer. The prover sees all initial challenges
and the prefix of fold challenges when choosing its next message. -/
theorem axis_bound (layers : Nat) (S : List R) (hs : S.Nodup) (errors : List R → R)
    (messages : List R → List R → UniPoly R)
    (bad : ∃ bs : List Bool, bs.length = layers + 1 ∧ errors (bs.map bitVal) ≠ zero)
    (degree : ∀ t : Bool, ∀ a s : List R, a.length+1+s.length = layers →
      Deg 46 (fun x => errors (bitVal t :: (a ++ x::s)))) :
    Bound S ((layers+1)+layers) ((layers+1)+46*layers) (accepts layers errors messages) := by
  obtain ⟨bs,len,wrong⟩ := bad
  have init := projection_bound S hs bs errors wrong
  rw [len] at init
  unfold accepts
  apply chain (n:=layers+1) (k:=layers) (d:=layers+1) (e:=46*layers) init
  intro p hp hb
  cases p with
  | nil => contradiction
  | cons b w =>
    have hw : w.length = layers := by simp at hp; exact hp
    have hf : collapse w (residualAt errors b) ≠ zero := of_decide_eq_false hb
    have hd : ∀ a s : List R, a.length+1+s.length = w.length →
        Deg 46 (fun x => residualAt errors b (a ++ x::s)) := by
      rw [hw]
      intro a s h
      exact (degree false a s h).plus ((dc b).times (degree true a s h))
    have h := fold_bound S hs w _ _ (messages (b::w)) hd hf
    rw [hw] at h
    exact h

end Dreggference.Evm.P3BatchSound
#print axioms Dreggference.Evm.P3BatchSound.axis_bound
