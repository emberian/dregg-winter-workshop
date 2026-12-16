import Dsig.Piop.Core
import Dsig.ConcreteSecurity.Counting
import Dsig.Tactics.StdAxioms

/-! SmallWood+ DECS challenge replacement. Seed offsets are i+j, exactly as
in exit_smallwood.py. The uniform finite sample space enumerates tails first.
No random-oracle or independence axiom is needed for the counting theorem. -/
namespace Dsig.Crypto.SmallWood
open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.ConcreteSecurity
set_option autoImplicit false

variable {F : Type}

def tapes (S : List F) : Nat → List (List F)
  | 0 => [[]]
  | n+1 => (tapes S n).flatMap fun t => S.map (fun x => x :: t)

theorem tapes_length (S : List F) (n : Nat) : (tapes S n).length = S.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tapes, Nat.pow_succ, ← ih]
    generalize tapes S n = ts
    induction ts with
    | nil => simp
    | cons a l ih' => simp [ih', Nat.succ_mul, Nat.add_comm]

private theorem split_count (S : List F) (n k : Nat) (p q : List F → Bool)
    (split : ∀ t, S.countP (fun x => p (x :: t)) = if q t then k else 0) :
    (tapes S (n+1)).countP p = (tapes S n).countP q * k := by
  rw [tapes]
  generalize tapes S n = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, ih, List.countP_cons]
    simp only [Function.comp_def, split]
    cases q t <;> simp [Nat.add_mul, Nat.add_comm]

private theorem single [DecidableEq F] (S : List F) (nd : S.Nodup) (z : F) (mem : z ∈ S) :
    S.countP (fun x => decide (x = z)) = 1 := by
  induction S with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons]
    by_cases he : x = z
    · subst z
      rw [List.countP_eq_zero.mpr (fun y hy => by
        simp only [decide_eq_true_eq]
        exact fun e => hx (e ▸ hy))]
      simp
    · simp [he, ih ht ((List.mem_cons.mp mem).resolve_left (Ne.symm he))]

variable [LawfulField F]

def dot : List F → List F → F
  | a::u, x::s => add (mul a x) (dot u s)
  | _, _ => zero

def hankel (u : List F) : Nat → List F → List F
  | 0, _ => []
  | h+1, s => dot u s :: hankel u h s.tail

theorem skip_zero (u : List F) (h : Nat) (s : List F) :
    hankel (zero::u) h s = hankel u h s.tail := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih =>
    rw [hankel, hankel, ih]
    cases s with
    | nil => cases u <;> rfl
    | cons x xs => simp [dot, zero_mul, zero_add]

variable [DecidableEq F]

private theorem pivot (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (a : F) (ha : a ≠ zero) (u : List F) (y : List F) :
    (tapes S (u.length + y.length)).countP
      (fun t => decide (hankel (a::u) y.length t = y)) = S.length ^ u.length := by
  induction y with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, hankel, decide_true]
    exact (congrFun List.countP_true _).trans (tapes_length _ _)
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    refine (split_count S _ 1 _ (fun t => decide (hankel (a::u) y.length t = y)) ?_).trans
      (by rw [ih, Nat.mul_one])
    intro t
    simp only [hankel, dot, List.tail_cons, List.cons.injEq]
    by_cases h : hankel (a::u) y.length t = y
    · simp only [h, and_true, decide_true, ↓reduceIte]
      let z := mul (LawfulField.inv a) (sub b (dot u t))
      have hz : add (mul a z) (dot u t) = b := by
        unfold z
        rw [← mul_assoc, LawfulField.mul_inv_cancel _ ha, one_mul, sub_add_cancel]
      refine Eq.trans (List.countP_congr ?_) (single S nd z (full z))
      intro x _
      simp only [decide_eq_true_eq]
      exact ⟨fun hx => LawfulIntegralDomain.mul_left_cancel ha
        (add_right_cancel (hx.trans hz.symm)), fun he => he.symm ▸ hz⟩
    · simp [h]

/-- Exact size of every fiber, including when the vector has leading zeroes.
The target is fixed before sampling. No assumption on its coordinates. -/
theorem fiber (S : List F) (nd : S.Nodup) (full : ∀ a : F, a ∈ S)
    (u y : List F) (nz : ∃ a ∈ u, a ≠ zero) :
    (tapes S (u.length - 1 + y.length)).countP
      (fun t => decide (hankel u y.length t = y)) = S.length ^ (u.length-1) := by
  induction u with
  | nil => simp at nz
  | cons a u ih =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    by_cases h : a = zero
    · subst a
      have nz' : ∃ b ∈ u, b ≠ zero := by
        obtain ⟨b,hb,hne⟩ := nz
        exact ⟨b,(List.mem_cons.mp hb).resolve_left hne,hne⟩
      have hu : 0 < u.length := List.length_pos_of_mem nz'.choose_spec.1
      rw [show u.length + y.length = u.length-1 + y.length + 1 by omega]
      refine (split_count S _ S.length _ (fun t => decide (hankel u y.length t = y)) ?_).trans ?_
      · intro t
        simp only [skip_zero, List.tail_cons]
        by_cases ht : hankel u y.length t = y <;> simp [ht]
      · rw [ih nz', ← Nat.pow_succ, show (u.length-1).succ = u.length by omega]
    · exact pivot S nd full a h u y

#assert_std_axioms fiber tapes_length
end Dsig.Crypto.SmallWood
