-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDftMatrix

/-! Lift the per-basis coefficient identities to arbitrary input lanes by linearity modulo q. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def lin (v c : Nat → Nat) (n : Nat) := (sum n (fun q => v q * c q)) % pkfQ49
def dft (d : Bool) (v : Nat → Nat) (s k : Nat) := lin v (matrix d s k) 16

theorem lin_step (v c : Nat → Nat) (n : Nat) :
    lin v c (n+1) = (lin v c n + v n * c n)%pkfQ49 := by
  unfold lin sum
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.mod_add_mod]

theorem lin_congr (v c f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → c j = f j) :
    lin v c n = lin v f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lin_step,lin_step,ih (fun _ l => h _ (by omega)),h _ (by omega)]

theorem lin_lt (v c : Nat → Nat) (n : Nat) : lin v c n < pkfQ49 := Nat.mod_lt _ (by decide)

private theorem distributive (l m x a b r : Nat) :
    ((l + m*r)%pkfQ49 + x*((a + b*r)%pkfQ49))%pkfQ49 =
      ((l+x*a)%pkfQ49 + (m+x*b)%pkfQ49*r)%pkfQ49 := by
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_mod (l + m*r), Nat.mul_mod_mod,
    ← Nat.add_mod,Nat.add_mod (l+x*a),Nat.mod_mul_mod,← Nat.add_mod,Nat.mul_add x,Nat.add_mul m]
  congr 1
  ac_rfl

theorem lin_add_mul (v c f g : Nat → Nat) (r n : Nat)
    (h : ∀ j, j < n → c j = (f j + g j*r)%pkfQ49) :
    lin v c n = (lin v f n + lin v g n*r)%pkfQ49 := by
  induction n with
  | zero => simp [lin,sum]
  | succ n ih =>
    rw [lin_step,lin_step v f,lin_step v g,h n (by omega),ih (fun _ l => h _ (by omega))]
    exact distributive _ _ _ _ _ _

theorem lin_scale (v c : Nat → Nat) (r n : Nat) :
    lin v (fun i => (c i*r)%pkfQ49) n = (lin v c n*r)%pkfQ49 := by
  have zero : lin v (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [lin_step,ih];simp
  simpa only [zero,Nat.zero_add] using
    lin_add_mul v (fun i => (c i*r)%pkfQ49) (fun _ => 0) c r n (fun _ _ => by rw [Nat.zero_add])

theorem butterfly (d : Bool) (v : Nat → Nat) {s i : Nat} (hs : s < 4) (hi : i < 8) :
    let r := twiddle d s (i%2^s)
    let a := firstLane s i
    let b := secondLane s i
    let t := dft d v s b * r % pkfQ49
    dft d v (s+1) a = (dft d v s a + t)%pkfQ49 ∧
    dft d v (s+1) b = (dft d v s a + pkfQ49 - t)%pkfQ49 := by
  let a := firstLane s i
  let b := secondLane s i
  let r := twiddle d s (i%2^s)
  have f := lin_add_mul v (matrix d (s+1) a) (matrix d s a) (matrix d s b) r 16
    (fun j hj => (stages d s hs ⟨i,hi⟩ ⟨j,hj⟩).1)
  have g := lin_add_mul v (matrix d s a) (matrix d (s+1) b) (matrix d s b) r 16
    (fun j hj => (stages d s hs ⟨i,hi⟩ ⟨j,hj⟩).2)
  have alg (x y z : Nat) (hy : y < pkfQ49) (eq : x = (y+z)%pkfQ49) :
      y = (x+pkfQ49-z%pkfQ49)%pkfQ49 := by rw [show pkfQ49 = 562949953418401 by decide] at hy eq ⊢;omega
  exact ⟨f.trans (Nat.add_mod_mod _ _ _).symm, alg _ _ _ (lin_lt _ _ _) g⟩

private theorem delta (v : Nat → Nat) (q c n : Nat) :
    lin v (fun j => if j = q then c else 0) n =
      if q < n then (v q*c)%pkfQ49 else 0 := by
  induction n with
  | zero => simp [lin,sum]
  | succ n ih =>
    rw [lin_step,ih]
    by_cases eq : n = q
    · subst n; simp
    · rw [ite_eq_right eq,Nat.mul_zero,Nat.add_zero]
      by_cases h : q < n
      · rw [ite_eq_left h,ite_eq_left (by omega),Nat.mod_mod]
      · rw [ite_eq_right h,ite_eq_right (by omega),Nat.zero_mod]

theorem dft_initial (d : Bool) (v : Nat → Nat) {q : Nat} (hq : q < 16) :
    dft d v 0 (rev4 q) = v q * power d q % pkfQ49 := by
  refine (lin_congr v _ (fun j => if j = q then power d q else 0) 16 ?_).trans
    ((delta v q (power d q) 16).trans (ite_eq_left hq))
  intro i hi
  have eq : rev4 i = rev4 q ↔ i=q := by
    refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
    have l : rev4 (rev4 i) = i := rev_involutive ⟨i,hi⟩
    have r : rev4 (rev4 q) = q := rev_involutive ⟨q,hq⟩
    rw [h,r] at l
    exact l.symm
  simp only [matrix,Nat.pow_zero,Nat.div_one,Nat.mod_one,eq,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  split
  · subst i
    cases d
    · simp only [unit,power,Bool.false_eq_true,ite_false,Nat.mul_one,root,Nat.mod_mod]
    · simp only [unit,power,ite_true,Nat.mul_comm pkfInv16]
  · rfl

theorem dft_final (d : Bool) (v : Nat → Nat) {k : Nat} (hk : k < 16) :
    dft d v 4 k = (lin v (fun q => root d ((2*k+1)*q)) 16 * unit d) % pkfQ49 := by
  refine (lin_congr v _ _ _ ?_).trans (lin_scale v (fun q => root d ((2*k+1)*q)) _ _)
  intro q _
  have l : rev4 q < 2^4 := Nat.mod_lt _ (by decide)
  rw [matrix,Nat.div_eq_of_lt l,Nat.div_eq_of_lt (show k < 2^4 from hk),
      ite_eq_left rfl,Nat.mod_eq_of_lt (show k < 2^4 from hk)]
  change root d (q + 2*k*(q/1*1)) * unit d % pkfQ49 = _
  rw [Nat.div_one,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.butterfly
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dft_initial
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dft_final
