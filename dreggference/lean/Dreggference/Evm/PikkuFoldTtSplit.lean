-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordRules

/-! The in-place low child v minus v times r is the reference multiplier by one minus r in the eight-lane ring. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def prodTerm (v r : Vec) (i j : Nat) :=
  get v j * get r ((i+8-j)%8) * (if j > i then pkfW32 else 1)

variable {v r : Vec} {i j : Nat}

theorem split_scalar (x y : Nat) (hx : x < pkfQ49) (hy : y < pkfQ49) :
    ((pkfQ49+x-y)%pkfQ49 + y)%pkfQ49 = x := by
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt hx]

theorem split_product (hv : Small v) (hr : Small r) (hi : i < 8) (hj : j < 8) :
    (prodTerm v (Reference.sub Reference.one r) i j + prodTerm v r i j) % pkfQ49 =
      if j = i then get v i else 0 := by
  let k := (i+8-j)%8
  have hk : k < 8 := Nat.mod_lt _ (by decide)
  have one : get Reference.one k = if j = i then 1 else 0 := by
    rw [Reference.one,tab_get _ _ _ hk]
    dsimp [k]
    split <;> split <;> first | rfl | omega
  have l := split_scalar _ _ (one_small k) (hr k)
  unfold prodTerm
  rw [Reference.sub,tab_get _ _ _ hk,← Nat.add_mul,← Nat.mul_add,Nat.mul_right_comm,
      ← Nat.mul_mod_mod,l,one]
  by_cases eq : j = i
  · subst j
    simp [Nat.mod_eq_of_lt (hv i)]
  · simp [eq]

theorem split_sum (hv : Small v) (hr : Small r) (hi : i < 8) (n : Nat) (hn : n ≤ 8) :
    (sum n (prodTerm v (Reference.sub Reference.one r) i) + sum n (prodTerm v r i))%pkfQ49 =
      if i < n then get v i else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have s (f : Nat → Nat) : sum (n+1) f = sum n f + f n := by
      simp only [sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [s,s,Nat.add_add_add_comm,Nat.add_mod,ih (by omega),split_product hv hr hi (by omega)]
    split <;> split <;> split <;> first | omega | simp [Nat.mod_eq_of_lt (hv i)]

theorem tab_ext8 {f g : Nat → Nat} (h : ∀ i, i < 8 → f i = g i) : tab 8 f = tab 8 g := by
  unfold tab
  rw [List.map_congr_left (fun i l => h i (List.mem_range.mp l))]

theorem split_low (hv : Small v) (hr : Small r) :
    Reference.sub v (Reference.mul v r) =
      Reference.mul v (Reference.sub Reference.one r) := by
  apply tab_ext8
  intro i hi
  have h := split_sum hv hr hi 8 (by decide)
  rw [ite_eq_left hi,Nat.add_mod] at h
  have alg (x y t : Nat) (hy : y < pkfQ49) (ht : t < pkfQ49)
      (eq : (y+t)%pkfQ49 = x) : (pkfQ49+x-t)%pkfQ49 = y := by
    rw [show pkfQ49 = 562949953418401 by decide] at hy ht eq ⊢
    omega
  rw [Reference.mul,tab_get _ _ _ hi]
  exact alg _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h

def ttWeight (ps : Array Vec) (s n j : Nat) :=
  (List.range n).foldl (fun v b =>
    let r := ps[4*s+b]?.getD Reference.zero
    Reference.mul v (if j.testBit b then r else Reference.sub Reference.one r)) Reference.one

theorem tt_small (ps : Array Vec) (s n j : Nat) : Small (ttWeight ps s n j) := by
  cases n with
  | zero => exact one_small
  | succ n =>
    rw [ttWeight,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact mul_small _ _

/-- Extend one equality weight by the next point. -/
theorem tt_step (ps : Array Vec) (s n j : Nat) :
    ttWeight ps s (n+1) j = Reference.mul (ttWeight ps s n j)
      (if j.testBit n then ps[4*s+n]?.getD Reference.zero
       else Reference.sub Reference.one (ps[4*s+n]?.getD Reference.zero)) := by
  unfold ttWeight
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem fold_same {α : Type} (l : List Nat) (f g : α → Nat → α)
    (x : α) (h : ∀ i, i ∈ l → ∀ y, f y i = g y i) :
    l.foldl f x = l.foldl g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,List.foldl_cons,h a List.mem_cons_self]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem tt_prior (ps : Array Vec) (s n j m : Nat) (hm : m ≤ n) :
    ttWeight ps s m (j+2^n) = ttWeight ps s m j := by
  unfold ttWeight
  apply fold_same
  intro i hi y
  have l : i < n := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hm
  have t : (j+2^n).testBit i = j.testBit i := by
    have p := congrArg (fun z : Nat => z.testBit i) (Nat.add_mod_right j (2^n))
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using p
  rw [t]

theorem tt_children (ps : Array Vec) (s n j : Nat) (hj : j < 2^n)
    (l : ps[4*s+n]?.getD Reference.zero = r) (hr : Small r) :
    let v := ttWeight ps s n j
    ttWeight ps s (n+1) j = Reference.sub v (Reference.mul v r) ∧
    ttWeight ps s (n+1) (j+2^n) = Reference.mul v r := by
  have bit : (j+2^n).testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_right _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hj]
    rfl
  dsimp only
  constructor
  · rw [tt_step,l,ite_eq_right (by rw [Nat.testBit_lt_two_pow hj];decide)]
    exact (split_low (tt_small ps s n j) hr).symm
  · rw [tt_step,tt_prior ps s n j n (by omega),ite_eq_left bit,l]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.split_low
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.tt_children
