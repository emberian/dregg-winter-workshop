-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldReduceSum

/-! Accumulate unnormalized packed sums for both signed selectors and Rademacher rows, then normalize once. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def rawSum (n : Nat) (f : Nat → Nat → Nat) (j : Nat) := sum n (fun i => f i j)
def rawPack (v : Nat → Nat) (i : Nat) := swarPack4 (v i) (v (i+1)) (v (i+2)) (v (i+3))
def rawRows (n : Nat) (f : Nat → Nat → Nat) (i : Nat) := rawPack (rawSum n f) i

variable {f : Nat → Nat → Nat} {n i : Nat} {v : Nat → Vec}

theorem raw_step (f : Nat → Nat → Nat) (n j : Nat) :
    rawSum (n+1) f j = rawSum n f j + f n j := by
  simp only [rawSum,sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem raw_limit (f : Nat → Nat → Nat) (n j : Nat)
    (h : ∀ k, k < n → f k j < pkfQ49) : rawSum n f j ≤ n*(pkfQ49-1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [raw_step,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun k l => h k (by omega))) (by have := h n (by omega);omega)

theorem raw_lt (hn : n ≤ 32) (h : ∀ k, k < n → ∀ j, f k j < pkfQ49) (j : Nat) :
    rawSum n f j < 32*pkfQ49 :=
  Nat.lt_of_le_of_lt (raw_limit f n j (fun k l => h k l j))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide))

theorem raw_fit (hn : n ≤ 32) (h : ∀ k, k < n → ∀ j, f k j < pkfQ49) (j : Nat) :
    rawRows n f j < 2^256 :=
  wide_bound (raw_lt hn h j) (raw_lt hn h _) (raw_lt hn h _) (raw_lt hn h _)

theorem raw_add (hn : n < 32) (h : ∀ k, k ≤ n → ∀ j, f k j < pkfQ49) (j : Nat) :
    wadd (rawRows n f j) (rawPack (f n) j) = rawRows (n+1) f j := by
  have t : rawRows n f j + rawPack (f n) j = rawRows (n+1) f j := by
    unfold rawRows rawPack
    rw [swarPack4_add,raw_step,raw_step f n (j+1),raw_step f n (j+2),raw_step f n (j+3)]
  rw [wadd,t,Nat.mod_eq_of_lt (raw_fit (show n+1 ≤ 32 by omega)
    (fun k l => h k (by omega)) j)]

theorem raw_double (hn : n ≤ 16) (h : ∀ k, k < n → ∀ j, f k j < pkfQ49) (j : Nat) :
    rawSum n f j * 2 < 32*pkfQ49 := by
  have t := Nat.le_trans (raw_limit f n j (fun k l => h k l j))
    (Nat.mul_le_mul_right _ hn)
  rw [show pkfQ49 = 562949953418401 by decide] at t ⊢
  omega

theorem raw_sumK (n : Nat) (v : Nat → Vec) (hi : i < 8) :
    get (sumK n v) i = rawSum n (fun k => get (v k)) i % pkfQ49 := by
  induction n with
  | zero =>
    change get Reference.zero i = 0
    exact tab_get 8 i _ hi
  | succ n ih =>
    rw [sum_step,Reference.add,tab_get _ _ _ hi,ih,Nat.mod_add_mod,raw_step]

theorem raw_doubled (n : Nat) (v : Nat → Vec) (hi : i < 8) :
    get (Reference.add (sumK n v) (sumK n v)) i =
      rawSum n (fun k => get (v k)) i * 2 % pkfQ49 := by
  rw [Reference.add,tab_get _ _ _ hi,raw_sumK n v hi,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_two]

theorem raw_doubled_call (e : Env) (hr : 3 < e.rank) (hn : n ≤ 16)
    (h : ∀ k, k < n → Small (v k)) (hi : i+4 ≤ 8)
    {F : Mem} {expr : EvmStmt} (p : Pushes e.ctx.calldata F expr
      (rawRows n (fun k => get (v k)) i)) :
    From e F (fun G => AddFrame F G ∧
      reg G 43 = half (Reference.add (sumK n v) (sumK n v)) i)
      (reduceOp (eShl expr (pushNat 1))) := by
  let g := fun k => get (v k)
  have l (j : Nat) : rawSum n g j * 2 < 32*pkfQ49 := raw_double hn h j
  have t := wide_bound (l i) (l (i+1)) (l (i+2)) (l (i+3))
  have z := leftPush p 1 (by decide)
  rw [Nat.shiftLeft_eq,Nat.pow_one,rawRows,rawPack,wide_mul,Nat.mod_eq_of_lt t] at z
  refine hoare_weaken (fun _ x => x) (imply ?_) (fun _ x => x)
    (reduce_call e hr (l i) (l (i+1)) (l (i+2)) (l (i+3)) z)
  rintro G ⟨k,u⟩
  refine ⟨k,?_⟩
  rw [half,raw_doubled _ _ (by omega),raw_doubled _ _ (by omega),
    raw_doubled _ _ (by omega),raw_doubled _ _ (by omega)]
  exact u

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.raw_add
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.raw_doubled_call
