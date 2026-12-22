-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldMulDiagonal

/-! Unpack the low and high diagonal halves and reduce the two output words. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {F G H base : Mem} {a b : Vec} {k i : Nat}

def lowD (i : Nat) := eAnd (loadMul (12+i)) (pushNat (2^128-1))
def highD (i : Nat) := eShr (loadMul (12+i)) (pushNat 128)
def coefficient (i : Nat) :=
  if i < 4 then lowD i else if i < 11 then eAdd (lowD i) (highD (i-4)) else highD (i-4)
def reduced (i : Nat) :=
  let v := if i == 7 then coefficient i else eAdd (coefficient i) (eMul (coefficient (i+8)) (pushNat pkfW32))
  eMod v (pushNat pkfQ49)
def outputExpr (i : Nat) :=
  ePack4 (reduced i) (reduced (i+1)) (reduced (i+2)) (reduced (i+3))
def outputCode := [setVar 46 (outputExpr 0),setVar 47 (outputExpr 4)]

def Diags (F : Mem) (a b : Vec) := ∀ j, j < 11 → val F (atMul (12+j)) = diagonal a b j

theorem table_diags (t : MulTable base a b 23 F) : Diags F a b := by
  intro j hj
  rw [t.data _ (by omega),tableValue,ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

theorem diag_expr (t : Diags F a b) (hk : k < 11) :
    Pushes cd F (loadMul (12+k)) (diagonal a b k) := by
  rw [← t k hk]
  exact readAt _ (by unfold atMul scratchBase; omega)

theorem coeff_push (t : Diags F a b) (ha : Small a) (hb : Small b)
    (hi : i < 15) : Pushes cd F (coefficient i) (coeff a b i) := by
  have l (k : Nat) (hk : k < 11) : Pushes cd F (lowD k) (dot (column k) a b k 0) := by
    rw [← (split_diagonal ha hb k).1]
    exact andPush (diag_expr t hk) (constPush _ (by decide))
  have u (k : Nat) (hk : k < 11) : Pushes cd F (highD k) (dot (column k) a b k 4) := by
    rw [← (split_diagonal ha hb k).2]
    exact rightPush (diag_expr t hk) 128 (by decide)
  dsimp only [coefficient,coeff]
  split
  · exact l i (by omega)
  split
  · have bound (j m : Nat) : dot (column j) a b j m < 2^100 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (dot_bound ha hb _ _ _) (Nat.mul_le_mul_right _ (size_col j)))
        pkf_mul_bounds.1
    have := bound i 0
    have := bound (i-4) 4
    rw [← wadd_small (show dot (column i) a b i 0 + dot (column (i-4)) a b (i-4) 4 < 2^256 by omega)]
    exact (l i (by omega)).add (u _ (by omega))
  · exact u _ (by omega)

theorem reduced_push (t : Diags F a b) (ha : Small a) (hb : Small b)
    (hi : i < 8) : Pushes cd F (reduced i) (get (Reference.mul a b) i) := by
  rw [← coeff_eq a b i hi, ← degree_reduction ha hb]
  dsimp only [reduced]
  apply modPush
  have l := coeff_push (cd := cd) t ha hb (i := i) (by omega)
  split
  · exact l
  · rename_i ne
    have h7 : i ≠ 7 := by simpa using ne
    exact l.add (product (coeff_push t ha hb (by omega)) (constPush _ (by decide)))

theorem out_push (t : Diags F a b) (ha : Small a) (hb : Small b) (hi : i+4 ≤ 8) :
    Pushes cd F (outputExpr i) (half (Reference.mul a b) i) :=
  pack_push (mul_small _ _) i (reduced_push t ha hb (by omega)) (reduced_push t ha hb (by omega))
    (reduced_push t ha hb (by omega)) (reduced_push t ha hb (by omega))

def MulFrame (F G : Mem) := ∀ j, j < 32*32 ∨ 0x600 ≤ j ∧ j < scratchBase ∨ atMul 23 ≤ j → G j = F j

theorem finish_mul (e : Env) (ha : Small a) (hb : Small b) (t : MulTable base a b 23 F) :
    From e F (fun g => MulFrame base g ∧ (reg g 46,reg g 47) = packK (Reference.mul a b))
      (seqList outputCode) := by
  let v := Reference.mul a b
  let A := put F 46 (half v 0)
  have d := table_diags t
  have e' : Diags A a b := by
    intro j hj
    unfold A put
    rw [val_upd_apart _ _ (word_length _) (.inr (by unfold atMul scratchBase; omega)),d j hj]
  refine hoare_seq (assign e F (by decide) _ (out_push d ha hb (by decide : 0+4 ≤ 8) [])) ?_
  refine doneWith (assign e A (by decide) _ (out_push e' ha hb (by decide : 4+4 ≤ 8) [])) ?_
  constructor
  · intro j hj
    have r : j < 32*32 ∨ 0x600 ≤ j := by unfold atMul scratchBase at hj;omega
    unfold A put
    rw [upd_apart _ _ _ (by rw [word_length];omega),upd_apart _ _ _ (by rw [word_length];omega),
      t.kept _ (by unfold scratchBase at *; omega)]
  · exact Prod.ext ((other _ _ (by decide)).trans (same _ _ (pack_lt (mul_small a b) 0)))
      (same _ _ (pack_lt (mul_small a b) 4))

theorem mul_body (e : Env) (ha : Small a) (hb : Small b) (p : Args F a b) :
    From e F (fun g => MulFrame F g ∧ (reg g 46,reg g 47) = packK (Reference.mul a b))
      pkfFnMulK8.body := by
  change From e F _ (seqList ((aCode ++ bCode) ++ (mulCode ++ outputCode)))
  refine chain (xs := aCode ++ bCode) (y := mulCode.head (by decide))
    (ys := mulCode.tail ++ outputCode) (ab_run e ha hb p) ?_
  refine chain (xs := mulCode) (y := setVar 46 (outputExpr 0)) (ys := [setVar 47 (outputExpr 4)])
    (col_run e ha hb) ?_
  exact C80.start (fun _ t => finish_mul e ha hb t)

theorem mul_call (e : Env) (hr : 5 < e.rank) (ha : Small a) (hb : Small b) (p : Args F a b) :
    From e F (fun g => MulFrame F g ∧ (reg g 46,reg g 47) = packK (Reference.mul a b))
      (.callFn 5) :=
  invoke e (fn := pkfFnMulK8) hr rfl fun _ => mul_body _ ha hb p

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.coeff_push
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mul_body
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mul_call
