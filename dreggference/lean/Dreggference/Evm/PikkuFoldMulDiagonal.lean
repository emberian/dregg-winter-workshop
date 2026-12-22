-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldMulTable

/-! The eleven paired diagonals of function 5, with unsigned-word bounds on every intermediate product and sum. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F base : Mem} {a b : Vec} {k n : Nat} {cd : Bytes}

def multiplyTerm (k j : Nat) := eMul (loadMul (k-j)) (loadMul (8+j))
def mulExpr (k : Nat) :=
  let l := (column k).map (multiplyTerm k)
  (l.drop 1).foldl eAdd (l.headD (pushNat 0))
def mulCode := (List.range 11).map fun k => saveMul (12+k) (mulExpr k)

theorem MulTable.load (h : MulTable base a b n F) {j : Nat} (hj : j < n) (hn : n ≤ 23) :
    Pushes cd F (loadMul j) (tableValue a b j) := by
  rw [← h.data j hj]
  exact readAt _ (by unfold atMul scratchBase;omega)

theorem mul_term (h : MulTable base a b (12+k) F) (hk : k < 11) (j : Nat) (hj : j ∈ column k) :
    Pushes cd F (multiplyTerm k j) (wmul (get a (k-j)) (pairB b j)) := by
  simp only [column,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hj
  have x := h.load (cd := cd) (j := k-j) (by omega) (by omega)
  have y := h.load (cd := cd) (j := 8+j) (by omega) (by omega)
  rw [tableValue,ite_eq_left (by omega)] at x
  rw [tableValue,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left] at y
  exact product x y

private theorem c_nil (a b : Vec) (t : Nat) : combined [] a b t = 0 := by
  simp only [combined,dot,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.add_zero]

theorem sum_terms (ha : Small a) (hb : Small b) (l : List Nat) (hl : l.length ≤ 4)
    (t : Nat) (terms : ∀ j ∈ l, Pushes cd F (multiplyTerm t j) (wmul (get a (t-j)) (pairB b j))) :
    let exprs := l.map (multiplyTerm t)
    Pushes cd F ((exprs.drop 1).foldl eAdd (exprs.headD (pushNat 0))) (combined l a b t) := by
  have term (j : Nat) (hj : j ∈ l) :
      Pushes cd F (multiplyTerm t j) (get a (t-j) * pairB b j) := by
    have bound := combined_lt ha hb (l := [j]) (by decide : 1 ≤ 4) t
    have eq := combined_step a b [] j t
    simp only [List.nil_append,c_nil,Nat.zero_add] at eq
    rw [eq] at bound
    rw [← wmul_small bound]
    exact terms j hj
  have go (pre tail : List Nat) (eq : pre ++ tail = l) (init : EvmStmt)
      (h : Pushes cd F init (combined pre a b t)) :
      Pushes cd F ((tail.map (multiplyTerm t)).foldl eAdd init) (combined l a b t) := by
    induction tail generalizing pre init with
    | nil => rw [List.append_nil] at eq; subst pre; exact h
    | cons j tail ih =>
      have join : (pre ++ [j]) ++ tail = l := by simpa [List.append_assoc] using eq
      have short : (pre ++ [j]).length ≤ 4 := by
        rw [← join,List.length_append] at hl;omega
      have small := combined_lt ha hb short t
      rw [combined_step] at small
      rw [List.map_cons,List.foldl_cons]
      apply ih _ join
      rw [combined_step,← wadd_small small]
      exact h.add (term j (by rw [← eq]; simp))
  cases l with
  | nil => rw [c_nil]; exact constPush 0 (by decide)
  | cons j tail =>
    dsimp only [List.map_cons,List.drop_succ_cons,List.drop_zero,List.headD_cons]
    apply go [j] tail rfl
    have eq := combined_step a b [] j t
    simp only [List.nil_append,c_nil,Nat.zero_add] at eq
    rw [eq];exact term j List.mem_cons_self

theorem mul_expr (h : MulTable base a b (12+k) F) (ha : Small a) (hb : Small b)
    (hk : k < 11) : Pushes cd F (mulExpr k) (tableValue a b (12+k)) := by
  rw [tableValue,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  exact sum_terms ha hb (column k) (size_col _) k (mul_term h hk)

theorem col_run (e : Env) (ha : Small a) (hb : Small b) :
    Exec e (MulTable base a b 12) (MulTable base a b 23) (seqList mulCode) :=
  table_loop e ha hb 12 11 (by decide) mulExpr (fun _ h _ t => mul_expr t ha hb h) (by decide)

theorem ab_run (e : Env) (ha : Small a) (hb : Small b) (p : Args F a b) :
    From e F (MulTable F a b 12) (seqList (aCode ++ bCode)) := by
  have left : Exec e (MulTable F a b 0) (MulTable F a b 8) (seqList aCode) := by
    have h := table_loop (base := F) e ha hb 0 8 (by decide) loadA
      (fun i hi g t => by
        rw [Nat.zero_add]
        exact a_input (t.args p) ha hi) (by decide)
    simpa only [aCode,Nat.zero_add] using h
  have right : Exec e (MulTable F a b 8) (MulTable F a b 12) (seqList bCode) :=
    table_loop e ha hb 8 4 (by decide) loadB (fun _ hj _ t => b_input (t.args p) hb hj) (by decide)
  exact enter ⟨fun _ _ => rfl,fun _ h => by omega⟩
    (chain (xs := aCode) (y := bCode.head (by decide)) (ys := bCode.tail) left right)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.sum_terms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.col_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.ab_run
