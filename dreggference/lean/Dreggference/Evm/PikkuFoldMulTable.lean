-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFieldStack

/-! The multiplier stores eight scalar limbs, four paired limbs and eleven diagonals in a contiguous scratch array. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev scratchBase : Nat := 0x1140
def atMul (i : Nat) := scratchBase + 32*i
def loadMul (i : Nat) := eMload (pushNat (atMul i))
def saveMul (i : Nat) (expr : EvmStmt) := mstore (pushNat (atMul i)) expr

def tableValue (a b : Vec) (i : Nat) :=
  if i < 8 then get a i else if i < 12 then pairB b (i-8) else diagonal a b (i-12)

structure MulTable (base : Mem) (a b : Vec) (n : Nat) (F : Mem) : Prop where
  kept : ∀ j, j < scratchBase ∨ atMul 23 ≤ j → F j = base j
  data : ∀ i, i < n → val F (atMul i) = tableValue a b i

structure Args (F : Mem) (a b : Vec) : Prop where
  a0 : reg F 32 = half a 0
  a4 : reg F 33 = half a 4
  b0 : reg F 34 = half b 0
  b4 : reg F 35 = half b 4

variable {F G H base : Mem} {a b : Vec} {cd : Bytes} {i j n : Nat}

theorem table_small (ha : Small a) (hb : Small b) (i : Nat) :
    tableValue a b i < 2^256 := by
  unfold tableValue
  split
  · exact Nat.lt_trans (ha _) (by decide)
  split
  · have bound (j : Nat) : pairB b j ≤ pkfQ49 + pkfQ49*stride :=
      Nat.add_le_add (Nat.le_of_lt (hb _)) (Nat.mul_le_mul_right _ (Nat.le_of_lt (hb _)))
    exact Nat.lt_of_le_of_lt (bound _) (by decide)
  · exact combined_lt ha hb (size_col _) _

theorem MulTable.args (t : MulTable base a b n F) (p : Args base a b) : Args F a b := by
  have eq (k : Nat) (hk : k < 48) : reg F k = reg base k :=
    val_congr fun _ _ _ => t.kept _ (.inl (by unfold scratchBase;omega))
  exact ⟨(eq _ (by decide)).trans p.a0,(eq _ (by decide)).trans p.a4,
    (eq _ (by decide)).trans p.b0,(eq _ (by decide)).trans p.b4⟩

theorem MulTable.next (h : MulTable base a b n F) (ha : Small a) (hb : Small b)
    (hn : n < 23) : MulTable base a b (n+1) (store F (atMul n) (tableValue a b n)) := by
  constructor
  · intro j hj
    unfold store
    rw [upd_apart _ _ _ (by rw [word_length]; unfold atMul at *; omega),h.kept j hj]
  · intro j hj
    unfold store
    by_cases eq : j = n
    · subst j; exact val_word _ _ (table_small ha hb _)
    · rw [val_upd_apart _ _ (word_length _) (.inl (by unfold atMul; omega))]
      exact h.data _ (by omega)

theorem MulTable.save (e : Env) (h : MulTable base a b n F) (ha : Small a) (hb : Small b)
    (hn : n < 23) {expr : EvmStmt} (p : Pushes e.ctx.calldata F expr (tableValue a b n)) :
    From e F (MulTable base a b (n+1)) (saveMul n expr) := by
  refine doneWith (exactStep (G := store F (atMul n) (tableValue a b n)) ?_) (h.next ha hb hn)
  simp only [saveMul,mstore,seqList,prun,p [],Option.bind_some,prun_pushNat]
  rw [Nat.mod_eq_of_lt (show atMul n < 2^256 by unfold atMul scratchBase;omega)]
  rfl

def loadA (i : Nat) := extract (getVar (32+i/4)) (i%4)
def loadB (j : Nat) := eOr (extract (getVar 34) j) (eShl (extract (getVar 35) j) (pushNat 128))

theorem a_input (h : Args F a b) (ha : Small a) (hi : i < 8) :
    Pushes cd F (loadA i) (tableValue a b i) := by
  rw [tableValue,ite_eq_left hi,loadA]
  by_cases lo : i < 4
  · rw [show 32+i/4 = 32 by omega,show i%4 = i by omega]
    have p : Pushes cd F (getVar 32) (half a 0) := h.a0 ▸ getAt 32 (by decide)
    simpa only [Nat.zero_add] using extract_push ha p i lo
  · rw [show 32+i/4 = 33 by omega]
    have p : Pushes cd F (getVar 33) (half a 4) := h.a4 ▸ getAt 33 (by decide)
    have q := extract_push ha p (i%4) (by omega)
    rw [show 4+i%4 = i by omega] at q
    exact q

theorem b_input (h : Args F a b) (hb : Small b) (hj : j < 4) :
    Pushes cd F (loadB j) (tableValue a b (8+j)) := by
  have p0 : Pushes cd F (getVar 34) (half b 0) := h.b0 ▸ getAt 34 (by decide)
  have p4 : Pushes cd F (getVar 35) (half b 4) := h.b4 ▸ getAt 35 (by decide)
  have q := orPush (extract_push hb p0 j hj)
    (leftPush (extract_push hb p4 j hj) 128 (by decide))
  have lt : get b j < 2^128 := Nat.lt_trans (hb _) (by decide)
  have small : get b (4+j) <<< 128 < 2^256 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (hb _))) (by decide)
  rw [Nat.mod_eq_of_lt small,Nat.zero_add,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt lt,
      Nat.add_comm,Nat.shiftLeft_eq,Nat.add_comm 4 j] at q
  rw [tableValue,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact q

def aCode := (List.range 8).map fun i => saveMul i (loadA i)
def bCode := (List.range 4).map fun i => saveMul (8+i) (loadB i)

/-- Execute an unrolled increasing sequence of stores by induction on the indices. -/
theorem table_loop (e : Env) (ha : Small a) (hb : Small b) (m n : Nat) (endAt : m+n ≤ 23)
    (fn : Nat → EvmStmt)
    (step : ∀ i, i < n → ∀ F, MulTable base a b (m+i) F →
      Pushes e.ctx.calldata F (fn i) (tableValue a b (m+i)))
    (pos : 0 < n) :
    Exec e (MulTable base a b m) (MulTable base a b (m+n))
      (seqList ((List.range n).map fun i => saveMul (m+i) (fn i))) := by
  suffices aux : ∀ i l, i+l = n → 0 < l →
      Exec e (MulTable base a b (m+i)) (MulTable base a b (m+n))
        (seqList ((List.range' i l).map fun t => saveMul (m+t) (fn t))) by
    rw [List.range_eq_range']
    exact aux 0 n (by omega) pos
  intro i l
  induction l generalizing i with
  | zero => intros; omega
  | succ l ih =>
    intro h _
    rw [List.range'_succ,List.map_cons]
    have one : Exec e (MulTable base a b (m+i)) (MulTable base a b (m+i+1))
        (saveMul (m+i) (fn i)) :=
      C80.start fun f p => p.save e ha hb (by omega) (step i (by omega) f p)
    cases l with
    | zero =>
      rw [show m+n = m+i+1 by omega]
      exact one
    | succ l =>
      have rest := ih (i+1) (by omega) (by omega)
      rw [← Nat.add_assoc m i 1] at rest
      rw [List.range'_succ,List.map_cons] at rest ⊢
      exact hoare_cons one rest

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.a_input
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.b_input
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.table_loop
