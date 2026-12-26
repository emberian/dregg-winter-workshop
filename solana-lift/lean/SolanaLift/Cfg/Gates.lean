-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms

/-! Two static regions for the short conditional return
`jne r2, 0, +1 / mov r0, 1 / exit`. Both arms share the same SLBC.
A disabled lane has a zero input enable and a zero word in every column. -/
namespace SolanaLift.Cfg
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false
abbrev W := BitVec 64
abbrev Lane := Nat → W

namespace Branch

/-- Columns 0..18 are the continuation. Column 19 is twice the enable,
20 is remaining CU. 28 is the broadcast enable, 29 is zero. -/
def common : List SlabAndRow :=
  [⟨.word 0, .const 1, .word 0⟩, .eqLin (.word 29) .zero, addCarryRow 0 28 29] ++
  addNoOverflowRows 0 0 19 ++
  (List.range 30).map fun i => ⟨(SlabLin.word 28).not, .word i, .zero⟩

def setConst (i : Nat) (x : W) : SlabAndRow := ⟨.word 28, .const x, .word i⟩

/-- The test uses a complementary pair of bits z,n. The non-wrapping
sum n + remainder = r2 excludes n=1 when r2=0. The mask -z excludes
z=1 when r2 is nonzero. -/
def testRows : List SlabAndRow :=
  [.eqLin (.word 1) .zero, .eqLin (.word 5) .zero, .eqLin (.word 8) .zero,
   addCarryRow 21 24 29, ⟨.word 10, .word 24, .zero⟩] ++
  addNoOverflowRows 21 22 0 ++ addNoOverflowRows 22 23 10 ++
  addNoOverflowRows 0 21 25 ++ addNoOverflowRows 25 20 7

def diamond (a b : W) : SlabCircuit :=
  {numWords := 30, pubIoWords := [], andRows :=
    testRows ++ (common ++ [setConst 26 a, setConst 27 b])}

def ret (c : W) : SlabCircuit :=
  {numWords := 30, pubIoWords := [], andRows :=
    addNoOverflowRows 0 20 7 ++
      [.eqLin (.word 1) (.word 0), .eqLin (.word 5) (.word 19), setConst 26 c] ++ common}

def input : List Nat := List.range 19
def middle : List Nat := [0,0,2,3,4,19,6,20,21,9,10,11,12,13,14,15,16,17,18]
def terminal : List Nat := [29,19,2,3,4,5,6,20,8,9,10,11,12,13,14,15,16,17,18]

def valid (c : SlabCircuit) (ws : Array W) : Bool :=
  ws.size == c.numWords && c.mulRows.isEmpty && c.allShoutReads.isEmpty && c.pubIoWords.isEmpty &&
  c.allAndRows.all fun r =>
    let w := fun i => ws.getD i 0
    (r.a.eval w &&& r.b.eval w) == r.c.eval w

theorem valid_sound {c : SlabCircuit} {ws : Array W} (h : valid c ws = true) :
    c.Sat [] (fun i => ws.getD i 0) := by
  simp only [valid, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_,hm⟩,hr⟩,hp⟩,ha⟩ := h
  rw [sat_iff_pubIo]
  refine ⟨by simp [hp], fun r h => ?_, by simp [hm], by simp [hr]⟩
  rw [SlabAndRow.Sat, ha r h, BitVec.xor_self]

theorem diamond_sound {a b : W} {w : Lane} (h : (diamond a b).Sat [] w) (en : w 0 = 1) :
    w 21 = (if w 10 = 0 then 1 else 0) ∧
    1 + (w 21).toNat + (w 20).toNat = (w 7).toNat := by
  have hall : ∀ r ∈ testRows, r.Sat w :=
    fun r hr => h.2.2.1 r (by simp [SlabCircuit.allAndRows, diamond, hr])
  simp only [testRows, forall_mem_append', forall_mem_cons',
    addNoOverflowRows_sat_iff] at hall
  obtain ⟨⟨⟨⟨⟨_,_,_,hc,hm,_⟩,hz⟩,hx⟩,hcst⟩,hcu⟩ := hall
  have zero : w 29 = 0#64 := by
    have h0 : (SlabAndRow.eqLin (.word 29) .zero).Sat w :=
      h.2.2.1 _ (by simp [diamond, SlabCircuit.allAndRows, common])
    simpa only [eqLin_sat_iff, eval_word, eval_zero] using h0
  have hneg := carryEq_sum ((addCarryRow_sat_iff ..).mp hc)
  rw [zero] at hneg
  rw [en] at hz hcst
  simp at hz hcst
  refine ⟨?_, by omega⟩
  by_cases hzero : w 10 = 0
  · rw [ite_eq_left hzero]
    rw [hzero] at hx
    apply BitVec.eq_of_toNat_eq
    simp at hx ⊢
    omega
  · rw [ite_eq_right hzero]
    apply Classical.byContradiction
    intro hn
    have hp : (w 21).toNat ≠ 0 := fun e => hn (BitVec.eq_of_toNat_eq e)
    have hone : w 21 = 1 := by apply BitVec.eq_of_toNat_eq; simp; omega
    have hallones : w 24 = BitVec.allOnes 64 := by
      rw [hone] at hneg
      have e := congrArg (fun x : W => x - 1) hneg
      simp only [BitVec.add_comm 1, BitVec.add_sub_cancel] at e
      exact e.symm
    simp only [SlabAndRow.Sat, eval_word, eval_zero, hallones, BitVec.and_allOnes, BitVec.xor_zero] at hm
    exact hzero hm

theorem ret_sound {c : W} {w : Lane} (h : (ret c).Sat [] w) (en : w 0 = 1) :
    1 + (w 20).toNat = (w 7).toNat := by
  have ha : ∀ r ∈ addNoOverflowRows 0 20 7, r.Sat w :=
    fun r hr => h.2.2.1 r (by simp [SlabCircuit.allAndRows, ret, hr])
  simpa [en] using addNoOverflowRows_sound ha

#assert_std_axioms valid_sound diamond_sound ret_sound
end Branch
end SolanaLift.Cfg
