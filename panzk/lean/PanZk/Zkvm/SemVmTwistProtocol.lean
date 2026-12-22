-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmTwist
import Dsig.Piop.TwistSharedLanes
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTwistProtocol` — the Twist argument on a region's table gives `TwistFact`

`SemVmTwist.TwistFact` says the cells of a port, lane after lane, read one memory from zero. The
one-address Twist verifier (`Dsig.Piop.Twist.Shared.twist_shared_sound`) certifies `SInst.Good` of
the columns it runs on. This module joins the two.

* `tableInst`: the argument's columns, read off the region's own lane table. Cycle `j` is cell
  `j % 2 ^ sv` of lane `j / 2 ^ sv`; a row is the bits of the cell's increment word and then of its
  indicator word (`ν = 0`, so digit `i`'s stored indicators start at `64 + Σ_(i' < i) (2 ^ w_i' - 1)`);
  the read lanes are the bits of the read word; the address bits are the low `logK` bits of the
  gated address word and, above them, its bit 63.
* `tableInst_ops`: on good columns the argument's accesses are the cells' cycles (`cellOp`). The key
  is where the link clause is used: the digits' base and `tkey` have the same bits below `2 ^ κ`.
* `twistFact_of_good`, `twistFact_of_protocol`: `TwistFact` from good columns, and from the count of
  challenge tuples on which the verifier accepts and its output claims hold.
* `demo_good`, `stale_not_good`: a two-lane table that writes a word and reads it back has good
  columns; the same table with the second read returning zero does not. -/

namespace PanZk.Zkvm.SemVmTwistProtocol

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmTwist
open Dsig.Piop.MemTwist (TOp Reads)
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared
open Dsig.BinField
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. The columns -/

/-- The cell of cycle `j`: slot `j % 2 ^ sv` of the block. -/
def cellAt (sv : Nat) (cells : List Nat) (j : Nat) : Nat := cells.getD (j % 2 ^ sv) 0

/-- The lane of cycle `j`: row `j / 2 ^ sv` of the table. -/
def laneAt (sv : Nat) (ws : List (Nat → BitVec 64)) (j : Nat) : Nat → BitVec 64 :=
  ws.getD (j / 2 ^ sv) (fun _ => 0#64)

/-- Entry `e` of a cell's row: the increment word's bits, then the indicator word's. -/
def rowBit (w : Nat → BitVec 64) (cell e : Nat) : Bool :=
  if e < 64 then (w (twInc cell)).getLsbD e else (w (twOh cell)).getLsbD (e - 64)

/-- Bit `b` of a cell's Twist address: a low bit of the gated address word, or its null flag. -/
def addrBit (k : Nat) (w : Nat → BitVec 64) (cell b : Nat) : Bool :=
  if b < k then (w (twT cell)).getLsbD b else (w (twT cell)).getLsbD 63

/-- **The instance the argument runs on** for port `P`: `2 ^ sv` cells a lane, `2 ^ lv` lanes. -/
def tableInst (F : ChallengeField) (P : TwistPort) (sv lv : Nat) (cells : List Nat)
    (ws : List (Nat → BitVec 64)) : SInst F.E where
  cs := P.digits
  τ := sv + lv
  ν := 0
  rv := 7
  init := fun _ => zero
  lw := lwF F
  Rw := fun x => bitVal (rowBit (laneAt sv ws (x / 128)) (cellAt sv cells (x / 128)) (x % 128))
  Rv := fun x => bitVal ((laneAt sv ws (x / 64) (twRv (cellAt sv cells (x / 64)))).getLsbD (x % 64))
  RaBit := fun b j => bitVal (addrBit P.logK (laneAt sv ws j) (cellAt sv cells j) b)

/-- **The shape of a port's table**: at least one digit, each at least two bits wide, the stored
indicators in one word, `2 ^ sv` cells a lane and `2 ^ lv` lanes. -/
structure Shape (P : TwistPort) (sv lv : Nat) (cells : List Nat) (ws : List (Nat → BitVec 64)) : Prop where
  digits_ne : P.digits ≠ []
  digit_two : ∀ w ∈ P.digits, 2 ≤ w
  stored : (P.digits.map (fun w => 2 ^ w - 1)).sum ≤ 64
  cells_len : cells.length = 2 ^ sv
  lanes_len : ws.length = 2 ^ lv

/-! ## 2. Words, digits and lists -/

theorem bitVal_01 {R : Type} [LawfulCommRing R] (c : Bool) : (bitVal c : R) = zero ∨ (bitVal c : R) = one := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem decide_bitVal {R : Type} [LawfulCommRing R] [DecidableEq R] (hne : (one : R) ≠ zero) (c : Bool) :
    decide ((bitVal c : R) = one) = c := by
  cases c
  · exact decide_eq_false (Ne.symm hne)
  · exact decide_eq_true rfl

/-- A word is the word of its bits. -/
theorem bvOf_word {R : Type} [LawfulCommRing R] [DecidableEq R] (hne : (one : R) ≠ zero) (g : Nat → R)
    (b : BitVec 64) (h : ∀ u, u < 64 → g u = bitVal (b.getLsbD u)) :
    bvOf (fun u => decide (g u = one)) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro u hu
  rw [getLsbD_bvOf _ u hu, h u hu, decide_bitVal hne]

theorem bitVal_inj {R : Type} [LawfulCommRing R] [DecidableEq R] (hne : (one : R) ≠ zero) {a b : Bool}
    (h : (bitVal a : R) = bitVal b) : a = b := by
  rw [← decide_bitVal hne a, h, decide_bitVal hne b]

theorem tkey_eq (k : Nat) (t : BitVec 64) : tkey k t = 2 ^ k * (t.getLsbD 63).toNat + t.toNat % 2 ^ k := by
  unfold tkey
  cases t.getLsbD 63 <;> simp [Nat.add_comm]

theorem tkey_lt (k : Nat) (t : BitVec 64) : tkey k t < 2 ^ (k + 1) := by
  have := Nat.mod_lt t.toNat (Nat.two_pow_pos k)
  unfold tkey
  rw [Nat.pow_succ]
  split <;> omega

/-- The bits of a cell's key are its address bits. -/
theorem tkey_testBit (k : Nat) (w : Nat → BitVec 64) (cell b : Nat) (hb : b < k + 1) :
    (tkey k (w (twT cell))).testBit b = addrBit k w cell b := by
  rw [tkey_eq, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos k))]
  unfold addrBit
  by_cases h : b < k
  · rw [ite_eq_left h, ite_eq_left h, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
    rfl
  · have : b - k = 0 := by omega
    rw [ite_eq_right h, ite_eq_right h, this]
    cases (w (twT cell)).getLsbD 63 <;> rfl

/-- Every bit below the digits' total width is a bit of one digit. -/
theorem digit_of_bit : ∀ (cs : List Nat) (c : Nat), c < cs.sum →
    ∃ i, i < cs.length ∧ ∃ t, t < cs.getD i 0 ∧ (cs.take i).sum + t = c
  | [], c, h => absurd h (by simp)
  | w :: cs, c, h => by
    by_cases hc : c < w
    · exact ⟨0, by simp, c, by simpa using hc, by simp⟩
    · simp only [List.sum_cons] at h
      obtain ⟨i, hi, t, ht, he⟩ := digit_of_bit cs (c - w) (by omega)
      refine ⟨i + 1, by simp; omega, t, by simpa using ht, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]
      omega

theorem getD_two {cs : List Nat} (h : ∀ w ∈ cs, 2 ≤ w) (i : Nat) (hi : i < cs.length) : 2 ≤ cs.getD i 0 := by
  rw [getD_lt _ _ _ hi]; exact h _ (List.getElem_mem hi)

/-- When every digit is at least two bits wide and the instance has links, every address bit is
linked. -/
theorem bitOf_surj {R : Type} [LawfulCommRing R] (I : SInst R) (hl : I.links = true) (hw : ∀ w ∈ I.cs, 2 ≤ w)
    (c : Nat) (hc : c < I.κ) :
    ∃ q, q < I.nb ∧ I.bitOf q = c := by
  obtain ⟨i, hi, t, ht, he⟩ := digit_of_bit I.cs c hc
  have hm : (i, t) ∈ I.wbp := by
    unfold SInst.wbp SInst.wds
    simp only [hl, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩, ?_⟩
    · have := getD_two hw i hi
      exact decide_eq_true (show 1 < I.cs.getD i 0 by omega)
    · exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
  refine ⟨q, hq, ?_⟩
  unfold SInst.bitOf
  rw [getD_lt _ _ _ hq, hqe]
  exact he

theorem range_getD {α β : Type} (d : α) (f : α → β) : ∀ l : List α,
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← range_getD d f l]
    rfl

/-- A table's cells, lane after lane, by cycle number. -/
theorem flatMap_cycles {α β γ : Type} (da : α) (db : β) (f : α → β → γ) (cells : List β) (hpos : 0 < cells.length) :
    ∀ ws : List α, (ws.flatMap fun w => cells.map (f w))
      = (List.range (cells.length * ws.length)).map
          (fun e => f (ws.getD (e / cells.length) da) (cells.getD (e % cells.length) db))
  | [] => by simp
  | w :: ws => by
    rw [List.flatMap_cons, flatMap_cycles da db f cells hpos ws, List.length_cons, Nat.mul_succ, Nat.add_comm,
      List.range_add, List.map_append, List.map_map]
    congr 1
    · rw [← range_getD db (f w) cells]
      apply List.map_congr_left
      intro e he
      have he' := List.mem_range.mp he
      rw [Nat.div_eq_of_lt he', Nat.mod_eq_of_lt he']
      rfl
    · apply List.map_congr_left
      intro e _
      show _ = f ((w :: ws).getD ((cells.length + e) / cells.length) da) (cells.getD ((cells.length + e) % cells.length) db)
      rw [Nat.add_div_left _ hpos, Nat.add_mod_left]
      rfl

/-! ## 3. The columns are the cells' words -/

section Inst

variable (F : ChallengeField) (P : TwistPort) (sv lv : Nat) (cells : List Nat) (ws : List (Nat → BitVec 64))

theorem one_ne : (one : F.E) ≠ zero := Ne.symm LawfulIntegralDomain.zero_ne_one

theorem tableInst_row (e j : Nat) (he : e < 128) :
    (tableInst F P sv lv cells ws).row e j = bitVal (rowBit (laneAt sv ws j) (cellAt sv cells j) e) := by
  show bitVal (rowBit (laneAt sv ws ((e + 128 * j) / 128)) (cellAt sv cells ((e + 128 * j) / 128)) ((e + 128 * j) % 128)) = _
  rw [show (e + 128 * j) / 128 = j by omega, show (e + 128 * j) % 128 = e by omega]

theorem tableInst_bits : (tableInst F P sv lv cells ws).Bits := fun _ _ _ _ _ _ => bitVal_01 _
theorem tableInst_rvBits : (tableInst F P sv lv cells ws).RvBits := fun _ _ _ _ _ _ => bitVal_01 _
theorem tableInst_incBits : (tableInst F P sv lv cells ws).IncBits := fun _ _ _ _ _ _ => bitVal_01 _

/-- The argument's read word is the cell's. -/
theorem tableInst_rdBV (j : Nat) :
    (tableInst F P sv lv cells ws).rdBV 0 j = laneAt sv ws j (twRv (cellAt sv cells j)) := by
  apply bvOf_word (one_ne F)
  intro u hu
  show bitVal ((laneAt sv ws ((u + 64 * (0 + 1 * j)) / 64) (twRv (cellAt sv cells ((u + 64 * (0 + 1 * j)) / 64)))).getLsbD
    ((u + 64 * (0 + 1 * j)) % 64)) = _
  rw [show (u + 64 * (0 + 1 * j)) / 64 = j by omega, show (u + 64 * (0 + 1 * j)) % 64 = u by omega]

/-- The argument's increment is the cell's. -/
theorem tableInst_incBV (j : Nat) :
    (tableInst F P sv lv cells ws).incBV 0 j = laneAt sv ws j (twInc (cellAt sv cells j)) := by
  apply bvOf_word (one_ne F)
  intro u hu
  show (tableInst F P sv lv cells ws).row (64 * 0 + u) j = _
  rw [show 64 * 0 + u = u by omega, tableInst_row F P sv lv cells ws u j (by omega)]
  unfold rowBit
  rw [ite_eq_left hu]

variable {P sv lv cells ws}

theorem Shape.sum_eq (hS : Shape P sv lv cells ws) : P.digits.sum = P.logK + 1 := by
  obtain ⟨hne, h2, _, _, _⟩ := hS
  unfold TwistPort.logK
  cases hd : P.digits with
  | nil => exact absurd hd hne
  | cons w t =>
    have := h2 w (by rw [hd]; exact List.mem_cons_self)
    simp only [List.sum_cons]
    omega

/-- **The digits' base is the cell's key**: below `2 ^ κ`, with the same bits by the link clause. -/
theorem tableInst_base (hS : Shape P sv lv cells ws) (hG : (tableInst F P sv lv cells ws).Good) (j : Nat)
    (hj : j < 2 ^ (sv + lv)) :
    (tableInst F P sv lv cells ws).base j = tkey P.logK (laneAt sv ws j (twT (cellAt sv cells j))) := by
  obtain ⟨hU, hL, _, _⟩ := hG
  have hκ : (tableInst F P sv lv cells ws).κ = P.logK + 1 := hS.sum_eq
  have hb := (tableInst F P sv lv cells ws).base_lt (one_ne F) hU j hj
  rw [hκ] at hb
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < P.logK + 1
  · obtain ⟨q, hq, hqc⟩ := bitOf_surj (tableInst F P sv lv cells ws) rfl hS.digit_two c (by rw [hκ]; exact hc)
    have h := hL q hq j hj
    rw [hqc] at h
    rw [tkey_testBit _ _ _ _ hc]
    exact (bitVal_inj (one_ne F) h).symm
  · have hp : 2 ^ (P.logK + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (tkey_lt _ _) hp)]

/-- **The argument's accesses are the table's cycles.** -/
theorem tableInst_ops (hS : Shape P sv lv cells ws) (hG : (tableInst F P sv lv cells ws).Good) :
    (tableInst F P sv lv cells ws).ops = ws.flatMap fun w => cells.map (cellOp P.logK w) := by
  rw [flatMap_cycles (fun _ => 0#64) 0 (cellOp P.logK) cells (by rw [hS.cells_len]; exact Nat.two_pow_pos _) ws,
    hS.cells_len, hS.lanes_len, ← Nat.pow_add]
  show (List.range (2 ^ (sv + lv) * 1)).map _ = _
  rw [Nat.mul_one]
  apply List.map_congr_left
  intro e he
  have he' := List.mem_range.mp he
  show (⟨(tableInst F P sv lv cells ws).base (e / 1) + e % 1, (tableInst F P sv lv cells ws).rdBV (e % 1) (e / 1),
    (tableInst F P sv lv cells ws).rdBV (e % 1) (e / 1) ^^^ (tableInst F P sv lv cells ws).incBV (e % 1) (e / 1)⟩ : TOp Nat 64)
      = cellOp P.logK (laneAt sv ws e) (cellAt sv cells e)
  rw [Nat.div_one, Nat.mod_one, Nat.add_zero, tableInst_base F hS hG e he', tableInst_rdBV, tableInst_incBV]
  rfl

/-! ## 4. `TwistFact` -/

theorem phi_zero (lw : List F.E) : phi lw 0#64 = zero := by
  unfold phi
  apply sumTo_eq_zero
  intro u _
  rw [BitVec.getLsbD_zero]
  exact LawfulCommRing.mul_zero _

/-- **Good columns: the table's cells read one memory from zero.** -/
theorem twistFact_of_good (hS : Shape P sv lv cells ws) (hG : (tableInst F P sv lv cells ws).Good) :
    Reads zeroMem [] (ws.flatMap fun w => cells.map (cellOp P.logK w)) := by
  rw [← tableInst_ops F hS hG]
  exact (tableInst F P sv lv cells ws).good_reads F.char2 (lwF_length F) zeroMem
    (fun _ => (phi_zero F _).symm) (tableInst_rvBits F P sv lv cells ws) (tableInst_incBits F P sv lv cells ws)
    (lanes_indep F) hG

/-- Good columns on a port's own cells give `TwistFact`. -/
theorem twistFact_of_good_port {src : SemSrc} (hS : Shape P sv lv (portCells P (compile src).effects) ws)
    (hG : (tableInst F P sv lv (portCells P (compile src).effects) ws).Good) : TwistFact P src ws :=
  twistFact_of_good F hS hG

/-- A row's used entries fit the row table: 64 increment bits and the stored indicators. -/
theorem tableInst_rowUsed (hS : Shape P sv lv cells ws) :
    (tableInst F P sv lv cells ws).rowUsed ≤ 2 ^ (tableInst F P sv lv cells ws).rv := by
  show 64 * 1 + ((List.range P.digits.length).map (fun i => 2 ^ P.digits.getD i 0 - 1)).sum ≤ 128
  rw [range_getD 0 (fun w => 2 ^ w - 1) P.digits]
  have := hS.stored
  omega

open V in
/-- **The Twist verifier on a region's table certifies `TwistFact`.** Take the port's cells in
program order and a table of `2 ^ lv` lanes, any prover strategy, and challenges from all of the
field. If the challenge tuples on which `verify_shared_mode` accepts and every claim it returns
holds of the table exceed the soundness bound of the argument, the table's cells read one memory
from zero. -/
theorem twistFact_of_protocol {src : SemSrc} (hS : Shape P sv lv (portCells P (compile src).effects) ws)
    (node : Nat → F.E) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node ((tableInst F P sv lv (portCells P (compile src).effects) ws).redDeg + 1))
    (Pr : SProver F.E)
    (hcount : sharedErrorNumerator (P.logK + 1) (sv + lv) 0 P.digits.length 7 6
          * F.elems.length ^ (tableInst F P sv lv (portCells P (compile src).effects) ws).a7
      < ((tuples F.elems (tableInst F P sv lv (portCells P (compile src).effects) ws).a7).filter
          (fun t => decide (Accepts (tableInst F P sv lv (portCells P (compile src).effects) ws) Pr node t
            ∧ ClaimsHold (tableInst F P sv lv (portCells P (compile src).effects) ws) Pr t))).length * F.elems.length) :
    TwistFact P src ws := by
  by_cases hG : (tableInst F P sv lv (portCells P (compile src).effects) ws).Good
  · exact twistFact_of_good_port F hS hG
  · have hw : ∀ i, i < P.digits.length → 0 < P.digits.getD i 0 := fun i hi => by
      have := getD_two hS.digit_two i hi; omega
    have h := twist_shared_sound (tableInst F P sv lv (portCells P (compile src).effects) ws) F.char2 F.elems
      F.nodup_elems node h0 h1 hnd (List.length_pos_iff.mpr hS.digits_ne) hw (Nat.two_pow_pos _)
      (tableInst_rowUsed F hS) (tableInst_bits F P sv lv _ ws) Pr hG
    rw [show (tableInst F P sv lv (portCells P (compile src).effects) ws).κ = P.logK + 1 from hS.sum_eq] at h
    exact absurd h (Nat.not_le.mpr hcount)

end Inst

/-! ## 5. A table with good columns, and one without -/

/-- A port of two words: one 2-bit digit, a low address bit and the null flag. -/
def demoPort : TwistPort := ⟨0, [2]⟩

/-- A lane with one cell at word 0: increment, indicators, read word, gated address. -/
def demoLane (inc oh rv t : BitVec 64) : Nat → BitVec 64 := fun x => [inc, oh, rv, t].getD x 0#64

/-- Word 1 goes from 0 to 5, then is read as 5. -/
def demoTable : List (Nat → BitVec 64) := [demoLane 5 1 0 1, demoLane 0 1 5 1]

/-- The second lane reads 0 from word 1 after the first stored 5. -/
def staleTable : List (Nat → BitVec 64) := [demoLane 5 1 0 1, demoLane 0 1 0 1]

theorem demo_shape : Shape demoPort 0 1 [0] demoTable := ⟨by decide, by decide, by decide, rfl, rfl⟩

theorem demo_good : (tableInst bin192 demoPort 0 1 [0] demoTable).Good := by decide +kernel

theorem stale_not_good : ¬ (tableInst bin192 demoPort 0 1 [0] staleTable).Good := by decide +kernel

end PanZk.Zkvm.SemVmTwistProtocol

#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.tableInst_ops
#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.twistFact_of_good
#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.twistFact_of_good_port
#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.twistFact_of_protocol
#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.demo_good
#assert_std_axioms PanZk.Zkvm.SemVmTwistProtocol.stale_not_good
