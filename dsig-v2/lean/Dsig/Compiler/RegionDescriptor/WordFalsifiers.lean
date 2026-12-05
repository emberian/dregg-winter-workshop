import Dsig.Compiler.RegionDescriptor.WordCompile

/-! # `Dsig.Compiler.RegionDescriptor.WordFalsifiers` — the word descriptor without one of its checks

Each falsifier removes one check from the word descriptor of a one-operation region on small
inputs (`2` and `3`, or `1` and `1` for the multiplication), writes down an assignment for a wrong
output that the weakened descriptor accepts, and shows that the real descriptor accepts no
assignment for that output (`compileRegionW_sound`).

* `falsifier_word_carry_bool_needed`: without the booleanity gate of the low carry `c0`, `prim .add`
  accepts the sum `p61 + 5`, a word with halves `6` and `2^29 − 2^22`. The carry
  `c0 = 2^29 − 2^22` makes `2 + 3 = 6 + 2^32 c0` hold modulo `p61`, because
  `2^32 (2^29 − 2^22) = p61 − 1`, and the high half absorbs it.
* `falsifier_word_scaled_pull_needed`: without the scaled lookup of the carry limb `u1`, `prim .mul`
  accepts `1 · 1 = p61 + 1`; the carry `2^29 − 2^22` is below `2^32` but not below `2^28`: its
  limb `u1 = 8128` has the high byte `31`, a byte but not below `16`.
* `falsifier_word_and_gate_needed`: without the gate `and_lo`, `prim .and` accepts `2 &&& 3 = 258`.
* `falsifier_word_byte_pull_needed`: without the byte lookup of `t1h`, the high byte of the auxiliary
  limb `t1`, `prim .ltu` accepts `2 <ᵤ 3 = 0`. The difference `t = 2 − 3` is taken as `−1` with
  no borrow, through `t0 = 0` and the out-of-range limb `t1 = 2^45 − 2^38`, and
  `2^16 t1 = −1` modulo `p61`; `t1` is its bytes `t1l = 0` and `t1h = t1 / 2^8`.
* `falsifier_word_byte_split_needed`: without the gate `split_t1`, the same `2 <ᵤ 3 = 0` is accepted
  with the same `t1` and the in-range bytes `t1l = t1h = 0`.
* `falsifier_word_nibble_pull_needed`: without the nibble lookup of nibble `0` of limb pair `0`,
  `prim .and` accepts `2 &&& 3 = 3`: the nibble `and` column `an00` holds `3` for the nibbles `2`
  and `3`, and the byte `and` `a0` and the output follow it.

The assignments are explicit cell functions read through `wColumnsOf`: the limb cells of the
honest rows of the wrong wire values, with the byte and nibble cells computed from them
(`extCells`), and the cells of the mutation set by hand. The gates of `wGatesW` on the eight rows
of table `w` are checked by evaluation; the byte and nibble splits and the pulls follow from the
completeness lemmas of `WordCells`, whose hypotheses on the cells are checked by evaluation. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The operand copies of every row of `cells` are the limbs of the wires they name. -/
def CopyOk (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c →
    (cells i "x0" = cells (wxi i c.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i c.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i c.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i c.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i c.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i c.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i c.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i c.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i c.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i c.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i c.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i c.gates[i]?) "o3")

/-- Every range-checked limb of `cells` is its two byte cells. -/
def SplitOk (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ col ∈ wRanged, cells i col = cells i (loB col) + 256 * cells i (hiB col)

/-- Every nibble split of `cells` holds. -/
def NibSumsOk (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ L ∈ wAndLimbs, NibSums cells i L

/-- Every byte cell of `cells` is a byte. -/
def BytesLt (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ b ∈ wByteCols, cells i b < 256

/-- The high byte of every scaled limb of `cells` is below `16`. -/
def ScaledLt (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ col ∈ wScaled, cells i (hiB col) < 16

/-- Every nibble triple of `cells` is two nibbles and their `and`. -/
def NibsOk (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, NibOk cells i L.1 n

/-- The gates of the word descriptor hold for the assignment of `cells` when the gates of
`wGatesW` hold and the cells satisfy the byte and nibble splits. -/
theorem gates_of_cells (c : WCircuit) (cells : Nat → String → Nat) (pub : TableAssignment)
    (hw : ∀ g ∈ wGatesW, polyGateSat (wDescriptor c) pub (witnessOfCols (wColumnsOf c cells)) g = true)
    (hlt : CellsLt c cells) (hs : SplitOk c cells) (hn : NibSumsOk c cells) :
    ∀ g ∈ wGates, polyGateSat (wDescriptor c) pub (witnessOfCols (wColumnsOf c cells)) g = true := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact hw g hg
    · exact wSplitGates_complete c cells pub hlt hs g hg
  · exact wNibGates_complete c cells pub hlt hn g hg

theorem wPulls_nodup : wPulls.Nodup := by decide

theorem wSplitGates_nodup : wSplitGates.Nodup := by decide

/-- A pull of the word descriptor other than `q` holds for the assignment of `cells` when the
cells satisfy the hypotheses of the pull lemmas; `q` is the one pull these facts need not cover,
through `hq`. -/
theorem pulls_of_cells (c : WCircuit) (cells : Nat → String → Nat) (pub : TableAssignment)
    (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) (hcopy : CopyOk c cells) (q : EmitLogUpPull)
    (hb : ∀ b ∈ wByteCols, bytePull b ≠ q → ∀ i, i < wRows c → cells i b < 256)
    (hs : ∀ col ∈ wScaled, scaledPull col ≠ q → ∀ i, i < wRows c → cells i (hiB col) < 16)
    (hn : ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, nibPull L.1 n ≠ q → ∀ i, i < wRows c → NibOk cells i L.1 n)
    (p : EmitLogUpPull) (hp : p ∈ wPulls) (hpq : p ≠ q) :
    logupPullSat (wDescriptor c) pub (witnessOfCols (wColumnsOf c cells)) p = true := by
  rcases List.mem_append.mp hp with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact wWires_complete c cells pub hwf hfit hcopy p h
      · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp h
        exact wBytePull_complete c cells pub hb' (hb b hb' hpq)
    · obtain ⟨col, hc, rfl⟩ := List.mem_map.mp h
      exact wScaledPull_complete c cells pub hc (hs col hc hpq)
  · obtain ⟨L, hL, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn', rfl⟩ := List.mem_map.mp h
    exact wNibPull_complete c cells pub hL hn' (hn L hL n hn' hpq)

/-- The pull that no word descriptor has: `pulls_of_cells` with it covers every pull. -/
def noPull : EmitLogUpPull :=
  { name := "", source := "", target := "", selector := .const 0, multiplicity := ""
    sourceTuple := [], targetTuple := [] }

theorem ne_noPull (p : EmitLogUpPull) (hp : p ∈ wPulls) : p ≠ noPull := by
  intro h; subst h; revert hp; decide

/-! ## Without the booleanity gate of `c0` -/

/-- The wrong sum `p61 + 5`: low half `6`, high half `carryK`. -/
def addWrong : Nat := 2287828610704211974

/-- `2^29 − 2^22`: `2^32` times it is `p61 − 1`. -/
def carryK : Nat := 532676608

theorem addWrong_lt : addWrong < W64 := by decide

/-- The circuit of `prim .add`: two inputs, the constants `0` and `1`, the sum, its copy. -/
abbrev addCirc : WCircuit := regionCircuitW addRegion

theorem addCirc_gates :
    addCirc.gates = [.inp, .inp, .const 0, .const 1, .add 0 1, .add 4 2] := rfl

theorem addCirc_wf : WGatesWF addCirc.gates := (regionCircuitW_wf_fit addRegion trivial (by decide)).1

/-- The statement of the wrong sum. -/
abbrev wrongPub : TableAssignment := regionStatementW addRegion addIns fun _ => addWrong

/-- The real descriptor accepts no assignment for the wrong sum. -/
theorem addWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW addRegion) wrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound addRegion trivial (by decide) addIns addIns_lt
    (fun _ => addWrong) (fun _ => addWrong_lt) wit hsat) ⟨0, by decide⟩
  exact absurd (show addWrong = 5 from h.trans rfl) (by decide)

/-- Wire values with the sum and its copy replaced by the wrong sum. -/
def wrongV : Nat → Nat := fun i => if i = 4 ∨ i = 5 then addWrong else wV addCirc (regionPinW addIns) i

/-- The word descriptor without the booleanity gate of the low carry. -/
def wDescriptorNoBoolC0 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with polyGates := wGatesW.erase gBoolC0 ++ wSplitGates ++ wNibGates }

/-- The honest rows of the wrong wire values, with the low carry of the sum set to `carryK`. -/
def carryCells : Nat → String → Nat := extCells fun r col =>
  if r = 4 ∧ col = "c0" then carryK else (wRowV addCirc.gates[r]? wrongV r).cell col

set_option maxRecDepth 65536 in
theorem carryCells_gatesW : ∀ g ∈ wGatesW.erase gBoolC0,
    polyGateSat (wDescriptorNoBoolC0 addCirc) wrongPub (witnessOfCols (wColumnsOf addCirc carryCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem carryCells_lt : CellsLt addCirc carryCells := by unfold CellsLt; decide
theorem carryCells_split : SplitOk addCirc carryCells := by unfold SplitOk; decide
theorem carryCells_nibSums : NibSumsOk addCirc carryCells := by unfold NibSumsOk NibSums; decide
theorem carryCells_bytes : BytesLt addCirc carryCells := by unfold BytesLt; decide
theorem carryCells_scaled : ScaledLt addCirc carryCells := by unfold ScaledLt; decide
theorem carryCells_nibs : NibsOk addCirc carryCells := by unfold NibsOk NibOk; decide
theorem carryCells_copy : CopyOk addCirc carryCells := by unfold CopyOk; decide

/-- **Falsifier.** Without the booleanity gate of `c0` the word descriptor of `prim .add` accepts
the wrong sum `p61 + 5` of `2` and `3`; the real descriptor accepts no assignment for it. -/
theorem falsifier_word_carry_bool_needed :
    Sat (wDescriptorNoBoolC0 addCirc) wrongPub (witnessOfCols (wColumnsOf addCirc carryCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW addRegion) wrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, addWrong_rejected⟩
  · rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact carryCells_gatesW g h
      · exact wSplitGates_complete addCirc carryCells wrongPub carryCells_lt carryCells_split g h
    · exact wNibGates_complete addCirc carryCells wrongPub carryCells_lt carryCells_nibSums g h
  · exact pulls_of_cells addCirc carryCells wrongPub addCirc_wf (by decide) carryCells_copy noPull
      (fun b hb _ i hi => carryCells_bytes i hi b hb) (fun col hc _ i hi => carryCells_scaled i hi col hc)
      (fun L hL n hn _ i hi => carryCells_nibs i hi L hL n hn) p hp (ne_noPull p hp)
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the byte lookup of `t1h`, and without the byte split of `t1` -/

/-- Unsigned comparison of two words. -/
def ltuRegion : Region 2 1 := .prim .ltu

/-- The circuit of `prim .ltu`: two inputs, the constants `0` and `1`, the comparison, its copy. -/
abbrev ltuCirc : WCircuit := regionCircuitW ltuRegion

theorem ltuCirc_wf : WGatesWF ltuCirc.gates := (regionCircuitW_wf_fit ltuRegion trivial (by decide)).1

/-- The statement of the wrong comparison `2 <ᵤ 3 = 0`. -/
abbrev ltuWrongPub : TableAssignment := regionStatementW ltuRegion addIns fun _ => 0

/-- The real descriptor accepts no assignment for the wrong comparison. -/
theorem ltuWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW ltuRegion) ltuWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound ltuRegion trivial (by decide) addIns addIns_lt
    (fun _ => 0) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show (0 : Nat) = 1 from h.trans rfl) (by decide)

/-- `(p61 − 1) / 2^16 = 2^45 − 2^38`: `2^16` times it is `−1` modulo `p61`. -/
def limbNegOne : Nat := 34909494181888

/-- Wire values with the comparison and its copy replaced by `0`. -/
def ltuWrongV : Nat → Nat := fun i => if i = 4 ∨ i = 5 then 0 else wV ltuCirc (regionPinW addIns) i

/-- The honest limb cells of the wrong wire values, with the difference of the comparison row set
to `t = −1` through the out-of-range limb `t1 = limbNegOne`, and both its carries `0`. -/
def limbBase : Nat → String → Nat := fun r col =>
  if r = 4 ∧ col = "t1" then limbNegOne
  else if r = 4 ∧ (col = "t0" ∨ col = "t2" ∨ col = "t3" ∨ col = "c0" ∨ col = "c1") then 0
  else (wRowV ltuCirc.gates[r]? ltuWrongV r).cell col

/-- The cells of `limbBase` with their bytes: `t1` is `t1l = 0` and `t1h = limbNegOne / 2^8`. -/
def limbCells : Nat → String → Nat := extCells limbBase

/-- The word descriptor without the byte lookup of the high byte of `t1`. -/
def wDescriptorNoByteT1h (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with logupPulls := wPulls.erase (bytePull "t1h") }

set_option maxRecDepth 65536 in
theorem limbCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoByteT1h ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc limbCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem limbCells_lt : CellsLt ltuCirc limbCells := by unfold CellsLt; decide
theorem limbCells_split : SplitOk ltuCirc limbCells := by unfold SplitOk; decide
theorem limbCells_nibSums : NibSumsOk ltuCirc limbCells := by unfold NibSumsOk NibSums; decide
theorem limbCells_scaled : ScaledLt ltuCirc limbCells := by unfold ScaledLt; decide
theorem limbCells_nibs : NibsOk ltuCirc limbCells := by unfold NibsOk NibOk; decide
theorem limbCells_copy : CopyOk ltuCirc limbCells := by unfold CopyOk; decide

/-- Every byte cell other than `t1h` is a byte. -/
theorem limbCells_bytes : ∀ b ∈ wByteCols, b ≠ "t1h" → ∀ i, i < wRows ltuCirc → limbCells i b < 256 := by
  decide

/-- The out-of-range byte: the dropped pull is the only one the assignment violates. -/
theorem limbCells_t1h : ¬ limbCells 4 "t1h" < 256 := by decide

/-- **Falsifier.** Without the byte lookup of `t1h` the word descriptor of `prim .ltu` accepts
`2 <ᵤ 3 = 0`: the difference `2 − 3` is taken as `−1 = 0 + 2^16 t1` with no borrow, and `t1`
splits into the byte `0` and the non-byte `t1 / 2^8`; the real descriptor accepts no assignment
for that output. -/
theorem falsifier_word_byte_pull_needed :
    Sat (wDescriptorNoByteT1h ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc limbCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW ltuRegion) ltuWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, ltuWrong_rejected⟩
  · exact gates_of_cells ltuCirc limbCells ltuWrongPub limbCells_gatesW limbCells_lt limbCells_split
      limbCells_nibSums g hg
  · have hp' : p ∈ wPulls.erase (bytePull "t1h") := hp
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wPulls_nodup).mp hp'
    refine pulls_of_cells ltuCirc limbCells ltuWrongPub ltuCirc_wf (by decide) limbCells_copy (bytePull "t1h")
      (fun b hb hbq i hi => limbCells_bytes b hb (fun e => hbq (by rw [e])) i hi)
      (fun col hc _ i hi => limbCells_scaled i hi col hc)
      (fun L hL n hn _ i hi => limbCells_nibs i hi L hL n hn) p hmem hne
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-- The word descriptor without the byte split of `t1`. -/
def wDescriptorNoSplitT1 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with polyGates := wGatesW ++ wSplitGates.erase (splitGate "t1") ++ wNibGates }

/-- The cells of `limbBase` with the bytes of `t1` both `0`: bytes, but not the bytes of `t1`. -/
def splitCells : Nat → String → Nat := fun r col =>
  if r = 4 ∧ (col = "t1l" ∨ col = "t1h") then 0 else extCells limbBase r col

set_option maxRecDepth 65536 in
theorem splitCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoSplitT1 ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc splitCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem splitCells_lt : CellsLt ltuCirc splitCells := by unfold CellsLt; decide
theorem splitCells_nibSums : NibSumsOk ltuCirc splitCells := by unfold NibSumsOk NibSums; decide
theorem splitCells_bytes : BytesLt ltuCirc splitCells := by unfold BytesLt; decide
theorem splitCells_scaled : ScaledLt ltuCirc splitCells := by unfold ScaledLt; decide
theorem splitCells_nibs : NibsOk ltuCirc splitCells := by unfold NibsOk NibOk; decide
theorem splitCells_copy : CopyOk ltuCirc splitCells := by unfold CopyOk; decide

/-- Every range-checked limb other than `t1` is its two bytes. -/
theorem splitCells_split : ∀ col ∈ wRanged, col ≠ "t1" → ∀ i, i < wRows ltuCirc →
    splitCells i col = splitCells i (loB col) + 256 * splitCells i (hiB col) := by
  decide

/-- The limb `t1` is not its two bytes: the dropped gate is the only one the assignment violates. -/
theorem splitCells_t1 : splitCells 4 "t1" ≠ splitCells 4 (loB "t1") + 256 * splitCells 4 (hiB "t1") := by
  decide

/-- **Falsifier.** Without the byte split of `t1` the word descriptor of `prim .ltu` accepts
`2 <ᵤ 3 = 0` with the out-of-range limb `t1` and the bytes `t1l = t1h = 0`; the real descriptor
accepts no assignment for that output. -/
theorem falsifier_word_byte_split_needed :
    Sat (wDescriptorNoSplitT1 ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc splitCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW ltuRegion) ltuWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, ltuWrong_rejected⟩
  · rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact splitCells_gatesW g h
      · obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wSplitGates_nodup).mp h
        obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hmem
        exact wSplitGate_complete ltuCirc splitCells ltuWrongPub splitCells_lt hcol
          (splitCells_split col hcol (fun e => hne (by rw [e])))
    · exact wNibGates_complete ltuCirc splitCells ltuWrongPub splitCells_lt splitCells_nibSums g h
  · exact pulls_of_cells ltuCirc splitCells ltuWrongPub ltuCirc_wf (by decide) splitCells_copy noPull
      (fun b hb _ i hi => splitCells_bytes i hi b hb) (fun col hc _ i hi => splitCells_scaled i hi col hc)
      (fun L hL n hn _ i hi => splitCells_nibs i hi L hL n hn) p hp (ne_noPull p hp)
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the scaled lookup of `u1` -/

/-- Multiplication of two words. -/
def mulRegion : Region 2 1 := .prim .mul

/-- The inputs `1` and `1`. -/
def oneIns : Fin 2 → Nat := fun _ => 1

theorem oneIns_lt (i : Fin 2) : oneIns i < W64 := by unfold oneIns; decide

/-- The circuit of `prim .mul`: two inputs, the constants `0` and `1`, the product, its copy. -/
abbrev mulCirc : WCircuit := regionCircuitW mulRegion

theorem mulCirc_wf : WGatesWF mulCirc.gates := (regionCircuitW_wf_fit mulRegion trivial (by decide)).1

/-- The wrong product `1 · 1 = p61 + 1`, a word with halves `2` and `2^29 − 2^22`. -/
def mulWrong : Nat := 2287828610704211970

abbrev mulWrongPub : TableAssignment := regionStatementW mulRegion oneIns fun _ => mulWrong

theorem mulWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW mulRegion) mulWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound mulRegion trivial (by decide) oneIns oneIns_lt
    (fun _ => mulWrong) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show mulWrong = 1 from h.trans rfl) (by decide)

/-- The word descriptor without the scaled lookup that keeps the carry limb `u1` below `2^12`. -/
def wDescriptorNoScaledU1 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with logupPulls := wPulls.erase (scaledPull "u1") }

/-- Wire values with the product and its copy replaced by the wrong product. -/
def mulWrongV : Nat → Nat := fun i => if i = 4 ∨ i = 5 then mulWrong else wV mulCirc (regionPinW oneIns) i

/-- The honest rows of the wrong wire values, with the low product carry `K1 = u0 + 2^16 u1` of the
product row set to `2^29 − 2^22`, so `u1 = 8128`, with bytes `192` and `31`. -/
def mulCells : Nat → String → Nat := extCells fun r col =>
  if r = 4 ∧ col = "u1" then 8128
  else if r = 4 ∧ (col = "u0" ∨ col = "u2" ∨ col = "u3") then 0
  else (wRowV mulCirc.gates[r]? mulWrongV r).cell col

theorem mulCells_u1h : ¬ mulCells 4 (hiB "u1") < 16 := by decide

set_option maxRecDepth 65536 in
theorem mulCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoScaledU1 mulCirc) mulWrongPub (witnessOfCols (wColumnsOf mulCirc mulCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem mulCells_lt : CellsLt mulCirc mulCells := by unfold CellsLt; decide
theorem mulCells_split : SplitOk mulCirc mulCells := by unfold SplitOk; decide
theorem mulCells_nibSums : NibSumsOk mulCirc mulCells := by unfold NibSumsOk NibSums; decide
theorem mulCells_bytes : BytesLt mulCirc mulCells := by unfold BytesLt; decide
theorem mulCells_nibs : NibsOk mulCirc mulCells := by unfold NibsOk NibOk; decide
theorem mulCells_copy : CopyOk mulCirc mulCells := by unfold CopyOk; decide

/-- The high byte of every scaled limb other than `u1` is below `16`. -/
theorem mulCells_scaled : ∀ col ∈ wScaled, col ≠ "u1" → ∀ i, i < wRows mulCirc → mulCells i (hiB col) < 16 := by
  decide

/-- **Falsifier.** Without the scaled lookup of `u1` the word descriptor of `prim .mul` accepts
`1 · 1 = p61 + 1`: the carry `2^29 − 2^22`, below `2^32` but not `2^28`, makes `1 = 2 + 2^32 K1`
modulo `p61`, and the high half absorbs it. The real descriptor accepts no assignment for it. -/
theorem falsifier_word_scaled_pull_needed :
    Sat (wDescriptorNoScaledU1 mulCirc) mulWrongPub (witnessOfCols (wColumnsOf mulCirc mulCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW mulRegion) mulWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, mulWrong_rejected⟩
  · exact gates_of_cells mulCirc mulCells mulWrongPub mulCells_gatesW mulCells_lt mulCells_split
      mulCells_nibSums g hg
  · have hp' : p ∈ wPulls.erase (scaledPull "u1") := hp
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wPulls_nodup).mp hp'
    exact pulls_of_cells mulCirc mulCells mulWrongPub mulCirc_wf (by decide) mulCells_copy (scaledPull "u1")
      (fun b hb _ i hi => mulCells_bytes i hi b hb)
      (fun col hc hcq i hi => mulCells_scaled col hc (fun e => hcq (by rw [e])) i hi)
      (fun L hL n hn _ i hi => mulCells_nibs i hi L hL n hn) p hmem hne
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the low `and` gate, and without a nibble lookup -/

/-- Bitwise `and` of two words. -/
def andRegion : Region 2 1 := .prim .and

abbrev andCirc : WCircuit := regionCircuitW andRegion

theorem andCirc_wf : WGatesWF andCirc.gates := (regionCircuitW_wf_fit andRegion trivial (by decide)).1

/-- The wrong `2 &&& 3 = 258`. -/
abbrev andWrongPub : TableAssignment := regionStatementW andRegion addIns fun _ => 258

theorem andWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW andRegion) andWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound andRegion trivial (by decide) addIns addIns_lt
    (fun _ => 258) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show (258 : Nat) = 2 from h.trans rfl) (by decide)

/-- The word descriptor without the gate tying the low half of an `and` row to its byte `and`s. -/
def wDescriptorNoAndLo (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with polyGates := wGatesW.erase gAndLo ++ wSplitGates ++ wNibGates }

/-- The honest rows of the wire values with the `and` and its copy replaced by `258`. -/
def andCells : Nat → String → Nat := extCells fun r =>
  (wRowV andCirc.gates[r]? (fun i => if i = 4 ∨ i = 5 then 258 else wV andCirc (regionPinW addIns) i) r).cell

set_option maxRecDepth 65536 in
theorem andCells_gatesW : ∀ g ∈ wGatesW.erase gAndLo,
    polyGateSat (wDescriptorNoAndLo andCirc) andWrongPub (witnessOfCols (wColumnsOf andCirc andCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem andCells_lt : CellsLt andCirc andCells := by unfold CellsLt; decide
theorem andCells_split : SplitOk andCirc andCells := by unfold SplitOk; decide
theorem andCells_nibSums : NibSumsOk andCirc andCells := by unfold NibSumsOk NibSums; decide
theorem andCells_bytes : BytesLt andCirc andCells := by unfold BytesLt; decide
theorem andCells_scaled : ScaledLt andCirc andCells := by unfold ScaledLt; decide
theorem andCells_nibs : NibsOk andCirc andCells := by unfold NibsOk NibOk; decide
theorem andCells_copy : CopyOk andCirc andCells := by unfold CopyOk; decide

/-- **Falsifier.** Without the gate `and_lo` the word descriptor of `prim .and` accepts
`2 &&& 3 = 258`: the nibble lookups still hold the true nibbles, but nothing ties the output limbs
to them. The real descriptor accepts no assignment for it. -/
theorem falsifier_word_and_gate_needed :
    Sat (wDescriptorNoAndLo andCirc) andWrongPub (witnessOfCols (wColumnsOf andCirc andCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW andRegion) andWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, andWrong_rejected⟩
  · rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact andCells_gatesW g h
      · exact wSplitGates_complete andCirc andCells andWrongPub andCells_lt andCells_split g h
    · exact wNibGates_complete andCirc andCells andWrongPub andCells_lt andCells_nibSums g h
  · exact pulls_of_cells andCirc andCells andWrongPub andCirc_wf (by decide) andCells_copy noPull
      (fun b hb _ i hi => andCells_bytes i hi b hb) (fun col hc _ i hi => andCells_scaled i hi col hc)
      (fun L hL n hn _ i hi => andCells_nibs i hi L hL n hn) p hp (ne_noPull p hp)
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-- The wrong `2 &&& 3 = 3`. -/
abbrev nibWrongPub : TableAssignment := regionStatementW andRegion addIns fun _ => 3

theorem nibWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW andRegion) nibWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound andRegion trivial (by decide) addIns addIns_lt
    (fun _ => 3) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show (3 : Nat) = 2 from h.trans rfl) (by decide)

/-- The word descriptor without the nibble lookup of nibble `0` of limb pair `0`. -/
def wDescriptorNoNib00 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with logupPulls := wPulls.erase (nibPull "0" "0") }

/-- The honest rows of the wire values with the `and` and its copy replaced by `3`, the nibble
`and` `an00` and the byte `and` `a0` of the `and` row set to `3`. -/
def nibCells : Nat → String → Nat := fun r col =>
  if r = 4 ∧ (col = "an00" ∨ col = "a0") then 3
  else extCells (fun r =>
    (wRowV andCirc.gates[r]? (fun i => if i = 4 ∨ i = 5 then 3 else wV andCirc (regionPinW addIns) i) r).cell) r col

set_option maxRecDepth 65536 in
theorem nibCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoNib00 andCirc) nibWrongPub (witnessOfCols (wColumnsOf andCirc nibCells)) g =
      true := by
  decide

set_option maxRecDepth 65536 in
theorem nibCells_lt : CellsLt andCirc nibCells := by unfold CellsLt; decide
theorem nibCells_split : SplitOk andCirc nibCells := by unfold SplitOk; decide
theorem nibCells_nibSums : NibSumsOk andCirc nibCells := by unfold NibSumsOk NibSums; decide
theorem nibCells_bytes : BytesLt andCirc nibCells := by unfold BytesLt; decide
theorem nibCells_scaled : ScaledLt andCirc nibCells := by unfold ScaledLt; decide
theorem nibCells_copy : CopyOk andCirc nibCells := by unfold CopyOk; decide

/-- Every nibble triple other than nibble `0` of limb pair `0` is two nibbles and their `and`. -/
theorem nibCells_nibs : ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, (L.1, n) ≠ ("0", "0") →
    ∀ i, i < wRows andCirc → NibOk nibCells i L.1 n := by
  unfold NibOk; decide

/-- Nibble `0` of limb pair `0` of the `and` row is not the `and` of its nibbles: the dropped pull is
the only one the assignment violates. -/
theorem nibCells_an00 : ¬ NibOk nibCells 4 "0" "0" := by unfold NibOk; decide

/-- **Falsifier.** Without the nibble lookup of nibble `0` of limb pair `0` the word descriptor of
`prim .and` accepts `2 &&& 3 = 3`: the nibble `and` column holds `3` for the nibbles `2` and `3`,
and the byte `and` and the output follow it. The real descriptor accepts no assignment for it. -/
theorem falsifier_word_nibble_pull_needed :
    Sat (wDescriptorNoNib00 andCirc) nibWrongPub (witnessOfCols (wColumnsOf andCirc nibCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW andRegion) nibWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, nibWrong_rejected⟩
  · exact gates_of_cells andCirc nibCells nibWrongPub nibCells_gatesW nibCells_lt nibCells_split
      nibCells_nibSums g hg
  · have hp' : p ∈ wPulls.erase (nibPull "0" "0") := hp
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wPulls_nodup).mp hp'
    refine pulls_of_cells andCirc nibCells nibWrongPub andCirc_wf (by decide) nibCells_copy (nibPull "0" "0")
      (fun b hb _ i hi => nibCells_bytes i hi b hb) (fun col hc _ i hi => nibCells_scaled i hi col hc)
      (fun L hL n hn hq i hi => nibCells_nibs L hL n hn (fun e => hq ?_) i hi) p hmem hne
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2]
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

end Dsig.Compiler.RegionDescriptor
