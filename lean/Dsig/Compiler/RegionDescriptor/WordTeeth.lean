import Dsig.Compiler.RegionDescriptor.WordCompile

/-! # `Dsig.Compiler.RegionDescriptor.WordTeeth` — the word descriptor without one of its checks

Each tooth removes one check from the word descriptor of a one-operation region on small
inputs (`2` and `3`, or `1` and `1` for the multiplication), writes down an assignment for a wrong output that the weakened descriptor accepts,
and shows that the real descriptor accepts no assignment for that output (`compileRegionW_sound`).

* `tooth_word_carry_bool_needed`: without the booleanity gate of the low carry `c0`, `prim .add`
  accepts the sum `p61 + 5`, a word with halves `6` and `2^29 − 2^22`. The carry
  `c0 = 2^29 − 2^22` makes `2 + 3 = 6 + 2^32 c0` hold modulo `p61`, because
  `2^32 (2^29 − 2^22) = p61 − 1`, and the high half absorbs it.
* `tooth_word_scaled_pull_needed`: without the scaled pull of the carry limb `u1`, `prim .mul`
  accepts `1 · 1 = p61 + 1`; the carry `2^29 − 2^22` is below `2^32` but not below `2^28`.
* `tooth_word_and_gate_needed`: without the gate `and_lo`, `prim .and` accepts `2 &&& 3 = 258`.
* `tooth_word_range_pull_needed`: without the range pull of the auxiliary limb `t1`,
  `prim .ltu` accepts `2 <ᵤ 3 = 0`. The difference `t = 2 − 3` is taken as `−1` with no borrow,
  through `t0 = 0` and the out-of-range limb `t1 = 2^45 − 2^38`, and `2^16 t1 = −1` modulo `p61`.

The assignments are explicit cell functions read through `wColumnsOf`. The gates on the eight
rows of table `w` and the operand copies are checked by evaluation; the pulls into the
65536-row table `r` follow from the completeness lemmas of `WordCells`, without evaluating `r`. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- `2^29 − 2^22`: `2^32` times it is `p61 − 1`. -/
def carryK : Nat := 532676608

/-- The wrong sum `p61 + 5`: low half `6`, high half `carryK`. -/
def addWrong : Nat := 2287828610704211974

theorem addWrong_lt : addWrong < W64 := by decide

/-- The circuit of `prim .add`: two inputs, the constants `0` and `1`, the sum, its copy. -/
abbrev addCirc : WCircuit := regionCircuitW addRegion

theorem addCirc_gates :
    addCirc.gates = [.inp, .inp, .const 0, .const 1, .add 0 1, .add 4 2] := rfl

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

/-! ## Without the booleanity gate of `c0` -/

/-- The word descriptor without the booleanity gate of the low carry. -/
def wDescriptorNoBoolC0 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with polyGates := wGatesW.erase gBoolC0 ++ rGates }

/-- The honest rows of the wrong wire values, with the low carry of the sum set to `carryK`. -/
def carryCells : Nat → String → Nat := fun r col =>
  if r = 4 ∧ col = "c0" then carryK else (wRowV addCirc.gates[r]? wrongV r).cell col

set_option maxRecDepth 65536 in
theorem carryCells_gatesW : ∀ g ∈ wGatesW.erase gBoolC0,
    polyGateSat (wDescriptorNoBoolC0 addCirc) wrongPub (witnessOfCols (wColumnsOf addCirc carryCells)) g =
      true := by
  decide

theorem carryCells_gates : ∀ g ∈ (wDescriptorNoBoolC0 addCirc).polyGates,
    polyGateSat (wDescriptorNoBoolC0 addCirc) wrongPub (witnessOfCols (wColumnsOf addCirc carryCells)) g =
      true := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact carryCells_gatesW g h
  · exact rGates_complete addCirc carryCells wrongPub g h

theorem carryCells_scaled : ∀ r, r < wRows addCirc → ∀ col ∈ ["u1", "u3", "v1"], carryCells r col < 4096 := by
  decide

theorem carryCells_bytes : ∀ i, i < wRows addCirc →
    BytesOk carryCells i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧ BytesOk carryCells i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧
      BytesOk carryCells i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧ BytesOk carryCells i "x3" "xb3" "y3" "yb3" "a6" "a7" := by
  unfold BytesOk; decide

theorem addCirc_wf : WGatesWF addCirc.gates := (regionCircuitW_wf_fit addRegion trivial (by decide)).1

theorem carryCells_copy : ∀ i, i < wRows addCirc →
    let cells := carryCells
    (cells i "x0" = cells (wxi i addCirc.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i addCirc.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i addCirc.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i addCirc.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i addCirc.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i addCirc.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i addCirc.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i addCirc.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i addCirc.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i addCirc.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i addCirc.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i addCirc.gates[i]?) "o3") := by
  decide

theorem carryCells_ranges : ∀ r, r < wRows addCirc → ∀ col ∈ wRanged, carryCells r col < 65536 := by
  decide

/-- **Tooth.** Without the booleanity gate of `c0` the word descriptor of `prim .add` accepts
the wrong sum `p61 + 5` of `2` and `3`; the real descriptor accepts no assignment for it. -/
#tooth tooth_word_carry_bool_needed :
    Sat (wDescriptorNoBoolC0 addCirc) wrongPub (witnessOfCols (wColumnsOf addCirc carryCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW addRegion) wrongPub wit := by
  refine ⟨⟨carryCells_gates, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, addWrong_rejected⟩
  · have hp' : p ∈ wPulls := hp
    rcases List.mem_append.mp hp' with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact wWires_complete addCirc carryCells wrongPub addCirc_wf (by decide) carryCells_copy p h
        · exact wRanges_complete addCirc carryCells wrongPub carryCells_ranges p h
      · exact wScaleds_complete addCirc carryCells wrongPub carryCells_scaled p h
    · exact wAnds_complete addCirc carryCells wrongPub carryCells_bytes p h
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the range pull of `t1` -/

/-- Unsigned comparison of two words. -/
def ltuRegion : Region 2 1 := .prim .ltu

/-- The circuit of `prim .ltu`: two inputs, the constants `0` and `1`, the comparison, its copy. -/
abbrev ltuCirc : WCircuit := regionCircuitW ltuRegion

/-- The statement of the wrong comparison `2 <ᵤ 3 = 0`. -/
abbrev ltuWrongPub : TableAssignment := regionStatementW ltuRegion addIns fun _ => 0

/-- The real descriptor accepts no assignment for the wrong comparison. -/
theorem ltuWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW ltuRegion) ltuWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound ltuRegion trivial (by decide) addIns addIns_lt
    (fun _ => 0) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show (0 : Nat) = 1 from h.trans rfl) (by decide)

/-- The word descriptor without the range pull of the auxiliary limb `t1`. -/
def wDescriptorNoRangeT1 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with logupPulls := wPulls.erase (rangePull "range_t1" "t1" "mt1") }

/-- `(p61 − 1) / 2^16 = 2^45 − 2^38`: `2^16` times it is `−1` modulo `p61`. -/
def limbNegOne : Nat := 34909494181888

/-- Wire values with the comparison and its copy replaced by `0`. -/
def ltuWrongV : Nat → Nat := fun i => if i = 4 ∨ i = 5 then 0 else wV ltuCirc (regionPinW addIns) i

/-- The honest rows of the wrong wire values, with the difference of the comparison row set to
`t = −1` through the out-of-range limb `t1 = limbNegOne`, and both its carries `0`. -/
def limbCells : Nat → String → Nat := fun r col =>
  if r = 4 ∧ col = "t1" then limbNegOne
  else if r = 4 ∧ (col = "t0" ∨ col = "t2" ∨ col = "t3" ∨ col = "c0" ∨ col = "c1") then 0
  else (wRowV ltuCirc.gates[r]? ltuWrongV r).cell col

set_option maxRecDepth 65536 in
theorem limbCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoRangeT1 ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc limbCells)) g =
      true := by
  decide

theorem limbCells_gates : ∀ g ∈ (wDescriptorNoRangeT1 ltuCirc).polyGates,
    polyGateSat (wDescriptorNoRangeT1 ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc limbCells)) g =
      true := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact limbCells_gatesW g h
  · exact rGates_complete ltuCirc limbCells ltuWrongPub g h

theorem limbCells_scaled : ∀ r, r < wRows ltuCirc → ∀ col ∈ ["u1", "u3", "v1"], limbCells r col < 4096 := by
  decide

theorem limbCells_bytes : ∀ i, i < wRows ltuCirc →
    BytesOk limbCells i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧ BytesOk limbCells i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧
      BytesOk limbCells i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧ BytesOk limbCells i "x3" "xb3" "y3" "yb3" "a6" "a7" := by
  unfold BytesOk; decide

theorem ltuCirc_wf : WGatesWF ltuCirc.gates := (regionCircuitW_wf_fit ltuRegion trivial (by decide)).1

theorem limbCells_copy : ∀ i, i < wRows ltuCirc →
    let cells := limbCells
    (cells i "x0" = cells (wxi i ltuCirc.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i ltuCirc.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i ltuCirc.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i ltuCirc.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i ltuCirc.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i ltuCirc.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i ltuCirc.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i ltuCirc.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i ltuCirc.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i ltuCirc.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i ltuCirc.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i ltuCirc.gates[i]?) "o3") := by
  decide

/-- Every range-checked column other than `t1` stays below `65536`. -/
theorem limbCells_ranges : ∀ q ∈ wRangeCols,
    rangePull q.1 q.2.1 q.2.2 ≠ rangePull "range_t1" "t1" "mt1" →
      ∀ r, r < wRows ltuCirc → limbCells r q.2.1 < 65536 := by
  decide

/-- The out-of-range limb: the dropped pull is the only one the assignment violates. -/
theorem limbCells_t1 : ¬ limbCells 4 "t1" < 65536 := by decide

theorem wPulls_nodup : wPulls.Nodup := by decide

/-- **Tooth.** Without the range pull of `t1` the word descriptor of `prim .ltu` accepts
`2 <ᵤ 3 = 0`: the difference `2 − 3` is taken as `−1 = 0 + 2^16 t1` with no borrow; the real
descriptor accepts no assignment for that output. -/
#tooth tooth_word_range_pull_needed :
    Sat (wDescriptorNoRangeT1 ltuCirc) ltuWrongPub (witnessOfCols (wColumnsOf ltuCirc limbCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW ltuRegion) ltuWrongPub wit := by
  refine ⟨⟨limbCells_gates, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, ltuWrong_rejected⟩
  · have hp' : p ∈ wPulls.erase (rangePull "range_t1" "t1" "mt1") := hp
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wPulls_nodup).mp hp'
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact wWires_complete ltuCirc limbCells ltuWrongPub ltuCirc_wf (by decide) limbCells_copy p h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          exact wRange_complete ltuCirc limbCells ltuWrongPub q hq (limbCells_ranges q hq hne)
      · exact wScaleds_complete ltuCirc limbCells ltuWrongPub limbCells_scaled p h
    · exact wAnds_complete ltuCirc limbCells ltuWrongPub limbCells_bytes p h
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the scaled pull of `u1` -/

/-- Multiplication of two words. -/
def mulRegion : Region 2 1 := .prim .mul

/-- The inputs `1` and `1`. -/
def oneIns : Fin 2 → Nat := fun _ => 1

theorem oneIns_lt (i : Fin 2) : oneIns i < W64 := by unfold oneIns; decide

/-- The circuit of `prim .mul`: two inputs, the constants `0` and `1`, the product, its copy. -/
abbrev mulCirc : WCircuit := regionCircuitW mulRegion

/-- The wrong product `1 · 1 = p61 + 1`, a word with halves `2` and `2^29 − 2^22`. -/
def mulWrong : Nat := 2287828610704211970

abbrev mulWrongPub : TableAssignment := regionStatementW mulRegion oneIns fun _ => mulWrong

theorem mulWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW mulRegion) mulWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound mulRegion trivial (by decide) oneIns oneIns_lt
    (fun _ => mulWrong) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show mulWrong = 1 from h.trans rfl) (by decide)

/-- The word descriptor without the scaled pull that keeps the carry limb `u1` below `2^12`. -/
def wDescriptorNoScaledU1 (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with logupPulls := wPulls.erase (scaledPull "scaled_u1" "u1" "su1") }

/-- Wire values with the product and its copy replaced by the wrong product. -/
def mulWrongV : Nat → Nat := fun i => if i = 4 ∨ i = 5 then mulWrong else wV mulCirc (regionPinW oneIns) i

/-- The honest rows of the wrong wire values, with the low product carry `K1 = u0 + 2^16 u1` of the
product row set to `2^29 − 2^22`, so `u1 = 8128`. -/
def mulCells : Nat → String → Nat := fun r col =>
  if r = 4 ∧ col = "u1" then 8128
  else if r = 4 ∧ (col = "u0" ∨ col = "u2" ∨ col = "u3") then 0
  else (wRowV mulCirc.gates[r]? mulWrongV r).cell col

theorem mulCells_u1 : ¬ mulCells 4 "u1" < 4096 := by decide

set_option maxRecDepth 65536 in
theorem mulCells_gatesW : ∀ g ∈ wGatesW,
    polyGateSat (wDescriptorNoScaledU1 mulCirc) mulWrongPub (witnessOfCols (wColumnsOf mulCirc mulCells)) g =
      true := by
  decide

theorem mulCells_copy : ∀ i, i < wRows mulCirc →
    let cells := mulCells
    (cells i "x0" = cells (wxi i mulCirc.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i mulCirc.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i mulCirc.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i mulCirc.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i mulCirc.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i mulCirc.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i mulCirc.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i mulCirc.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i mulCirc.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i mulCirc.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i mulCirc.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i mulCirc.gates[i]?) "o3") := by
  decide

theorem mulCells_ranges : ∀ r, r < wRows mulCirc → ∀ col ∈ wRanged, mulCells r col < 65536 := by
  decide

theorem mulCells_bytes : ∀ i, i < wRows mulCirc →
    BytesOk mulCells i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧ BytesOk mulCells i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧
      BytesOk mulCells i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧ BytesOk mulCells i "x3" "xb3" "y3" "yb3" "a6" "a7" := by
  unfold BytesOk; decide


theorem mulCirc_wf : WGatesWF mulCirc.gates := (regionCircuitW_wf_fit mulRegion trivial (by decide)).1

theorem mulCells_scaled : ∀ q ∈ wScaledCols, scaledPull q.1 q.2.1 q.2.2 ≠ scaledPull "scaled_u1" "u1" "su1" →
    ∀ r, r < wRows mulCirc → mulCells r q.2.1 < 4096 := by
  decide

/-- **Tooth.** Without the scaled pull of `u1` the word descriptor of `prim .mul` accepts
`1 · 1 = p61 + 1`: the carry `2^29 − 2^22`, below `2^32` but not `2^28`, makes `1 = 2 + 2^32 K1`
modulo `p61`, and the high half absorbs it. The real descriptor accepts no assignment for it. -/
#tooth tooth_word_scaled_pull_needed :
    Sat (wDescriptorNoScaledU1 mulCirc) mulWrongPub (witnessOfCols (wColumnsOf mulCirc mulCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW mulRegion) mulWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, mulWrong_rejected⟩
  · rcases List.mem_append.mp hg with h | h
    · exact mulCells_gatesW g h
    · exact rGates_complete mulCirc mulCells mulWrongPub g h
  · have hp' : p ∈ wPulls.erase (scaledPull "scaled_u1" "u1" "su1") := hp
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff wPulls_nodup).mp hp'
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact wWires_complete mulCirc mulCells mulWrongPub mulCirc_wf (by decide) mulCells_copy p h
        · exact wRanges_complete mulCirc mulCells mulWrongPub mulCells_ranges p h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact wScaledP_complete mulCirc mulCells mulWrongPub q hq (mulCells_scaled q hq hne)
    · exact wAnds_complete mulCirc mulCells mulWrongPub mulCells_bytes p h
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

/-! ## Without the low `and` gate -/

/-- Bitwise `and` of two words. -/
def andRegion : Region 2 1 := .prim .and

abbrev andCirc : WCircuit := regionCircuitW andRegion

/-- The wrong `2 &&& 3 = 258`. -/
abbrev andWrongPub : TableAssignment := regionStatementW andRegion addIns fun _ => 258

theorem andWrong_rejected (wit : TableAssignment) : ¬ Sat (compileRegionW andRegion) andWrongPub wit := by
  intro hsat
  have h := congrFun (compileRegionW_sound andRegion trivial (by decide) addIns addIns_lt
    (fun _ => 258) (fun _ => by decide) wit hsat) ⟨0, by decide⟩
  exact absurd (show (258 : Nat) = 2 from h.trans rfl) (by decide)

/-- The word descriptor without the gate tying the low half of an `and` row to its byte `and`s. -/
def wDescriptorNoAndLo (c : WCircuit) : CanonicalDescriptor :=
  { wDescriptor c with polyGates := wGatesW.erase gAndLo ++ rGates }

/-- The honest rows of the wire values with the `and` and its copy replaced by `258`. -/
def andCells : Nat → String → Nat := fun r =>
  (wRowV andCirc.gates[r]? (fun i => if i = 4 ∨ i = 5 then 258 else wV andCirc (regionPinW addIns) i) r).cell

set_option maxRecDepth 65536 in
theorem andCells_gatesW : ∀ g ∈ wGatesW.erase gAndLo,
    polyGateSat (wDescriptorNoAndLo andCirc) andWrongPub (witnessOfCols (wColumnsOf andCirc andCells)) g =
      true := by
  decide

theorem andCells_copy : ∀ i, i < wRows andCirc →
    let cells := andCells
    (cells i "x0" = cells (wxi i andCirc.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i andCirc.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i andCirc.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i andCirc.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i andCirc.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i andCirc.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i andCirc.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i andCirc.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i andCirc.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i andCirc.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i andCirc.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i andCirc.gates[i]?) "o3") := by
  decide

theorem andCells_ranges : ∀ r, r < wRows andCirc → ∀ col ∈ wRanged, andCells r col < 65536 := by
  decide

theorem andCells_bytes : ∀ i, i < wRows andCirc →
    BytesOk andCells i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧ BytesOk andCells i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧
      BytesOk andCells i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧ BytesOk andCells i "x3" "xb3" "y3" "yb3" "a6" "a7" := by
  unfold BytesOk; decide


theorem andCirc_wf : WGatesWF andCirc.gates := (regionCircuitW_wf_fit andRegion trivial (by decide)).1

theorem andCells_scaled : ∀ r, r < wRows andCirc → ∀ col ∈ ["u1", "u3", "v1"], andCells r col < 4096 := by
  decide

/-- **Tooth.** Without the gate `and_lo` the word descriptor of `prim .and` accepts
`2 &&& 3 = 258`: the byte lookups still hold the true bytes, but nothing ties the output limbs to
them. The real descriptor accepts no assignment for it. -/
#tooth tooth_word_and_gate_needed :
    Sat (wDescriptorNoAndLo andCirc) andWrongPub (witnessOfCols (wColumnsOf andCirc andCells)) ∧
      ∀ wit, ¬ Sat (compileRegionW andRegion) andWrongPub wit := by
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun b hb => ?_⟩, andWrong_rejected⟩
  · rcases List.mem_append.mp hg with h | h
    · exact andCells_gatesW g h
    · exact rGates_complete andCirc andCells andWrongPub g h
  · have hp' : p ∈ wPulls := hp
    rcases List.mem_append.mp hp' with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact wWires_complete andCirc andCells andWrongPub andCirc_wf (by decide) andCells_copy p h
        · exact wRanges_complete andCirc andCells andWrongPub andCells_ranges p h
      · exact wScaleds_complete andCirc andCells andWrongPub andCells_scaled p h
    · exact wAnds_complete andCirc andCells andWrongPub andCells_bytes p h
  · exact absurd hb (List.not_mem_nil)
  · exact absurd hb (List.not_mem_nil)

end Dsig.Compiler.RegionDescriptor
