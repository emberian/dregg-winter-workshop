import Dsig.Emit.Generators
import Dsig.Automata.DcborTreeAut
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Pass
import Dsig.Tactics.FieldAlg

/-! # The emitted descriptors and what their generators prove

`allEmittedDescriptors` lists the seven `.dsig.cbor` files (`dfa_routing`, `kripke_box`,
`kripke_mu`, `detvpa_json`, `umem_rw`, `treeaut_bool`, `keccak_calls`). For each parametric generator
(`FinDfa`, Kripke `□/◇` and `μ`, `DetVpa`, `UMem`, `HedgeTreeAut`, Keccak calls, `DcborTreeAut`)
`Sat` of the generated descriptor implies the relation it is for, and a descriptor with one
constraint removed is shown to accept an assignment outside that relation. -/
namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir
open Dsig.Automata
open Dsig.Kripke

set_option autoImplicit false

/-! ## 1. Master Registry & Kernel-Checked Canonicality / Schema / Wire Round-Trip Proofs -/

def allEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("dfa_routing", dfaRoutingDescriptor),
  ("kripke_box", kripkeBoxDescriptor),
  ("kripke_mu", kripkeMuDescriptor),
  ("detvpa_json", detvpaJsonDescriptor),
  ("umem_rw", umemRwDescriptor),
  ("treeaut_bool", treeAutBoolDescriptor),
  ("keccak_calls", keccakCallsDescriptor)
]

/-- **Law `#1` Emission Soundness (`allEmittedDescriptors_valid`)**:
    Every emitted relation descriptor passes full schema, gate-degree, and unit-numerator
    booleanity validation AND RFC 8949 §4.2 Deterministic CBOR well-formedness verification. -/
theorem allEmittedDescriptors_valid :
    allEmittedDescriptors.all
      (fun (_, d) =>
        (validateDescriptor d).isOk &&
        Dcbor.WF (encodeDescriptor d)) = true := by
  decide

/-- Every emitted descriptor's Deterministic CBOR wire encoding round-trips uniquely through
    `decodeDescriptorBytes` (`Dcbor.decode` composed with `decodeDescriptor`). -/
theorem allEmittedDescriptors_dcbor_roundtrip :
    ∀ pair ∈ allEmittedDescriptors,
      decodeDescriptorBytes (encodeDescriptorBytes pair.2) = some pair.2 := by
  intro pair hMem
  have hAll := List.all_eq_true.mp allEmittedDescriptors_valid pair hMem
  simp only [Bool.and_eq_true] at hAll
  exact decodeDescriptorBytes_encodeDescriptorBytes pair.2 hAll.2

abbrev descriptorSat := checkSatBool

/-! ## 2. `compileDfaRoutingDescriptor` Soundness, Completeness & Mutation Refutation -/

def dfaPubAssignment (syms : List Nat) : TableAssignment :=
  fun tbl col r =>
    if tbl == "step" && col == "sym" then Fp61.ofNat (syms[r]?.getD 0) else Fp61.ofNat 0

def dfaPrefixStateFrom (A : FinDfa) (q : Nat) (syms : List Nat) : Nat → Nat
  | 0 => q
  | r + 1 => A.step (dfaPrefixStateFrom A q syms r) (syms[r]?.getD 0)

private theorem dfaPrefixStateFrom_cons (A : FinDfa) (q a : Nat) (ws : List Nat) :
    ∀ r : Nat, dfaPrefixStateFrom A q (a :: ws) (r + 1) = dfaPrefixStateFrom A (A.step q a) ws r
  | 0 => rfl
  | r + 1 => by
    show A.step (dfaPrefixStateFrom A q (a :: ws) (r + 1)) ((a :: ws)[r + 1]?.getD 0) =
      A.step (dfaPrefixStateFrom A (A.step q a) ws r) (ws[r]?.getD 0)
    rw [dfaPrefixStateFrom_cons A q a ws r, List.getElem?_cons_succ]

theorem dfaPrefixStateFrom_full (A : FinDfa) :
    ∀ (syms : List Nat) (q : Nat), dfaPrefixStateFrom A q syms syms.length = finDfaRunFrom A q syms
  | [], _ => rfl
  | a :: ws, q => by
    simp only [List.length_cons, dfaPrefixStateFrom_cons, finDfaRunFrom]
    exact dfaPrefixStateFrom_full A ws (A.step q a)

private theorem dfaPrefixStateFrom_lt {A : FinDfa} (hWF : A.WF) {syms : List Nat}
    (hSyms : ∀ a ∈ syms, a < A.alphabetSize) :
    ∀ r, r ≤ syms.length → dfaPrefixStateFrom A A.init syms r < A.numStates
  | 0, _ => hWF.1
  | r + 1, hr => by
    simp only [dfaPrefixStateFrom]
    have hPrev := dfaPrefixStateFrom_lt hWF hSyms r (by omega)
    have hSymLt : syms[r]?.getD 0 < A.alphabetSize := by
      have hrLt : r < syms.length := by omega
      rw [List.getElem?_eq_getElem hrLt, Option.getD_some]
      exact hSyms syms[r] (List.getElem_mem hrLt)
    exact hWF.2 _ hPrev _ hSymLt

def honestDfaWitness (A : FinDfa) (logTraceRows : Nat) (syms : List Nat) : TableAssignment :=
  let traceLen := 1 <<< logTraceRows
  let rawRows := dfaTransitionRows A
  let stepTuple (r : Nat) : List Nat :=
    let st := dfaPrefixStateFrom A A.init syms r
    let a := syms[r]?.getD 0
    [st, a, A.step st a]
  fun tbl col r =>
    if tbl == "step" then
      let st := dfaPrefixStateFrom A A.init syms r
      let nxt := dfaPrefixStateFrom A A.init syms (r + 1)
      if col == "st" then Fp61.ofNat st
      else if col == "nxt" then Fp61.ofNat nxt
      else if col == "nxt_acc" then Fp61.ofNat (if A.acc nxt then 1 else 0)
      else Fp61.ofNat 0
    else if tbl == "bnd" && col == "end_st" then
      if r == 1 then Fp61.ofNat (dfaPrefixStateFrom A A.init syms traceLen) else Fp61.ofNat 0
    else if tbl == "delta" && col == "m" then
      match rawRows[r]? with
      | some row =>
        Fp61.ofNat (((List.range traceLen).filter (fun i => stepTuple i == row)).length)
      | none => Fp61.ofNat 0
    else
      Fp61.ofNat 0

private theorem tupleWeightSum_unit_map {α : Type} (f : α → List Fp61) :
    ∀ (xs : List α) (tup : List Fp61),
      tupleWeightSum (xs.map fun x => (Fp61.ofNat 1, f x)) tup =
        Fp61.ofNat ((xs.filter fun x => f x == tup).length)
  | [], _ => rfl
  | x :: xs, tup => by
    simp only [List.map_cons, tupleWeightSum, tupleWeightSum_unit_map f xs tup, List.filter]
    by_cases hx : f x = tup
    · simp only [hx, beq_self_eq_true, ↓reduceIte, List.length_cons]
      rw [Nat.add_comm _ 1, Fp61.ofNat_add_ring]
    · simp [beq_eq_false_iff_ne.mpr hx]

private theorem range_succ_eq_cons_map :
    ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1) :=
  fun _ => List.range_succ_eq_map

private theorem count_append_singleton_head {α : Type} [DecidableEq α] (x : α) (xs : List α) (z : α) :
    (xs ++ [x]).count z = (x :: xs).count z := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

/-! ### `dfa_routing` unfolding lemmas: tables, constraints, row environments -/

private def dfaStepTable (logTraceRows : Nat) : EmitTable :=
  { name := "step"
    logRows := logTraceRows
    columns := [
      .preprocessedIndex "i",
      .pubCol "sym",
      .preprocessedValues "is_last" ((List.range ((1 <<< logTraceRows) - 1)).map (fun _ => 0) ++ [1]),
      .committed "st",
      .committed "nxt",
      .committed "nxt_acc"
    ] }

private def dfaDeltaTable (A : FinDfa) (logDeltaRows : Nat) : EmitTable :=
  { name := "delta"
    logRows := logDeltaRows
    columns := [
      .preprocessedValues "st"
        (((List.range (1 <<< logDeltaRows)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[0]?.getD 0),
      .preprocessedValues "sym"
        (((List.range (1 <<< logDeltaRows)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[1]?.getD 0),
      .preprocessedValues "nxt"
        (((List.range (1 <<< logDeltaRows)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[2]?.getD 0),
      .preprocessedValues "acc"
        (((List.range (1 <<< logDeltaRows)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r =>
            if A.acc (r[2]?.getD 0) then 1 else 0),
      .committed "m"
    ] }

private def dfaFinalGate : EmitPolyGate :=
  { name := "final_accepts"
    table := "step"
    expr := .mul [.col "is_last", .sub (.const 1) (.col "nxt_acc")] }

private def dfaDeltaPull : EmitLogUpPull :=
  { name := "dfa_delta"
    source := "step"
    target := "delta"
    selector := .const 1
    multiplicity := "m"
    sourceTuple := [.col "st", .col "sym", .col "nxt", .col "nxt_acc"]
    targetTuple := [.col "st", .col "sym", .col "nxt", .col "acc"] }

private def dfaRunBus : EmitLinMemBus :=
  { name := "dfa_run"
    terms := [
      { op := "push", table := "step", multiplicity := .const 1,
        tuple := [.add [.col "i", .const 1], .col "nxt"] },
      { op := "pop", table := "step", multiplicity := .const 1,
        tuple := [.col "i", .col "st"] },
      { op := "push", table := "bnd", multiplicity := .col "push",
        tuple := [.col "pos", .col "init_st"] },
      { op := "pop", table := "bnd", multiplicity := .col "pop",
        tuple := [.col "pos", .col "end_st"] }
    ] }

private theorem dfa_find_step (A : FinDfa) (lt ld : Nat) :
    (compileDfaRoutingDescriptor A lt ld).tables.find? (fun t => t.name == "step") =
      some (dfaStepTable lt) := rfl

private theorem dfa_find_delta (A : FinDfa) (lt ld : Nat) :
    (compileDfaRoutingDescriptor A lt ld).tables.find? (fun t => t.name == "delta") =
      some (dfaDeltaTable A ld) := rfl

/-- `Sat` on the DFA routing descriptor is exactly its one gate, one pull and one bus. -/
private theorem dfa_sat_iff (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    Sat (compileDfaRoutingDescriptor A lt ld) pub w ↔
      (polyGateSat (compileDfaRoutingDescriptor A lt ld) pub w dfaFinalGate = true ∧
       logupPullSat (compileDfaRoutingDescriptor A lt ld) pub w dfaDeltaPull = true ∧
       linmemBusSat (compileDfaRoutingDescriptor A lt ld) pub w dfaRunBus = true) := by
  constructor
  · intro h
    exact ⟨h.1 dfaFinalGate (List.Mem.head _), h.2.1 dfaDeltaPull (List.Mem.head _),
      h.2.2.1 dfaRunBus (List.Mem.head _)⟩
  · rintro ⟨hg, hp, hb⟩
    refine ⟨fun g hg' => ?_, fun p hp' => ?_, fun b hb' => ?_, fun _ h => (List.not_mem_nil h).elim⟩
    · have hEq : g = dfaFinalGate := List.mem_singleton.mp hg'
      rw [hEq]; exact hg
    · have hEq : p = dfaDeltaPull := List.mem_singleton.mp hp'
      rw [hEq]; exact hp
    · have hEq : b = dfaRunBus := List.mem_singleton.mp hb'
      rw [hEq]; exact hb

/-- The single gate `is_last * (1 - nxt_acc)`, row by row. -/
private theorem dfa_gate_sat_iff (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    polyGateSat (compileDfaRoutingDescriptor A lt ld) pub w dfaFinalGate = true ↔
      ∀ r, r < 1 <<< lt →
        CommRingOps.mul
          (Fp61.ofNat ((((List.range ((1 <<< lt) - 1)).map (fun _ => 0) ++ [1])[r]?).getD 0))
          (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "step" "nxt_acc" r)) CommRingOps.one) =
        Fp61.ofNat 0 := by
  have h : polyGateSat (compileDfaRoutingDescriptor A lt ld) pub w dfaFinalGate =
      (List.range (1 <<< lt)).all fun r =>
        CommRingOps.mul
          (Fp61.ofNat ((((List.range ((1 <<< lt) - 1)).map (fun _ => 0) ++ [1])[r]?).getD 0))
          (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "step" "nxt_acc" r)) CommRingOps.one) ==
        Fp61.ofNat 0 := rfl
  rw [h, List.all_eq_true]
  exact ⟨fun H r hr => eq_of_beq (H r (List.mem_range.mpr hr)),
    fun H r hr => beq_iff_eq.mpr (H r (List.mem_range.mp hr))⟩

private theorem dfa_isLast_last (T : Nat) :
    (((List.range (T - 1)).map (fun _ => 0) ++ [1])[T - 1]?).getD 0 = 1 := by
  have hLen : ((List.range (T - 1)).map (fun _ => (0 : Nat))).length = T - 1 := by
    rw [List.length_map, List.length_range]
  rw [List.getElem?_append_right (Nat.le_of_eq hLen), hLen, Nat.sub_self]
  rfl

private theorem dfa_isLast_not_last {T r : Nat} (h : r < T - 1) :
    (((List.range (T - 1)).map (fun _ => 0) ++ [1])[r]?).getD 0 = 0 := by
  have hLen : ((List.range (T - 1)).map (fun _ => (0 : Nat))).length = T - 1 := by
    rw [List.length_map, List.length_range]
  rw [List.getElem?_append_left (by rw [hLen]; exact h), List.getElem?_map, List.getElem?_range h]
  rfl

/-- Field image of a transition row `[q, a, q']`, as it appears in the `delta` lookup table. -/
private def dfaFpRow (A : FinDfa) (row : List Nat) : List Fp61 :=
  [Fp61.ofNat (row[0]?.getD 0), Fp61.ofNat (row[1]?.getD 0), Fp61.ofNat (row[2]?.getD 0),
   Fp61.ofNat (if A.acc (row[2]?.getD 0) then 1 else 0)]

private theorem dfa_row_form (A : FinDfa) {row : List Nat} (h : row ∈ dfaTransitionRows A) :
    ∃ q a, q < A.numStates ∧ a < A.alphabetSize ∧ row = [q, a, A.step q a] := by
  unfold dfaTransitionRows at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ⟨q, hq, a, ha, hR⟩
  exact ⟨q, a, hq, ha, hR.symm⟩

private theorem dfaFpRow_inj (A : FinDfa) (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    {x y : List Nat} (hx : x ∈ dfaTransitionRows A) (hy : y ∈ dfaTransitionRows A)
    (h : dfaFpRow A x = dfaFpRow A y) : x = y := by
  obtain ⟨q1, a1, hq1, ha1, rfl⟩ := dfa_row_form A hx
  obtain ⟨q2, a2, hq2, ha2, rfl⟩ := dfa_row_form A hy
  have h' : [Fp61.ofNat q1, Fp61.ofNat a1, Fp61.ofNat (A.step q1 a1),
        Fp61.ofNat (if A.acc (A.step q1 a1) then 1 else 0)] =
      [Fp61.ofNat q2, Fp61.ofNat a2, Fp61.ofNat (A.step q2 a2),
        Fp61.ofNat (if A.acc (A.step q2 a2) then 1 else 0)] := h
  simp only [List.cons.injEq] at h'
  have hq := fp61_ofNat_inj_lt (Nat.lt_trans hq1 hStatesLt) (Nat.lt_trans hq2 hStatesLt) h'.1
  have ha := fp61_ofNat_inj_lt (Nat.lt_trans ha1 hAlphaLt) (Nat.lt_trans ha2 hAlphaLt) h'.2.1
  rw [hq, ha]

private theorem dfaFpRow_beq (A : FinDfa) (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    {x y : List Nat} (hx : x ∈ dfaTransitionRows A) (hy : y ∈ dfaTransitionRows A) :
    (dfaFpRow A x == dfaFpRow A y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨dfaFpRow_inj A hStatesLt hAlphaLt hx hy, fun h => congrArg (dfaFpRow A) h⟩

/-- Target tuple of the `delta` lookup at row `j`. -/
private theorem dfa_delta_tuple (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) {j : Nat}
    (hj : j < 1 <<< ld) :
    evalEmitTuple (evalEmitColAt (d := compileDfaRoutingDescriptor A lt ld) pub w (dfaDeltaTable A ld) j)
        dfaDeltaPull.targetTuple =
      dfaFpRow A ((dfaTransitionRows A)[j]?.getD [0, 0, A.step 0 0]) := by
  have h0 : evalEmitTuple
        (evalEmitColAt (d := compileDfaRoutingDescriptor A lt ld) pub w (dfaDeltaTable A ld) j)
        dfaDeltaPull.targetTuple =
      [Fp61.ofNat (((((List.range (1 <<< ld)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[0]?.getD 0)[j]?).getD 0),
       Fp61.ofNat (((((List.range (1 <<< ld)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[1]?.getD 0)[j]?).getD 0),
       Fp61.ofNat (((((List.range (1 <<< ld)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r => r[2]?.getD 0)[j]?).getD 0),
       Fp61.ofNat (((((List.range (1 <<< ld)).map fun idx =>
          (dfaTransitionRows A)[idx]?.getD [0, 0, A.step 0 0]).map fun r =>
            if A.acc (r[2]?.getD 0) then 1 else 0)[j]?).getD 0)] := rfl
  rw [h0]
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, dfaFpRow]

private theorem dfa_sym_lt {A : FinDfa} {syms : List Nat} (hSyms : ∀ a ∈ syms, a < A.alphabetSize)
    {r : Nat} (hr : r < syms.length) : syms[r]?.getD 0 < A.alphabetSize := by
  rw [List.getElem?_eq_getElem hr, Option.getD_some]
  exact hSyms syms[r] (List.getElem_mem hr)

/-- `LogUp` pull soundness: every trace row is a genuine transition of `A` on the public symbol. -/
private theorem dfa_step_trans (A : FinDfa) (hWF : A.WF) (hAlphaPos : 0 < A.alphabetSize)
    (hAlphaLt : A.alphabetSize < p61) (lt ld : Nat) (hTraceLt : (1 <<< lt) < p61)
    (syms : List Nat) (hSymsLen : syms.length = (1 <<< lt))
    (hSymsAlpha : ∀ a ∈ syms, a < A.alphabetSize) (w : TableAssignment)
    (hPull : logupPullSat (compileDfaRoutingDescriptor A lt ld) (dfaPubAssignment syms) w dfaDeltaPull = true)
    (r : Nat) (hr : r < 1 <<< lt) :
    ∃ q < A.numStates,
      w "step" "st" r = Fp61.ofNat q ∧
      w "step" "nxt" r = Fp61.ofNat (A.step q (syms[r]?.getD 0)) ∧
      w "step" "nxt_acc" r = Fp61.ofNat (if A.acc (A.step q (syms[r]?.getD 0)) then 1 else 0) := by
  obtain ⟨j, hjLt, hTupEq, _⟩ := logupPullSat_sound_row (src := dfaStepTable lt) (tgt := dfaDeltaTable A ld)
    (dfa_find_step A lt ld) (dfa_find_delta A lt ld) hTraceLt hPull r hr rfl
  have hjLt' : j < 1 <<< ld := hjLt
  have hTup : dfaFpRow A ((dfaTransitionRows A)[j]?.getD [0, 0, A.step 0 0]) =
      [w "step" "st" r, Fp61.ofNat (syms[r]?.getD 0), w "step" "nxt" r, w "step" "nxt_acc" r] :=
    (dfa_delta_tuple A lt ld (dfaPubAssignment syms) w hjLt').symm.trans hTupEq
  obtain ⟨q, a, hqLt, haLt, hRowForm⟩ : ∃ q a, q < A.numStates ∧ a < A.alphabetSize ∧
      (dfaTransitionRows A)[j]?.getD [0, 0, A.step 0 0] = [q, a, A.step q a] := by
    cases hRawJ : (dfaTransitionRows A)[j]? with
    | none => exact ⟨0, 0, Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.1, hAlphaPos, rfl⟩
    | some row =>
      obtain ⟨q, a, hq, ha, hR⟩ := dfa_row_form A (List.mem_of_getElem? hRawJ)
      exact ⟨q, a, hq, ha, hR⟩
  rw [hRowForm] at hTup
  have hTup' : [Fp61.ofNat q, Fp61.ofNat a, Fp61.ofNat (A.step q a),
        Fp61.ofNat (if A.acc (A.step q a) then 1 else 0)] =
      [w "step" "st" r, Fp61.ofNat (syms[r]?.getD 0), w "step" "nxt" r, w "step" "nxt_acc" r] := hTup
  simp only [List.cons.injEq, and_true] at hTup'
  obtain ⟨hSt, hSym, hNxt, hAcc⟩ := hTup'
  have hSymAtLt : syms[r]?.getD 0 < A.alphabetSize := dfa_sym_lt hSymsAlpha (by omega)
  have haEq : a = syms[r]?.getD 0 :=
    fp61_ofNat_inj_lt (Nat.lt_trans haLt hAlphaLt) (Nat.lt_trans hSymAtLt hAlphaLt) hSym
  subst haEq
  exact ⟨q, hqLt, hSt.symm, hNxt.symm, hAcc.symm⟩

/-- A `step`-table bus term with constant multiplicity `1` contributes one tuple per trace row. -/
private theorem dfa_collect_step (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment)
    (op : String) (tuple : List EmitExpr) :
    linmemTermCollect (compileDfaRoutingDescriptor A lt ld) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      some ((List.range (1 <<< lt)).map fun r =>
        evalEmitTuple (evalEmitColAt (d := compileDfaRoutingDescriptor A lt ld) pub w (dfaStepTable lt) r)
          tuple) := by
  have hAll : ((List.range (1 <<< lt)).all fun _ =>
      Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true :=
    List.all_eq_true.mpr fun _ _ => by decide
  have hFilt : (List.range (1 <<< lt)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1) =
      List.range (1 <<< lt) :=
    List.filter_eq_self.mpr fun _ _ => by decide
  have h : linmemTermCollect (compileDfaRoutingDescriptor A lt ld) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      (if ((List.range (1 <<< lt)).all fun _ =>
          Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true then
        some (((List.range (1 <<< lt)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1)).map fun r =>
          evalEmitTuple (evalEmitColAt (d := compileDfaRoutingDescriptor A lt ld) pub w (dfaStepTable lt) r)
            tuple)
      else none) := rfl
  rw [h, ite_eq_left hAll, hFilt]

private theorem dfa_collect_cons {d : CanonicalDescriptor} {pub w : TableAssignment} (wantOp : String)
    (term : EmitLinMemTerm) (rest : List EmitLinMemTerm) {tups restTups : List (List Fp61)}
    (h1 : linmemTermCollect d pub w term = some tups)
    (h2 : collectLinMemOp d pub w wantOp rest = some restTups) :
    collectLinMemOp d pub w wantOp (term :: rest) =
      some (if term.op == wantOp then tups ++ restTups else restTups) := by
  have h : collectLinMemOp d pub w wantOp (term :: rest) =
      (match linmemTermCollect d pub w term, collectLinMemOp d pub w wantOp rest with
       | some tups, some restTups =>
         if term.op == wantOp then some (tups ++ restTups) else some restTups
       | _, _ => none) := rfl
  rw [h, h1, h2]
  cases term.op == wantOp <;> rfl

private theorem dfa_bnd_push (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileDfaRoutingDescriptor A lt ld) pub w
        { op := "push", table := "bnd", multiplicity := .col "push",
          tuple := [.col "pos", .col "init_st"] } =
      some [[Fp61.ofNat 0, Fp61.ofNat A.init]] := rfl

private theorem dfa_bnd_pop (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileDfaRoutingDescriptor A lt ld) pub w
        { op := "pop", table := "bnd", multiplicity := .col "pop",
          tuple := [.col "pos", .col "end_st"] } =
      some [[Fp61.ofNat (1 <<< lt), w "bnd" "end_st" 1]] := rfl

/-- Pushes of the `dfa_run` bus: `(i + 1, nxt_i)` per trace row, plus the boundary `(0, init)`. -/
private theorem dfa_collect_push (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileDfaRoutingDescriptor A lt ld) pub w "push" dfaRunBus.terms =
      some (((List.range (1 <<< lt)).map fun r =>
          [CommRingOps.add (Fp61.ofNat r) (Fp61.ofNat 1), w "step" "nxt" r]) ++
        [[Fp61.ofNat 0, Fp61.ofNat A.init]]) := by
  have h4 := dfa_collect_cons "push" _ [] (dfa_bnd_pop A lt ld pub w)
    (rfl : collectLinMemOp (compileDfaRoutingDescriptor A lt ld) pub w "push" [] = some [])
  have h3 := dfa_collect_cons "push" _ _ (dfa_bnd_push A lt ld pub w) h4
  have h2 := dfa_collect_cons "push" _ _ (dfa_collect_step A lt ld pub w "pop" [.col "i", .col "st"]) h3
  have h1 := dfa_collect_cons "push" _ _
    (dfa_collect_step A lt ld pub w "push" [.add [.col "i", .const 1], .col "nxt"]) h2
  exact h1

/-- Pops of the `dfa_run` bus: `(i, st_i)` per trace row, plus the boundary `(2^lt, end_st)`. -/
private theorem dfa_collect_pop (A : FinDfa) (lt ld : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileDfaRoutingDescriptor A lt ld) pub w "pop" dfaRunBus.terms =
      some (((List.range (1 <<< lt)).map fun r => [Fp61.ofNat r, w "step" "st" r]) ++
        [[Fp61.ofNat (1 <<< lt), w "bnd" "end_st" 1]]) := by
  have h4 := dfa_collect_cons "pop" _ [] (dfa_bnd_pop A lt ld pub w)
    (rfl : collectLinMemOp (compileDfaRoutingDescriptor A lt ld) pub w "pop" [] = some [])
  have h3 := dfa_collect_cons "pop" _ _ (dfa_bnd_push A lt ld pub w) h4
  have h2 := dfa_collect_cons "pop" _ _ (dfa_collect_step A lt ld pub w "pop" [.col "i", .col "st"]) h3
  have h1 := dfa_collect_cons "pop" _ _
    (dfa_collect_step A lt ld pub w "push" [.add [.col "i", .const 1], .col "nxt"]) h2
  exact h1

private theorem dfa_linmemBusSat_of_counts {d : CanonicalDescriptor} {pub w : TableAssignment}
    {b : EmitLinMemBus} {pushes pops : List (List Fp61)}
    (hOps : b.terms.all (fun tm => tm.op == "push" || tm.op == "pop") = true)
    (hPush : collectLinMemOp d pub w "push" b.terms = some pushes)
    (hPop : collectLinMemOp d pub w "pop" b.terms = some pops)
    (hCnt : ∀ tup : List Fp61, pushes.count tup = pops.count tup) :
    linmemBusSat d pub w b = true := by
  unfold linmemBusSat
  rw [hOps, hPush, hPop]
  simp only [Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro tup _
  exact hCnt tup

/-- A shifted chain plus its head has the same multiset as the full chain. -/
private theorem dfa_bus_counts (T : Nat) (f : Nat → List Fp61) (tup : List Fp61) :
    (((List.range T).map fun r => f (r + 1)) ++ [f 0]).count tup =
      ((List.range (T + 1)).map f).count tup := by
  simp only [List.count_append, range_succ_eq_cons_map, List.map_cons, List.map_map, List.count_cons,
    List.count_nil, Function.comp_def, Nat.zero_add]

private theorem dfa_gate_zero_of_one (x y : Fp61) (hy : y = Fp61.ofNat 1) :
    CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) y) CommRingOps.one) =
      Fp61.ofNat 0 := by
  subst hy; field_alg

/-- Transition row taken by the honest run at trace step `i`. -/
private def dfaStepNatRow (A : FinDfa) (syms : List Nat) (i : Nat) : List Nat :=
  [dfaPrefixStateFrom A A.init syms i, syms[i]?.getD 0,
   A.step (dfaPrefixStateFrom A A.init syms i) (syms[i]?.getD 0)]

private theorem dfaStepNatRow_mem {A : FinDfa} (hWF : A.WF) {syms : List Nat}
    (hSyms : ∀ a ∈ syms, a < A.alphabetSize) {i : Nat} (hi : i < syms.length) :
    dfaStepNatRow A syms i ∈ dfaTransitionRows A :=
  (mem_dfaTransitionRows_iff A _ _ _).mpr
    ⟨dfaPrefixStateFrom_lt hWF hSyms i (Nat.le_of_lt hi), dfa_sym_lt hSyms hi, rfl⟩

/-- **Constructive Soundness & Honest-Witness Completeness (`compileDfaRoutingDescriptor_sound_and_complete`)**. -/
theorem compileDfaRoutingDescriptor_sound_and_complete (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows))
    (syms : List Nat) (hSymsLen : syms.length = (1 <<< logTraceRows))
    (hSymsAlpha : ∀ a ∈ syms, a < A.alphabetSize) :
    (∀ witVal : TableAssignment,
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows) (dfaPubAssignment syms) witVal →
      finDfaAccepts A syms = true) ∧
    (finDfaAccepts A syms = true →
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows)
        (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)) := by
  have hTracePos : 1 ≤ 1 <<< logTraceRows := shiftLeft_one_pos logTraceRows
  have h0p : (0 : Nat) < p61 := by decide
  constructor
  · intro witVal hSatProp
    obtain ⟨hGate, hPull, hBus⟩ :=
      (dfa_sat_iff A logTraceRows logDeltaRows (dfaPubAssignment syms) witVal).mp hSatProp
    have hStepTrans := dfa_step_trans A hWF hAlphaPos hAlphaLt logTraceRows logDeltaRows hTraceLt
      syms hSymsLen hSymsAlpha witVal hPull
    obtain ⟨pushes, pops, hPushEq, hPopEq, hCnt, _⟩ := linmemBusSat_sound_counts hBus
    have hPushes := (dfa_collect_push A logTraceRows logDeltaRows (dfaPubAssignment syms) witVal).symm.trans
      hPushEq
    have hPops := (dfa_collect_pop A logTraceRows logDeltaRows (dfaPubAssignment syms) witVal).symm.trans
      hPopEq
    cases hPushes
    cases hPops
    have hPopInPush : ∀ tup : List Fp61,
        tup ∈ ((List.range (1 <<< logTraceRows)).map fun r => [Fp61.ofNat r, witVal "step" "st" r]) ++
          [[Fp61.ofNat (1 <<< logTraceRows), witVal "bnd" "end_st" 1]] →
        tup ∈ ((List.range (1 <<< logTraceRows)).map fun r =>
            [CommRingOps.add (Fp61.ofNat r) (Fp61.ofNat 1), witVal "step" "nxt" r]) ++
          [[Fp61.ofNat 0, Fp61.ofNat A.init]] := by
      intro tup htup
      have hPos := List.count_pos_iff.mpr htup
      rw [← hCnt tup] at hPos
      exact List.count_pos_iff.mp hPos
    have hChain : ∀ r, r < 1 <<< logTraceRows →
        witVal "step" "st" r = Fp61.ofNat (dfaPrefixStateFrom A A.init syms r) ∧
        witVal "step" "nxt" r = Fp61.ofNat (dfaPrefixStateFrom A A.init syms (r + 1)) := by
      intro r
      induction r with
      | zero =>
        intro hr0
        have hPop0 : [Fp61.ofNat 0, witVal "step" "st" 0] ∈
            ((List.range (1 <<< logTraceRows)).map fun r => [Fp61.ofNat r, witVal "step" "st" r]) ++
              [[Fp61.ofNat (1 <<< logTraceRows), witVal "bnd" "end_st" 1]] :=
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨0, List.mem_range.mpr hr0, rfl⟩))
        have hSt0 : witVal "step" "st" 0 = Fp61.ofNat A.init := by
          rcases List.mem_append.mp (hPopInPush _ hPop0) with hStepM | hBndM
          · exfalso
            rcases List.mem_map.mp hStepM with ⟨k, hk, hkEq⟩
            rw [List.mem_range] at hk
            simp only [List.cons.injEq, and_true] at hkEq
            rw [← Fp61.ofNat_add_ring k 1] at hkEq
            have := fp61_ofNat_inj_lt (by omega : k + 1 < p61) h0p hkEq.1
            omega
          · simp only [List.mem_singleton, List.cons.injEq, and_true] at hBndM
            exact hBndM.2
        obtain ⟨q, hqLt, hStQ, hNxtQ, _⟩ := hStepTrans 0 hr0
        have hqInit : q = A.init :=
          fp61_ofNat_inj_lt (Nat.lt_trans hqLt hStatesLt) (Nat.lt_trans hWF.1 hStatesLt)
            (hStQ.symm.trans hSt0)
        subst hqInit
        exact ⟨hSt0, hNxtQ⟩
      | succ m ih =>
        intro hm1
        obtain ⟨_, hNxtM⟩ := ih (by omega)
        have hPopM1 : [Fp61.ofNat (m + 1), witVal "step" "st" (m + 1)] ∈
            ((List.range (1 <<< logTraceRows)).map fun r => [Fp61.ofNat r, witVal "step" "st" r]) ++
              [[Fp61.ofNat (1 <<< logTraceRows), witVal "bnd" "end_st" 1]] :=
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨m + 1, List.mem_range.mpr hm1, rfl⟩))
        have hStM1 : witVal "step" "st" (m + 1) = witVal "step" "nxt" m := by
          rcases List.mem_append.mp (hPopInPush _ hPopM1) with hStepM | hBndM
          · rcases List.mem_map.mp hStepM with ⟨k, hk, hkEq⟩
            rw [List.mem_range] at hk
            simp only [List.cons.injEq, and_true] at hkEq
            rw [← Fp61.ofNat_add_ring k 1] at hkEq
            have hkEqM : k + 1 = m + 1 :=
              fp61_ofNat_inj_lt (by omega : k + 1 < p61) (by omega : m + 1 < p61) hkEq.1
            have hkm : k = m := by omega
            subst hkm
            exact hkEq.2.symm
          · exfalso
            simp only [List.mem_singleton, List.cons.injEq, and_true] at hBndM
            have := fp61_ofNat_inj_lt (by omega : m + 1 < p61) h0p hBndM.1
            omega
        rw [hNxtM] at hStM1
        obtain ⟨q, hqLt, hStQ, hNxtQ, _⟩ := hStepTrans (m + 1) hm1
        have hPrefLt := dfaPrefixStateFrom_lt hWF hSymsAlpha (m + 1) (by omega)
        have hqEq : q = dfaPrefixStateFrom A A.init syms (m + 1) :=
          fp61_ofNat_inj_lt (Nat.lt_trans hqLt hStatesLt) (Nat.lt_trans hPrefLt hStatesLt)
            (hStQ.symm.trans hStM1)
        subst hqEq
        exact ⟨hStM1, hNxtQ⟩
    have hLastLt : (1 <<< logTraceRows) - 1 < 1 <<< logTraceRows := by omega
    have hLastGate := (dfa_gate_sat_iff A logTraceRows logDeltaRows (dfaPubAssignment syms) witVal).mp hGate
      ((1 <<< logTraceRows) - 1) hLastLt
    rw [dfa_isLast_last (1 <<< logTraceRows)] at hLastGate
    have hNxtAccLast : witVal "step" "nxt_acc" ((1 <<< logTraceRows) - 1) = Fp61.ofNat 1 := by
      rcases fp61_mul2_eq_zero hLastGate with hBad | hSub
      · exact absurd hBad (by decide)
      · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
    obtain ⟨qL, hqLLt, hStL, _, hAccL⟩ := hStepTrans ((1 <<< logTraceRows) - 1) hLastLt
    obtain ⟨hChainStL, _⟩ := hChain ((1 <<< logTraceRows) - 1) hLastLt
    have hPrefLLt := dfaPrefixStateFrom_lt hWF hSymsAlpha ((1 <<< logTraceRows) - 1) (by omega)
    have hqLEq : qL = dfaPrefixStateFrom A A.init syms ((1 <<< logTraceRows) - 1) :=
      fp61_ofNat_inj_lt (Nat.lt_trans hqLLt hStatesLt) (Nat.lt_trans hPrefLLt hStatesLt)
        (hStL.symm.trans hChainStL)
    subst hqLEq
    rw [hNxtAccLast] at hAccL
    have hStepEqFull :
        A.step (dfaPrefixStateFrom A A.init syms ((1 <<< logTraceRows) - 1))
          (syms[(1 <<< logTraceRows) - 1]?.getD 0) = finDfaRunFrom A A.init syms := by
      have h1 : dfaPrefixStateFrom A A.init syms (((1 <<< logTraceRows) - 1) + 1) =
          A.step (dfaPrefixStateFrom A A.init syms ((1 <<< logTraceRows) - 1))
            (syms[(1 <<< logTraceRows) - 1]?.getD 0) := rfl
      rw [← h1, show ((1 <<< logTraceRows) - 1) + 1 = syms.length by omega, dfaPrefixStateFrom_full]
    rw [hStepEqFull] at hAccL
    unfold finDfaAccepts
    cases hAccVal : A.acc (finDfaRunFrom A A.init syms)
    · rw [hAccVal] at hAccL
      exact absurd hAccL (by decide)
    · rfl
  · intro hAcc
    refine (dfa_sat_iff A logTraceRows logDeltaRows (dfaPubAssignment syms)
      (honestDfaWitness A logTraceRows syms)).mpr ⟨?_, ?_, ?_⟩
    · refine (dfa_gate_sat_iff A logTraceRows logDeltaRows _ _).mpr fun r hr => ?_
      by_cases hLast : r = (1 <<< logTraceRows) - 1
      · have hFull : dfaPrefixStateFrom A A.init syms (r + 1) = finDfaRunFrom A A.init syms := by
          rw [show r + 1 = syms.length by omega, dfaPrefixStateFrom_full]
        have hAccT : A.acc (dfaPrefixStateFrom A A.init syms (r + 1)) = true := by
          rw [hFull]; exact hAcc
        exact dfa_gate_zero_of_one _ _
          (congrArg (fun b : Bool => Fp61.ofNat (if b then 1 else 0)) hAccT)
      · rw [dfa_isLast_not_last (by omega)]
        exact LawfulCommRing.zero_mul _
    · have hNd : ((dfaTransitionRows A).map (dfaFpRow A)).Nodup :=
        nodup_map_inj_on (dfaFpRow A) (dfaTransitionRows_nodup A)
          (fun x hx y hy h => dfaFpRow_inj A hStatesLt hAlphaLt hx hy h)
      have hStepTup : ∀ i,
          evalEmitTuple (evalEmitColAt (d := compileDfaRoutingDescriptor A logTraceRows logDeltaRows)
              (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms) (dfaStepTable logTraceRows) i)
            dfaDeltaPull.sourceTuple = dfaFpRow A (dfaStepNatRow A syms i) := fun _ => rfl
      refine logupPullSat_complete_of_rawRows ((dfaTransitionRows A).map (dfaFpRow A))
        (dfa_find_step A logTraceRows logDeltaRows) (dfa_find_delta A logTraceRows logDeltaRows)
        hNd (by rw [List.length_map]; exact hDeltaFit) ?_ ?_ (fun _ _ => .inr rfl) ?_
      · intro j hj
        have hj' : j < (dfaTransitionRows A).length := by rw [List.length_map] at hj; exact hj
        rw [dfa_delta_tuple A logTraceRows logDeltaRows _ _ (Nat.lt_of_lt_of_le hj' hDeltaFit),
          List.getElem_map, List.getElem?_eq_getElem hj', Option.getD_some]
      · intro j _
        have hW : evalEmitExpr
              (evalEmitColAt (d := compileDfaRoutingDescriptor A logTraceRows logDeltaRows)
                (dfaPubAssignment syms) (honestDfaWitness A logTraceRows syms)
                (dfaDeltaTable A logDeltaRows) j)
              (.col dfaDeltaPull.multiplicity) =
            (match (dfaTransitionRows A)[j]? with
             | some row =>
               Fp61.ofNat (((List.range (1 <<< logTraceRows)).filter
                 (fun i => dfaStepNatRow A syms i == row)).length)
             | none => Fp61.ofNat 0) := rfl
        rw [hW]
        by_cases hj : j < ((dfaTransitionRows A).map (dfaFpRow A)).length
        · have hj' : j < (dfaTransitionRows A).length := by rw [List.length_map] at hj; exact hj
          rw [dite_eq_left hj, List.getElem?_eq_getElem hj']
          refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr fun i hi => ?_)
          have hiLt : i < syms.length := by rw [hSymsLen]; exact List.mem_range.mp hi
          rw [List.getElem_map, hStepTup i,
            dfaFpRow_beq A hStatesLt hAlphaLt (dfaStepNatRow_mem hWF hSymsAlpha hiLt)
              (List.getElem_mem hj')]
          rfl
        · have hj' : (dfaTransitionRows A).length ≤ j := by
            rw [List.length_map] at hj; exact Nat.le_of_not_lt hj
          rw [dite_eq_right hj, List.getElem?_eq_none hj']
      · intro r hr _
        have hrLt : r < syms.length := by rw [hSymsLen]; exact hr
        rw [hStepTup r]
        exact List.mem_map.mpr ⟨_, dfaStepNatRow_mem hWF hSymsAlpha hrLt, rfl⟩
    · have hP : (((List.range (1 <<< logTraceRows)).map fun r =>
            [CommRingOps.add (Fp61.ofNat r) (Fp61.ofNat 1),
             honestDfaWitness A logTraceRows syms "step" "nxt" r]) ++
            [[Fp61.ofNat 0, Fp61.ofNat A.init]]) =
          ((List.range (1 <<< logTraceRows)).map fun r =>
            [Fp61.ofNat (r + 1), Fp61.ofNat (dfaPrefixStateFrom A A.init syms (r + 1))]) ++
            [[Fp61.ofNat 0, Fp61.ofNat (dfaPrefixStateFrom A A.init syms 0)]] :=
        congrArg (· ++ [[Fp61.ofNat 0, Fp61.ofNat A.init]])
          (List.map_congr_left fun r _ =>
            congrArg (fun x => [x, Fp61.ofNat (dfaPrefixStateFrom A A.init syms (r + 1))])
              (Fp61.ofNat_add_ring r 1).symm)
      have hQ : (((List.range (1 <<< logTraceRows)).map fun r =>
            [Fp61.ofNat r, honestDfaWitness A logTraceRows syms "step" "st" r]) ++
            [[Fp61.ofNat (1 <<< logTraceRows), honestDfaWitness A logTraceRows syms "bnd" "end_st" 1]]) =
          (List.range ((1 <<< logTraceRows) + 1)).map fun r =>
            [Fp61.ofNat r, Fp61.ofNat (dfaPrefixStateFrom A A.init syms r)] :=
        ((congrArg (List.map fun r => [Fp61.ofNat r, Fp61.ofNat (dfaPrefixStateFrom A A.init syms r)])
          List.range_succ).trans List.map_append).symm
      exact dfa_linmemBusSat_of_counts rfl
        ((dfa_collect_push A logTraceRows logDeltaRows _ _).trans (congrArg some hP))
        ((dfa_collect_pop A logTraceRows logDeltaRows _ _).trans (congrArg some hQ))
        (dfa_bus_counts (1 <<< logTraceRows)
          (fun r => [Fp61.ofNat r, Fp61.ofNat (dfaPrefixStateFrom A A.init syms r)]))

theorem compileDfaRoutingDescriptor_sat_iff (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows))
    (syms : List Nat) (hSymsLen : syms.length = (1 <<< logTraceRows))
    (hSymsAlpha : ∀ a ∈ syms, a < A.alphabetSize) :
    (∃ witVal : TableAssignment,
      Sat (compileDfaRoutingDescriptor A logTraceRows logDeltaRows) (dfaPubAssignment syms) witVal) ↔
    finDfaAccepts A syms = true := by
  have h := compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
    logTraceRows logDeltaRows hTraceLt hDeltaFit syms hSymsLen hSymsAlpha
  exact ⟨fun ⟨w, hw⟩ => h.1 w hw, fun hAcc => ⟨honestDfaWitness A logTraceRows syms, h.2 hAcc⟩⟩

def mutantUnpinnedIsLastDfaDescriptor : CanonicalDescriptor :=
  let base := compileDfaRoutingDescriptor routingDfaModel 2 3
  { base with
    tables := base.tables.map fun t =>
      if t.name == "step" then
        { t with columns := [
            .preprocessedIndex "i", .pubCol "sym", .committed "is_last",
            .committed "st", .committed "nxt", .committed "nxt_acc"] }
      else t
    polyGates := mkBoolGate "is_last_bool" "step" "is_last" :: base.polyGates }

theorem falsifier_unpinned_is_last_accepts_rejected_word :
    let rejectedWord : List Nat := [0, 0, 0, 0]
    let forgedWit : TableAssignment := fun tbl col r =>
      if tbl == "step" && col == "is_last" then Fp61.ofNat 0
      else honestDfaWitness routingDfaModel 2 rejectedWord tbl col r
    finDfaAccepts routingDfaModel rejectedWord = false ∧
    descriptorSat mutantUnpinnedIsLastDfaDescriptor (dfaPubAssignment rejectedWord) forgedWit = true ∧
    (∀ anyWit : TableAssignment,
      descriptorSat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment rejectedWord) anyWit = false) := by
  have hRej : finDfaAccepts routingDfaModel [0, 0, 0, 0] = false := by decide
  refine ⟨hRej, by decide, fun anyWit => ?_⟩
  cases hS : descriptorSat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment [0, 0, 0, 0]) anyWit
  · rfl
  · exfalso
    have hSatAny : Sat (compileDfaRoutingDescriptor routingDfaModel 2 3) (dfaPubAssignment [0, 0, 0, 0]) anyWit :=
      (checkSatBool_iff_sat _ _ _).mp hS
    have hAcc := (compileDfaRoutingDescriptor_sat_iff routingDfaModel routingDfaModel_wf
      (by decide) (by decide) (by decide) 2 3 (by decide) (by decide) [0, 0, 0, 0] (by decide) (by decide)).mp
      ⟨anyWit, hSatAny⟩
    rw [hRej] at hAcc; cases hAcc

def dfaWordLang (A : FinDfa) (logTraceRows : Nat) : Lang where
  Stmt := { syms : List Nat // syms.length = (1 <<< logTraceRows) ∧ ∀ a ∈ syms, a < A.alphabetSize }
  Wit := Unit
  Rel := fun s _ => finDfaAccepts A s.1 = true

def dfaToDescriptorPass (A : FinDfa) (hWF : A.WF)
    (hAlphaPos : 0 < A.alphabetSize)
    (hStatesLt : A.numStates < p61) (hAlphaLt : A.alphabetSize < p61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : (1 <<< logTraceRows) < p61)
    (hDeltaFit : (dfaTransitionRows A).length ≤ (1 <<< logDeltaRows)) :
    Pass (dfaWordLang A logTraceRows) descriptorSatLang where
  fwd s := (compileDfaRoutingDescriptor A logTraceRows logDeltaRows, dfaPubAssignment s.1)
  wit s _ := honestDfaWitness A logTraceRows s.1
  back _ _ := ()
  grade := {}
  complete s _ hAcc :=
    (compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
      logTraceRows logDeltaRows hTraceLt hDeltaFit s.1 s.2.1 s.2.2).2 hAcc
  sound s w' hSat :=
    (compileDfaRoutingDescriptor_sound_and_complete A hWF hAlphaPos hStatesLt hAlphaLt
      logTraceRows logDeltaRows hTraceLt hDeltaFit s.1 s.2.1 s.2.2).1 w' hSat

/-! ## 3. `compileKripkeBoxDiamondDescriptor_sound` (`kripke_box`) + Mutation Refutation -/

private theorem mem_of_nodup_len_eq_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hNd : xs.Nodup) (hLen : xs.length = ys.length)
    (hSub : ∀ x ∈ xs, x ∈ ys) :
    ∀ y ∈ ys, y ∈ xs := by
  intro y hy
  exact Decidable.byContradiction fun hNot => by
    have hSubErase : ∀ x ∈ xs, x ∈ ys.erase y := fun x hx =>
      (mem_erase_other (fun (heq : x = y) => hNot (heq ▸ hx))).mpr (hSub x hx)
    have hLe := nodup_sublist_len_le xs (ys.erase y) hNd hSubErase
    have hEr := length_erase_member hy
    have hPos := List.length_pos_of_mem hy
    omega

/-- Row-wise reading of a satisfied polynomial gate on its (resolved) table. -/
private theorem kripke_polyGate_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {g : EmitPolyGate} {t : EmitTable}
    (hT : d.tables.find? (fun t => t.name == g.table) = some t)
    (hSat : polyGateSat d pub w g = true) (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalEmitExpr (evalEmitColAt pub w t r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at hSat
  rw [hT] at hSat
  exact beq_iff_eq.mp (List.all_eq_true.mp hSat r (List.mem_range.mpr hr))

/-- Weighted-multiplicity balance of a satisfied `LogUp` pull at any tuple occurring on either side. -/
private theorem kripke_logup_balance {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hSat : logupPullSat d pub w p = true) (tup : List Fp61)
    (hMem : (∃ r < 1 <<< src.logRows, evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple = tup) ∨
      (∃ j < 1 <<< tgt.logRows, evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple = tup))
    (hOne : p.extraSources = [] := by rfl) :
    tupleWeightSum ((List.range (1 <<< src.logRows)).map fun r =>
        (evalEmitExpr (evalEmitColAt pub w src r) p.selector,
         evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple)) tup =
    tupleWeightSum ((List.range (1 <<< tgt.logRows)).map fun j =>
        (evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity),
         evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple)) tup := by
  rw [logupPullSat_eq_one hSrc hTgt hOne] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  rcases hMem with ⟨r, hr, rfl⟩ | ⟨j, hj, rfl⟩
  · exact hSat.2 (_, _) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)))
  · exact hSat.2 (_, _) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))

/-- On an index-keyed target (`[id, val]` tuples), the only row matching `[u, c]` is row `u`. -/
private theorem kripke_tupleWeightSum_id_single (wtF valF : Nat → Fp61) (u : Nat) (c : Fp61)
    (hu : u < p61) (hVal : valF u = c) :
    ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, k < p61) →
      tupleWeightSum (ks.map fun k => (wtF k, [Fp61.ofNat k, valF k])) [Fp61.ofNat u, c] =
        if u ∈ ks then wtF u else Fp61.ofNat 0
  | [], _, _ => by simp only [List.map_nil, tupleWeightSum, List.not_mem_nil, ↓reduceIte]
  | k :: rest, hNd, hBnd => by
    rw [List.nodup_cons] at hNd
    have ih := kripke_tupleWeightSum_id_single wtF valF u c hu hVal rest hNd.2
      (fun x hx => hBnd x (List.mem_cons_of_mem k hx))
    by_cases hku : k = u
    · subst hku
      simp only [List.map_cons, tupleWeightSum, ih, hVal, beq_self_eq_true, ↓reduceIte,
        List.mem_cons_self, hNd.1, fp61_add_ofNat_zero]
    · have hNe : ([Fp61.ofNat k, valF k] == [Fp61.ofNat u, c]) = false :=
        beq_eq_false_iff_ne.mpr fun h =>
          hku (fp61_ofNat_inj_lt (hBnd k List.mem_cons_self) hu (List.head_eq_of_cons_eq h))
      have hku' : ¬u = k := fun h => hku h.symm
      simp only [List.map_cons, tupleWeightSum, ih, hNe, Bool.false_eq_true, ↓reduceIte,
        fp61_ofNat_zero_add, List.mem_cons, hku', false_or]

/-- A filter of `List.range N` whose predicate has at most one solution has length `≤ 1`. -/
private theorem kripke_filter_length_le_one (P : Nat → Bool) (N : Nat)
    (hUniq : ∀ a < N, ∀ b < N, P a = true → P b = true → a = b) :
    ((List.range N).filter P).length ≤ 1 := by
  have hNd : ((List.range N).filter P).Nodup := List.Pairwise.filter P List.nodup_range
  cases hF : (List.range N).filter P with
  | nil => exact Nat.zero_le _
  | cons r₁ rest =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons r₂ tl =>
      exfalso
      have hr1 : r₁ ∈ (List.range N).filter P := by rw [hF]; exact List.mem_cons_self
      have hr2 : r₂ ∈ (List.range N).filter P := by
        rw [hF]; exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨hr1R, hP1⟩ := List.mem_filter.mp hr1
      obtain ⟨hr2R, hP2⟩ := List.mem_filter.mp hr2
      have hEq := hUniq r₁ (List.mem_range.mp hr1R) r₂ (List.mem_range.mp hr2R) hP1 hP2
      rw [hF, List.nodup_cons] at hNd
      exact hNd.1 (hEq ▸ List.mem_cons_self)

/-- Well-formed Kripke frame public inputs for `compileKripkeBoxDiamondDescriptor`. -/
def KripkeBoxDiaFrameWF (logWorlds logRels : Nat) (pub : TableAssignment) : Prop :=
  let W := 1 <<< logWorlds
  let R := 1 <<< logRels
  (∀ j < R, pub "rel" "live" j = Fp61.ofNat 0 ∨ pub "rel" "live" j = Fp61.ofNat 1) ∧
  (∀ j < R, pub "rel" "live" j = Fp61.ofNat 1 →
    ∃ u < W, ∃ v < W, pub "rel" "src" j = Fp61.ofNat u ∧ pub "rel" "dst" j = Fp61.ofNat v) ∧
  (∀ j₁ < R, ∀ j₂ < R,
    pub "rel" "live" j₁ = Fp61.ofNat 1 → pub "rel" "live" j₂ = Fp61.ofNat 1 →
    pub "rel" "src" j₁ = pub "rel" "src" j₂ → pub "rel" "dst" j₁ = pub "rel" "dst" j₂ → j₁ = j₂) ∧
  (∀ u < W, pub "world" "out_deg" u =
    Fp61.ofNat (((List.range R).filter
      (fun j => pub "rel" "live" j == Fp61.ofNat 1 && pub "rel" "src" j == Fp61.ofNat u)).length))

/-- **Parametric Kripke `□/◇` Soundness (`compileKripkeBoxDiamondDescriptor_sound`)**:
    Whenever `Sat (compileKripkeBoxDiamondDescriptor logWorlds logRels logEdges) pub wit` holds on a
    well-formed Kripke frame (`W, R, E < p61`):
    1. **Non-Omission `□`**: Every world `u < W` claiming `claim_box = 1` satisfies `p(v) = 1` at
       **every** live successor `v` of `u` in `"rel"` (no successor can be omitted or duplicated);
    2. **Witnessed `◇`**: Every world `u < W` claiming `claim_dia = 1` has a genuine live edge
       `(u, v)` in `"rel"` with `v < W` and `q(v) = 1`. -/
theorem compileKripkeBoxDiamondDescriptor_sound (logWorlds logRels logEdges : Nat)
    (hWLt : (1 <<< logWorlds) < p61) (hRLt : (1 <<< logRels) < p61) (hELt : (1 <<< logEdges) < p61)
    (pub wit : TableAssignment)
    (hFrame : KripkeBoxDiaFrameWF logWorlds logRels pub)
    (hSat : Sat (compileKripkeBoxDiamondDescriptor logWorlds logRels logEdges) pub wit) :
    (∀ u < 1 <<< logWorlds, pub "world" "claim_box" u = Fp61.ofNat 1 →
      ∀ j < 1 <<< logRels,
        pub "rel" "live" j = Fp61.ofNat 1 → pub "rel" "src" j = Fp61.ofNat u →
        ∃ v < 1 <<< logWorlds, pub "rel" "dst" j = Fp61.ofNat v ∧ pub "world" "p" v = Fp61.ofNat 1) ∧
    (∀ u < 1 <<< logWorlds, pub "world" "claim_dia" u = Fp61.ofNat 1 →
      ∃ j < 1 <<< logRels, ∃ v < 1 <<< logWorlds,
        pub "rel" "live" j = Fp61.ofNat 1 ∧
        pub "rel" "src" j = Fp61.ofNat u ∧
        pub "rel" "dst" j = Fp61.ofNat v ∧
        pub "world" "q" v = Fp61.ofNat 1) := by
  let d := compileKripkeBoxDiamondDescriptor logWorlds logRels logEdges
  obtain ⟨_, hLiveEndpoints, hRelNodup, hOutDeg⟩ := hFrame
  rcases hSat with ⟨hGates, hLogups, _, _⟩
  let tWorld : EmitTable := d.tables[0]'(by show 0 < 3; decide)
  let tRel : EmitTable := d.tables[1]'(by show 1 < 3; decide)
  let tEdge : EmitTable := d.tables[2]'(by show 2 < 3; decide)
  have hG : ∀ (i : Nat) (h : i < 9), polyGateSat d pub wit (d.polyGates[i]'h) = true :=
    fun i h => hGates _ (List.getElem_mem h)
  have hL : ∀ (i : Nat) (h : i < 5), logupPullSat d pub wit (d.logupPulls[i]'h) = true :=
    fun i h => hLogups _ (List.getElem_mem h)
  -- Gate readings:
  have hActBool : ∀ e < 1 <<< logEdges,
      wit "edge" "active" e = Fp61.ofNat 0 ∨ wit "edge" "active" e = Fp61.ofNat 1 :=
    fun e he => fp61_bool_of_mul_sub_one (x := wit "edge" "active" e)
      (kripke_polyGate_row (t := tEdge) rfl (hG 2 (by decide)) e he)
  have hUseBool : ∀ j < 1 <<< logRels,
      wit "rel" "use_box" j = Fp61.ofNat 0 ∨ wit "rel" "use_box" j = Fp61.ofNat 1 :=
    fun j hj => fp61_bool_of_mul_sub_one (x := wit "rel" "use_box" j)
      (kripke_polyGate_row (t := tRel) rfl (hG 3 (by decide)) j hj)
  have hClaimBox : ∀ u < 1 <<< logWorlds,
      pub "world" "claim_box" u = Fp61.ofNat 1 → wit "world" "box" u = Fp61.ofNat 1 := by
    intro u hu hCl
    have hr : CommRingOps.mul (pub "world" "claim_box" u)
        (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit "world" "box" u)) CommRingOps.one) =
        Fp61.ofNat 0 :=
      kripke_polyGate_row (t := tWorld) rfl (hG 4 (by decide)) u hu
    rw [hCl] at hr
    rcases fp61_mul2_eq_zero hr with h1 | hSub
    · exact absurd h1 (by decide)
    · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
  have hClaimDia : ∀ u < 1 <<< logWorlds,
      pub "world" "claim_dia" u = Fp61.ofNat 1 → wit "world" "dia" u = Fp61.ofNat 1 := by
    intro u hu hCl
    have hr : CommRingOps.mul (pub "world" "claim_dia" u)
        (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit "world" "dia" u)) CommRingOps.one) =
        Fp61.ofNat 0 :=
      kripke_polyGate_row (t := tWorld) rfl (hG 5 (by decide)) u hu
    rw [hCl] at hr
    rcases fp61_mul2_eq_zero hr with h1 | hSub
    · exact absurd h1 (by decide)
    · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
  have hBoxSucc : ∀ e < 1 <<< logEdges, wit "edge" "active" e = Fp61.ofNat 1 →
      wit "edge" "src_box" e = Fp61.ofNat 1 → wit "edge" "dst_p" e = Fp61.ofNat 1 := by
    intro e he hAct hSB
    have hr : CommRingOps.mul (wit "edge" "active" e)
        (CommRingOps.mul (wit "edge" "src_box" e)
          (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit "edge" "dst_p" e)) CommRingOps.one)) =
        Fp61.ofNat 0 :=
      kripke_polyGate_row (t := tEdge) rfl (hG 6 (by decide)) e he
    rw [hAct, hSB] at hr
    rcases fp61_mul3_eq_zero hr with h1 | h2 | hSub
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
  have hUseLive : ∀ j < 1 <<< logRels,
      wit "rel" "use_box" j ≠ Fp61.ofNat 0 → pub "rel" "live" j = Fp61.ofNat 1 := by
    intro j hj hNz
    have hr : CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "rel" "live" j))
        (CommRingOps.mul (wit "rel" "use_box" j) CommRingOps.one) = Fp61.ofNat 0 :=
      kripke_polyGate_row (t := tRel) rfl (hG 7 (by decide)) j hj
    rcases fp61_mul2_eq_zero hr with hSub | hU0
    · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
    · exact absurd hU0 hNz
  have hDiaLive : ∀ j < 1 <<< logRels,
      wit "rel" "m_dia" j ≠ Fp61.ofNat 0 → pub "rel" "live" j = Fp61.ofNat 1 := by
    intro j hj hNz
    have hr : CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "rel" "live" j))
        (CommRingOps.mul (wit "rel" "m_dia" j) CommRingOps.one) = Fp61.ofNat 0 :=
      kripke_polyGate_row (t := tRel) rfl (hG 8 (by decide)) j hj
    rcases fp61_mul2_eq_zero hr with hSub | hM0
    · exact (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
    · exact absurd hM0 hNz
  constructor
  · -- Part 1: `□` non-omission soundness.
    intro u hu hClBox j hj hLiveJ hSrcJ
    obtain ⟨_, _, v, hvLt, _, hDstJ⟩ := hLiveEndpoints j hj hLiveJ
    have hBoxU : wit "world" "box" u = Fp61.ofNat 1 := hClaimBox u hu hClBox
    -- Active edge rows claiming `(src = u, src_box = 1)`, and live `rel` rows out of `u`:
    let actU := (List.range (1 <<< logEdges)).filter fun e =>
      wit "edge" "active" e == Fp61.ofNat 1 &&
      [wit "edge" "src" e, wit "edge" "src_box" e] == [Fp61.ofNat u, Fp61.ofNat 1]
    let liveU := (List.range (1 <<< logRels)).filter fun r =>
      pub "rel" "live" r == Fp61.ofNat 1 && pub "rel" "src" r == Fp61.ofNat u
    have hActULe : actU.length ≤ 1 <<< logEdges :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
    have hLiveULe : liveU.length ≤ 1 <<< logRels :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
    -- From `box_degree`: `actU.length = liveU.length`.
    have hActULen : actU.length = liveU.length := by
      have hBal : tupleWeightSum ((List.range (1 <<< logEdges)).map fun e =>
            (wit "edge" "active" e, [wit "edge" "src" e, wit "edge" "src_box" e]))
            [Fp61.ofNat u, Fp61.ofNat 1] =
          tupleWeightSum ((List.range (1 <<< logWorlds)).map fun k =>
            (pub "world" "out_deg" k, [Fp61.ofNat k, wit "world" "box" k]))
            [Fp61.ofNat u, Fp61.ofNat 1] :=
        kripke_logup_balance (src := tEdge) (tgt := tWorld) rfl rfl (hL 0 (by decide)) _
          (.inr ⟨u, hu, congrArg (fun x => [Fp61.ofNat u, x]) hBoxU⟩)
      have hSrcW := tupleWeightSum_bool_map
        (fun e => wit "edge" "active" e)
        (fun e => [wit "edge" "src" e, wit "edge" "src_box" e])
        (List.range (1 <<< logEdges)) [Fp61.ofNat u, Fp61.ofNat 1]
        (fun e he => hActBool e (List.mem_range.mp he))
      have hTgtW := kripke_tupleWeightSum_id_single
        (fun k => pub "world" "out_deg" k) (fun k => wit "world" "box" k) u (Fp61.ofNat 1)
        (Nat.lt_trans hu hWLt) hBoxU (List.range (1 <<< logWorlds)) List.nodup_range
        (fun k hk => Nat.lt_trans (List.mem_range.mp hk) hWLt)
      simp only [List.mem_range.mpr hu, ↓reduceIte] at hTgtW
      have hFp : Fp61.ofNat actU.length = Fp61.ofNat liveU.length :=
        (hSrcW.symm.trans hBal).trans (hTgtW.trans (hOutDeg u hu))
      exact fp61_ofNat_inj_lt (Nat.lt_of_le_of_lt hActULe hELt) (Nat.lt_of_le_of_lt hLiveULe hRLt) hFp
    -- Every `e ∈ actU` lands on a live `rel` row out of `u` (via `edge_in_rel` + `use_box_live`):
    have hActInLive : ∀ e ∈ actU, wit "edge" "dst" e ∈ liveU.map (pub "rel" "dst") := by
      intro e heMem
      obtain ⟨heR, hCondE⟩ := List.mem_filter.mp heMem
      have heLt : e < 1 <<< logEdges := List.mem_range.mp heR
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hCondE
      obtain ⟨rRel, hrRelLt, hTupEq, hUseNz⟩ : ∃ r < 1 <<< logRels,
          [pub "rel" "src" r, pub "rel" "dst" r] = [wit "edge" "src" e, wit "edge" "dst" e] ∧
          wit "rel" "use_box" r ≠ Fp61.ofNat 0 :=
        logupPullSat_sound_row (src := tEdge) (tgt := tRel) rfl rfl hELt (hL 2 (by decide)) e heLt hCondE.1
      simp only [List.cons.injEq, and_true] at hTupEq
      have hLiveR := hUseLive rRel hrRelLt hUseNz
      have hrInLiveU : rRel ∈ liveU := List.mem_filter.mpr
        ⟨List.mem_range.mpr hrRelLt,
         Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hLiveR, beq_iff_eq.mpr (hTupEq.1.trans hCondE.2.1)⟩⟩
      exact hTupEq.2 ▸ List.mem_map_of_mem hrInLiveU
    -- `actU.map dst` has no duplicates (no duplicate neighbor pull):
    have hActDstNodup : (actU.map (wit "edge" "dst")).Nodup := by
      apply nodup_map_of_lt_inj (wit "edge" "dst") actU
        (List.Pairwise.filter _ (pairwise_lt_range (1 <<< logEdges)))
      intro e₁ he₁ e₂ he₂ heLt12 hDstEq
      obtain ⟨he₁R, hC₁⟩ := List.mem_filter.mp he₁
      obtain ⟨he₂R, hC₂⟩ := List.mem_filter.mp he₂
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hC₁ hC₂
      -- Both `e₁ ≠ e₂` contribute `+1` to `[u, dst e₁]` on the source side of `edge_in_rel`.
      let dupFilt := (List.range (1 <<< logEdges)).filter fun r =>
        wit "edge" "active" r == Fp61.ofNat 1 &&
        [wit "edge" "src" r, wit "edge" "dst" r] == [Fp61.ofNat u, wit "edge" "dst" e₁]
      let tgtFilt := (List.range (1 <<< logRels)).filter fun r =>
        wit "rel" "use_box" r == Fp61.ofNat 1 &&
        [pub "rel" "src" r, pub "rel" "dst" r] == [Fp61.ofNat u, wit "edge" "dst" e₁]
      have hBal : tupleWeightSum ((List.range (1 <<< logEdges)).map fun r =>
            (wit "edge" "active" r, [wit "edge" "src" r, wit "edge" "dst" r]))
            [Fp61.ofNat u, wit "edge" "dst" e₁] =
          tupleWeightSum ((List.range (1 <<< logRels)).map fun r =>
            (wit "rel" "use_box" r, [pub "rel" "src" r, pub "rel" "dst" r]))
            [Fp61.ofNat u, wit "edge" "dst" e₁] :=
        kripke_logup_balance (src := tEdge) (tgt := tRel) rfl rfl (hL 2 (by decide)) _
          (.inl ⟨e₁, List.mem_range.mp he₁R, congrArg (fun x => [x, wit "edge" "dst" e₁]) hC₁.2.1⟩)
      have hSrcEq := tupleWeightSum_bool_map
        (fun r => wit "edge" "active" r)
        (fun r => [wit "edge" "src" r, wit "edge" "dst" r])
        (List.range (1 <<< logEdges)) [Fp61.ofNat u, wit "edge" "dst" e₁]
        (fun r hr => hActBool r (List.mem_range.mp hr))
      have hTgtEq := tupleWeightSum_bool_map
        (fun r => wit "rel" "use_box" r)
        (fun r => [pub "rel" "src" r, pub "rel" "dst" r])
        (List.range (1 <<< logRels)) [Fp61.ofNat u, wit "edge" "dst" e₁]
        (fun r hr => hUseBool r (List.mem_range.mp hr))
      have hFp : Fp61.ofNat dupFilt.length = Fp61.ofNat tgtFilt.length :=
        (hSrcEq.symm.trans hBal).trans hTgtEq
      have hm1 : e₁ ∈ dupFilt := List.mem_filter.mpr
        ⟨he₁R, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hC₁.1,
          beq_iff_eq.mpr (congrArg (fun x => [x, wit "edge" "dst" e₁]) hC₁.2.1)⟩⟩
      have hm2 : e₂ ∈ dupFilt := List.mem_filter.mpr
        ⟨he₂R, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hC₂.1,
          beq_iff_eq.mpr (show [wit "edge" "src" e₂, wit "edge" "dst" e₂] =
            [Fp61.ofNat u, wit "edge" "dst" e₁] by rw [hC₂.2.1, hDstEq])⟩⟩
      have hCntGe2 : 2 ≤ dupFilt.length :=
        nodup_sublist_len_le [e₁, e₂] dupFilt
          (List.nodup_cons.mpr ⟨fun h => Nat.ne_of_lt heLt12 (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩)
          (fun x hx => by
            rcases List.mem_cons.mp hx with hx1 | hx2
            · rw [hx1]; exact hm1
            · rw [List.mem_singleton.mp hx2]; exact hm2)
      have hDupLe : dupFilt.length ≤ 1 <<< logEdges :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
      -- Target side: at most one `rel` row with `use_box = 1` carries `[u, dst e₁]` (`rel` is duplicate-free).
      have hTgtLe : tgtFilt.length ≤ 1 :=
        kripke_filter_length_le_one _ _ (fun a ha b hb hPa hPb => by
          simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hPa hPb
          exact hRelNodup a ha b hb
            (hUseLive a ha (by rw [hPa.1]; decide)) (hUseLive b hb (by rw [hPb.1]; decide))
            (hPa.2.1.trans hPb.2.1.symm) (hPa.2.2.trans hPb.2.2.symm))
      have hEqLen : dupFilt.length = tgtFilt.length :=
        fp61_ofNat_inj_lt (Nat.lt_of_le_of_lt hDupLe hELt)
          (Nat.lt_of_le_of_lt hTgtLe (by decide)) hFp
      exact absurd (Nat.le_trans hCntGe2 (Nat.le_trans (Nat.le_of_eq hEqLen) hTgtLe)) (by decide)
    -- Therefore every live `rel` row out of `u` is covered by an active edge row:
    have hjInLiveU : j ∈ liveU := List.mem_filter.mpr
      ⟨List.mem_range.mpr hj, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hLiveJ, beq_iff_eq.mpr hSrcJ⟩⟩
    have hDstInAct := mem_of_nodup_len_eq_subset hActDstNodup
      (by rw [List.length_map, List.length_map]; exact hActULen)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact hActInLive e he)
      (pub "rel" "dst" j) (List.mem_map_of_mem hjInLiveU)
    rcases List.mem_map.mp hDstInAct with ⟨e, heActU, hDstEqE⟩
    obtain ⟨heR, hCE⟩ := List.mem_filter.mp heActU
    have heLt : e < 1 <<< logEdges := List.mem_range.mp heR
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hCE
    have hDstPEq1 := hBoxSucc e heLt hCE.1 hCE.2.2
    obtain ⟨v', hv'Lt, hPVEq, _⟩ : ∃ v' < 1 <<< logWorlds,
        [Fp61.ofNat v', pub "world" "p" v'] = [wit "edge" "dst" e, wit "edge" "dst_p" e] ∧
        wit "world" "m_val_p" v' ≠ Fp61.ofNat 0 :=
      logupPullSat_sound_row (src := tEdge) (tgt := tWorld) rfl rfl hELt (hL 1 (by decide)) e heLt hCE.1
    simp only [List.cons.injEq, and_true] at hPVEq
    have hv'EqV : v' = v := fp61_ofNat_inj_lt (Nat.lt_trans hv'Lt hWLt) (Nat.lt_trans hvLt hWLt)
      (hPVEq.1.trans (hDstEqE.trans hDstJ))
    rw [hv'EqV] at hPVEq
    exact ⟨v, hvLt, hDstJ, hPVEq.2.trans hDstPEq1⟩
  · -- Part 2: `◇` witness soundness.
    intro u hu hClDia
    have hDiaU : wit "world" "dia" u = Fp61.ofNat 1 := hClaimDia u hu hClDia
    obtain ⟨j, hjLt, hEdgeEq, hMDiaNz⟩ : ∃ j < 1 <<< logRels,
        [pub "rel" "src" j, pub "rel" "dst" j] = [Fp61.ofNat u, wit "world" "wit_dst" u] ∧
        wit "rel" "m_dia" j ≠ Fp61.ofNat 0 :=
      logupPullSat_sound_row (src := tWorld) (tgt := tRel) rfl rfl hWLt (hL 3 (by decide)) u hu hDiaU
    obtain ⟨v, hvLt, hQEq, _⟩ : ∃ v < 1 <<< logWorlds,
        [Fp61.ofNat v, pub "world" "q" v] = [wit "world" "wit_dst" u, Fp61.ofNat 1] ∧
        wit "world" "m_val_q" v ≠ Fp61.ofNat 0 :=
      logupPullSat_sound_row (src := tWorld) (tgt := tWorld) rfl rfl hWLt (hL 4 (by decide)) u hu hDiaU
    simp only [List.cons.injEq, and_true] at hEdgeEq hQEq
    exact ⟨j, hjLt, v, hvLt, hDiaLive j hjLt hMDiaNz, hEdgeEq.1, hEdgeEq.2.trans hQEq.1.symm, hQEq.2⟩

/-- Mutant `kripke_box` descriptor omitting `"box_degree"` (omitted-world `S6` vulnerability). -/
def mutantUnboundOutDegKripkeDescriptor : CanonicalDescriptor :=
  let base := compileKripkeBoxDiamondDescriptor 1 1 1
  { base with logupPulls := base.logupPulls.filter (fun p => p.name != "box_degree") }

/-- `theorem` (`falsifier_kripke_unbound_outdeg_omits_world`):
    Frame of 2 worlds `{0, 1}` with single live edge `0 → 1`, where `p(1) = 0` (`□ p` is FALSE at `0`!):
    1. Dropping `"box_degree"` allows the cheating prover to set `active := 0` (omitting `0 → 1`)
       and verify `claim_box(0) = 1`!
    2. Our real `compileKripkeBoxDiamondDescriptor 1 1 1` **REJECTS EVERY WITNESS**! -/
theorem falsifier_kripke_unbound_outdeg_omits_world :
    let pub : TableAssignment := fun tbl col r =>
      if tbl == "world" then
        if r == 0 && (col == "out_deg" || col == "claim_box") then Fp61.ofNat 1
        else Fp61.ofNat 0
      else if tbl == "rel" then
        if r == 0 && col == "dst" then Fp61.ofNat 1
        else if r == 0 && col == "live" then Fp61.ofNat 1
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    let omitWit : TableAssignment := fun tbl col r =>
      if tbl == "world" && r == 0 && col == "box" then Fp61.ofNat 1
      else Fp61.ofNat 0
    descriptorSat mutantUnboundOutDegKripkeDescriptor pub omitWit = true ∧
    (∀ anyWit : TableAssignment,
      descriptorSat (compileKripkeBoxDiamondDescriptor 1 1 1) pub anyWit = false) := by
  refine ⟨by decide, fun anyWit => ?_⟩
  let pub : TableAssignment := fun tbl col r =>
    if tbl == "world" then
      if r == 0 && (col == "out_deg" || col == "claim_box") then Fp61.ofNat 1
      else Fp61.ofNat 0
    else if tbl == "rel" then
      if r == 0 && col == "dst" then Fp61.ofNat 1
      else if r == 0 && col == "live" then Fp61.ofNat 1
      else Fp61.ofNat 0
    else Fp61.ofNat 0
  cases hS : descriptorSat (compileKripkeBoxDiamondDescriptor 1 1 1) pub anyWit
  · rfl
  · exfalso
    have hWF : KripkeBoxDiaFrameWF 1 1 pub := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; match j with | 0 | 1 => decide | j + 2 => omega
      · intro j hj hL
        match j with
        | 0 => exact ⟨0, by decide, 1, by decide, rfl, rfl⟩
        | 1 => exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hL) (by decide)
        | j + 2 => omega
      · intro j₁ hj1 j₂ hj2 hL1 hL2 _ _
        match j₁, j₂ with
        | 0, 0 => rfl
        | 1, _ => exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hL1) (by decide)
        | _, 1 => exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hL2) (by decide)
        | j₁ + 2, _ => omega
        | _, j₂ + 2 => omega
      · intro u hu; match u with | 0 | 1 => decide | u + 2 => omega
    have hSound := (compileKripkeBoxDiamondDescriptor_sound 1 1 1 (by decide) (by decide) (by decide)
      pub anyWit hWF ((checkSatBool_iff_sat _ _ _).mp hS)).1 0 (by decide) rfl 0 (by decide) rfl rfl
    rcases hSound with ⟨v, hv, hDstV, hPV⟩
    match v with
    | 0 => exact absurd (show Fp61.ofNat 1 = Fp61.ofNat 0 from hDstV) (by decide)
    | 1 => exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hPV) (by decide)
    | v + 2 => omega

/-! ## 4. `compileMuRankDescentDescriptor_sound` (`kripke_mu`) + Mutation Refutation -/

/-- Decidable `k`-step backward reachability to a `p = 1` world along live `"rel"` edges. -/
def muReachableSteps (pub : TableAssignment) (W R : Nat) : Nat → Nat → Bool
  | 0, u => decide (u < W) && (pub "world" "p" u == Fp61.ofNat 1)
  | k + 1, u =>
    (decide (u < W) && (pub "world" "p" u == Fp61.ofNat 1)) ||
    (decide (u < W) && (List.range R).any fun j =>
      (pub "rel" "live" j == Fp61.ofNat 1) &&
      (pub "rel" "src" j == Fp61.ofNat u) &&
      (List.range W).any fun v =>
        (pub "rel" "dst" j == Fp61.ofNat v) && muReachableSteps pub W R k v)

private theorem kripkeMu_mul2_eq_zero {a b : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b CommRingOps.one) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 := by
  rw [LawfulCommRing.mul_one] at h
  exact LawfulIntegralDomain.mul_eq_zero a b h

private theorem kripkeMu_mul3_eq_zero {a b c : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b (CommRingOps.mul c CommRingOps.one)) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 ∨ c = Fp61.ofNat 0 := by
  rcases LawfulIntegralDomain.mul_eq_zero a _ h with h1 | h2
  · exact .inl h1
  · exact .inr (kripkeMu_mul2_eq_zero h2)

/-- Row extraction for one `PolyGate`: the gate expression vanishes on every row of its table. -/
private theorem kripkeMu_polyGate_row {d : CanonicalDescriptor} {pub wit : TableAssignment}
    {g : EmitPolyGate} {t : EmitTable}
    (hSat : polyGateSat d pub wit g = true)
    (hFind : d.tables.find? (fun t => t.name == g.table) = some t)
    (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalEmitExpr (evalEmitColAt (d := d) pub wit t r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at hSat
  rw [hFind] at hSat
  exact beq_iff_eq.mp (List.all_eq_true.mp hSat r (List.mem_range.mpr hr))

/-- Pigeonhole: `W + 1` values below `W` contain a repeated pair. -/
private theorem kripkeMu_first_dup {f : Nat → Nat} {W : Nat}
    (hBnd : ∀ k ≤ W, f k < W) :
    ∃ a b, a < b ∧ b ≤ W ∧ f a = f b := by
  cases hPair : (List.range (W + 1)).findSome? (fun a =>
      ((List.range (W + 1)).find? (fun b => decide (a < b) && decide (f a = f b))).map
        (fun b => (a, b))) with
  | some _ =>
    obtain ⟨a, _, hOpt⟩ := List.exists_of_findSome?_eq_some hPair
    cases hHd : (List.range (W + 1)).find? (fun b => decide (a < b) && decide (f a = f b)) with
    | none => rw [hHd] at hOpt; simp at hOpt
    | some b =>
      have hCond := List.find?_some hHd
      have hbR := List.mem_range.mp (List.mem_of_find?_eq_some hHd)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact ⟨a, b, hCond.1, by omega, hCond.2⟩
  | none =>
    exfalso
    have hNd : ((List.range (W + 1)).map f).Nodup :=
      nodup_map_of_lt_inj f (List.range (W + 1)) (pairwise_lt_range (W + 1))
        fun a ha b hb hab hEq => by
          have hNone := List.findSome?_eq_none_iff.mp hPair a ha
          cases hHd : (List.range (W + 1)).find?
              (fun x => decide (a < x) && decide (f a = f x)) with
          | none =>
            have hNo := List.find?_eq_none.mp hHd b hb
            simp [hab, hEq] at hNo
          | some _ => rw [hHd] at hNone; simp at hNone
    have hLe := nodup_sublist_len_le _ (List.range W) hNd (fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact List.mem_range.mpr (hBnd k (by have := List.mem_range.mp hk; omega)))
    simp only [List.length_map, List.length_range] at hLe
    omega

/-- Telescoping of `len` consecutive strict rank descents, each by a gap in `[1, G]`. -/
private theorem kripkeMu_telescope (tau : Nat → Fp61) (f : Nat → Nat) (G N : Nat)
    (hStep : ∀ k < N, ∃ d, 1 ≤ d ∧ d ≤ G ∧
      tau (f k) = CommRingOps.add (tau (f (k + 1))) (Fp61.ofNat d)) (a : Nat) :
    ∀ len, 1 ≤ len → a + len ≤ N →
      ∃ S, len ≤ S ∧ S ≤ len * G ∧ tau (f a) = CommRingOps.add (tau (f (a + len))) (Fp61.ofNat S)
  | 0, hPos, _ => by omega
  | 1, _, hN => by
    obtain ⟨d, hd1, hdG, hEq⟩ := hStep a (by omega)
    exact ⟨d, hd1, by simpa using hdG, hEq⟩
  | m + 2, _, hN => by
    obtain ⟨S₁, hS1Lo, hS1Hi, hEq1⟩ :=
      kripkeMu_telescope tau f G N hStep a (m + 1) (by omega) (by omega)
    obtain ⟨d, hd1, hdG, hEq2⟩ := hStep (a + (m + 1)) (by omega)
    have hHi : S₁ + d ≤ (m + 1) * G + G := Nat.add_le_add hS1Hi hdG
    rw [← Nat.succ_mul] at hHi
    have hEq3 : tau (f a) =
        CommRingOps.add (tau (f (a + (m + 1) + 1))) (Fp61.ofNat (S₁ + d)) := by
      rw [hEq1, hEq2, LawfulCommRing.add_assoc, ← Fp61.ofNat_add_ring d S₁, Nat.add_comm d S₁]
    exact ⟨S₁ + d, by omega, hHi, hEq3⟩

private def kripkeMu_iter (nxt : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => u
  | k + 1 => nxt (kripkeMu_iter nxt u k)

private theorem kripkeMu_reach_base {pub : TableAssignment} {W R : Nat} (k : Nat) {w : Nat}
    (hw : w < W) (hp : pub "world" "p" w = Fp61.ofNat 1) :
    muReachableSteps pub W R k w = true := by
  cases k <;> simp [muReachableSteps, hw, hp]

private theorem kripkeMu_reach_step {pub : TableAssignment} {W R k w v j : Nat}
    (hw : w < W) (hv : v < W) (hj : j < R)
    (hLive : pub "rel" "live" j = Fp61.ofNat 1) (hSrc : pub "rel" "src" j = Fp61.ofNat w)
    (hDst : pub "rel" "dst" j = Fp61.ofNat v) (hR : muReachableSteps pub W R k v = true) :
    muReachableSteps pub W R (k + 1) w = true := by
  simp only [muReachableSteps, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  exact .inr ⟨hw, j, List.mem_range.mpr hj, ⟨hLive, hSrc⟩, v, List.mem_range.mpr hv, hDst, hR⟩

/-- Combinatorial core of rank descent: if every unsupported-by-`p` world `w` with `x w = 1` has a
    live edge to a successor `nxt w` with `x (nxt w) = 1` and a rank `tau` that is strictly larger
    by a gap in `[1, G]`, and `W * G < p61`, then every world with `x = 1` reaches a `p = 1` world
    in at most `W` live transitions (a `tau`-cycle would sum to a nonzero multiple of `p61`). -/
private theorem kripkeMu_descent_core (pub : TableAssignment) (x tau : Nat → Fp61) (nxt : Nat → Nat)
    (W R G : Nat) (hProdLt : W * G < p61)
    (hPBool : ∀ u < W, pub "world" "p" u = Fp61.ofNat 0 ∨ pub "world" "p" u = Fp61.ofNat 1)
    (hStepFrom : ∀ w < W, x w = Fp61.ofNat 1 → pub "world" "p" w = Fp61.ofNat 0 →
      nxt w < W ∧ x (nxt w) = Fp61.ofNat 1 ∧
      (∃ j < R, pub "rel" "live" j = Fp61.ofNat 1 ∧
        pub "rel" "src" j = Fp61.ofNat w ∧ pub "rel" "dst" j = Fp61.ofNat (nxt w)) ∧
      (∃ gap, 1 ≤ gap ∧ gap ≤ G ∧ tau w = CommRingOps.add (tau (nxt w)) (Fp61.ofNat gap)))
    (u₀ : Nat) (hu₀ : u₀ < W) (hx₀ : x u₀ = Fp61.ofNat 1) :
    muReachableSteps pub W R W u₀ = true := by
  cases hR₀ : muReachableSteps pub W R W u₀ with
  | true => rfl
  | false =>
    exfalso
    have hInv : ∀ k, k ≤ W →
        kripkeMu_iter nxt u₀ k < W ∧ x (kripkeMu_iter nxt u₀ k) = Fp61.ofNat 1 ∧
        muReachableSteps pub W R (W - k) (kripkeMu_iter nxt u₀ k) = false := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨hu₀, hx₀, hR₀⟩
      | succ k ih =>
        intro hk1
        obtain ⟨hLtK, hxK, hUnK⟩ := ih (by omega)
        have hSubEq : W - k = (W - (k + 1)) + 1 := by omega
        rw [hSubEq] at hUnK
        have hP0K : pub "world" "p" (kripkeMu_iter nxt u₀ k) = Fp61.ofNat 0 := by
          rcases hPBool _ hLtK with h0 | h1
          · exact h0
          · rw [kripkeMu_reach_base _ hLtK h1] at hUnK; cases hUnK
        obtain ⟨hLtN, hxN, ⟨j, hjLt, hLive, hSrc, hDst⟩, _⟩ := hStepFrom _ hLtK hxK hP0K
        refine ⟨hLtN, hxN, ?_⟩
        cases hRN : muReachableSteps pub W R (W - (k + 1)) (kripkeMu_iter nxt u₀ (k + 1)) with
        | false => rfl
        | true =>
          rw [kripkeMu_reach_step hLtK hLtN hjLt hLive hSrc hDst hRN] at hUnK
          cases hUnK
    obtain ⟨a, b, hab, hbW, hSeqEq⟩ :=
      kripkeMu_first_dup (f := kripkeMu_iter nxt u₀) (fun k hk => (hInv k hk).1)
    have hStep : ∀ k < W, ∃ d, 1 ≤ d ∧ d ≤ G ∧
        tau (kripkeMu_iter nxt u₀ k) =
          CommRingOps.add (tau (kripkeMu_iter nxt u₀ (k + 1))) (Fp61.ofNat d) := by
      intro k hk
      obtain ⟨hLtK, hxK, hUnK⟩ := hInv k (by omega)
      have hP0K : pub "world" "p" (kripkeMu_iter nxt u₀ k) = Fp61.ofNat 0 := by
        rcases hPBool _ hLtK with h0 | h1
        · exact h0
        · rw [kripkeMu_reach_base _ hLtK h1] at hUnK; cases hUnK
      exact (hStepFrom _ hLtK hxK hP0K).2.2.2
    obtain ⟨S, hSLo, hSHi, hTele⟩ :=
      kripkeMu_telescope tau (kripkeMu_iter nxt u₀) G W hStep a (b - a) (by omega) (by omega)
    rw [show a + (b - a) = b by omega, hSeqEq] at hTele
    have hZeroS : Fp61.ofNat S = Fp61.ofNat 0 := by
      have h1 : CommRingOps.add (tau (kripkeMu_iter nxt u₀ b)) (Fp61.ofNat S) =
          CommRingOps.add (tau (kripkeMu_iter nxt u₀ b)) CommRingOps.zero := by
        rw [← hTele]; field_alg
      exact LawfulCommRing.add_left_cancel h1
    have hSLtP : S < p61 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hSHi (Nat.mul_le_mul_right G (by omega))) hProdLt
    have hS0 := fp61_ofNat_inj_lt hSLtP (by decide : 0 < p61) hZeroS
    omega

/-- **Parametric Least-Fixpoint `μ` Soundness (`compileMuRankDescentDescriptor_sound`)**:
    Whenever `Sat (compileMuRankDescentDescriptor logWorlds logRels logRange) pub wit` holds with
    `(1 <<< logWorlds) * (1 <<< logRange) < p61`, every world `u < 1 <<< logWorlds` claiming
    `claim(u) = 1` reaches a `p = 1` base world in at most `1 <<< logWorlds` live transitions! -/
theorem compileMuRankDescentDescriptor_sound (logWorlds logRels logRange : Nat)
    (hWLt : (1 <<< logWorlds) < p61) (_hRLt : (1 <<< logRels) < p61)
    (hProdLt : (1 <<< logWorlds) * (1 <<< logRange) < p61)
    (pub wit : TableAssignment)
    (hPBool : ∀ u < 1 <<< logWorlds, pub "world" "p" u = Fp61.ofNat 0 ∨ pub "world" "p" u = Fp61.ofNat 1)
    (hSat : Sat (compileMuRankDescentDescriptor logWorlds logRels logRange) pub wit) :
    ∀ u < 1 <<< logWorlds, pub "world" "claim" u = Fp61.ofNat 1 →
      muReachableSteps pub (1 <<< logWorlds) (1 <<< logRels) (1 <<< logWorlds) u = true := by
  let d := compileMuRankDescentDescriptor logWorlds logRels logRange
  rcases hSat with ⟨hGates, hLogups, _, hBefores⟩
  let tWorld := d.tables[0]'(by simp [d, compileMuRankDescentDescriptor])
  let tRel := d.tables[1]'(by simp [d, compileMuRankDescentDescriptor])
  let tRange := d.tables[2]'(by simp [d, compileMuRankDescentDescriptor])
  let pEdge := d.logupPulls[0]'(by simp [d, compileMuRankDescentDescriptor])
  let pMem := d.logupPulls[1]'(by simp [d, compileMuRankDescentDescriptor])
  let bDesc := d.beforeBounds[0]'(by simp [d, compileMuRankDescentDescriptor])
  have hFindW : d.tables.find? (fun t => t.name == "world") = some tWorld := rfl
  have hFindR : d.tables.find? (fun t => t.name == "rel") = some tRel := rfl
  have hFindG : d.tables.find? (fun t => t.name == "range") = some tRange := rfl
  have hNeedsSup : ∀ w < 1 <<< logWorlds, wit "world" "x" w = Fp61.ofNat 1 →
      pub "world" "p" w = Fp61.ofNat 0 → wit "world" "isup" w = Fp61.ofNat 1 := by
    intro w hw hx hp0
    have hr := kripkeMu_polyGate_row (d := d) (t := tWorld)
      (hGates _ (.tail _ (.tail _ (.head _)))) hFindW w hw
    change CommRingOps.mul (wit "world" "x" w)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "world" "p" w))
        (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit "world" "isup" w))
          CommRingOps.one)) = Fp61.ofNat 0 at hr
    rw [hx, hp0] at hr
    rcases kripkeMu_mul3_eq_zero hr with h1 | h2 | hSub
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact (LawfulCommRing.eq_of_sub_eq_zero (R := Fp61) hSub).symm
  have hClaimX : ∀ w < 1 <<< logWorlds, pub "world" "claim" w = Fp61.ofNat 1 →
      wit "world" "x" w = Fp61.ofNat 1 := by
    intro w hw hCl
    have hr := kripkeMu_polyGate_row (d := d) (t := tWorld)
      (hGates _ (.tail _ (.tail _ (.tail _ (.head _))))) hFindW w hw
    change CommRingOps.mul (pub "world" "claim" w)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit "world" "x" w))
        CommRingOps.one) = Fp61.ofNat 0 at hr
    rw [hCl] at hr
    rcases kripkeMu_mul2_eq_zero hr with h1 | hSub
    · exact absurd h1 (by decide)
    · exact (LawfulCommRing.eq_of_sub_eq_zero (R := Fp61) hSub).symm
  have hRelLive : ∀ j < 1 <<< logRels, wit "rel" "m" j ≠ Fp61.ofNat 0 →
      pub "rel" "live" j = Fp61.ofNat 1 := by
    intro j hj hNz
    have hr := kripkeMu_polyGate_row (d := d) (t := tRel)
      (hGates _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) hFindR j hj
    change CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "rel" "live" j))
      (CommRingOps.mul (wit "rel" "m" j) CommRingOps.one) = Fp61.ofNat 0 at hr
    rcases kripkeMu_mul2_eq_zero hr with hSub | hM0
    · exact (LawfulCommRing.eq_of_sub_eq_zero (R := Fp61) hSub).symm
    · exact absurd hM0 hNz
  have hPullEdge : logupPullSat d pub wit pEdge = true := hLogups _ (.head _)
  have hPullMem : logupPullSat d pub wit pMem = true := hLogups _ (.tail _ (.head _))
  have hBefDesc : beforeBoundSat d pub wit bDesc = true := hBefores _ (.head _)
  -- Single-step extraction on any world `w` with `x(w) = 1` and `p(w) = 0`:
  have hStepFrom : ∀ w < 1 <<< logWorlds, wit "world" "x" w = Fp61.ofNat 1 →
      pub "world" "p" w = Fp61.ofNat 0 →
      (wit "world" "sup" w).val < 1 <<< logWorlds ∧
      wit "world" "x" (wit "world" "sup" w).val = Fp61.ofNat 1 ∧
      (∃ j < 1 <<< logRels, pub "rel" "live" j = Fp61.ofNat 1 ∧
        pub "rel" "src" j = Fp61.ofNat w ∧
        pub "rel" "dst" j = Fp61.ofNat (wit "world" "sup" w).val) ∧
      (∃ gap, 1 ≤ gap ∧ gap ≤ 1 <<< logRange ∧
        wit "world" "tau" w =
          CommRingOps.add (wit "world" "tau" (wit "world" "sup" w).val) (Fp61.ofNat gap)) := by
    intro w hw hx hp0
    have hIsup := hNeedsSup w hw hx hp0
    obtain ⟨j, hjLt, hTupE, hMNz⟩ := logupPullSat_sound_row (d := d) (p := pEdge)
      (src := tWorld) (tgt := tRel) hFindW hFindR hWLt hPullEdge w hw hIsup
    obtain ⟨v', hv'Lt, hTupM, _⟩ := logupPullSat_sound_row (d := d) (p := pMem)
      (src := tWorld) (tgt := tWorld) hFindW hFindW hWLt hPullMem w hw hIsup
    obtain ⟨gap, hGapLt, hGapEq⟩ := beforeBoundSat_sound_row (d := d) (bb := bDesc)
      (src := tWorld) (rng := tRange) hFindW hFindG (fun _ _ => rfl) hWLt hBefDesc w hw hIsup
    change [pub "rel" "src" j, pub "rel" "dst" j] = [Fp61.ofNat w, wit "world" "sup" w] at hTupE
    change wit "rel" "m" j ≠ Fp61.ofNat 0 at hMNz
    change [Fp61.ofNat v', wit "world" "x" v', wit "world" "tau" v'] =
      [wit "world" "sup" w, Fp61.ofNat 1, wit "world" "sup_tau" w] at hTupM
    change CommRingOps.sub (CommRingOps.sub (wit "world" "tau" w) (wit "world" "sup_tau" w))
      (Fp61.ofNat 1) = Fp61.ofNat gap at hGapEq
    simp only [List.cons.injEq, and_true] at hTupE hTupM
    have hjR : j < 1 <<< logRels := hjLt
    have hv'W : v' < 1 <<< logWorlds := hv'Lt
    have hGapG : gap < 1 <<< logRange := hGapLt
    have hvEq : (wit "world" "sup" w).val = v' := by
      rw [← hTupM.1]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hv'W hWLt)
    rw [hvEq]
    have hTauEq : wit "world" "tau" w =
        CommRingOps.add (wit "world" "tau" v') (Fp61.ofNat (gap + 1)) := by
      rw [hTupM.2.2, Fp61.ofNat_add_ring, ← hGapEq]; field_alg
    exact ⟨hv'W, hTupM.2.1,
      ⟨j, hjR, hRelLive j hjR hMNz, hTupE.1, hTupE.2.trans hTupM.1.symm⟩,
      ⟨gap + 1, Nat.le_add_left 1 gap, Nat.succ_le_of_lt hGapG, hTauEq⟩⟩
  intro u₀ hu₀ hCl₀
  exact kripkeMu_descent_core pub (wit "world" "x") (wit "world" "tau")
    (fun w => (wit "world" "sup" w).val) (1 <<< logWorlds) (1 <<< logRels) (1 <<< logRange)
    hProdLt hPBool hStepFrom u₀ hu₀ (hClaimX u₀ hu₀ hCl₀)

/-- Mutant `kripke_mu` descriptor omitting the `"descent"` `Before` bound (self-justifying cycle bug). -/
def mutantNoDescentMuDescriptor : CanonicalDescriptor :=
  { (compileMuRankDescentDescriptor 1 1 1) with beforeBounds := [] }

/-- A public input over 2 worlds with no `p = 1` world, a claim at world `0`, and no base world
    reachable from `0` is rejected by the real `compileMuRankDescentDescriptor 1 1 1` for every
    witness. -/
private theorem kripkeMu_unreachable_claim_rejected (pub : TableAssignment)
    (hP : ∀ u < 1 <<< 1, pub "world" "p" u = Fp61.ofNat 0)
    (hClaim : pub "world" "claim" 0 = Fp61.ofNat 1)
    (hUnreach : muReachableSteps pub (1 <<< 1) (1 <<< 1) (1 <<< 1) 0 = false)
    (anyWit : TableAssignment) :
    descriptorSat (compileMuRankDescentDescriptor 1 1 1) pub anyWit = false := by
  refine Bool.eq_false_iff.mpr (fun hS => ?_)
  have hReach := compileMuRankDescentDescriptor_sound 1 1 1 (by decide) (by decide) (by decide)
    pub anyWit (fun u hu => .inl (hP u hu)) ((checkSatBool_iff_sat _ _ _).mp hS) 0 (by decide) hClaim
  rw [hUnreach] at hReach
  cases hReach

/-- `theorem` (`falsifier_mu_without_descent_accepts_cycle`):
    2-world cycle `0 ↔ 1` with `p(0) = 0, p(1) = 0` (`μ X. (p ∨ ◇ X)` is empty!):
    1. Dropping `"descent"` allows `0` and `1` to mutually support each other (`x = [1, 1]`)!
    2. Our real `compileMuRankDescentDescriptor 1 1 1` **REJECTS EVERY WITNESS**! -/
theorem falsifier_mu_without_descent_accepts_cycle :
    let pub : TableAssignment := fun tbl col r =>
      if tbl == "world" && r == 0 && col == "claim" then Fp61.ofNat 1
      else if tbl == "rel" then
        if col == "live" then Fp61.ofNat 1
        else if col == "src" then Fp61.ofNat r
        else if col == "dst" then Fp61.ofNat (1 - r)
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    let cycleWit : TableAssignment := fun tbl col r =>
      if tbl == "world" then
        if col == "x" || col == "isup" || col == "m_w" then Fp61.ofNat 1
        else if col == "sup" then Fp61.ofNat (1 - r)
        else Fp61.ofNat 0
      else if tbl == "rel" && col == "m" then Fp61.ofNat 1
      else Fp61.ofNat 0
    descriptorSat mutantNoDescentMuDescriptor pub cycleWit = true ∧
    (∀ anyWit : TableAssignment,
      descriptorSat (compileMuRankDescentDescriptor 1 1 1) pub anyWit = false) := by
  refine ⟨by decide, fun anyWit => ?_⟩
  refine kripkeMu_unreachable_claim_rejected _ ?_ ?_ ?_ anyWit <;> decide

/-! ## 5. `compileDetVpaDescriptor_sound` (`detvpa_json`) + Mutation Refutation -/

/-- Semantic properties certified by `compileDetVpaDescriptor`:
    1. Unredacted tokens equal `pub_ch` (`red = 0 → ch = pub_ch`);
    2. Every step `r < N` executes a valid transition from `S.transitions`;
    3. State and stack-depth chain contiguously from `(S.initState, 0)` at `0` to `(S.acceptState, 0)` at `N`;
    4. Every return step `r` (`ret = 1`) has a matched call step `k = mate(r)` (`call = 1`) strictly
       before `r` (`k < r`) with identical stack depth `depth(k) = depth(r) - 1` and stack sort
       `ssym(k) = ssym(r)` (bijective via `stack` `LinMem` multiset equality). -/
def DetVpaRunSpec (S : DetVpaConfinementSpec) (logTok : Nat) (pub wit : TableAssignment) : Prop :=
  let N := 1 <<< logTok
  (∀ r < N, pub "tok" "red" r = Fp61.ofNat 0 → wit "tok" "ch" r = pub "tok" "pub_ch" r) ∧
  (∀ r < N, ∃ tr ∈ S.transitions,
    wit "tok" "st" r = Fp61.ofNat tr.st ∧
    wit "tok" "ch" r = Fp61.ofNat tr.ch ∧
    pub "tok" "red" r = Fp61.ofNat tr.red ∧
    wit "tok" "nxt" r = Fp61.ofNat tr.nxt ∧
    wit "tok" "call" r = Fp61.ofNat tr.call ∧
    wit "tok" "ret" r = Fp61.ofNat tr.ret ∧
    wit "tok" "ssym" r = Fp61.ofNat tr.ssym) ∧
  wit "tok" "st" 0 = Fp61.ofNat S.initState ∧
  wit "tok" "depth" 0 = Fp61.ofNat 0 ∧
  (∀ r, r + 1 < N →
    wit "tok" "st" (r + 1) = wit "tok" "nxt" r ∧
    wit "tok" "depth" (r + 1) =
      CommRingOps.sub (CommRingOps.add (wit "tok" "depth" r) (wit "tok" "call" r)) (wit "tok" "ret" r)) ∧
  wit "tok" "nxt" (N - 1) = Fp61.ofNat S.acceptState ∧
  CommRingOps.sub (CommRingOps.add (wit "tok" "depth" (N - 1)) (wit "tok" "call" (N - 1)))
    (wit "tok" "ret" (N - 1)) = Fp61.ofNat 0 ∧
  (∀ r < N, wit "tok" "ret" r = Fp61.ofNat 1 →
    ∃ k < r,
      wit "tok" "mate" r = Fp61.ofNat k ∧
      wit "tok" "call" k = Fp61.ofNat 1 ∧
      wit "tok" "depth" k = CommRingOps.sub (wit "tok" "depth" r) (Fp61.ofNat 1) ∧
      wit "tok" "ssym" k = wit "tok" "ssym" r)

/-- `i`-th table of `compileDetVpaDescriptor` (`0 = tok`, `1 = delta`, `2 = bnd`, `3 = range`). -/
private def detvpaTable (S : DetVpaConfinementSpec) (logTok logDelta logRange i : Nat) : EmitTable :=
  (compileDetVpaDescriptor S logTok logDelta logRange).tables[i]?.getD ⟨"", 0, []⟩

/-- `i`-th term of the `bus`-th `LinMem` bus of `compileDetVpaDescriptor` (`0 = run`, `1 = stack`). -/
private def detvpaBusTerm (S : DetVpaConfinementSpec) (logTok logDelta logRange bus i : Nat) :
    EmitLinMemTerm :=
  (((compileDetVpaDescriptor S logTok logDelta logRange).linmemBuses[bus]?.map (·.terms)).getD [])[i]?.getD
    ⟨"", "", .const 0, []⟩

private theorem detvpa_deltaCol_get (S : DetVpaConfinementSpec) (logDelta c j : Nat)
    (hj : j < 1 <<< logDelta) :
    (((List.range (1 <<< logDelta)).map fun idx =>
        (S.transitions[idx]?.getD S.padTrans).toRow).map (fun r => r[c]?.getD 0))[j]?.getD 0 =
      (S.transitions[j]?.getD S.padTrans).toRow[c]?.getD 0 := by
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem detvpa_getD_mem (S : DetVpaConfinementSpec) (hPad : S.padTrans ∈ S.transitions)
    (j : Nat) : S.transitions[j]?.getD S.padTrans ∈ S.transitions := by
  cases hGet : S.transitions[j]? with
  | none => exact hPad
  | some x => exact List.mem_of_getElem? hGet

/-- A `LinMem` term with boolean multiplicities collects exactly its multiplicity-`1` rows. -/
private theorem detvpa_linmemTermCollect_of_bool {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {term : EmitLinMemTerm} {t : EmitTable}
    (hFind : d.tables.find? (fun t => t.name == term.table) = some t)
    (hBool : ∀ r < 1 <<< t.logRows,
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1) :
    linmemTermCollect d pub w term =
      some (((List.range (1 <<< t.logRows)).filter fun r =>
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity == Fp61.ofNat 1).map
        fun r => evalEmitTuple (evalEmitColAt pub w t r) term.tuple) := by
  unfold linmemTermCollect
  rw [hFind]
  dsimp only
  have hAll : ((List.range (1 <<< t.logRows)).all fun r =>
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity == Fp61.ofNat 0 ||
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity == Fp61.ofNat 1) = true := by
    rw [List.all_eq_true]
    intro r hr
    rcases hBool r (List.mem_range.mp hr) with h | h
    · rw [h]; decide
    · rw [h]; decide
  rw [hAll]
  rfl

private theorem detvpa_collectLinMemOp_cons_eq {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} (op : String) {term : EmitLinMemTerm} {rest : List EmitLinMemTerm}
    {tups restTups : List (List Fp61)} (hOp : (term.op == op) = true)
    (h1 : linmemTermCollect d pub w term = some tups)
    (h2 : collectLinMemOp d pub w op rest = some restTups) :
    collectLinMemOp d pub w op (term :: rest) = some (tups ++ restTups) := by
  simp only [collectLinMemOp, h1, h2, hOp, ↓reduceIte]

private theorem detvpa_collectLinMemOp_cons_ne {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} (op : String) {term : EmitLinMemTerm} {rest : List EmitLinMemTerm}
    {tups restTups : List (List Fp61)} (hOp : (term.op == op) = false)
    (h1 : linmemTermCollect d pub w term = some tups)
    (h2 : collectLinMemOp d pub w op rest = some restTups) :
    collectLinMemOp d pub w op (term :: rest) = some restTups := by
  simp only [collectLinMemOp, h1, h2, hOp, Bool.false_eq_true, ↓reduceIte]

/-- **Parametric `DetVpa` Soundness (`compileDetVpaDescriptor_sound`)**. -/
theorem compileDetVpaDescriptor_sound (S : DetVpaConfinementSpec) (hWF : S.WF)
    (logTok logDelta logRange : Nat)
    (hSafe : (1 <<< logTok) + (1 <<< logRange) < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileDetVpaDescriptor S logTok logDelta logRange) pub wit) :
    DetVpaRunSpec S logTok pub wit := by
  have hNPos : 1 ≤ 1 <<< logTok := shiftLeft_one_pos logTok
  have hGPos : 1 ≤ 1 <<< logRange := shiftLeft_one_pos logRange
  have hNLt : 1 <<< logTok < p61 := by omega
  obtain ⟨hGates, hLogups, hLinmems, hBefores⟩ := hSat
  -- 1. `public_text` gate:
  have hPubText : ∀ r < 1 <<< logTok,
      pub "tok" "red" r = Fp61.ofNat 0 → wit "tok" "ch" r = pub "tok" "pub_ch" r := by
    intro r hr hRed0
    have hg : ((List.range (1 <<< logTok)).all fun r =>
        CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "tok" "red" r))
          (CommRingOps.mul (CommRingOps.sub (wit "tok" "ch" r) (pub "tok" "pub_ch" r))
            CommRingOps.one) == Fp61.ofNat 0) = true := hGates _ List.mem_cons_self
    have h0 := beq_iff_eq.mp (List.all_eq_true.mp hg r (List.mem_range.mpr hr))
    rw [hRed0] at h0
    rcases fp61_mul2_eq_zero h0 with h1 | hSub
    · exact absurd h1 (by decide)
    · exact LawfulCommRing.eq_of_sub_eq_zero hSub
  -- 2. `delta` LogUp pull:
  have hStepDelta : ∀ r < 1 <<< logTok, ∃ tr ∈ S.transitions,
      wit "tok" "st" r = Fp61.ofNat tr.st ∧
      wit "tok" "ch" r = Fp61.ofNat tr.ch ∧
      pub "tok" "red" r = Fp61.ofNat tr.red ∧
      wit "tok" "nxt" r = Fp61.ofNat tr.nxt ∧
      wit "tok" "call" r = Fp61.ofNat tr.call ∧
      wit "tok" "ret" r = Fp61.ofNat tr.ret ∧
      wit "tok" "ssym" r = Fp61.ofNat tr.ssym := by
    intro r hr
    obtain ⟨j, hjLt, hTupEq, _⟩ := logupPullSat_sound_row
      (src := detvpaTable S logTok logDelta logRange 0)
      (tgt := detvpaTable S logTok logDelta logRange 1)
      (by exact rfl) (by exact rfl) hNLt (hLogups _ List.mem_cons_self) r hr (by exact rfl)
    have hjLt' : j < 1 <<< logDelta := hjLt
    have hCol := fun c => detvpa_deltaCol_get S logDelta c j hjLt'
    have hTup : [Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[0]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[1]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[2]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[3]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[4]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[5]?.getD 0),
        Fp61.ofNat ((S.transitions[j]?.getD S.padTrans).toRow[6]?.getD 0)] =
        [wit "tok" "st" r, wit "tok" "ch" r, pub "tok" "red" r, wit "tok" "nxt" r,
          wit "tok" "call" r, wit "tok" "ret" r, wit "tok" "ssym" r] := by
      rw [← hCol 0, ← hCol 1, ← hCol 2, ← hCol 3, ← hCol 4, ← hCol 5, ← hCol 6]
      exact hTupEq
    simp only [List.cons.injEq, and_true] at hTup
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hTup
    exact ⟨S.transitions[j]?.getD S.padTrans, detvpa_getD_mem S hWF.2.2.1 j,
      e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm⟩
  -- 3. `run` LinMem bus (`[0, initState, 0] → ... → [N, acceptState, 0]`):
  obtain ⟨pushesRun, popsRun, hPushRunEq, hPopRunEq, hCntRun, _⟩ :=
    linmemBusSat_sound_counts (hLinmems _ List.mem_cons_self)
  have hR0 := detvpa_linmemTermCollect_of_bool
    (d := compileDetVpaDescriptor S logTok logDelta logRange) (pub := pub) (w := wit)
    (term := detvpaBusTerm S logTok logDelta logRange 0 0)
    (t := detvpaTable S logTok logDelta logRange 0) rfl (fun _ _ => .inr rfl)
  have hR1 := detvpa_linmemTermCollect_of_bool
    (d := compileDetVpaDescriptor S logTok logDelta logRange) (pub := pub) (w := wit)
    (term := detvpaBusTerm S logTok logDelta logRange 0 1)
    (t := detvpaTable S logTok logDelta logRange 0) rfl (fun _ _ => .inr rfl)
  have hR2 : linmemTermCollect (compileDetVpaDescriptor S logTok logDelta logRange) pub wit
      (detvpaBusTerm S logTok logDelta logRange 0 2) =
      some [[Fp61.ofNat 0, Fp61.ofNat S.initState, Fp61.ofNat 0]] := rfl
  have hR3 : linmemTermCollect (compileDetVpaDescriptor S logTok logDelta logRange) pub wit
      (detvpaBusTerm S logTok logDelta logRange 0 3) =
      some [[Fp61.ofNat (1 <<< logTok), Fp61.ofNat S.acceptState, Fp61.ofNat 0]] := rfl
  have hPushRun := Option.some.inj (hPushRunEq.symm.trans
    (detvpa_collectLinMemOp_cons_eq "push" rfl hR0
      (detvpa_collectLinMemOp_cons_ne "push" rfl hR1
        (detvpa_collectLinMemOp_cons_eq "push" rfl hR2
          (detvpa_collectLinMemOp_cons_ne "push" rfl hR3 rfl)))))
  have hPopRun := Option.some.inj (hPopRunEq.symm.trans
    (detvpa_collectLinMemOp_cons_ne "pop" rfl hR0
      (detvpa_collectLinMemOp_cons_eq "pop" rfl hR1
        (detvpa_collectLinMemOp_cons_ne "pop" rfl hR2
          (detvpa_collectLinMemOp_cons_eq "pop" rfl hR3 rfl)))))
  have hPushRunMem : ∀ x ∈ pushesRun,
      (∃ k < 1 <<< logTok, x = [CommRingOps.add (Fp61.ofNat k) (Fp61.ofNat 1), wit "tok" "nxt" k,
        CommRingOps.sub (CommRingOps.add (wit "tok" "depth" k) (wit "tok" "call" k))
          (wit "tok" "ret" k)]) ∨
      x = [Fp61.ofNat 0, Fp61.ofNat S.initState, Fp61.ofNat 0] := by
    intro x hx
    rw [hPushRun] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp h
      have hkLt : k < 1 <<< logTok := List.mem_range.mp (List.mem_filter.mp hk).1
      have hkEq' : [CommRingOps.add (Fp61.ofNat k) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero),
          wit "tok" "nxt" k,
          CommRingOps.sub (CommRingOps.add (wit "tok" "depth" k)
            (CommRingOps.add (wit "tok" "call" k) CommRingOps.zero)) (wit "tok" "ret" k)] = x := hkEq
      simp only [LawfulCommRing.add_zero] at hkEq'
      exact .inl ⟨k, hkLt, hkEq'.symm⟩
    · have h' : x ∈ [[Fp61.ofNat 0, Fp61.ofNat S.initState, Fp61.ofNat 0]] := h
      exact .inr (List.mem_singleton.mp h')
  have hPopRunMem : ∀ x ∈ popsRun,
      (∃ k < 1 <<< logTok, x = [Fp61.ofNat k, wit "tok" "st" k, wit "tok" "depth" k]) ∨
      x = [Fp61.ofNat (1 <<< logTok), Fp61.ofNat S.acceptState, Fp61.ofNat 0] := by
    intro x hx
    rw [hPopRun] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp h
      have hkLt : k < 1 <<< logTok := List.mem_range.mp (List.mem_filter.mp hk).1
      have hkEq' : [Fp61.ofNat k, wit "tok" "st" k, wit "tok" "depth" k] = x := hkEq
      exact .inl ⟨k, hkLt, hkEq'.symm⟩
    · have h' : x ∈ [[Fp61.ofNat (1 <<< logTok), Fp61.ofNat S.acceptState, Fp61.ofNat 0]] := h
      exact .inr (List.mem_singleton.mp h')
  have hPushRunIn : ∀ k < 1 <<< logTok,
      [CommRingOps.add (Fp61.ofNat k) (Fp61.ofNat 1), wit "tok" "nxt" k,
        CommRingOps.sub (CommRingOps.add (wit "tok" "depth" k) (wit "tok" "call" k))
          (wit "tok" "ret" k)] ∈ pushesRun := by
    intro k hk
    rw [hPushRun]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_filter.mpr
      ⟨List.mem_range.mpr hk, beq_iff_eq.mpr rfl⟩, ?_⟩)
    show [CommRingOps.add (Fp61.ofNat k) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero),
      wit "tok" "nxt" k,
      CommRingOps.sub (CommRingOps.add (wit "tok" "depth" k)
        (CommRingOps.add (wit "tok" "call" k) CommRingOps.zero)) (wit "tok" "ret" k)] = _
    simp only [LawfulCommRing.add_zero]
  have hPopRunIn : ∀ k < 1 <<< logTok,
      [Fp61.ofNat k, wit "tok" "st" k, wit "tok" "depth" k] ∈ popsRun := by
    intro k hk
    rw [hPopRun]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_filter.mpr
      ⟨List.mem_range.mpr hk, beq_iff_eq.mpr rfl⟩, rfl⟩)
  have hPopInPushRun : ∀ tup ∈ popsRun, tup ∈ pushesRun := by
    intro tup htup
    exact List.count_pos_iff.mp (by rw [hCntRun tup]; exact List.count_pos_iff.mpr htup)
  have hPushInPopRun : ∀ tup ∈ pushesRun, tup ∈ popsRun := by
    intro tup htup
    exact List.count_pos_iff.mp (by rw [← hCntRun tup]; exact List.count_pos_iff.mpr htup)
  -- Initial `(st 0, depth 0) = (initState, 0)`:
  have hInitEq : wit "tok" "st" 0 = Fp61.ofNat S.initState ∧ wit "tok" "depth" 0 = Fp61.ofNat 0 := by
    rcases hPushRunMem _ (hPopInPushRun _ (hPopRunIn 0 (by omega))) with ⟨k, hk, hkEq⟩ | hBnd
    · exfalso
      simp only [List.cons.injEq, and_true] at hkEq
      rw [← Fp61.ofNat_add_ring k 1] at hkEq
      have := fp61_ofNat_inj_lt (by decide : 0 < p61) (by omega : k + 1 < p61) hkEq.1
      omega
    · simp only [List.cons.injEq, and_true, true_and] at hBnd
      exact hBnd
  -- Step chaining `r → r + 1`:
  have hRunStep : ∀ r, r + 1 < 1 <<< logTok →
      wit "tok" "st" (r + 1) = wit "tok" "nxt" r ∧
      wit "tok" "depth" (r + 1) =
        CommRingOps.sub (CommRingOps.add (wit "tok" "depth" r) (wit "tok" "call" r)) (wit "tok" "ret" r) := by
    intro r hr1
    rcases hPushRunMem _ (hPopInPushRun _ (hPopRunIn (r + 1) hr1)) with ⟨k, hk, hkEq⟩ | hBnd
    · simp only [List.cons.injEq, and_true] at hkEq
      rw [← Fp61.ofNat_add_ring k 1] at hkEq
      have hkEqR : r + 1 = k + 1 := fp61_ofNat_inj_lt (by omega) (by omega) hkEq.1
      have hkr : k = r := by omega
      subst hkr
      exact ⟨hkEq.2.1, hkEq.2.2⟩
    · exfalso
      simp only [List.cons.injEq, and_true] at hBnd
      have := fp61_ofNat_inj_lt (by omega : r + 1 < p61) (by decide : 0 < p61) hBnd.1
      omega
  -- Final acceptance `(nxt (N - 1), depth_after (N - 1)) = (acceptState, 0)`:
  have hEndEq : wit "tok" "nxt" (1 <<< logTok - 1) = Fp61.ofNat S.acceptState ∧
      CommRingOps.sub (CommRingOps.add (wit "tok" "depth" (1 <<< logTok - 1))
        (wit "tok" "call" (1 <<< logTok - 1))) (wit "tok" "ret" (1 <<< logTok - 1)) = Fp61.ofNat 0 := by
    rcases hPopRunMem _ (hPushInPopRun _ (hPushRunIn (1 <<< logTok - 1) (by omega)))
      with ⟨k, hk, hkEq⟩ | hBnd
    · exfalso
      simp only [List.cons.injEq, and_true] at hkEq
      rw [← Fp61.ofNat_add_ring (1 <<< logTok - 1) 1] at hkEq
      have := fp61_ofNat_inj_lt (by omega : 1 <<< logTok - 1 + 1 < p61) (by omega : k < p61) hkEq.1
      omega
    · simp only [List.cons.injEq, and_true] at hBnd
      exact ⟨hBnd.2.1, hBnd.2.2⟩
  -- 4. `stack` LinMem bus + `mate_order` Before bound:
  have hCallBool : ∀ r < 1 <<< logTok,
      wit "tok" "call" r = Fp61.ofNat 0 ∨ wit "tok" "call" r = Fp61.ofNat 1 := by
    intro r hr
    obtain ⟨tr, htr, _, _, _, _, hCall, _, _⟩ := hStepDelta r hr
    rcases (hWF.2.2.2 tr htr).2.2.2.2.1 with h0 | h1
    · exact .inl (by rw [hCall, h0])
    · exact .inr (by rw [hCall, h1])
  have hRetBool : ∀ r < 1 <<< logTok,
      wit "tok" "ret" r = Fp61.ofNat 0 ∨ wit "tok" "ret" r = Fp61.ofNat 1 := by
    intro r hr
    obtain ⟨tr, htr, _, _, _, _, _, hRet, _⟩ := hStepDelta r hr
    rcases (hWF.2.2.2 tr htr).2.2.2.2.2.1 with h0 | h1
    · exact .inl (by rw [hRet, h0])
    · exact .inr (by rw [hRet, h1])
  obtain ⟨pushesSt, popsSt, hPushStEq, hPopStEq, hCntSt, _⟩ :=
    linmemBusSat_sound_counts (hLinmems _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hS0 := detvpa_linmemTermCollect_of_bool
    (d := compileDetVpaDescriptor S logTok logDelta logRange) (pub := pub) (w := wit)
    (term := detvpaBusTerm S logTok logDelta logRange 1 0)
    (t := detvpaTable S logTok logDelta logRange 0) rfl hCallBool
  have hS1 := detvpa_linmemTermCollect_of_bool
    (d := compileDetVpaDescriptor S logTok logDelta logRange) (pub := pub) (w := wit)
    (term := detvpaBusTerm S logTok logDelta logRange 1 1)
    (t := detvpaTable S logTok logDelta logRange 0) rfl hRetBool
  have hPushSt := Option.some.inj (hPushStEq.symm.trans
    (detvpa_collectLinMemOp_cons_eq "push" rfl hS0
      (detvpa_collectLinMemOp_cons_ne "push" rfl hS1 rfl)))
  have hPopSt := Option.some.inj (hPopStEq.symm.trans
    (detvpa_collectLinMemOp_cons_ne "pop" rfl hS0
      (detvpa_collectLinMemOp_cons_eq "pop" rfl hS1 rfl)))
  have hMateSound : ∀ r < 1 <<< logTok, wit "tok" "ret" r = Fp61.ofNat 1 →
      ∃ k < r,
        wit "tok" "mate" r = Fp61.ofNat k ∧
        wit "tok" "call" k = Fp61.ofNat 1 ∧
        wit "tok" "depth" k = CommRingOps.sub (wit "tok" "depth" r) (Fp61.ofNat 1) ∧
        wit "tok" "ssym" k = wit "tok" "ssym" r := by
    intro r hr hRet1
    have hPopMem : [CommRingOps.sub (wit "tok" "depth" r) (Fp61.ofNat 1),
        wit "tok" "ssym" r, wit "tok" "mate" r] ∈ popsSt := by
      rw [hPopSt]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr
        ⟨List.mem_range.mpr hr, beq_iff_eq.mpr hRet1⟩, rfl⟩)
    have hInPush : [CommRingOps.sub (wit "tok" "depth" r) (Fp61.ofNat 1),
        wit "tok" "ssym" r, wit "tok" "mate" r] ∈ pushesSt :=
      List.count_pos_iff.mp (by rw [hCntSt _]; exact List.count_pos_iff.mpr hPopMem)
    rw [hPushSt] at hInPush
    rcases List.mem_append.mp hInPush with h | h
    · obtain ⟨k, hkFilt, hkTup⟩ := List.mem_map.mp h
      have hkLtN : k < 1 <<< logTok := List.mem_range.mp (List.mem_filter.mp hkFilt).1
      have hkCall : wit "tok" "call" k = Fp61.ofNat 1 := beq_iff_eq.mp (List.mem_filter.mp hkFilt).2
      have hkTup' : [wit "tok" "depth" k, wit "tok" "ssym" k, Fp61.ofNat k] =
          [CommRingOps.sub (wit "tok" "depth" r) (Fp61.ofNat 1), wit "tok" "ssym" r,
            wit "tok" "mate" r] := hkTup
      simp only [List.cons.injEq, and_true] at hkTup'
      obtain ⟨gap, hGapLt, hGapEq⟩ := beforeBoundSat_sound_row
        (src := detvpaTable S logTok logDelta logRange 0)
        (rng := detvpaTable S logTok logDelta logRange 3)
        (by exact rfl) (by exact rfl) (by intro j _; rfl) hNLt
        (hBefores _ List.mem_cons_self) r hr hRet1
      have hGapLt' : gap < 1 <<< logRange := hGapLt
      have hGapEq' : CommRingOps.sub (CommRingOps.sub (Fp61.ofNat r) (wit "tok" "mate" r))
          (Fp61.ofNat 1) = Fp61.ofNat gap := hGapEq
      rw [← hkTup'.2.2] at hGapEq'
      have hkLtR : k < r := nat_lt_of_fp61_gap (bound := 1 <<< logTok) (rangeLen := 1 <<< logRange)
        (by omega) (by omega) hGapLt' hSafe hGapEq'
      exact ⟨k, hkLtR, hkTup'.2.2.symm, hkCall, hkTup'.1, hkTup'.2.1⟩
    · cases h
  exact ⟨hPubText, hStepDelta, hInitEq.1, hInitEq.2, hRunStep, hEndEq.1, hEndEq.2, hMateSound⟩

/-- Mutant `detvpa_json` descriptor omitting `"mate_order"` (crossed-bracket `[}{]` vulnerability). -/
def mutantNoMateOrderVpaDescriptor : CanonicalDescriptor :=
  { (compileDetVpaDescriptor jsonRedactionVpaSpec 2 6 2) with beforeBounds := [] }

/-- `theorem` (`falsifier_detvpa_without_mate_order_crosses_frames`):
    Input `"[}{]"` (`[3, 2, 1, 4]`): `[` at `0`, `}` at `1`, `{` at `2`, `]` at `3`:
    1. Dropping `"mate_order"` allows `}` at `1` to claim future mate `2` (`{`) and `]` at `3` to
       claim mate `0` (`[`), verifying a malformed JSON bracket stream!
    2. Our real `compileDetVpaDescriptor jsonRedactionVpaSpec 2 6 2` **REJECTS EVERY WITNESS**! -/
theorem falsifier_detvpa_without_mate_order_crosses_frames :
    let crossedChars : List Nat := [3, 2, 1, 4]
    let pub : TableAssignment := fun tbl col r =>
      if tbl == "tok" && col == "pub_ch" then Fp61.ofNat (crossedChars[r]?.getD 0)
      else Fp61.ofNat 0
    let crossedWit : TableAssignment := fun tbl col r =>
      if tbl == "tok" then
        if col == "ch" then Fp61.ofNat (crossedChars[r]?.getD 0)
        else if col == "depth" then Fp61.ofNat ([0, 1, 0, 1][r]?.getD 0)
        else if col == "call" then Fp61.ofNat ([1, 0, 1, 0][r]?.getD 0)
        else if col == "ret" then Fp61.ofNat ([0, 1, 0, 1][r]?.getD 0)
        else if col == "ssym" then Fp61.ofNat ([2, 1, 1, 2][r]?.getD 0)
        else if col == "mate" then Fp61.ofNat ([0, 2, 0, 0][r]?.getD 0)
        else Fp61.ofNat 0
      else if tbl == "delta" && col == "m" then
        Fp61.ofNat (if r ≤ 3 then 1 else 0)
      else Fp61.ofNat 0
    descriptorSat mutantNoMateOrderVpaDescriptor pub crossedWit = true ∧
    (∀ anyWit : TableAssignment,
      descriptorSat (compileDetVpaDescriptor jsonRedactionVpaSpec 2 6 2) pub anyWit = false) := by
  refine ⟨by decide +kernel, fun anyWit => ?_⟩
  let crossedChars : List Nat := [3, 2, 1, 4]
  let pub : TableAssignment := fun tbl col r =>
    if tbl == "tok" && col == "pub_ch" then Fp61.ofNat (crossedChars[r]?.getD 0)
    else Fp61.ofNat 0
  cases hS : descriptorSat (compileDetVpaDescriptor jsonRedactionVpaSpec 2 6 2) pub anyWit
  · rfl
  · exfalso
    have hSpec := compileDetVpaDescriptor_sound jsonRedactionVpaSpec jsonRedactionVpaSpec_wf
      2 6 2 (by decide) pub anyWit ((checkSatBool_iff_sat _ _ _).mp hS)
    obtain ⟨hPT, hDelta, hSt0, hDep0, hStep, _, _, hMate⟩ := hSpec
    -- Step 0 (`ch = 3`, `st = 0`, `red = 0`): unique transition in `jsonRedactionVpaSpec` has `ssym = 2, call = 1, ret = 0, nxt = 0`:
    have hCh0 : anyWit "tok" "ch" 0 = Fp61.ofNat 3 := hPT 0 (by decide) rfl
    have hCh1 : anyWit "tok" "ch" 1 = Fp61.ofNat 2 := hPT 1 (by decide) rfl
    obtain ⟨tr0, htr0Mem, htr0St, htr0Ch, htr0Red, htr0Nxt, htr0Call, htr0Ret, htr0Ssym⟩ := hDelta 0 (by decide)
    have hTr0Props : tr0.nxt = 0 ∧ tr0.ssym = 2 := by
      have hAll0 : jsonRedactionVpaSpec.transitions.all (fun tr =>
          !(decide (tr.st = 0 ∧ tr.ch = 3 ∧ tr.red = 0)) || decide (tr.nxt = 0 ∧ tr.ssym = 2)) = true := by decide
      have hImp := List.all_eq_true.mp hAll0 tr0 htr0Mem
      have hPrem : tr0.st = 0 ∧ tr0.ch = 3 ∧ tr0.red = 0 := by
        have htrB := jsonRedactionVpaSpec_wf.2.2.2 tr0 htr0Mem
        exact ⟨fp61_ofNat_inj_lt htrB.1 (by decide) (htr0St.symm.trans hSt0),
               fp61_ofNat_inj_lt htrB.2.1 (by decide) (htr0Ch.symm.trans hCh0),
               fp61_ofNat_inj_lt (by rcases htrB.2.2.1 with h | h <;> rw [h] <;> decide) (by decide) htr0Red.symm⟩
      simp [hPrem] at hImp; exact hImp
    have hSt1 : anyWit "tok" "st" 1 = Fp61.ofNat 0 :=
      (hStep 0 (by decide)).1.trans (htr0Nxt.trans (congrArg Fp61.ofNat hTr0Props.1))
    -- Step 1 (`ch = 2`, `st = 0`, `red = 0`): unique transition has `ret = 1, ssym = 1`!
    obtain ⟨tr1, htr1Mem, htr1St, htr1Ch, htr1Red, _, _, htr1Ret, htr1Ssym⟩ := hDelta 1 (by decide)
    have hTr1Props : tr1.ret = 1 ∧ tr1.ssym = 1 := by
      have hAll1 : jsonRedactionVpaSpec.transitions.all (fun tr =>
          !(decide (tr.st = 0 ∧ tr.ch = 2 ∧ tr.red = 0)) || decide (tr.ret = 1 ∧ tr.ssym = 1)) = true := by decide
      have hImp := List.all_eq_true.mp hAll1 tr1 htr1Mem
      have hPrem : tr1.st = 0 ∧ tr1.ch = 2 ∧ tr1.red = 0 := by
        have htrB := jsonRedactionVpaSpec_wf.2.2.2 tr1 htr1Mem
        exact ⟨fp61_ofNat_inj_lt htrB.1 (by decide) (htr1St.symm.trans hSt1),
               fp61_ofNat_inj_lt htrB.2.1 (by decide) (htr1Ch.symm.trans hCh1),
               fp61_ofNat_inj_lt (by rcases htrB.2.2.1 with h | h <;> rw [h] <;> decide) (by decide) htr1Red.symm⟩
      simp [hPrem] at hImp; exact hImp
    -- By `hMate` at `r = 1`, `mate(1) = k < 1` → `k = 0`, forcing `ssym(0) = ssym(1)` (`2 = 1`), contradiction!
    obtain ⟨k, hkLt1, _, _, _, hSsymEq⟩ := hMate 1 (by decide) (htr1Ret.trans (congrArg Fp61.ofNat hTr1Props.1))
    have hk0 : k = 0 := by omega
    subst hk0
    rw [htr0Ssym, hTr0Props.2, htr1Ssym, hTr1Props.2] at hSsymEq
    exact absurd hSsymEq (by decide)

/-! ## 6. `compileUmemRwDescriptor_sound` (`umem_rw`) + Mutation Refutations -/

/-- Reference causal read-after-write memory value at `(domVal, Fp61.ofNat cellAddr)` immediately
    before step `limit` (scanning live writes in `0 .. limit - 1`). -/
def causalMemValBefore (pub : TableAssignment) (cellAddr : Nat) (domVal : Fp61) : Nat → Fp61
  | 0 => pub "init_final" "init_val" cellAddr
  | r + 1 =>
    let prev := causalMemValBefore pub cellAddr domVal r
    if pub "mem_op" "live" r == Fp61.ofNat 1 &&
       pub "mem_op" "dom" r == domVal &&
       pub "mem_op" "addr" r == Fp61.ofNat cellAddr &&
       pub "mem_op" "is_write" r == Fp61.ofNat 1 then
      pub "mem_op" "write_val" r
    else prev

/-- Two-factor gate product `a * (b * 1) = 0` over the integral domain `Fp61`. -/
private theorem umemRw_mul2_eq_zero {a b : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b CommRingOps.one) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 := by
  rw [LawfulCommRing.mul_one] at h
  exact LawfulIntegralDomain.mul_eq_zero a b h

/-- Three-factor gate product `a * (b * (c * 1)) = 0` over the integral domain `Fp61`. -/
private theorem umemRw_mul3_eq_zero {a b c : Fp61}
    (h : CommRingOps.mul a (CommRingOps.mul b (CommRingOps.mul c CommRingOps.one)) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ b = Fp61.ofNat 0 ∨ c = Fp61.ofNat 0 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero a _ h with ha | hbc
  · exact .inl ha
  · exact .inr (LawfulIntegralDomain.mul_eq_zero b c hbc)

private theorem umemRw_one_ne_zero : (Fp61.ofNat 1 : Fp61) ≠ Fp61.ofNat 0 := by decide

/-- Row-wise reading of one satisfied polynomial gate. -/
private theorem umemRw_gate_row {d : CanonicalDescriptor} {pub : PublicAssign d} {wit : WitnessAssign d}
    {g : EmitPolyGate} (hg : polyGateSat d pub wit g = true) {t : EmitTable}
    (hFind : d.tables.find? (fun t => t.name == g.table) = some t)
    (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalEmitExpr (evalEmitColAt pub wit t r) g.expr = Fp61.ofNat 0 := by
  simp only [polyGateSat, hFind] at hg
  exact beq_iff_eq.mp (List.all_eq_true.mp hg r (List.mem_range.mpr hr))

/-- One `LinMem` term with a boolean multiplicity collects exactly its selected rows. -/
private theorem umemRw_termCollect {d : CanonicalDescriptor} {pub : PublicAssign d} {wit : WitnessAssign d}
    {term : EmitLinMemTerm} {t : EmitTable}
    (hFind : d.tables.find? (fun t => t.name == term.table) = some t)
    (hBool : ∀ r < 1 <<< t.logRows,
      evalEmitExpr (evalEmitColAt pub wit t r) term.multiplicity = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub wit t r) term.multiplicity = Fp61.ofNat 1) :
    linmemTermCollect d pub wit term =
      some (((List.range (1 <<< t.logRows)).filter (fun r =>
        evalEmitExpr (evalEmitColAt pub wit t r) term.multiplicity == Fp61.ofNat 1)).map
        (fun r => evalEmitTuple (evalEmitColAt pub wit t r) term.tuple)) := by
  have hAll : ((List.range (1 <<< t.logRows)).all fun r =>
      (evalEmitExpr (evalEmitColAt pub wit t r) term.multiplicity == Fp61.ofNat 0 ||
       evalEmitExpr (evalEmitColAt pub wit t r) term.multiplicity == Fp61.ofNat 1)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact hBool r (List.mem_range.mp hr)
  simp only [linmemTermCollect, hFind, hAll, ↓reduceIte]

/-- The gate facts of `umem_rw` on one `mem_op` row: `live` booleanity, the `clk = step + 1`
    binding and the `new_val` selection. -/
private theorem umemRw_gate_facts (logOps logAddrs logRange : Nat) (pub wit : TableAssignment)
    (hGates : ∀ g ∈ (compileUmemRwDescriptor logOps logAddrs logRange).polyGates,
      polyGateSat (compileUmemRwDescriptor logOps logAddrs logRange) pub wit g = true)
    (r : Nat) (hr : r < 1 <<< logOps) :
    (pub "mem_op" "live" r = Fp61.ofNat 0 ∨ pub "mem_op" "live" r = Fp61.ofNat 1) ∧
    (pub "mem_op" "live" r = Fp61.ofNat 1 → wit "mem_op" "clk" r = Fp61.ofNat (r + 1)) ∧
    (pub "mem_op" "live" r = Fp61.ofNat 1 →
      wit "mem_op" "new_val" r =
        if pub "mem_op" "is_write" r == Fp61.ofNat 1 then pub "mem_op" "write_val" r
        else wit "mem_op" "read_val" r) := by
  have hLiveG : CommRingOps.mul (pub "mem_op" "live" r)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "mem_op" "live" r)) CommRingOps.one) =
      Fp61.ofNat 0 :=
    umemRw_gate_row (hGates _ (.head _)) rfl r hr
  have hWrG : CommRingOps.mul (pub "mem_op" "is_write" r)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "mem_op" "is_write" r)) CommRingOps.one) =
      Fp61.ofNat 0 :=
    umemRw_gate_row (hGates _ (.tail _ (.head _))) rfl r hr
  have hClkG : CommRingOps.mul (pub "mem_op" "live" r)
      (CommRingOps.mul (CommRingOps.sub (wit "mem_op" "clk" r)
        (CommRingOps.add (Fp61.ofNat r) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)))
        CommRingOps.one) = Fp61.ofNat 0 :=
    umemRw_gate_row (hGates _ (.tail _ (.tail _ (.head _)))) rfl r hr
  have hSelG : CommRingOps.mul (pub "mem_op" "live" r)
      (CommRingOps.mul (pub "mem_op" "is_write" r)
        (CommRingOps.mul (CommRingOps.sub (wit "mem_op" "new_val" r) (pub "mem_op" "write_val" r))
          CommRingOps.one)) = Fp61.ofNat 0 :=
    umemRw_gate_row (hGates _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl r hr
  have hPresG : CommRingOps.mul (pub "mem_op" "live" r)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "mem_op" "is_write" r))
        (CommRingOps.mul (CommRingOps.sub (wit "mem_op" "new_val" r) (wit "mem_op" "read_val" r))
          CommRingOps.one)) = Fp61.ofNat 0 :=
    umemRw_gate_row (hGates _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl r hr
  refine ⟨?_, ?_, ?_⟩
  · rcases umemRw_mul2_eq_zero hLiveG with h0 | hSub
    · exact .inl h0
    · exact .inr (LawfulCommRing.eq_of_sub_eq_zero hSub).symm
  · intro hL
    rw [hL] at hClkG
    rcases umemRw_mul2_eq_zero hClkG with h1 | hSub
    · exact absurd h1 umemRw_one_ne_zero
    · rw [LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring] at hSub
      exact LawfulCommRing.eq_of_sub_eq_zero hSub
  · intro hL
    rw [hL] at hSelG hPresG
    rcases umemRw_mul2_eq_zero hWrG with hW0 | hSubW
    · rw [hW0] at hPresG ⊢
      rcases umemRw_mul3_eq_zero hPresG with h1 | h2 | hSub
      · exact absurd h1 umemRw_one_ne_zero
      · exact absurd h2 (by decide)
      · rw [ite_eq_right (by decide)]
        exact LawfulCommRing.eq_of_sub_eq_zero hSub
    · have hW1 : pub "mem_op" "is_write" r = Fp61.ofNat 1 :=
        (LawfulCommRing.eq_of_sub_eq_zero hSubW).symm
      rw [hW1] at hSelG ⊢
      rcases umemRw_mul3_eq_zero hSelG with h1 | h2 | hSub
      · exact absurd h1 umemRw_one_ne_zero
      · exact absurd h2 umemRw_one_ne_zero
      · rw [ite_eq_left (by decide)]
        exact LawfulCommRing.eq_of_sub_eq_zero hSub

/-- `umem_bus` conservation: the multiset of pushed `(dom, addr, clk, val)` tuples (initial cells
    plus live operations) is a permutation of the popped ones (live operations plus final cells). -/
private theorem umemRw_bus_perm (logOps logAddrs logRange : Nat) (pub wit : TableAssignment)
    (hLive : ∀ r < 1 <<< logOps,
      pub "mem_op" "live" r = Fp61.ofNat 0 ∨ pub "mem_op" "live" r = Fp61.ofNat 1)
    (hLinmems : ∀ b ∈ (compileUmemRwDescriptor logOps logAddrs logRange).linmemBuses,
      linmemBusSat (compileUmemRwDescriptor logOps logAddrs logRange) pub wit b = true) :
    (((List.range (1 <<< logAddrs)).map fun a =>
        [pub "init_final" "dom" a, Fp61.ofNat a, Fp61.ofNat 0, pub "init_final" "init_val" a]) ++
      (((List.range (1 <<< logOps)).filter fun r => pub "mem_op" "live" r == Fp61.ofNat 1).map fun r =>
        [pub "mem_op" "dom" r, pub "mem_op" "addr" r, wit "mem_op" "clk" r,
          wit "mem_op" "new_val" r])).Perm
    ((((List.range (1 <<< logOps)).filter fun r => pub "mem_op" "live" r == Fp61.ofNat 1).map fun r =>
        [pub "mem_op" "dom" r, pub "mem_op" "addr" r, wit "mem_op" "prev_clk" r,
          wit "mem_op" "read_val" r]) ++
      ((List.range (1 <<< logAddrs)).map fun a =>
        [pub "init_final" "dom" a, Fp61.ofNat a, wit "init_final" "final_clk" a,
          wit "init_final" "final_val" a])) := by
  obtain ⟨pushes, pops, hPushEq, hPopEq, _, hPerm⟩ :=
    linmemBusSat_sound_counts (hLinmems _ (.head _))
  have hFiltIF : (List.range (1 <<< logAddrs)).filter
      (fun _ => (Fp61.ofNat 1 : Fp61) == Fp61.ofNat 1) = List.range (1 <<< logAddrs) :=
    List.filter_eq_self.mpr fun _ _ => by decide
  have hT1 : linmemTermCollect (compileUmemRwDescriptor logOps logAddrs logRange) pub wit
      { op := "push", table := "init_final", multiplicity := .const 1,
        tuple := [.col "dom", .col "addr", .const 0, .col "init_val"] } =
      some (((List.range (1 <<< logAddrs)).filter
        (fun _ => (Fp61.ofNat 1 : Fp61) == Fp61.ofNat 1)).map fun a =>
        [pub "init_final" "dom" a, Fp61.ofNat a, Fp61.ofNat 0, pub "init_final" "init_val" a]) :=
    umemRw_termCollect (t := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[1]'(by show 1 < 3; decide))) rfl
      (fun _ _ => .inr rfl)
  have hT2 : linmemTermCollect (compileUmemRwDescriptor logOps logAddrs logRange) pub wit
      { op := "pop", table := "mem_op", multiplicity := .col "live",
        tuple := [.col "dom", .col "addr", .col "prev_clk", .col "read_val"] } =
      some (((List.range (1 <<< logOps)).filter
        (fun r => pub "mem_op" "live" r == Fp61.ofNat 1)).map fun r =>
        [pub "mem_op" "dom" r, pub "mem_op" "addr" r, wit "mem_op" "prev_clk" r,
          wit "mem_op" "read_val" r]) :=
    umemRw_termCollect (t := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[0]'(by show 0 < 3; decide))) rfl
      hLive
  have hT3 : linmemTermCollect (compileUmemRwDescriptor logOps logAddrs logRange) pub wit
      { op := "push", table := "mem_op", multiplicity := .col "live",
        tuple := [.col "dom", .col "addr", .col "clk", .col "new_val"] } =
      some (((List.range (1 <<< logOps)).filter
        (fun r => pub "mem_op" "live" r == Fp61.ofNat 1)).map fun r =>
        [pub "mem_op" "dom" r, pub "mem_op" "addr" r, wit "mem_op" "clk" r,
          wit "mem_op" "new_val" r]) :=
    umemRw_termCollect (t := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[0]'(by show 0 < 3; decide))) rfl
      hLive
  have hT4 : linmemTermCollect (compileUmemRwDescriptor logOps logAddrs logRange) pub wit
      { op := "pop", table := "init_final", multiplicity := .const 1,
        tuple := [.col "dom", .col "addr", .col "final_clk", .col "final_val"] } =
      some (((List.range (1 <<< logAddrs)).filter
        (fun _ => (Fp61.ofNat 1 : Fp61) == Fp61.ofNat 1)).map fun a =>
        [pub "init_final" "dom" a, Fp61.ofNat a, wit "init_final" "final_clk" a,
          wit "init_final" "final_val" a]) :=
    umemRw_termCollect (t := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[1]'(by show 1 < 3; decide))) rfl
      (fun _ _ => .inr rfl)
  rw [hFiltIF] at hT1 hT4
  simp only [collectLinMemOp, hT1, hT2, hT3, hT4] at hPushEq hPopEq
  have hPushes := Option.some.inj hPushEq
  have hPops := Option.some.inj hPopEq
  rw [← hPushes, ← hPops] at hPerm
  rw [List.append_nil, List.append_nil] at hPerm
  exact hPerm

/-- `clk_monotone`: every live `mem_op` row has `clk - prev_clk - 1` in the range table. -/
private theorem umemRw_before_gap (logOps logAddrs logRange : Nat) (pub wit : TableAssignment)
    (hNLt : (1 <<< logOps) < p61)
    (hBefores : ∀ bb ∈ (compileUmemRwDescriptor logOps logAddrs logRange).beforeBounds,
      beforeBoundSat (compileUmemRwDescriptor logOps logAddrs logRange) pub wit bb = true)
    (r : Nat) (hr : r < 1 <<< logOps) (hL : pub "mem_op" "live" r = Fp61.ofNat 1) :
    ∃ gap < 1 <<< logRange,
      CommRingOps.sub (CommRingOps.sub (wit "mem_op" "clk" r) (wit "mem_op" "prev_clk" r))
        (Fp61.ofNat 1) = Fp61.ofNat gap :=
  beforeBoundSat_sound_row (src := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[0]'(by show 0 < 3; decide)))
    (rng := ((compileUmemRwDescriptor logOps logAddrs logRange).tables[2]'(by show 2 < 3; decide)))
    rfl rfl (fun _ _ => rfl) hNLt (hBefores _ (.head _)) r hr hL

/-- Membership test for the bus tuples of memory cell `(domVal, cellF)`. -/
private def umemRwIsCell (domVal cellF : Fp61) (tup : List Fp61) : Bool :=
  tup[0]?.getD (Fp61.ofNat 0) == domVal && tup[1]?.getD (Fp61.ofNat 0) == cellF

/-- Live operations addressing cell `(domVal, Fp61.ofNat cellAddr)`, in step order. -/
private def umemRwCellOps (pub : TableAssignment) (cellAddr : Nat) (domVal : Fp61) (N : Nat) :
    List Nat :=
  (List.range N).filter fun r =>
    pub "mem_op" "live" r == Fp61.ofNat 1 &&
    pub "mem_op" "dom" r == domVal &&
    pub "mem_op" "addr" r == Fp61.ofNat cellAddr

private theorem umemRw_filter_eq_singleton (A c : Nat) (hc : c < A) :
    (List.range A).filter (fun a => a == c) = [c] := by
  induction A with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hcn : c < n
    · rw [ih hcn, show (n == c) = false from beq_eq_false_iff_ne.mpr (by omega)]
      rfl
    · have hEq : c = n := by omega
      subst hEq
      have hNil : (List.range c).filter (fun a => a == c) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by
          have := List.mem_range.mp ha
          simp only [beq_iff_eq]
          omega
      rw [hNil, beq_self_eq_true]
      rfl

/-- The `init_final` side of the bus contributes exactly one tuple to cell `cellAddr`. -/
private theorem umemRw_initFinal_filter (A cellAddr : Nat) (hCell : cellAddr < A) (hA : A < p61)
    (dom f g : Nat → Fp61) :
    ((List.range A).map fun a => [dom a, Fp61.ofNat a, f a, g a]).filter
        (umemRwIsCell (dom cellAddr) (Fp61.ofNat cellAddr)) =
      [[dom cellAddr, Fp61.ofNat cellAddr, f cellAddr, g cellAddr]] := by
  rw [List.filter_map]
  have hPred : (List.range A).filter (umemRwIsCell (dom cellAddr) (Fp61.ofNat cellAddr) ∘
      fun a => [dom a, Fp61.ofNat a, f a, g a]) = (List.range A).filter (fun a => a == cellAddr) := by
    apply List.filter_congr
    intro a ha
    have haLt : a < A := List.mem_range.mp ha
    show (dom a == dom cellAddr && Fp61.ofNat a == Fp61.ofNat cellAddr) = (a == cellAddr)
    by_cases hac : a = cellAddr
    · rw [hac, beq_self_eq_true, beq_self_eq_true, beq_self_eq_true]
      rfl
    · have hNe : Fp61.ofNat a ≠ Fp61.ofNat cellAddr := fun hEq =>
        hac (fp61_ofNat_inj_lt (Nat.lt_trans haLt hA) (Nat.lt_trans hCell hA) hEq)
      rw [beq_eq_false_iff_ne.mpr hac, beq_eq_false_iff_ne.mpr hNe, Bool.and_false]
  rw [hPred, umemRw_filter_eq_singleton A cellAddr hCell]
  rfl

/-- The `mem_op` side of the bus contributes one tuple per live operation on the cell. -/
private theorem umemRw_op_filter (pub : TableAssignment) (cellAddr : Nat) (domVal : Fp61) (N : Nat)
    (c v : Nat → Fp61) :
    (((List.range N).filter (fun r => pub "mem_op" "live" r == Fp61.ofNat 1)).map fun r =>
        [pub "mem_op" "dom" r, pub "mem_op" "addr" r, c r, v r]).filter
        (umemRwIsCell domVal (Fp61.ofNat cellAddr)) =
      (umemRwCellOps pub cellAddr domVal N).map fun r => [domVal, Fp61.ofNat cellAddr, c r, v r] := by
  have hF : ∀ r,
      ((umemRwIsCell domVal (Fp61.ofNat cellAddr) ∘
          fun r => [pub "mem_op" "dom" r, pub "mem_op" "addr" r, c r, v r]) r &&
        (pub "mem_op" "live" r == Fp61.ofNat 1)) =
      (pub "mem_op" "live" r == Fp61.ofNat 1 && pub "mem_op" "dom" r == domVal &&
        pub "mem_op" "addr" r == Fp61.ofNat cellAddr) := by
    intro r
    show ((pub "mem_op" "dom" r == domVal && pub "mem_op" "addr" r == Fp61.ofNat cellAddr) &&
      (pub "mem_op" "live" r == Fp61.ofNat 1)) = _
    cases (pub "mem_op" "live" r == Fp61.ofNat 1) <;>
      cases (pub "mem_op" "dom" r == domVal) <;>
      cases (pub "mem_op" "addr" r == Fp61.ofNat cellAddr) <;> rfl
  rw [List.filter_map, List.filter_filter, List.filter_congr (fun r _ => hF r)]
  apply List.map_congr_left
  intro r hr
  have hc := (List.mem_filter.mp hr).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  show [pub "mem_op" "dom" r, pub "mem_op" "addr" r, c r, v r] = _
  rw [hc.1.2, hc.2]

/-- Offline memory-checking core: once the bus tuples of one cell balance, the clocks are pinned
    to `step + 1` and every `prev_clk` is strictly earlier, each live operation on the cell reads
    the causal value. -/
private theorem umemRw_causal_core (pub wit : TableAssignment) (cellAddr : Nat) (domVal : Fp61)
    (N G : Nat) (hSafe : N + G < p61)
    (hNewVal : ∀ r < N, pub "mem_op" "live" r = Fp61.ofNat 1 →
      wit "mem_op" "new_val" r =
        if pub "mem_op" "is_write" r == Fp61.ofNat 1 then pub "mem_op" "write_val" r
        else wit "mem_op" "read_val" r)
    (hGap : ∀ r < N, pub "mem_op" "live" r = Fp61.ofNat 1 →
      ∃ gap < G,
        CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (r + 1)) (wit "mem_op" "prev_clk" r))
          (Fp61.ofNat 1) = Fp61.ofNat gap)
    (finalTup : List Fp61)
    (hCP : ([domVal, Fp61.ofNat cellAddr, Fp61.ofNat 0, pub "init_final" "init_val" cellAddr] ::
        (umemRwCellOps pub cellAddr domVal N).map fun r =>
          [domVal, Fp61.ofNat cellAddr, Fp61.ofNat (r + 1), wit "mem_op" "new_val" r]).Perm
      (((umemRwCellOps pub cellAddr domVal N).map fun r =>
          [domVal, Fp61.ofNat cellAddr, wit "mem_op" "prev_clk" r, wit "mem_op" "read_val" r]) ++
        [finalTup])) :
    ∀ r < N,
      pub "mem_op" "live" r = Fp61.ofNat 1 →
      pub "mem_op" "dom" r = domVal →
      pub "mem_op" "addr" r = Fp61.ofNat cellAddr →
      wit "mem_op" "read_val" r = causalMemValBefore pub cellAddr domVal r := by
  have hSMem : ∀ r, r ∈ umemRwCellOps pub cellAddr domVal N ↔
      (r < N ∧ pub "mem_op" "live" r = Fp61.ofNat 1 ∧ pub "mem_op" "dom" r = domVal ∧
        pub "mem_op" "addr" r = Fp61.ofNat cellAddr) := by
    intro r
    simp only [umemRwCellOps, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      and_assoc]
  have hSPw : (umemRwCellOps pub cellAddr domVal N).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  generalize umemRwCellOps pub cellAddr domVal N = S at hCP hSMem hSPw
  have hSBnd : ∀ r ∈ S, r < N := fun r hr => ((hSMem r).mp hr).1
  have hSNd : S.Nodup := hSPw.imp (fun h => Nat.ne_of_lt h)
  have hMono : ∀ a b (ha : a < S.length) (hb : b < S.length), a < b → S[a] < S[b] :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hSPw a b ha hb hab
  -- Clock projection of the balanced cell tuples.
  have hClkPerm : (Fp61.ofNat 0 :: S.map fun r => Fp61.ofNat (r + 1)).Perm
      ((S.map fun r => wit "mem_op" "prev_clk" r) ++ [finalTup[2]?.getD (Fp61.ofNat 0)]) := by
    have h := hCP.map (fun t : List Fp61 => t[2]?.getD (Fp61.ofNat 0))
    rw [List.map_cons, List.map_append, List.map_map, List.map_map] at h
    exact h
  have hPushNd : (Fp61.ofNat 0 :: S.map fun r => Fp61.ofNat (r + 1)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hMem => ?_, nodup_map_inj_on (fun r => Fp61.ofNat (r + 1)) hSNd ?_⟩
    · obtain ⟨s, hs, hEq⟩ := List.mem_map.mp hMem
      have hsN := hSBnd s hs
      have := fp61_ofNat_inj_lt (by omega : s + 1 < p61) (by omega : 0 < p61) hEq
      omega
    · intro a ha b hb hEq
      have haN := hSBnd a ha
      have hbN := hSBnd b hb
      have := fp61_ofNat_inj_lt (by omega : a + 1 < p61) (by omega : b + 1 < p61) hEq
      omega
  have hPrevNd : (S.map fun r => wit "mem_op" "prev_clk" r).Nodup :=
    (List.nodup_append.mp (hClkPerm.nodup_iff.mp hPushNd)).1
  have hPrevClkInj : ∀ i₁ i₂ (h1 : i₁ < S.length) (h2 : i₂ < S.length),
      wit "mem_op" "prev_clk" S[i₁] = wit "mem_op" "prev_clk" S[i₂] → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 hEqC
    refine nodup_getElem_inj hPrevNd (i := i₁) (j := i₂)
      (by rw [List.length_map]; exact h1) (by rw [List.length_map]; exact h2) ?_
    rw [List.getElem_map, List.getElem_map]
    exact hEqC
  -- Every operation on the cell pops either the initial tuple or an earlier operation's push.
  have hPrevFromPush : ∀ r ∈ S,
      (wit "mem_op" "prev_clk" r = Fp61.ofNat 0 ∧
       wit "mem_op" "read_val" r = pub "init_final" "init_val" cellAddr) ∨
      (∃ s ∈ S, s < r ∧
        wit "mem_op" "prev_clk" r = Fp61.ofNat (s + 1) ∧
        wit "mem_op" "read_val" r = wit "mem_op" "new_val" s) := by
    intro r hrS
    have hrM := (hSMem r).mp hrS
    have hPopMem : [domVal, Fp61.ofNat cellAddr, wit "mem_op" "prev_clk" r,
        wit "mem_op" "read_val" r] ∈
        (S.map fun r => [domVal, Fp61.ofNat cellAddr, wit "mem_op" "prev_clk" r,
          wit "mem_op" "read_val" r]) ++ [finalTup] :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hrS, rfl⟩))
    rcases List.mem_cons.mp (hCP.mem_iff.mpr hPopMem) with hInit | hStep
    · injection hInit with _ h1
      injection h1 with _ h2
      injection h2 with hClk h3
      injection h3 with hVal _
      exact .inl ⟨hClk, hVal⟩
    · obtain ⟨s, hsS, hsEq⟩ := List.mem_map.mp hStep
      injection hsEq with _ h1
      injection h1 with _ h2
      injection h2 with hClk h3
      injection h3 with hVal _
      obtain ⟨gap, hGapLt, hGapEq⟩ := hGap r hrM.1 hrM.2.1
      rw [← hClk] at hGapEq
      have hsN := hSBnd s hsS
      have hLt := nat_lt_of_fp61_gap (lo := s + 1) (hi := r + 1) (gap := gap)
        (bound := N) (rangeLen := G) (by omega) (by omega) hGapLt hSafe hGapEq
      exact .inr ⟨s, hsS, by omega, hClk.symm, hVal.symm⟩
  -- Strong induction pins `prev_clk` and `read_val` of the `idx`-th operation on the cell.
  have hSChain : ∀ idx, (hIdx : idx < S.length) →
      wit "mem_op" "prev_clk" S[idx] =
        Fp61.ofNat (if idx = 0 then 0 else S[idx - 1] + 1) ∧
      wit "mem_op" "read_val" S[idx] =
        (if idx = 0 then pub "init_final" "init_val" cellAddr
         else wit "mem_op" "new_val" S[idx - 1]) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hIdx
      have hMemIdx : S[idx] ∈ S := List.getElem_mem hIdx
      by_cases h0 : idx = 0
      · subst h0
        rcases hPrevFromPush S[0] hMemIdx with ⟨hC, hV⟩ | ⟨s, hsS, hsLt, _, _⟩
        · exact ⟨hC, hV⟩
        · exfalso
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hsS
          by_cases hj0 : j = 0
          · subst hj0; omega
          · have := hMono 0 j hIdx hj (by omega); omega
      · rw [ite_eq_right h0, ite_eq_right h0]
        rcases hPrevFromPush S[idx] hMemIdx with ⟨hC0, _⟩ | ⟨s, hsS, hsLt, hCs, hVs⟩
        · exfalso
          have hZeroTaken : wit "mem_op" "prev_clk" S[0] = Fp61.ofNat 0 :=
            (ih 0 (by omega) (by omega)).1
          exact h0 (hPrevClkInj idx 0 hIdx (by omega) (hC0.trans hZeroTaken.symm))
        · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hsS
          subst hjEq
          have hjLtIdx : j < idx := Decidable.byContradiction fun hGe => by
            by_cases hEqJ : j = idx
            · subst hEqJ; omega
            · have := hMono idx j hIdx hj (by omega); omega
          by_cases hjPred : j = idx - 1
          · subst hjPred; exact ⟨hCs, hVs⟩
          · exfalso
            have hj1Lt : j + 1 < idx := by omega
            have hTaken : wit "mem_op" "prev_clk" S[j + 1] = Fp61.ofNat (S[j] + 1) := by
              have h := (ih (j + 1) hj1Lt (by omega)).1
              rw [ite_eq_right (by omega)] at h
              exact h
            have hEqIdx := hPrevClkInj idx (j + 1) hIdx (by omega) (hCs.trans hTaken.symm)
            omega
  -- Connect the chain to `causalMemValBefore`.
  have hStepOut : ∀ k, k < N → k ∉ S → ∀ v,
      causalMemValBefore pub cellAddr domVal k = v →
      causalMemValBefore pub cellAddr domVal (k + 1) = v := by
    intro k hkN hkS v hv
    simp only [causalMemValBefore, hv]
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact absurd ((hSMem k).mpr ⟨hkN, hCond.1.1.1, hCond.1.1.2, hCond.1.2⟩) hkS
    · rfl
  have hCausalAtS : ∀ idx (hIdx : idx < S.length),
      wit "mem_op" "read_val" S[idx] = causalMemValBefore pub cellAddr domVal S[idx] := by
    intro idx
    induction idx with
    | zero =>
      intro hIdx0
      have hS0N := hSBnd S[0] (List.getElem_mem hIdx0)
      have hNoEarlier : ∀ k ≤ S[0],
          causalMemValBefore pub cellAddr domVal k = pub "init_final" "init_val" cellAddr := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hkLe
          refine hStepOut k (by omega) (fun hkS => ?_) _ (ihk (by omega))
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hkS
          by_cases hj0 : j = 0
          · subst hj0; omega
          · have := hMono 0 j hIdx0 hj (by omega); omega
      exact ((hSChain 0 hIdx0).2).trans (hNoEarlier S[0] (Nat.le_refl _)).symm
    | succ m ihm =>
      intro hIdxM1
      have hIdxM : m < S.length := by omega
      have hRead : wit "mem_op" "read_val" S[m + 1] = wit "mem_op" "new_val" S[m] := by
        have h := (hSChain (m + 1) hIdxM1).2
        rw [ite_eq_right (by omega)] at h
        exact h
      have hSmLt : S[m] < S[m + 1] := hMono m (m + 1) hIdxM hIdxM1 (by omega)
      have hSm1N := hSBnd S[m + 1] (List.getElem_mem hIdxM1)
      have hSmM := (hSMem S[m]).mp (List.getElem_mem hIdxM)
      have hAtSm1 : causalMemValBefore pub cellAddr domVal (S[m] + 1) =
          wit "mem_op" "new_val" S[m] := by
        rw [hNewVal S[m] hSmM.1 hSmM.2.1, ihm hIdxM]
        simp only [causalMemValBefore, hSmM.2.1, hSmM.2.2.1, hSmM.2.2.2, beq_self_eq_true,
          Bool.true_and]
      have hConst : ∀ k, S[m] < k → k ≤ S[m + 1] →
          causalMemValBefore pub cellAddr domVal k = wit "mem_op" "new_val" S[m] := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hLo hHi
          by_cases hk : k = S[m]
          · rw [hk]; exact hAtSm1
          · refine hStepOut k (by omega) (fun hkS => ?_) _ (ihk (by omega) (by omega))
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hkS
            by_cases hjm : j ≤ m
            · by_cases hEqM : j = m
              · subst hEqM; omega
              · have := hMono j m hj hIdxM (by omega); omega
            · by_cases hEqM1 : j = m + 1
              · subst hEqM1; omega
              · have := hMono (m + 1) j hIdxM1 hj (by omega); omega
      exact hRead.trans (hConst S[m + 1] hSmLt (Nat.le_refl _)).symm
  intro r hr hLiveR hDomR hAddrR
  obtain ⟨idx, hIdx, hEq⟩ := List.mem_iff_getElem.mp ((hSMem r).mpr ⟨hr, hLiveR, hDomR, hAddrR⟩)
  rw [← hEq]
  exact hCausalAtS idx hIdx

/-- **Parametric `UMem` Read-Write Consistency Soundness (`compileUmemRwDescriptor_sound`)**:
    Whenever `Sat (compileUmemRwDescriptor logOps logAddrs logRange) pub wit` holds with
    `(1 <<< logOps) + (1 <<< logRange) < p61` and `(1 <<< logAddrs) < p61`, for any initialized
    address cell `cellAddr < 1 <<< logAddrs` (`domVal := pub "init_final" "dom" cellAddr`),
    **every** live operation `r < 1 <<< logOps` addressing `(domVal, Fp61.ofNat cellAddr)` reads
    the exact causal memory value `wit "mem_op" "read_val" r = causalMemValBefore pub cellAddr domVal r`! -/
theorem compileUmemRwDescriptor_sound (logOps logAddrs logRange : Nat)
    (hSafe : (1 <<< logOps) + (1 <<< logRange) < p61)
    (hAddrLt : (1 <<< logAddrs) < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileUmemRwDescriptor logOps logAddrs logRange) pub wit)
    (cellAddr : Nat) (hCell : cellAddr < 1 <<< logAddrs) :
    let domVal := pub "init_final" "dom" cellAddr
    ∀ r < 1 <<< logOps,
      pub "mem_op" "live" r = Fp61.ofNat 1 →
      pub "mem_op" "dom" r = domVal →
      pub "mem_op" "addr" r = Fp61.ofNat cellAddr →
      wit "mem_op" "read_val" r = causalMemValBefore pub cellAddr domVal r := by
  intro domVal
  obtain ⟨hGates, _, hLinmems, hBefores⟩ := hSat
  have hNLt : (1 <<< logOps) < p61 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSafe
  have hFacts := umemRw_gate_facts logOps logAddrs logRange pub wit hGates
  have hGap : ∀ r < 1 <<< logOps, pub "mem_op" "live" r = Fp61.ofNat 1 →
      ∃ gap < 1 <<< logRange,
        CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (r + 1)) (wit "mem_op" "prev_clk" r))
          (Fp61.ofNat 1) = Fp61.ofNat gap := by
    intro r hr hL
    have h := umemRw_before_gap logOps logAddrs logRange pub wit hNLt hBefores r hr hL
    rw [(hFacts r hr).2.1 hL] at h
    exact h
  -- Restrict the balanced bus to the tuples of cell `(domVal, Fp61.ofNat cellAddr)`.
  have hCellPerm := (umemRw_bus_perm logOps logAddrs logRange pub wit
    (fun r hr => (hFacts r hr).1) hLinmems).filter (umemRwIsCell domVal (Fp61.ofNat cellAddr))
  rw [List.filter_append, List.filter_append,
    umemRw_initFinal_filter (1 <<< logAddrs) cellAddr hCell hAddrLt (pub "init_final" "dom"),
    umemRw_initFinal_filter (1 <<< logAddrs) cellAddr hCell hAddrLt (pub "init_final" "dom"),
    umemRw_op_filter pub cellAddr domVal (1 <<< logOps),
    umemRw_op_filter pub cellAddr domVal (1 <<< logOps)] at hCellPerm
  have hPushClk : ((umemRwCellOps pub cellAddr domVal (1 <<< logOps)).map fun r =>
        [domVal, Fp61.ofNat cellAddr, wit "mem_op" "clk" r, wit "mem_op" "new_val" r]) =
      (umemRwCellOps pub cellAddr domVal (1 <<< logOps)).map fun r =>
        [domVal, Fp61.ofNat cellAddr, Fp61.ofNat (r + 1), wit "mem_op" "new_val" r] := by
    apply List.map_congr_left
    intro r hr
    have hrF := List.mem_filter.mp hr
    have hrL : pub "mem_op" "live" r = Fp61.ofNat 1 := by
      have h := hrF.2
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1
    show [domVal, Fp61.ofNat cellAddr, wit "mem_op" "clk" r, wit "mem_op" "new_val" r] = _
    rw [(hFacts r (List.mem_range.mp hrF.1)).2.1 hrL]
  rw [hPushClk] at hCellPerm
  exact umemRw_causal_core pub wit cellAddr domVal (1 <<< logOps) (1 <<< logRange) hSafe
    (fun r hr hL => (hFacts r hr).2.2 hL) hGap _ hCellPerm

/-- Mutant `umem_rw` descriptor omitting `"clk_step_bind"` (`S6` time-travel vulnerability). -/
def mutantUntiedClkUmemDescriptor : CanonicalDescriptor :=
  { umemRwDescriptor with
    polyGates := umemRwDescriptor.polyGates.filter (fun g => g.name != "clk_step_bind") }

def timeTravelUmemPub : TableAssignment :=
  fun tbl col r =>
    if tbl == "mem_op" then
      if (r == 0 || r == 1) && col == "live" then Fp61.ofNat 1
      else if r == 1 && col == "is_write" then Fp61.ofNat 1
      else if r == 1 && col == "write_val" then Fp61.ofNat 42
      else Fp61.ofNat 0
    else Fp61.ofNat 0

def timeTravelUmemWit : TableAssignment :=
  fun tbl col r =>
    if tbl == "mem_op" then
      if r == 0 then
        if col == "prev_clk" then Fp61.ofNat 1
        else if col == "clk" then Fp61.ofNat 2
        else if col == "read_val" || col == "new_val" then Fp61.ofNat 42
        else Fp61.ofNat 0
      else if r == 1 then
        if col == "prev_clk" then Fp61.ofNat 0
        else if col == "clk" then Fp61.ofNat 1
        else if col == "read_val" then Fp61.ofNat 0
        else if col == "new_val" then Fp61.ofNat 42
        else Fp61.ofNat 0
      else Fp61.ofNat 0
    else if tbl == "init_final" && r == 0 then
      if col == "final_clk" then Fp61.ofNat 2
      else if col == "final_val" then Fp61.ofNat 42
      else Fp61.ofNat 0
    else if tbl == "range" && col == "m" then
      if r == 0 then Fp61.ofNat 2 else Fp61.ofNat 0
    else Fp61.ofNat 0

/-- `theorem` (`falsifier_untied_umem_clk_allows_timetravel`):
    1. Without `"clk_step_bind"`, step `0` (a READ) reads `42` from step `1`'s future WRITE;
    2. Under our real `umemRwDescriptor`, **NO witness `anyWit`** can claim `read_val(0) ≠ 0`! -/
theorem falsifier_untied_umem_clk_allows_timetravel :
    descriptorSat mutantUntiedClkUmemDescriptor timeTravelUmemPub timeTravelUmemWit = true ∧
    descriptorSat umemRwDescriptor timeTravelUmemPub timeTravelUmemWit = false ∧
    (∀ anyWit : TableAssignment,
      Sat umemRwDescriptor timeTravelUmemPub anyWit →
      anyWit "mem_op" "read_val" 0 = Fp61.ofNat 0) := by
  refine ⟨by decide, by decide, fun anyWit hSat => ?_⟩
  exact compileUmemRwDescriptor_sound 5 4 5 (by decide) (by decide)
    timeTravelUmemPub anyWit hSat 0 (by decide) 0 (by decide) rfl rfl rfl

/-! ## 7. `compileHedgeTreeAutDescriptor_sound` (`treeaut_bool`) + Mutation Refutation -/

/-- Rooted ordered tree node carrying explicit row `id` in `"node"` and symbol `label`. -/
inductive OrderedTree where
  | mk (id : Nat) (label : Nat) (children : List OrderedTree)
  deriving Repr

def OrderedTree.id : OrderedTree → Nat
  | .mk i _ _ => i

mutual
def evalHedgeTree (A : HedgeTreeAutSpec) : OrderedTree → Nat
  | .mk _ sym kids => A.vstep sym (evalHedgeKids A 0 kids)

def evalHedgeKids (A : HedgeTreeAutSpec) (hb : Nat) : List OrderedTree → Nat
  | [] => hb
  | c :: cs => evalHedgeKids A (A.hstep hb (evalHedgeTree A c)) cs
end

/-- Induction on `OrderedTree` with the hypothesis available for every child. -/
theorem OrderedTree.induct_mem {P : OrderedTree → Prop}
    (h : ∀ id label kids, (∀ c ∈ kids, P c) → P (.mk id label kids)) : ∀ t, P t := by
  intro t
  refine OrderedTree.rec (motive_1 := P) (motive_2 := fun ks => ∀ c ∈ ks, P c) ?_ ?_ ?_ t
  · intro id label kids ih
    exact h id label kids ih
  · intro c hc
    cases hc
  · intro head tail ihh iht c hc
    rcases List.mem_cons.mp hc with hEq | hc'
    · exact hEq ▸ ihh
    · exact iht c hc'

mutual
/-- `pub` lays out the subtree `v` in the `"node"` and `"hstep"` tables. For the node
    `.mk pid sym kids`: row `pid` of `"node"` is live and carries `label = sym` and
    `nch = kids.length`; the live `"hstep"` rows whose `parent` is `pid` are exactly the child
    edges (each position `j < kids.length` has a row with `pos = j` and `child = kids[j].id`, and
    every such row is one of these); and every child is laid out the same way.

    The predicate mentions the public columns only. Nothing is assumed about the committed
    columns (`q`, `hfin`, `hb`, `lab`, `ha`) or about the buses. -/
def SubtreeValidOn (logNodes logSteps : Nat) (pub : TableAssignment) : OrderedTree → Prop
  | .mk pid sym kids =>
    pid < 1 <<< logNodes ∧ sym < p61 ∧ kids.length < p61 ∧
    pub "node" "live" pid = Fp61.ofNat 1 ∧
    pub "node" "label" pid = Fp61.ofNat sym ∧
    pub "node" "nch" pid = Fp61.ofNat kids.length ∧
    (∀ j < kids.length, ∃ s < 1 <<< logSteps, ∃ c, kids[j]? = some c ∧
      pub "hstep" "live" s = Fp61.ofNat 1 ∧
      pub "hstep" "parent" s = Fp61.ofNat pid ∧
      pub "hstep" "pos" s = Fp61.ofNat j ∧
      pub "hstep" "child" s = Fp61.ofNat c.id) ∧
    (∀ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 →
      pub "hstep" "parent" s = Fp61.ofNat pid →
      ∃ j c, kids[j]? = some c ∧
        pub "hstep" "pos" s = Fp61.ofNat j ∧
        pub "hstep" "child" s = Fp61.ofNat c.id) ∧
    SubtreeListValidOn logNodes logSteps pub kids

def SubtreeListValidOn (logNodes logSteps : Nat) (pub : TableAssignment) : List OrderedTree → Prop
  | [] => True
  | c :: cs => SubtreeValidOn logNodes logSteps pub c ∧ SubtreeListValidOn logNodes logSteps pub cs
end

theorem SubtreeListValidOn.of_mem {logNodes logSteps : Nat} {pub : TableAssignment} :
    ∀ {ks : List OrderedTree}, SubtreeListValidOn logNodes logSteps pub ks →
      ∀ c ∈ ks, SubtreeValidOn logNodes logSteps pub c
  | [], _, c, hc => by cases hc
  | k :: ks, h, c, hc => by
    simp only [SubtreeListValidOn] at h
    rcases List.mem_cons.mp hc with hEq | hc'
    · exact hEq ▸ h.1
    · exact SubtreeListValidOn.of_mem h.2 c hc'

/-- The public input `pub` embeds the tree `root`, marks its root row with `is_root = 1`, and the
    automaton `A` and table sizes fit in `Fp61` (`hstep` / `vstep` stay inside `numH` / `numQ`). -/
def TreeEmbeddedIn (A : HedgeTreeAutSpec) (logNodes logSteps : Nat)
    (pub : TableAssignment) (root : OrderedTree) : Prop :=
  (1 <<< logNodes) < p61 ∧ (1 <<< logSteps) < p61 ∧
  (∀ hb < A.numH, ∀ q < A.numQ, A.hstep hb q < A.numH) ∧
  (∀ sym, ∀ hf < A.numH, A.vstep sym hf < A.numQ) ∧
  A.numH < p61 ∧ A.numQ < p61 ∧ (∀ s ∈ A.symbols, s < p61) ∧ A.padSym < p61 ∧
  0 < A.numH ∧
  pub "node" "is_root" root.id = Fp61.ofNat 1 ∧
  SubtreeValidOn logNodes logSteps pub root

theorem treeAut_ofNat_ne {a b : Nat} (ha : a < p61) (hb : b < p61) (hne : a ≠ b) :
    Fp61.ofNat a ≠ Fp61.ofNat b :=
  fun h => hne (fp61_ofNat_inj_lt ha hb h)

theorem treeAut_list3_inj {α : Type} {a b c x y z : α} (h : [a, b, c] = [x, y, z]) :
    a = x ∧ b = y ∧ c = z := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Row `j` of column `k` of a table padded out of `rows` reads row `j` of `rows` (or the pad). -/
theorem treeAut_padded_col (rows : List (List Nat)) (pad : List Nat) (n k j : Nat) (hj : j < n) :
    (((List.range n).map fun i => rows[i]?.getD pad).map fun r => r[k]?.getD 0)[j]?.getD 0 =
      (rows[j]?.getD pad)[k]?.getD 0 := by
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- `logupPullSat_sound_row` with the satisfaction hypothesis first, so the tables are inferred. -/
theorem treeAut_pull_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} (hSat : logupPullSat d pub w p = true) {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hSrcLt : (1 <<< src.logRows) < p61)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hActive : evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1)
    (hOne : p.extraSources = [] := by rfl) :
    ∃ j < 1 <<< tgt.logRows,
      evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple ∧
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) ≠ Fp61.ofNat 0 :=
  logupPullSat_sound_row hSrc hTgt hSrcLt hSat r hr hActive hOne

/-- A tuple collected from one `LinMem` term comes from an active row of that term's table. -/
theorem treeAut_mem_termCollect {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {term : EmitLinMemTerm} {l : List (List Fp61)}
    (h : linmemTermCollect d pub w term = some l) (tup : List Fp61) :
    tup ∈ l ↔ ∃ t, d.tables.find? (fun t => t.name == term.table) = some t ∧
      ∃ r, r < 1 <<< t.logRows ∧
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1 ∧
        evalEmitTuple (evalEmitColAt pub w t r) term.tuple = tup := by
  unfold linmemTermCollect at h
  cases hF : d.tables.find? (fun t => t.name == term.table) with
  | none => rw [hF] at h; cases h
  | some t =>
    rw [hF] at h
    dsimp only at h
    split at h
    · cases h
      constructor
      · intro hm
        rcases List.mem_map.mp hm with ⟨r, hrF, hrEq⟩
        have hrF' := List.mem_filter.mp hrF
        exact ⟨t, rfl, r, List.mem_range.mp hrF'.1, beq_iff_eq.mp hrF'.2, hrEq⟩
      · rintro ⟨t', ht', r, hr, hm, hEq⟩
        cases ht'
        exact List.mem_map.mpr
          ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hr, beq_iff_eq.mpr hm⟩, hEq⟩
    · cases h

/-- A tuple is among the collected `op` tuples of a `LinMem` bus exactly when some `op` term of
    the bus emits it on an active row. -/
theorem treeAut_mem_collect {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} (op : String) :
    ∀ (terms : List EmitLinMemTerm) (L : List (List Fp61)),
      collectLinMemOp d pub w op terms = some L →
      ∀ tup : List Fp61, tup ∈ L ↔ ∃ term, term ∈ terms ∧ term.op = op ∧
        ∃ t, d.tables.find? (fun t => t.name == term.table) = some t ∧
          ∃ r, r < 1 <<< t.logRows ∧
            evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1 ∧
            evalEmitTuple (evalEmitColAt pub w t r) term.tuple = tup
  | [], L, h, tup => by
    cases h
    constructor
    · intro hm; cases hm
    · rintro ⟨_, hm, _⟩; cases hm
  | term :: rest, L, h, tup => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => rw [h1] at h; cases h
    | some tups =>
      cases h2 : collectLinMemOp d pub w op rest with
      | none => rw [h1, h2] at h; cases h
      | some restTups =>
        rw [h1, h2] at h
        dsimp only at h
        have ih := treeAut_mem_collect op rest restTups h2 tup
        have hT := treeAut_mem_termCollect h1 tup
        split at h
        · rename_i hb
          have hop : term.op = op := beq_iff_eq.mp hb
          cases h
          rw [List.mem_append, hT, ih]
          constructor
          · rintro (hx | ⟨tm, hm, hx⟩)
            · exact ⟨term, List.mem_cons_self, hop, hx⟩
            · exact ⟨tm, List.mem_cons_of_mem _ hm, hx⟩
          · rintro ⟨tm, hm, ho, hx⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact .inl hx
            · exact .inr ⟨tm, hm', ho, hx⟩
        · rename_i hb
          have hop : ¬ term.op = op := fun e => hb (beq_iff_eq.mpr e)
          cases h
          rw [ih]
          constructor
          · rintro ⟨tm, hm, hx⟩
            exact ⟨tm, List.mem_cons_of_mem _ hm, hx⟩
          · rintro ⟨tm, hm, ho, hx⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact absurd ho hop
            · exact ⟨tm, hm', ho, hx⟩

theorem treeAut_mem_push_of_mem_pop {pushes pops : List (List Fp61)}
    (hCnt : ∀ tup : List Fp61, pushes.count tup = pops.count tup) {tup : List Fp61}
    (h : tup ∈ pops) : tup ∈ pushes :=
  List.count_pos_iff.mp (by rw [hCnt tup]; exact List.count_pos_iff.mpr h)

/-- `root_accepts` gate: every `is_root = 1` row carries the accepting state `q = 1`. -/
theorem treeAut_root_q_eq_one (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat)
    (pub wit : TableAssignment)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit)
    (rid : Nat) (hRid : rid < 1 <<< logNodes)
    (hIsRoot : pub "node" "is_root" rid = Fp61.ofNat 1) :
    wit "node" "q" rid = Fp61.ofNat 1 := by
  have hg := hSat.1 _ (List.Mem.head _)
  have hAll : ((List.range (1 <<< logNodes)).all fun r =>
      CommRingOps.mul (pub "node" "is_root" r)
        (CommRingOps.mul (CommRingOps.sub (wit "node" "q" r) (Fp61.ofNat 1)) CommRingOps.one)
        == Fp61.ofNat 0) = true := hg
  have h0 : CommRingOps.mul (pub "node" "is_root" rid)
      (CommRingOps.mul (CommRingOps.sub (wit "node" "q" rid) (Fp61.ofNat 1)) CommRingOps.one)
      = Fp61.ofNat 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp hAll rid (List.mem_range.mpr hRid))
  rw [hIsRoot] at h0
  rcases fp61_mul2_eq_zero h0 with h1 | hSub
  · exact absurd h1 (treeAut_ofNat_ne (by decide) (by decide) (by decide))
  · exact LawfulCommRing.eq_of_sub_eq_zero hSub

/-- Helper: `child_label` `LinMem` bus guarantees `wit "hstep" "lab" sIdx = wit "node" "q" cid`
    whenever a live `hstep` row `sIdx` pops `child = cid` with `cid < 1 <<< logNodes`. -/
theorem treeAut_child_label_eq (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat)
    (hNLt : (1 <<< logNodes) < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit)
    (cid sIdx : Nat) (hCid : cid < 1 <<< logNodes) (hSIdx : sIdx < 1 <<< logSteps)
    (hStepLive : pub "hstep" "live" sIdx = Fp61.ofNat 1)
    (hStepChild : pub "hstep" "child" sIdx = Fp61.ofNat cid) :
    wit "hstep" "lab" sIdx = wit "node" "q" cid := by
  have hBus := hSat.2.2.1 _ (List.Mem.head _)
  obtain ⟨pushes, pops, hPushEq, hPopEq, hCnt, _⟩ := linmemBusSat_sound_counts hBus
  have hInPop : [Fp61.ofNat cid, wit "hstep" "lab" sIdx] ∈ pops := by
    rw [treeAut_mem_collect "pop" _ _ hPopEq]
    refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, _, rfl, sIdx, hSIdx, hStepLive, ?_⟩
    show [pub "hstep" "child" sIdx, wit "hstep" "lab" sIdx] = _
    rw [hStepChild]
  have hInPush := treeAut_mem_push_of_mem_pop hCnt hInPop
  rw [treeAut_mem_collect "push" _ _ hPushEq] at hInPush
  obtain ⟨term, hMem, hOp, t, hFind, i, hi, _, hTup⟩ := hInPush
  rcases hMem with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · obtain rfl := Option.some.inj hFind
    have hi' : i < 1 <<< logNodes := hi
    have hTup' : [Fp61.ofNat i, wit "node" "q" i] = [Fp61.ofNat cid, wit "hstep" "lab" sIdx] := hTup
    injection hTup' with hA hB
    injection hB with hB _
    have hiEq : i = cid := fp61_ofNat_inj_lt (Nat.lt_trans hi' hNLt) (Nat.lt_trans hCid hNLt) hA
    subst hiEq
    exact hB.symm
  · exact absurd hOp (by decide)

/-- **Parametric Hedge `TreeAut` Soundness (`compileHedgeTreeAutDescriptor_sound`)**:
    Whenever `Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit` holds:
    1. Every `hstep` row transitions according to `A.hstep` (`htab` `LogUp` pull);
    2. Every `node` row transitions according to `A.vstep` (`vtab` `LogUp` pull);
    3. Every root node `rid < 1 <<< logNodes` with `is_root = 1` and `live = 1` produces an
       accepting `A.vstep` evaluation `q(rid) = 1`.
    The child-parent wire `lab = q(child)` (`child_label` `LinMem` bus) is `treeAut_child_label_eq`. -/
theorem compileHedgeTreeAutDescriptor_sound (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat)
    (hNLt : (1 <<< logNodes) < p61) (hSLt : (1 <<< logSteps) < p61)
    (hHtabWF : ∀ r ∈ A.htabRows, ∃ hb lab, r = [hb, lab, A.hstep hb lab] ∧ hb < p61 ∧ lab < p61)
    (hVtabWF : ∀ r ∈ A.vtabRows, ∃ sym hf, r = [sym, hf, A.vstep sym hf] ∧ sym < p61 ∧ hf < p61)
    (hPadWF : A.padSym < p61 ∧ 0 < A.numH)
    (pub wit : TableAssignment)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit) :
    (∀ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 →
      ∃ hb lab, hb < p61 ∧ lab < p61 ∧
        wit "hstep" "hb" s = Fp61.ofNat hb ∧
        wit "hstep" "lab" s = Fp61.ofNat lab ∧
        wit "hstep" "ha" s = Fp61.ofNat (A.hstep hb lab)) ∧
    (∀ i < 1 <<< logNodes, pub "node" "live" i = Fp61.ofNat 1 →
      ∃ sym hf, sym < p61 ∧ hf < p61 ∧
        pub "node" "label" i = Fp61.ofNat sym ∧
        wit "node" "hfin" i = Fp61.ofNat hf ∧
        wit "node" "q" i = Fp61.ofNat (A.vstep sym hf)) ∧
    (∀ rid < 1 <<< logNodes,
      pub "node" "is_root" rid = Fp61.ofNat 1 →
      pub "node" "live" rid = Fp61.ofNat 1 →
      ∃ sym hf, pub "node" "label" rid = Fp61.ofNat sym ∧
        wit "node" "hfin" rid = Fp61.ofNat hf ∧
        Fp61.ofNat (A.vstep sym hf) = Fp61.ofNat 1) := by
  have hStepSound : ∀ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 →
      ∃ hb lab, hb < p61 ∧ lab < p61 ∧
        wit "hstep" "hb" s = Fp61.ofNat hb ∧
        wit "hstep" "lab" s = Fp61.ofNat lab ∧
        wit "hstep" "ha" s = Fp61.ofNat (A.hstep hb lab) := by
    intro s hs hLiveS
    obtain ⟨j, hjLt, hTup, _⟩ :=
      treeAut_pull_row (hSat.2.1 _ (List.Mem.head _)) rfl rfl hSLt s hs hLiveS
    have hjLt' : j < 1 <<< logHtab := hjLt
    have hTup' :
        [Fp61.ofNat ((((List.range (1 <<< logHtab)).map fun i =>
            A.htabRows[i]?.getD [0, 0, A.hstep 0 0]).map fun r => r[0]?.getD 0)[j]?.getD 0),
         Fp61.ofNat ((((List.range (1 <<< logHtab)).map fun i =>
            A.htabRows[i]?.getD [0, 0, A.hstep 0 0]).map fun r => r[1]?.getD 0)[j]?.getD 0),
         Fp61.ofNat ((((List.range (1 <<< logHtab)).map fun i =>
            A.htabRows[i]?.getD [0, 0, A.hstep 0 0]).map fun r => r[2]?.getD 0)[j]?.getD 0)] =
        [wit "hstep" "hb" s, wit "hstep" "lab" s, wit "hstep" "ha" s] := hTup
    rw [treeAut_padded_col _ _ _ 0 j hjLt', treeAut_padded_col _ _ _ 1 j hjLt',
      treeAut_padded_col _ _ _ 2 j hjLt'] at hTup'
    cases hGet : A.htabRows[j]? with
    | none =>
      rw [hGet] at hTup'
      obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
      exact ⟨0, 0, by decide, by decide, h1.symm, h2.symm, h3.symm⟩
    | some row =>
      obtain ⟨hb, lab, hRowEq, hbLt, hLabLt⟩ := hHtabWF row (List.mem_of_getElem? hGet)
      rw [hGet, hRowEq] at hTup'
      obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
      exact ⟨hb, lab, hbLt, hLabLt, h1.symm, h2.symm, h3.symm⟩
  have hNodeSound : ∀ i < 1 <<< logNodes, pub "node" "live" i = Fp61.ofNat 1 →
      ∃ sym hf, sym < p61 ∧ hf < p61 ∧
        pub "node" "label" i = Fp61.ofNat sym ∧
        wit "node" "hfin" i = Fp61.ofNat hf ∧
        wit "node" "q" i = Fp61.ofNat (A.vstep sym hf) := by
    intro i hi hLiveI
    obtain ⟨j, hjLt, hTup, _⟩ :=
      treeAut_pull_row (hSat.2.1 _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl hNLt i hi hLiveI
    have hjLt' : j < 1 <<< logVtab := hjLt
    have hTup' :
        [Fp61.ofNat ((((List.range (1 <<< logVtab)).map fun i =>
            A.vtabRows[i]?.getD [A.padSym, 0, A.vstep A.padSym 0]).map fun r => r[0]?.getD 0)[j]?.getD 0),
         Fp61.ofNat ((((List.range (1 <<< logVtab)).map fun i =>
            A.vtabRows[i]?.getD [A.padSym, 0, A.vstep A.padSym 0]).map fun r => r[1]?.getD 0)[j]?.getD 0),
         Fp61.ofNat ((((List.range (1 <<< logVtab)).map fun i =>
            A.vtabRows[i]?.getD [A.padSym, 0, A.vstep A.padSym 0]).map fun r => r[2]?.getD 0)[j]?.getD 0)] =
        [pub "node" "label" i, wit "node" "hfin" i, wit "node" "q" i] := hTup
    rw [treeAut_padded_col _ _ _ 0 j hjLt', treeAut_padded_col _ _ _ 1 j hjLt',
      treeAut_padded_col _ _ _ 2 j hjLt'] at hTup'
    cases hGet : A.vtabRows[j]? with
    | none =>
      rw [hGet] at hTup'
      obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
      exact ⟨A.padSym, 0, hPadWF.1, by decide, h1.symm, h2.symm, h3.symm⟩
    | some row =>
      obtain ⟨sym, hf, hRowEq, hSymLt, hHfLt⟩ := hVtabWF row (List.mem_of_getElem? hGet)
      rw [hGet, hRowEq] at hTup'
      obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
      exact ⟨sym, hf, hSymLt, hHfLt, h1.symm, h2.symm, h3.symm⟩
  refine ⟨hStepSound, hNodeSound, ?_⟩
  intro rid hRid hIsRoot hLiveR
  have hQ1 := treeAut_root_q_eq_one A logNodes logSteps logHtab logVtab pub wit hSat rid hRid hIsRoot
  obtain ⟨sym, hf, _, _, hLab, hHf, hQ⟩ := hNodeSound rid hRid hLiveR
  exact ⟨sym, hf, hLab, hHf, hQ.symm.trans hQ1⟩

/-! ### Global soundness: `Sat` on an embedded tree forces `evalHedgeTree A root = 1` -/

theorem evalHedgeKids_append (A : HedgeTreeAutSpec) :
    ∀ (xs : List OrderedTree) (hb : Nat) (c : OrderedTree),
      evalHedgeKids A hb (xs ++ [c]) = A.hstep (evalHedgeKids A hb xs) (evalHedgeTree A c)
  | [], hb, c => by simp only [List.nil_append, evalHedgeKids]
  | x :: xs, hb, c => by
    simp only [List.cons_append, evalHedgeKids]
    exact evalHedgeKids_append A xs _ c

theorem treeAut_take_succ {α : Type} :
    ∀ (l : List α) (j : Nat) (c : α), l[j]? = some c → l.take (j + 1) = l.take j ++ [c]
  | [], j, c, h => by cases h
  | x :: xs, 0, c, h => by
    have hx : x = c := Option.some.inj h
    rw [hx]; rfl
  | x :: xs, j + 1, c, h => by
    have ih := treeAut_take_succ xs j c h
    show x :: xs.take (j + 1) = x :: (xs.take j ++ [c])
    rw [ih]

theorem evalHedgeKids_take_succ (A : HedgeTreeAutSpec) (kids : List OrderedTree) (j : Nat)
    (c : OrderedTree) (h : kids[j]? = some c) :
    evalHedgeKids A 0 (kids.take (j + 1)) =
      A.hstep (evalHedgeKids A 0 (kids.take j)) (evalHedgeTree A c) := by
  rw [treeAut_take_succ kids j c h, evalHedgeKids_append]

theorem evalHedgeKids_lt (A : HedgeTreeAutSpec)
    (hH : ∀ hb < A.numH, ∀ q < A.numQ, A.hstep hb q < A.numH) :
    ∀ (ks : List OrderedTree), (∀ c ∈ ks, evalHedgeTree A c < A.numQ) →
      ∀ hb < A.numH, evalHedgeKids A hb ks < A.numH
  | [], _, hb, hhb => by simpa only [evalHedgeKids] using hhb
  | k :: ks, hQ, hb, hhb => by
    simp only [evalHedgeKids]
    exact evalHedgeKids_lt A hH ks (fun c hc => hQ c (List.mem_cons_of_mem _ hc)) _
      (hH hb hhb _ (hQ k List.mem_cons_self))

theorem evalHedgeTree_lt (A : HedgeTreeAutSpec)
    (hH : ∀ hb < A.numH, ∀ q < A.numQ, A.hstep hb q < A.numH)
    (hV : ∀ sym, ∀ hf < A.numH, A.vstep sym hf < A.numQ) (h0 : 0 < A.numH) :
    ∀ t : OrderedTree, evalHedgeTree A t < A.numQ := by
  refine OrderedTree.induct_mem ?_
  intro id label kids ih
  simp only [evalHedgeTree]
  exact hV label _ (evalHedgeKids_lt A hH kids ih 0 h0)

theorem treeAut_htabWF (A : HedgeTreeAutSpec) (hH : A.numH < p61) (hQ : A.numQ < p61) :
    ∀ r ∈ A.htabRows, ∃ hb lab, r = [hb, lab, A.hstep hb lab] ∧ hb < p61 ∧ lab < p61 := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨hb, hhb, hr2⟩
  rcases List.mem_map.mp hr2 with ⟨lab, hlab, rfl⟩
  exact ⟨hb, lab, rfl, Nat.lt_trans (List.mem_range.mp hhb) hH,
    Nat.lt_trans (List.mem_range.mp hlab) hQ⟩

theorem treeAut_vtabWF (A : HedgeTreeAutSpec) (hH : A.numH < p61)
    (hSyms : ∀ s ∈ A.symbols, s < p61) :
    ∀ r ∈ A.vtabRows, ∃ sym hf, r = [sym, hf, A.vstep sym hf] ∧ sym < p61 ∧ hf < p61 := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨sym, hSymMem, hrSub⟩
  have hSymLt : sym < p61 := hSyms sym hSymMem
  have hrSub' : r ∈ (if (sym == 3 || sym == 4) = true then [[sym, 0, A.vstep sym 0]]
      else (List.range A.numH).map fun hf => [sym, hf, A.vstep sym hf]) := hrSub
  split at hrSub'
  · obtain rfl := List.mem_singleton.mp hrSub'
    exact ⟨sym, 0, rfl, hSymLt, by decide⟩
  · rcases List.mem_map.mp hrSub' with ⟨hf, hhf, rfl⟩
    exact ⟨sym, hf, rfl, hSymLt, Nat.lt_trans (List.mem_range.mp hhf) hH⟩

theorem treeAut_pos_succ (j : Nat) :
    CommRingOps.add (Fp61.ofNat j) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) =
      Fp61.ofNat (j + 1) := by
  rw [LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]

/-- `hrun` bus: every popped triple (a live node's `[id, nch, hfin]` or a live step's
    `[parent, pos, hb]`) is pushed by a live node as `[id, 0, 0]` or by a live step as
    `[parent, pos + 1, ha]`. -/
theorem treeAut_hrun_pop_source (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat) (pub wit : TableAssignment)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit)
    (a b c : Fp61)
    (hPop :
      (∃ i < 1 <<< logNodes, pub "node" "live" i = Fp61.ofNat 1 ∧
        Fp61.ofNat i = a ∧ pub "node" "nch" i = b ∧ wit "node" "hfin" i = c) ∨
      (∃ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 ∧
        pub "hstep" "parent" s = a ∧ pub "hstep" "pos" s = b ∧ wit "hstep" "hb" s = c)) :
    (∃ i < 1 <<< logNodes, pub "node" "live" i = Fp61.ofNat 1 ∧
      Fp61.ofNat i = a ∧ Fp61.ofNat 0 = b ∧ Fp61.ofNat 0 = c) ∨
    (∃ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 ∧
      pub "hstep" "parent" s = a ∧
      CommRingOps.add (pub "hstep" "pos" s)
        (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) = b ∧
      wit "hstep" "ha" s = c) := by
  obtain ⟨pushes, pops, hPH, hQH, hCnt, _⟩ :=
    linmemBusSat_sound_counts (hSat.2.2.1 _ (List.Mem.tail _ (List.Mem.head _)))
  have hIn : [a, b, c] ∈ pops := by
    rw [treeAut_mem_collect "pop" _ _ hQH]
    rcases hPop with ⟨i, hi, hL, hA, hB, hC⟩ | ⟨s, hs, hL, hA, hB, hC⟩
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, _, rfl, i, hi, hL, ?_⟩
      show [Fp61.ofNat i, pub "node" "nch" i, wit "node" "hfin" i] = _
      rw [hA, hB, hC]
    · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl,
        _, rfl, s, hs, hL, ?_⟩
      show [pub "hstep" "parent" s, pub "hstep" "pos" s, wit "hstep" "hb" s] = _
      rw [hA, hB, hC]
  have hPush := treeAut_mem_push_of_mem_pop hCnt hIn
  rw [treeAut_mem_collect "push" _ _ hPH] at hPush
  obtain ⟨term, hMem, hOp, t, hFind, r, hr, hLive, hTup⟩ := hPush
  rcases hMem with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
  · obtain rfl := Option.some.inj hFind
    have hTup' : [Fp61.ofNat r, Fp61.ofNat 0, Fp61.ofNat 0] = [a, b, c] := hTup
    obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
    exact .inl ⟨r, hr, hLive, h1, h2, h3⟩
  · exact absurd hOp (by decide)
  · obtain rfl := Option.some.inj hFind
    have hTup' : [pub "hstep" "parent" r,
        CommRingOps.add (pub "hstep" "pos" r) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero),
        wit "hstep" "ha" r] = [a, b, c] := hTup
    obtain ⟨h1, h2, h3⟩ := treeAut_list3_inj hTup'
    exact .inr ⟨r, hr, hLive, h1, h2, h3⟩
  · exact absurd hOp (by decide)

/-- One node of the induction: if every child's committed `q` is its `evalHedgeTree` value, then
    the `hrun` bus forces `hfin` to be the horizontal fold over the children and `vertical`
    forces `q` to be the node's `evalHedgeTree` value. -/
theorem treeAut_node_q (A : HedgeTreeAutSpec) (logNodes logSteps logHtab logVtab : Nat)
    (pub wit : TableAssignment) (root : OrderedTree)
    (hEmb : TreeEmbeddedIn A logNodes logSteps pub root)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit)
    (pid sym : Nat) (kids : List OrderedTree)
    (hV : SubtreeValidOn logNodes logSteps pub (.mk pid sym kids))
    (ih : ∀ c ∈ kids, wit "node" "q" c.id = Fp61.ofNat (evalHedgeTree A c)) :
    wit "node" "q" pid = Fp61.ofNat (evalHedgeTree A (.mk pid sym kids)) := by
  obtain ⟨hNLt, hSLt, hHcl, hVcl, hHLt, hQLt, hSyms, hPad, h0, _, _⟩ := hEmb
  simp only [SubtreeValidOn] at hV
  obtain ⟨hPid, hSym, hLen, hLive, hLabel, hNch, _, hOnly, hKids⟩ := hV
  have hKidV := SubtreeListValidOn.of_mem hKids
  obtain ⟨hStepS, hNodeS, _⟩ := compileHedgeTreeAutDescriptor_sound A logNodes logSteps logHtab
    logVtab hNLt hSLt (treeAut_htabWF A hHLt hQLt) (treeAut_vtabWF A hHLt hSyms) ⟨hPad, h0⟩
    pub wit hSat
  have hTreeLt : ∀ t : OrderedTree, evalHedgeTree A t < A.numQ := evalHedgeTree_lt A hHcl hVcl h0
  have hPreLt : ∀ j, evalHedgeKids A 0 (kids.take j) < A.numH := fun j =>
    evalHedgeKids_lt A hHcl _ (fun c _ => hTreeLt c) 0 h0
  -- Every live step under `pid` at position `j` carries the fold before and after child `j`.
  have hFold : ∀ j, ∀ s < 1 <<< logSteps, pub "hstep" "live" s = Fp61.ofNat 1 →
      pub "hstep" "parent" s = Fp61.ofNat pid → pub "hstep" "pos" s = Fp61.ofNat j →
      j < kids.length →
      wit "hstep" "hb" s = Fp61.ofNat (evalHedgeKids A 0 (kids.take j)) ∧
      wit "hstep" "ha" s = Fp61.ofNat (evalHedgeKids A 0 (kids.take (j + 1))) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ihj =>
      intro s hs hL hP hPos hj
      have hHb : wit "hstep" "hb" s = Fp61.ofNat (evalHedgeKids A 0 (kids.take j)) := by
        rcases treeAut_hrun_pop_source A logNodes logSteps logHtab logVtab pub wit hSat
            (Fp61.ofNat pid) (Fp61.ofNat j) (wit "hstep" "hb" s)
            (.inr ⟨s, hs, hL, hP, hPos, rfl⟩) with
          ⟨_, _, _, _, hB, hC⟩ | ⟨s', hs', hL', hP', hB, hC⟩
        · have hj0 : 0 = j := fp61_ofNat_inj_lt (by decide) (Nat.lt_trans hj hLen) hB
          subst hj0
          exact hC.symm
        · obtain ⟨j', c', hGet', hPos', _⟩ := hOnly s' hs' hL' hP'
          have hj'Len : j' < kids.length := (List.getElem?_eq_some_iff.mp hGet').1
          rw [hPos', treeAut_pos_succ] at hB
          have hjEq : j' + 1 = j :=
            fp61_ofNat_inj_lt (Nat.lt_of_le_of_lt hj'Len hLen) (Nat.lt_trans hj hLen) hB
          subst hjEq
          exact hC.symm.trans (ihj j' (Nat.lt_succ_self j') s' hs' hL' hP' hPos' hj'Len).2
      refine ⟨hHb, ?_⟩
      obtain ⟨j2, c, hGet, hPos2, hChild⟩ := hOnly s hs hL hP
      have hj2Len : j2 < kids.length := (List.getElem?_eq_some_iff.mp hGet).1
      have hj2 : j2 = j :=
        fp61_ofNat_inj_lt (Nat.lt_trans hj2Len hLen) (Nat.lt_trans hj hLen) (hPos2.symm.trans hPos)
      subst hj2
      have hcMem : c ∈ kids := List.mem_of_getElem? hGet
      have hcV := hKidV c hcMem
      have hcId : c.id < 1 <<< logNodes := by
        cases c with
        | mk cid csym ckids =>
          simp only [SubtreeValidOn] at hcV
          exact hcV.1
      have hLab : wit "hstep" "lab" s = Fp61.ofNat (evalHedgeTree A c) :=
        (treeAut_child_label_eq A logNodes logSteps logHtab logVtab hNLt pub wit hSat
          c.id s hcId hs hL hChild).trans (ih c hcMem)
      obtain ⟨hbv, labv, hbvLt, labvLt, hHbEq, hLabEq, hHaEq⟩ := hStepS s hs hL
      have hbvEq : hbv = evalHedgeKids A 0 (kids.take j2) :=
        fp61_ofNat_inj_lt hbvLt (Nat.lt_trans (hPreLt j2) hHLt) (hHbEq.symm.trans hHb)
      have labvEq : labv = evalHedgeTree A c :=
        fp61_ofNat_inj_lt labvLt (Nat.lt_trans (hTreeLt c) hQLt) (hLabEq.symm.trans hLab)
      rw [hHaEq, hbvEq, labvEq, evalHedgeKids_take_succ A kids j2 c hGet]
  -- `hfin(pid)` is the fold over all children.
  have hHfin : wit "node" "hfin" pid = Fp61.ofNat (evalHedgeKids A 0 kids) := by
    rcases treeAut_hrun_pop_source A logNodes logSteps logHtab logVtab pub wit hSat
        (Fp61.ofNat pid) (Fp61.ofNat kids.length) (wit "node" "hfin" pid)
        (.inl ⟨pid, hPid, hLive, rfl, hNch, rfl⟩) with
      ⟨_, _, _, _, hB, hC⟩ | ⟨s', hs', hL', hP', hB, hC⟩
    · have hLen0 : 0 = kids.length := fp61_ofNat_inj_lt (by decide) hLen hB
      have hNil : kids = [] := List.eq_nil_of_length_eq_zero hLen0.symm
      rw [hNil]
      exact hC.symm
    · obtain ⟨j', c', hGet', hPos', _⟩ := hOnly s' hs' hL' hP'
      have hj'Len : j' < kids.length := (List.getElem?_eq_some_iff.mp hGet').1
      rw [hPos', treeAut_pos_succ] at hB
      have hjEq : j' + 1 = kids.length :=
        fp61_ofNat_inj_lt (Nat.lt_of_le_of_lt hj'Len hLen) hLen hB
      have hHa := (hFold j' s' hs' hL' hP' hPos' hj'Len).2
      rw [hjEq, List.take_length] at hHa
      exact hC.symm.trans hHa
  obtain ⟨symv, hfv, hSymvLt, hHfvLt, hLabEq, hHfEq, hQEq⟩ := hNodeS pid hPid hLive
  have hSymEq : symv = sym := fp61_ofNat_inj_lt hSymvLt hSym (hLabEq.symm.trans hLabel)
  have hHfvEq : hfv = evalHedgeKids A 0 kids :=
    fp61_ofNat_inj_lt hHfvLt
      (Nat.lt_trans (evalHedgeKids_lt A hHcl kids (fun c _ => hTreeLt c) 0 h0) hHLt)
      (hHfEq.symm.trans hHfin)
  rw [hQEq, hSymEq, hHfvEq]
  simp only [evalHedgeTree]

/-- Every node `v` of an embedded tree carries `q(v.id) = evalHedgeTree A v`. -/
theorem treeAut_subtree_q (A : HedgeTreeAutSpec) (logNodes logSteps logHtab logVtab : Nat)
    (pub wit : TableAssignment) (root : OrderedTree)
    (hEmb : TreeEmbeddedIn A logNodes logSteps pub root)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit) :
    ∀ v : OrderedTree, SubtreeValidOn logNodes logSteps pub v →
      wit "node" "q" v.id = Fp61.ofNat (evalHedgeTree A v) := by
  refine OrderedTree.induct_mem ?_
  intro pid sym kids ih hV
  have hKids : SubtreeListValidOn logNodes logSteps pub kids := by
    simp only [SubtreeValidOn] at hV
    exact hV.2.2.2.2.2.2.2.2
  exact treeAut_node_q A logNodes logSteps logHtab logVtab pub wit root hEmb hSat pid sym kids hV
    (fun c hc => ih c hc (SubtreeListValidOn.of_mem hKids c hc))

/-- **Global hedge `TreeAut` soundness (`compileHedgeTreeAutDescriptor_tree_sound`)**:
    if the public input embeds `root` and some witness satisfies the descriptor, then the
    automaton accepts the tree: `evalHedgeTree A root = 1`. -/
theorem compileHedgeTreeAutDescriptor_tree_sound (A : HedgeTreeAutSpec)
    (logNodes logSteps logHtab logVtab : Nat) (pub wit : TableAssignment) (root : OrderedTree)
    (hEmb : TreeEmbeddedIn A logNodes logSteps pub root)
    (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit) :
    evalHedgeTree A root = 1 := by
  have hQ := treeAut_subtree_q A logNodes logSteps logHtab logVtab pub wit root hEmb hSat root
    hEmb.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, hHcl, hVcl, _, hQLt, _, _, h0, hIsRoot, hRootV⟩ := hEmb
  have hRid : root.id < 1 <<< logNodes := by
    cases root with
    | mk rid rsym rkids =>
      simp only [SubtreeValidOn] at hRootV
      exact hRootV.1
  have hQ1 := treeAut_root_q_eq_one A logNodes logSteps logHtab logVtab pub wit hSat root.id hRid
    hIsRoot
  exact fp61_ofNat_inj_lt (Nat.lt_trans (evalHedgeTree_lt A hHcl hVcl h0 root) hQLt) (by decide)
    (hQ.symm.trans hQ1)

/-! ## Reading a tree from public rows -/

/-- Compare the live edges of this parent to the expected position/child pairs.
Step rows may be interleaved across parents. Check both inclusions so a missing
edge or an extra live step at this parent cannot pass. -/
def checkNodeRows (logNodes logSteps : Nat) (pub : TableAssignment)
    (pid sym : Nat) (kids : List OrderedTree) : Bool :=
  let steps := (List.range (1 <<< logSteps)).filter fun s =>
    pub "hstep" "live" s == Fp61.ofNat 1 && pub "hstep" "parent" s == Fp61.ofNat pid
  let positions := List.range kids.length
  let matchesChild := fun j s : Nat =>
    kids[j]?.any fun c =>
      pub "hstep" "pos" s == Fp61.ofNat j && pub "hstep" "child" s == Fp61.ofNat c.id
  decide (pid < 1 <<< logNodes) && decide (sym < p61) && decide (kids.length < p61) &&
    pub "node" "live" pid == Fp61.ofNat 1 &&
    pub "node" "label" pid == Fp61.ofNat sym &&
    pub "node" "nch" pid == Fp61.ofNat kids.length &&
    positions.all (fun j => steps.any (matchesChild j)) &&
    steps.all (fun s => positions.any (fun j => matchesChild j s))

mutual
def checkSubtree (logNodes logSteps : Nat) (pub : TableAssignment) : OrderedTree → Bool
  | .mk pid sym kids =>
    checkNodeRows logNodes logSteps pub pid sym kids && checkChildren logNodes logSteps pub kids
def checkChildren (logNodes logSteps : Nat) (pub : TableAssignment) : List OrderedTree → Bool
  | [] => true
  | c :: cs => checkSubtree logNodes logSteps pub c && checkChildren logNodes logSteps pub cs
end

mutual
theorem checkSubtree_sound {ln ls : Nat} {pub : TableAssignment} :
    ∀ t, checkSubtree ln ls pub t = true → SubtreeValidOn ln ls pub t
  | .mk pid sym kids, h => by
    simp only [checkSubtree, Bool.and_eq_true] at h
    obtain ⟨rows, children⟩ := h
    simp only [checkNodeRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, List.mem_range, List.mem_filter] at rows
    obtain ⟨⟨⟨⟨⟨⟨⟨idLt, symLt⟩, arityLt⟩, live⟩, label⟩, nch⟩, forward⟩, backward⟩ := rows
    refine ⟨idLt, symLt, arityLt, live, label, nch, ?_, ?_, checkChildren_sound kids children⟩
    · intro j hj
      obtain ⟨s, ⟨hs, hl, hp⟩, matchRow⟩ := forward j hj
      rw [List.getElem?_eq_getElem hj, Option.any_some, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at matchRow
      exact ⟨s, hs, kids[j], List.getElem?_eq_getElem hj, hl, hp, matchRow⟩
    · intro s hs hl hp
      obtain ⟨j, hj, matchRow⟩ := backward s ⟨hs, hl, hp⟩
      rw [List.getElem?_eq_getElem hj, Option.any_some, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at matchRow
      exact ⟨j, kids[j], List.getElem?_eq_getElem hj, matchRow⟩

theorem checkChildren_sound {ln ls : Nat} {pub : TableAssignment} :
    ∀ ks, checkChildren ln ls pub ks = true → SubtreeListValidOn ln ls pub ks
  | [], _ => trivial
  | c :: cs, h => by
    simp only [checkChildren, Bool.and_eq_true] at h
    exact ⟨checkSubtree_sound c h.1, checkChildren_sound cs h.2⟩
end

/-- Acceptance for the shipped Boolean automaton, given the public-row check,
the descriptor's table sizes and a satisfying witness. -/
theorem checked_treeaut_bool (ln ls lh lv : Nat) (pub wit : TableAssignment) (root : OrderedTree)
    (hn : (1 <<< ln) < p61) (hs : (1 <<< ls) < p61)
    (hc : (pub "node" "is_root" root.id == Fp61.ofNat 1 && checkSubtree ln ls pub root) = true)
    (hw : Sat (compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec ln ls lh lv) pub wit) :
    evalHedgeTree boolHedgeTreeAutSpec root = 1 := by
  obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp hc
  refine compileHedgeTreeAutDescriptor_tree_sound _ ln ls lh lv pub wit root ?_ hw
  refine ⟨hn, hs, by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, eq_of_beq hr, checkSubtree_sound root ht⟩
  intro sym hf _
  simp only [boolHedgeTreeAutSpec]
  split <;> decide

/-- Mutant `treeaut_bool` descriptor omitting `"child_label"` (tampered child-state forgery). -/
def mutantNoChildLabelTreeAutDescriptor : CanonicalDescriptor :=
  let base := compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec 1 1 3 4
  { base with linmemBuses := base.linmemBuses.filter (fun b => b.name != "child_label") }

theorem treeAut_bool_htabWF :
    ∀ r ∈ boolHedgeTreeAutSpec.htabRows,
      ∃ hb lab, r = [hb, lab, boolHedgeTreeAutSpec.hstep hb lab] ∧ hb < p61 ∧ lab < p61 := by
  intro r hr
  have hr' : r ∈ (List.range 4).flatMap fun hb =>
      (List.range 2).map fun lab => [hb, lab, boolHedgeTreeAutSpec.hstep hb lab] := hr
  rcases List.mem_flatMap.mp hr' with ⟨hb, hhb, hr2⟩
  rcases List.mem_map.mp hr2 with ⟨lab, hlab, rfl⟩
  exact ⟨hb, lab, rfl, Nat.lt_trans (List.mem_range.mp hhb) (by decide),
    Nat.lt_trans (List.mem_range.mp hlab) (by decide)⟩

theorem treeAut_bool_vtabWF :
    ∀ r ∈ boolHedgeTreeAutSpec.vtabRows,
      ∃ sym hf, r = [sym, hf, boolHedgeTreeAutSpec.vstep sym hf] ∧ sym < p61 ∧ hf < p61 := by
  intro r hr
  have hr' : r ∈ [1, 2, 3, 4].flatMap fun sym =>
      if (sym == 3 || sym == 4) = true then [[sym, 0, boolHedgeTreeAutSpec.vstep sym 0]]
      else (List.range 4).map fun hf => [sym, hf, boolHedgeTreeAutSpec.vstep sym hf] := hr
  rcases List.mem_flatMap.mp hr' with ⟨sym, hSymMem, hrSub⟩
  have hSymLt : sym < p61 := by
    have hLt5 : sym < 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hSymMem
      omega
    exact Nat.lt_trans hLt5 (by decide)
  have hrSub' : r ∈ (if (sym == 3 || sym == 4) = true then [[sym, 0, boolHedgeTreeAutSpec.vstep sym 0]]
      else (List.range 4).map fun hf => [sym, hf, boolHedgeTreeAutSpec.vstep sym hf]) := hrSub
  split at hrSub'
  · obtain rfl := List.mem_singleton.mp hrSub'
    exact ⟨sym, 0, rfl, hSymLt, by decide⟩
  · rcases List.mem_map.mp hrSub' with ⟨hf, hhf, rfl⟩
    exact ⟨sym, hf, rfl, hSymLt, Nat.lt_trans (List.mem_range.mp hhf) (by decide)⟩

/-- Public input laying out the two-node tree `AND(leaf)`: root row `0` (`label = 1`, one child)
    and child row `1` (`label = leafSym`, no children), joined by `hstep` row `0`. -/
def treeAutAndLeafPub (leafSym : Nat) : TableAssignment := fun tbl col r =>
  if tbl == "node" then
    if col == "live" then Fp61.ofNat 1
    else if r == 0 && col == "label" then Fp61.ofNat 1
    else if r == 0 && col == "nch" then Fp61.ofNat 1
    else if r == 0 && col == "is_root" then Fp61.ofNat 1
    else if r == 1 && col == "label" then Fp61.ofNat leafSym
    else if r == 1 && col == "is_child" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "hstep" && r == 0 then
    if col == "live" || col == "child" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else Fp61.ofNat 0

theorem treeAutAndLeaf_embedded (leafSym : Nat) (hLeaf : leafSym < p61) :
    TreeEmbeddedIn boolHedgeTreeAutSpec 1 1 (treeAutAndLeafPub leafSym)
      (.mk 0 1 [.mk 1 leafSym []]) := by
  have hNoStep1 : ¬ treeAutAndLeafPub leafSym "hstep" "live" 1 = Fp61.ofNat 1 := fun h =>
    absurd (show (Fp61.ofNat 0 : Fp61) = Fp61.ofNat 1 from h) (by decide)
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, rfl, ?_⟩
  · intro sym hf _
    simp only [boolHedgeTreeAutSpec]
    split <;> decide
  · simp only [SubtreeValidOn, SubtreeListValidOn, and_true]
    refine ⟨by decide, by decide, (by decide : 1 < p61), rfl, rfl, rfl, ?_, ?_,
      ⟨by decide, hLeaf, (by decide : 0 < p61), rfl, rfl, rfl, ?_, ?_⟩⟩
    · intro j hj
      have hj0 : j = 0 := by
        simp only [List.length_cons, List.length_nil] at hj
        omega
      subst hj0
      exact ⟨0, by decide, .mk 1 leafSym [], rfl, rfl, rfl, rfl, rfl⟩
    · intro s hs hL _
      have hs2 : s < 2 := hs
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · exact ⟨0, .mk 1 leafSym [], rfl, rfl, rfl⟩
      · exact absurd hL hNoStep1
    · intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro s hs hL hP
      have hs2 : s < 2 := hs
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · exact absurd (show (Fp61.ofNat 0 : Fp61) = Fp61.ofNat 1 from hP) (by decide)
      · exact absurd hL hNoStep1

/-- A real edge passes. Altering its child column alone must fail before
checking any witness. -/
theorem checkSubtree_child_column :
    let tree : OrderedTree := .mk 0 1 [.mk 1 3 []]
    let pub := treeAutAndLeafPub 3
    checkSubtree 1 1 pub tree = true ∧
      checkSubtree 1 1 (fun t c s =>
        if t = "hstep" ∧ c = "child" then Fp61.zero else pub t c s) tree = false := by
  decide +kernel

/-- Witness for `AND(TRUE)` (`leafSym = 3`): `q(1) = 1`, `lab(0) = 1`, `ha(0) = hfin(0) = 1`, `q(0) = 1`. -/
def treeAutAndTrueWit : TableAssignment := fun tbl col r =>
  if tbl == "node" then
    if r == 0 && (col == "q" || col == "hfin") then Fp61.ofNat 1
    else if r == 1 && col == "q" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "hstep" && r == 0 then
    if col == "lab" || col == "ha" then Fp61.ofNat 1 else Fp61.ofNat 0
  else if tbl == "htab" && col == "m" && r == 1 then Fp61.ofNat 1
  else if tbl == "vtab" && col == "m" && (r == 1 || r == 8) then Fp61.ofNat 1
  else Fp61.ofNat 0

/-- Forged witness for `AND(FALSE)` (`leafSym = 4`): the child row keeps its true state `q(1) = 0`,
    but `hstep` row `0` consumes `lab = 1`. -/
def treeAutAndFalseForgedWit : TableAssignment := fun tbl col r =>
  if tbl == "node" then
    if r == 0 && (col == "q" || col == "hfin") then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "hstep" && r == 0 then
    if col == "lab" || col == "ha" then Fp61.ofNat 1 else Fp61.ofNat 0
  else if tbl == "htab" && col == "m" && r == 1 then Fp61.ofNat 1
  else if tbl == "vtab" && col == "m" && (r == 1 || r == 9) then Fp61.ofNat 1
  else Fp61.ofNat 0

/-- The hypotheses of `compileHedgeTreeAutDescriptor_tree_sound` are jointly satisfiable:
    `AND(TRUE)` is embedded, evaluates to `1`, and has a satisfying witness. -/
theorem falsifier_treeaut_embedded_true_tree_accepts :
    let tree : OrderedTree := .mk 0 1 [.mk 1 3 []]
    TreeEmbeddedIn boolHedgeTreeAutSpec 1 1 (treeAutAndLeafPub 3) tree ∧
    evalHedgeTree boolHedgeTreeAutSpec tree = 1 ∧
    descriptorSat (compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec 1 1 3 4)
      (treeAutAndLeafPub 3) treeAutAndTrueWit = true := by
  exact ⟨treeAutAndLeaf_embedded 3 (by decide), by decide, by decide⟩

/-- `theorem` (`falsifier_treeaut_unbound_child_label_forges`): the embedded tree `AND(FALSE)` evaluates
    to `0`.
    1. Dropping `"child_label"` lets `treeAutAndFalseForgedWit` through (`hstep` reads `lab = 1`
       while the child produced `q = 0`).
    2. Under the real descriptor no witness satisfies `Sat`, by
       `compileHedgeTreeAutDescriptor_tree_sound`. -/
theorem falsifier_treeaut_unbound_child_label_forges :
    let tree : OrderedTree := .mk 0 1 [.mk 1 4 []]
    TreeEmbeddedIn boolHedgeTreeAutSpec 1 1 (treeAutAndLeafPub 4) tree ∧
    evalHedgeTree boolHedgeTreeAutSpec tree = 0 ∧
    descriptorSat mutantNoChildLabelTreeAutDescriptor (treeAutAndLeafPub 4)
      treeAutAndFalseForgedWit = true ∧
    (∀ anyWit : TableAssignment,
      ¬ Sat (compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec 1 1 3 4)
        (treeAutAndLeafPub 4) anyWit) := by
  refine ⟨treeAutAndLeaf_embedded 4 (by decide), by decide, by decide, fun anyWit hSat => ?_⟩
  have hAcc := compileHedgeTreeAutDescriptor_tree_sound boolHedgeTreeAutSpec 1 1 3 4
    (treeAutAndLeafPub 4) anyWit (.mk 0 1 [.mk 1 4 []]) (treeAutAndLeaf_embedded 4 (by decide)) hSat
  exact absurd hAcc (by decide)

/-! ## 8. `compileKeccakCallsDescriptor_sound` (`keccak_calls`) + Mutation Refutation -/

/-- **Parametric `Keccak` Boundary Soundness (`compileKeccakCallsDescriptor_sound`)**:
    Whenever `Sat (compileKeccakCallsDescriptor logRows tableNames calls) pub wit` holds with
    `allUniqueStrings tableNames = true`, every bit table `nm ∈ tableNames` is strictly
    `{0, 1}`-valued across all `1 <<< logRows` bit positions. -/
theorem compileKeccakCallsDescriptor_sound (logRows : Nat)
    (tableNames : List String) (calls : List EmitKeccakCall)
    (hUniq : allUniqueStrings tableNames = true)
    (pub wit : TableAssignment)
    (hSat : Sat (compileKeccakCallsDescriptor logRows tableNames calls) pub wit) :
    ∀ nm ∈ tableNames, ∀ r < 1 <<< logRows,
      wit nm "bit" r = Fp61.ofNat 0 ∨ wit nm "bit" r = Fp61.ofNat 1 := by
  intro nm hMem r hr
  have hFindTbl : ∀ (ns : List String), allUniqueStrings ns = true → nm ∈ ns →
      (ns.map fun s => ({ name := s, logRows := logRows, columns := [.committed "bit"] } : EmitTable)).find?
        (fun t => t.name == nm) =
      some { name := nm, logRows := logRows, columns := [.committed "bit"] } := by
    intro ns; induction ns with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro hU hIn
      have hU' : (!rest.contains a && allUniqueStrings rest) = true := hU
      rw [Bool.and_eq_true] at hU'
      by_cases hEq : a = nm
      · subst hEq
        simp only [List.map_cons, List.find?_cons, beq_self_eq_true]
      · have hRest : nm ∈ rest := by
          rcases List.mem_cons.mp hIn with h | h
          · exact absurd h.symm hEq
          · exact h
        have hNe : (a == nm) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [List.map_cons, List.find?_cons, hNe]
        exact ih hU'.2 hRest
  have hg := hSat.1 (mkBoolGate s!"{nm}_bool" nm "bit") (List.mem_map.mpr ⟨nm, hMem, rfl⟩)
  have hg' : (match (tableNames.map fun s =>
        ({ name := s, logRows := logRows, columns := [.committed "bit"] } : EmitTable)).find?
        (fun t => t.name == nm) with
      | none => false
      | some t =>
        (List.range (1 <<< t.logRows)).all fun r =>
          evalEmitExpr
            (evalEmitColAt (d := compileKeccakCallsDescriptor logRows tableNames calls) pub wit t r)
            (mkBoolGate s!"{nm}_bool" nm "bit").expr == Fp61.ofNat 0) = true := hg
  rw [hFindTbl tableNames hUniq hMem] at hg'
  have h0 : CommRingOps.mul (wit nm "bit" r)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (wit nm "bit" r)) CommRingOps.one) =
      Fp61.ofNat 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp hg' r (List.mem_range.mpr hr))
  exact fp61_bool_of_mul_sub_one h0

theorem falsifier_keccak_missing_bool_allows_nonbit :
    let d := compileKeccakCallsDescriptor 2 ["kin", "kout"] []
    let mutant := { d with polyGates := d.polyGates.filter (fun g => g.name != "kin_bool") }
    let nonBitWit : TableAssignment := fun tbl col r =>
      if tbl == "kin" && col == "bit" && r == 0 then Fp61.ofNat 2 else Fp61.ofNat 0
    let pub : TableAssignment := fun _ _ _ => Fp61.ofNat 0
    descriptorSat mutant pub nonBitWit = true ∧
    descriptorSat d pub nonBitWit = false := by
  decide

/-! ## 9. `DcborTreeAut` Parametric Generator Bridge + Mutation Refutations -/

/-- **Parametric `DcborTreeAut` Soundness Bridge (`compileCborTreeAutDescriptor_sat_sound`)**:
    Connects `Dsig.Automata.compileCborTreeAutDescriptor` directly into `Dsig.Emit`. -/
theorem compileCborTreeAutDescriptor_sat_sound (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (w : TableAssignment)
    (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    acceptsCbor A v = true :=
  compileCborTreeAutDescriptor_sound A hBnd logT logD hTraceLt v hFit w hSat

/-- Mutant `DcborTreeAut` descriptor omitting `"tree_wires"` (`LinMem` wire-splicing vulnerability). -/
def mutantUnboundWiresCborTreeDescriptor : CanonicalDescriptor :=
  { (compileCborTreeAutDescriptor sampleCborPacketAut 3 4) with linmemBuses := [] }

/-- Rejected packet `["ok", "ok"]`: both leaves are valid `text` leaves (state `1`), but the array
    hedge needs a `uint` first (`hstepArr 0 1 = none`). Linearized rows:
    `0` array start, `1` leaf, `2` step `(h ← row 0, q ← row 1)`, `3` leaf,
    `4` step `(h ← row 2, q ← row 3)`, `5` array end `(h ← row 4)`. -/
def forgedCborPacket : Dcbor.Cbor := .array [.text [111, 107], .text [111, 107]]

/-- Forged witness: every row is a valid `aut_delta` transition, but step row `2` claims its
    element state is `arg2 = 0` (a `uint`) although row `1` produced `out_val = 1`. -/
def forgedCborWireWit : TableAssignment := fun tbl col r =>
  if tbl == "cbor_step" then
    if col == "arg1" then Fp61.ofNat (if r == 1 || r == 3 || r == 4 then 1 else if r == 5 then 2 else 0)
    else if col == "arg2" then Fp61.ofNat (if r == 4 then 1 else 0)
    else if col == "out_val" then
      Fp61.ofNat (if r == 1 || r == 2 || r == 3 then 1 else if r == 4 || r == 5 then 2 else 0)
    else if col == "out_acc" then Fp61.ofNat (if r == 5 then 1 else 0)
    else Fp61.ofNat 0
  else if tbl == "aut_delta" && col == "m" then
    Fp61.ofNat (if r == 1 then 2 else if r == 2 || r == 3 || r == 4 || r == 5 then 1 else 0)
  else Fp61.ofNat 0

/-- `theorem` (`falsifier_cbor_treeaut_unbound_wires_forges`): the automaton rejects `forgedCborPacket`;
    without `"tree_wires"` the forged witness is accepted for that packet's public input; with the
    real descriptor no witness is. -/
theorem falsifier_cbor_treeaut_unbound_wires_forges :
    let pub := cborTreePub sampleCborPacketAut 3 forgedCborPacket
    acceptsCbor sampleCborPacketAut forgedCborPacket = false ∧
    descriptorSat mutantUnboundWiresCborTreeDescriptor pub forgedCborWireWit = true ∧
    descriptorSat (compileCborTreeAutDescriptor sampleCborPacketAut 3 4) pub forgedCborWireWit = false ∧
    (∀ anyWit : TableAssignment,
      ¬ Sat (compileCborTreeAutDescriptor sampleCborPacketAut 3 4) pub anyWit) := by
  refine ⟨by decide, by decide, by decide, fun anyWit hSat => ?_⟩
  have hAcc := compileCborTreeAutDescriptor_sat_sound sampleCborPacketAut sampleCborPacketAut_bounded
    3 4 (by decide) forgedCborPacket (by decide) anyWit hSat
  exact absurd hAcc (by decide)

end Dsig.Emit
