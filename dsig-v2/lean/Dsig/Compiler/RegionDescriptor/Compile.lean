import Dsig.Compiler.RegionDescriptor.WordFalsifiers

/-! # `Dsig.Compiler.RegionDescriptor.Compile` — word regions to a `CanonicalDescriptor`

`compileRegion r` is the word-level descriptor of `r : Region a b` (`WordCompile`): one row of
table `w` per word, so a 64-bit operation costs a constant number of rows. The bit-gate backend
is kept as `compileRegionBit` (`CompileBit`).

* `compileRegion_sound`: a satisfying assignment for the statement of `ins` and `outs` forces
  `outs = r.eval ins`.
* `compileRegion_complete`: `regionWitness r ins` satisfies the statement of `ins` and
  `r.eval ins`.
* `compileRegion_valid`: the descriptor passes `validateDescriptor`.

All three are for `IsWord` regions with `regionCost r ≤ 2 ^ 24`.

## Ports

Input word `i` is row `i` of table `w` and output word `j` is row `regionOutputRow r j`, the
`j`-th of the last `b` rows of the circuit. Each port row holds the low and high 32-bit halves
of its word in the public columns `plo` and `phi` (`regionInputCells`, `regionOutputCells`,
`regionStatement_inputCells`, `regionStatement_outputCells`). On every other row of table `w`
both public columns of the statement are `0` (`regionStatement_other`), and no gate reads them there: the public-row gates
are multiplied by the preprocessed selector `ip`, which is `0` off the port rows.

`decodeInputs` and `decodeOutputs` read the port words off any public assignment, and
`compileRegion_sound_decode` is soundness in that form: for every satisfying assignment, the
decoded outputs are the region's value on the decoded inputs. The range condition on the port
cells (`PortsInRange`) is not a hypothesis: `Sat` implies it (`portsInRange_of_sat`). -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- A structural bound on the number of rows of table `w`. -/
abbrev regionCost {a b : Nat} (r : Region a b) : Nat := regionCostW r

/-- The descriptor of a region. -/
abbrev compileRegion {a b : Nat} (r : Region a b) : CanonicalDescriptor := compileRegionW r

/-- Public columns: halves of `ins` on the input rows, halves of `outs` on the output rows. -/
abbrev regionStatement {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) :
    TableAssignment := regionStatementW r ins outs

/-- The public columns `plo` and `phi` as lists, one entry per row of table `w`. -/
abbrev publicColumns {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) :
    List (String × List Nat) := publicColumnsW r ins outs

/-- The committed columns of the honest witness, as `(table, column, values)`. -/
abbrev regionWitnessColumns {a b : Nat} (r : Region a b) (ins : Fin a → Nat) :
    List (String × String × List Nat) := regionWitnessColumnsW r ins

/-- The honest witness: the entries of `regionWitnessColumns`. -/
abbrev regionWitness {a b : Nat} (r : Region a b) (ins : Fin a → Nat) : TableAssignment :=
  regionWitnessW r ins

/-- The number of rows of table `w`. -/
abbrev regionRows {a b : Nat} (r : Region a b) : Nat := wRows (regionCircuitW r)

theorem compileRegion_valid {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24) :
    validateDescriptor (compileRegion r) = .ok () :=
  compileRegionW_valid r ((Region.wordBackendOk_iff_isWord r).mpr hr) hfit

/-- **Soundness.** On a word region within the row bound, a satisfying assignment for the
statement of the words `ins` and `outs` forces `outs` to be the region's value on `ins`. -/
theorem compileRegion_sound {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64)
    (wit : TableAssignment) (hsat : Sat (compileRegion r) (regionStatement r ins outs) wit) :
    outs = r.eval ins :=
  compileRegionW_sound r ((Region.wordBackendOk_iff_isWord r).mpr hr) hfit ins hin outs hout wit hsat

/-- **Completeness.** On a word region within the row bound, the honest witness satisfies the
statement of the words `ins` and the region's value on them. -/
theorem compileRegion_complete {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) :
    Sat (compileRegion r) (regionStatement r ins (r.eval ins)) (regionWitness r ins) :=
  compileRegionW_complete r ((Region.wordBackendOk_iff_isWord r).mpr hr) hfit ins hin

/-! ## Port cells -/

/-- The row of output word `j`. -/
def regionOutputRow {a b : Nat} (r : Region a b) (j : Fin b) : Nat := (regionGatesW r).length - b + j.val

/-- The cells holding input word `i`: its low and high halves on row `i`. -/
def regionInputCells {a b : Nat} (_r : Region a b) (i : Fin a) : List (String × String × Nat) :=
  [("w", "plo", i.val), ("w", "phi", i.val)]

/-- The cells holding output word `j`: its low and high halves on row `regionOutputRow r j`. -/
def regionOutputCells {a b : Nat} (r : Region a b) (j : Fin b) : List (String × String × Nat) :=
  [("w", "plo", regionOutputRow r j), ("w", "phi", regionOutputRow r j)]

/-- The halves of a word, as field elements. -/
def wordHalves (v : Nat) : List Fp61 := [Fp61.ofNat (v % 4294967296), Fp61.ofNat (v / 4294967296 % 4294967296)]

/-- The rows of the input and output words. -/
def regionPortRows {a b : Nat} (r : Region a b) : List Nat :=
  (List.range a) ++ (List.finRange b).map (regionOutputRow r)

theorem regionGatesW_length {a b : Nat} (r : Region a b) (hr : r.IsWord) :
    a + 2 + b ≤ (regionGatesW r).length ∧ (regionGatesW r).length ≤ regionRows r := by
  obtain ⟨_, _, _, hlen, _⟩ := regionGatesW_facts r ((Region.wordBackendOk_iff_isWord r).mpr hr)
    (fun _ => 0) (fun _ => by decide)
  exact ⟨hlen, length_le_wRows (regionCircuitW r)⟩

theorem regionStatement_row {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat)
    (row : Nat) (hrow : row < regionRows r) :
    regionStatement r ins outs "w" "plo" row = Fp61.ofNat (regionWordW r ins outs row % 4294967296) ∧
      regionStatement r ins outs "w" "phi" row =
        Fp61.ofNat (regionWordW r ins outs row / 4294967296 % 4294967296) :=
  statementW_get r ins outs row hrow

/-- The input cells of the statement hold the halves of the input word. -/
theorem regionStatement_inputCells {a b : Nat} (r : Region a b) (hr : r.IsWord) (ins : Fin a → Nat)
    (outs : Fin b → Nat) (i : Fin a) :
    (regionInputCells r i).map (fun c => regionStatement r ins outs c.1 c.2.1 c.2.2) = wordHalves (ins i) := by
  obtain ⟨h1, h2⟩ := regionGatesW_length r hr
  obtain ⟨p1, p2⟩ := regionStatement_row r ins outs i.val (by omega)
  have hw : regionWordW r ins outs i.val = ins i := by
    simp [regionWordW, regionPinW, i.isLt]
  simp only [regionInputCells, List.map, p1, p2, hw, wordHalves]

/-- The output cells of the statement hold the halves of the output word. -/
theorem regionStatement_outputCells {a b : Nat} (r : Region a b) (hr : r.IsWord) (ins : Fin a → Nat)
    (outs : Fin b → Nat) (j : Fin b) :
    (regionOutputCells r j).map (fun c => regionStatement r ins outs c.1 c.2.1 c.2.2) = wordHalves (outs j) := by
  obtain ⟨h1, h2⟩ := regionGatesW_length r hr
  have hj := j.isLt
  obtain ⟨p1, p2⟩ := regionStatement_row r ins outs (regionOutputRow r j) (by unfold regionOutputRow; omega)
  have hw : regionWordW r ins outs (regionOutputRow r j) = outs j := by
    show regionWordW r ins outs ((regionGatesW r).length - b + j.val) = outs j
    simp only [regionWordW]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (regionGatesW r).length - b + j.val - ((regionGatesW r).length - b) = j.val by omega]
    simp [regionPinW, hj]
  simp only [regionOutputCells, List.map, p1, p2, hw, wordHalves]

/-- Off the port rows both public columns of the statement are `0`. -/
theorem regionStatement_other {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat)
    (row : Nat) (hrow : row < regionRows r) (hport : row ∉ regionPortRows r) :
    regionStatement r ins outs "w" "plo" row = Fp61.ofNat 0 ∧
      regionStatement r ins outs "w" "phi" row = Fp61.ofNat 0 := by
  obtain ⟨p1, p2⟩ := regionStatement_row r ins outs row hrow
  have hw : regionWordW r ins outs row = 0 := by
    simp only [regionWordW]
    by_cases h1 : row < a
    · exact absurd (List.mem_append_left _ (List.mem_range.mpr h1)) hport
    · rw [if_neg h1]
      by_cases h2 : (regionGatesW r).length - b ≤ row
      · by_cases h3 : row - ((regionGatesW r).length - b) < b
        · refine absurd (List.mem_append_right _ (List.mem_map.mpr
            ⟨⟨row - ((regionGatesW r).length - b), h3⟩, List.mem_finRange _, ?_⟩)) hport
          simp only [regionOutputRow]; omega
        · rw [if_pos h2]; simp [regionPinW, h3]
      · rw [if_neg h2]
  rw [p1, p2, hw]
  exact ⟨rfl, rfl⟩

/-! ## Soundness on the decoded ports -/

/-- The word a public assignment holds on a row: `plo + 2^32 phi`. -/
def portWord (pub : TableAssignment) (row : Nat) : Nat :=
  (pub "w" "plo" row).val + 4294967296 * (pub "w" "phi" row).val

/-- The input words a public assignment holds at the input cells. -/
def decodeInputs {a b : Nat} (_r : Region a b) (pub : TableAssignment) : Fin a → Nat :=
  fun i => portWord pub i.val

/-- The output words a public assignment holds at the output cells. -/
def decodeOutputs {a b : Nat} (r : Region a b) (pub : TableAssignment) : Fin b → Nat :=
  fun j => portWord pub (regionOutputRow r j)

/-- Every port cell holds a 32-bit half. -/
def PortsInRange {a b : Nat} (r : Region a b) (pub : TableAssignment) : Prop :=
  ∀ row ∈ regionPortRows r, (pub "w" "plo" row).val < 4294967296 ∧ (pub "w" "phi" row).val < 4294967296

/-- On a public row of a satisfying assignment the public columns hold 32-bit halves. -/
theorem pub_halves_lt (c : WCircuit) (pub wit : TableAssignment) (hfit : c.gates.length ≤ 2 ^ 24)
    (hsat : Sat (wDescriptor c) pub wit) (row : Nat) (hrN : row < wRows c) (hp : c.isPub row = true) :
    (pub "w" "plo" row).val < 4294967296 ∧ (pub "w" "phi" row).val < 4294967296 := by
  obtain ⟨u1, u2⟩ := wPub_row c pub wit hfit hsat row hrN hp
  have hR := wRow_ranges c pub wit hfit hsat row hrN
  have b0 := hR "o0" (by decide)
  have b1 := hR "o1" (by decide)
  have b2 := hR "o2" (by decide)
  have b3 := hR "o3" (by decide)
  have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) row "o0"
  have n1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) row "o1"
  have n2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) row "o2"
  have n3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) row "o3"
  have e1 : rowZ (d := wDescriptor c) pub wit (wTable c) row "plo" = ((pub "w" "plo" row).val : Int) := rfl
  have e2 : rowZ (d := wDescriptor c) pub wit (wTable c) row "phi" = ((pub "w" "phi" row).val : Int) := rfl
  omega

theorem isPub_input {a b : Nat} (r : Region a b) (hr : r.IsWord) (i : Nat) (hi : i < a) :
    (regionCircuitW r).isPub i = true := by
  obtain ⟨⟨e, hgs, _⟩, _, _, hlen, _⟩ := regionGatesW_facts r ((Region.wordBackendOk_iff_isWord r).mpr hr)
    (fun _ => 0) (fun _ => by decide)
  have hl : i < (regionGatesW r).length := by omega
  have hg : (regionGatesW r)[i]? = some WGate.inp := by
    rw [hgs, List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  show (decide (i < (regionGatesW r).length) &&
    ((regionGatesW r)[i]? == some WGate.inp || decide ((regionGatesW r).length - b ≤ i))) = true
  rw [hg]
  simp [hl]

theorem isPub_output {a b : Nat} (r : Region a b) (hr : r.IsWord) (j : Fin b) :
    (regionCircuitW r).isPub (regionOutputRow r j) = true := by
  obtain ⟨h1, _⟩ := regionGatesW_length r hr
  have hj := j.isLt
  exact wIsPub_out (regionCircuitW r) _ (by show _ < (regionGatesW r).length; unfold regionOutputRow; omega)
    (by show (regionGatesW r).length - b ≤ _; unfold regionOutputRow; omega)

/-- A satisfying assignment holds 32-bit halves on every port cell: `PortsInRange` is implied by
`Sat`, so the decoded soundness below needs no range hypothesis. -/
theorem portsInRange_of_sat {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (pub wit : TableAssignment) (hsat : Sat (compileRegion r) pub wit) : PortsInRange r pub := by
  obtain ⟨h1, h2⟩ := regionGatesW_length r hr
  have hf := (regionCircuitW_wf_fit r ((Region.wordBackendOk_iff_isWord r).mpr hr) hfit).2
  intro row hrow
  rcases List.mem_append.mp hrow with h | h
  · have hi := List.mem_range.mp h
    exact pub_halves_lt _ pub wit hf hsat row (by show row < regionRows r; omega) (isPub_input r hr row hi)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    have hj := j.isLt
    exact pub_halves_lt _ pub wit hf hsat _ (by show _ < regionRows r; unfold regionOutputRow; omega)
      (isPub_output r hr j)

theorem portWord_lt (pub : TableAssignment) (row : Nat) (h1 : (pub "w" "plo" row).val < 4294967296)
    (h2 : (pub "w" "phi" row).val < 4294967296) : portWord pub row < W64 := by
  unfold portWord W64; omega

theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x := by
  apply Fp61.ext
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt x.isLt]

/-- **Soundness on the decoded ports.** For every assignment satisfying the descriptor of a word
region within the row bound, the output words it holds at the output cells are the region's
value on the input words it holds at the input cells. -/
theorem compileRegion_sound_decode {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (pub wit : TableAssignment) (hsat : Sat (compileRegion r) pub wit) :
    decodeOutputs r pub = r.eval (decodeInputs r pub) := by
  have hr' := (Region.wordBackendOk_iff_isWord r).mpr hr
  have hrange := portsInRange_of_sat r hr hfit pub wit hsat
  obtain ⟨⟨e, hgs, he⟩, hwf, hcost, hlen, _, hOut, hlt⟩ :=
    regionGatesW_facts r hr' (decodeInputs r pub) (fun i =>
      portWord_lt pub i.val (hrange i.val (List.mem_append_left _ (List.mem_range.mpr i.isLt))).1
        (hrange i.val (List.mem_append_left _ (List.mem_range.mpr i.isLt))).2)
  have hN : (regionGatesW r).length ≤ wRows (regionCircuitW r) := length_le_wRows (regionCircuitW r)
  have hpub := wDescriptor_sound (regionCircuitW r) pub wit hwf (Nat.le_trans hcost hfit)
    (regionPinW (decodeInputs r pub)) (fun row hrow => by
      have h1 := winp_row_lt hgs he hrow
      obtain ⟨q1, q2⟩ := hrange row (List.mem_append_left _ (List.mem_range.mpr h1))
      have hp : regionPinW (decodeInputs r pub) row = portWord pub row := by
        simp [regionPinW, h1, decodeInputs]
      have hw := portWord_lt pub row q1 q2
      rw [hp, Nat.mod_eq_of_lt hw]
      simp only [portWord, W32]
      constructor
      · rw [show ((pub "w" "plo" row).val + 4294967296 * (pub "w" "phi" row).val) % 4294967296 =
            (pub "w" "plo" row).val by omega, ofNat_val]
      · rw [show ((pub "w" "plo" row).val + 4294967296 * (pub "w" "phi" row).val) / 4294967296 =
            (pub "w" "phi" row).val by omega, ofNat_val]) hsat
  funext j
  have hj := j.isLt
  have hrow : (regionGatesW r).length - b + j.val < (regionGatesW r).length := by omega
  obtain ⟨q1, q2⟩ := hpub ((regionGatesW r).length - b + j.val)
    (wIsPub_out (regionCircuitW r) _ hrow (by show (regionGatesW r).length - b ≤ _; omega))
  have hv : ((regionCircuitW r).eval (regionPinW (decodeInputs r pub))).getD
      ((regionGatesW r).length - b + j.val) 0 = r.eval (decodeInputs r pub) j := by
    have := hOut j.val hj
    simp only [regionPinW, hj, ↓reduceDIte] at this
    exact this
  rw [hv] at q1 q2
  have h2 := hlt j
  simp only [decodeOutputs, portWord, regionOutputRow, q1, q2, W32]
  have hp : (4294967296 : Nat) < p61 := by decide
  simp only [W64] at h2
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) hp),
    Nat.mod_eq_of_lt (show r.eval (decodeInputs r pub) j / 4294967296 < p61 by omega)]
  omega

/-- The statement of word ports decodes to those ports. -/
theorem regionStatement_decode {a b : Nat} (r : Region a b) (hr : r.IsWord) (ins : Fin a → Nat)
    (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64) :
    decodeInputs r (regionStatement r ins outs) = ins ∧ decodeOutputs r (regionStatement r ins outs) = outs ∧
      PortsInRange r (regionStatement r ins outs) := by
  have hp : (4294967296 : Nat) < p61 := by decide
  have dec : ∀ (v : Nat), v < W64 → ∀ row,
      (regionStatement r ins outs "w" "plo" row = Fp61.ofNat (v % 4294967296) ∧
        regionStatement r ins outs "w" "phi" row = Fp61.ofNat (v / 4294967296 % 4294967296)) →
      portWord (regionStatement r ins outs) row = v ∧
        (regionStatement r ins outs "w" "plo" row).val < 4294967296 ∧
        (regionStatement r ins outs "w" "phi" row).val < 4294967296 := by
    intro v hv row ⟨h1, h2⟩
    simp only [W64] at hv
    simp only [portWord, h1, h2, Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) hp)]
    omega
  have hI : ∀ i : Fin a, regionStatement r ins outs "w" "plo" i.val = Fp61.ofNat (ins i % 4294967296) ∧
      regionStatement r ins outs "w" "phi" i.val = Fp61.ofNat (ins i / 4294967296 % 4294967296) := by
    intro i
    have := regionStatement_inputCells r hr ins outs i
    simp only [regionInputCells, List.map, wordHalves, List.cons.injEq, and_true] at this
    exact this
  have hO : ∀ j : Fin b, regionStatement r ins outs "w" "plo" (regionOutputRow r j) = Fp61.ofNat (outs j % 4294967296) ∧
      regionStatement r ins outs "w" "phi" (regionOutputRow r j) = Fp61.ofNat (outs j / 4294967296 % 4294967296) := by
    intro j
    have := regionStatement_outputCells r hr ins outs j
    simp only [regionOutputCells, List.map, wordHalves, List.cons.injEq, and_true] at this
    exact this
  refine ⟨funext fun i => (dec _ (hin i) _ (hI i)).1, funext fun j => (dec _ (hout j) _ (hO j)).1, ?_⟩
  intro row hrow
  rcases List.mem_append.mp hrow with h | h
  · have hi := List.mem_range.mp h
    exact (dec _ (hin ⟨row, hi⟩) _ (hI ⟨row, hi⟩)).2
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact (dec _ (hout j) _ (hO j)).2


/-- Which primitives can be sent to either descriptor backend. -/
theorem checkedPrim_isWord (op : BOp) (h : op.wordOkB = true) : op.IsWord :=
  (BOp.wordOkB_iff op).mp h

/-- A primitive's output before the public copy gates in `regionGatesBit`. -/
def primOutput (op : BOp) : List Nat × Gs :=
  let t := bConst true (List.replicate (64 * 2) Gate.inp)
  let f := bConst false t.2
  primG ⟨t.1, f.1⟩ op (inputWords 2 0) (inputWords 2 1) f.2

/-- Start with the input pins, allocate the constants, then lower the checked
operation. No wire relation is required of the caller. -/
theorem checkedPrim_bits (op : BOp) (h : op.wordOkB = true) (ins : Fin 2 → Nat) :
    BitsR (regionPinBit ins) (primOutput op).2 (primOutput op).1
      (bitsN 64 (wordBOp op (BitVec.ofNat 64 (ins 0)) (BitVec.ofNat 64 (ins 1))).getLsbD) := by
  let t := bConst true (List.replicate (64 * 2) Gate.inp)
  let f := bConst false t.2
  obtain ⟨st, bt⟩ := bConst_spec (regionPinBit ins) true (List.replicate (64 * 2) Gate.inp)
  obtain ⟨sf, bf⟩ := bConst_spec (regionPinBit ins) false t.2
  have hk : ConstsR (regionPinBit ins) f.2 ⟨t.1, f.1⟩ := ⟨bt.mono sf, bf⟩
  exact (primG_spec hk op (checkedPrim_isWord op h)
    ((inputWords_spec ins 0).mono (st.trans sf)) ((inputWords_spec ins 1).mono (st.trans sf))).2

/-- Read the checked primitive from the bit descriptor's public output rows. -/
theorem checkedPrim_copy (op : BOp) (h : op.wordOkB = true) (ins : Fin 2 → Nat) :
    ∀ i, i < 64 → BitR (regionPinBit ins) (regionGatesBit (.prim op)) ((primOutput op).2.length + i)
      ((wordBOp op (BitVec.ofNat 64 (ins 0)) (BitVec.ofNat 64 (ins 1))).getLsbD i) := by
  have bits := checkedPrim_bits op h ins
  obtain ⟨_, _, hc⟩ := copyG_spec (regionPinBit ins) _ _ _ bits
  have len := ListR.length_eq bits
  rw [bitsN_length] at len
  intro i hi
  have bit := hc i (by rw [len]; exact hi)
  rw [getD_bitsN _ hi] at bit
  exact bit

end Dsig.Compiler.RegionDescriptor
