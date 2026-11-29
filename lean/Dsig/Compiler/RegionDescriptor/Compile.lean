import Dsig.Compiler.RegionDescriptor.Lower
import Dsig.Compiler.RegionDescriptor.Descriptor

/-! # `Dsig.Compiler.RegionDescriptor.Compile` — word regions to a `CanonicalDescriptor`

`compileRegion r` is the descriptor of the gate circuit of `r : Region a b`: `64 * a` public
input rows first (the bits of the input words, least significant first), two constant rows, the
gates of `lowerRegion`, and `64 * b` public output rows last (copies of the output wires).

* `compileRegion_sound`: a satisfying assignment for the statement of `ins` and `outs` forces
  `outs = r.eval ins`.
* `compileRegion_complete`: `regionWitness r ins` satisfies the statement of `ins` and
  `r.eval ins`.

Both are for `IsWord` regions with `regionCost r ≤ 2 ^ 24`, a bound on the row count that is a
plain recursive function of the region; under the same hypotheses `compileRegion_valid` says the
descriptor passes `validateDescriptor`. The statement and the witness are lookups into the
computable lists `publicColumn` and `regionWitnessColumns`. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## Output rows -/

/-- One copy gate per wire. -/
def copyG : List Nat → Gs → Gs
  | [], gs => gs
  | w :: ws, gs => copyG ws (bAnd w w gs).2

theorem copyG_spec (pin : Nat → Bool) : ∀ (ws : List Nat) (bs : List Bool) (gs : Gs),
    BitsR pin gs ws bs →
    Step gs (copyG ws gs) ∧ (copyG ws gs).length = gs.length + ws.length ∧
      ∀ i, i < ws.length → BitR pin (copyG ws gs) (gs.length + i) (bs.getD i false)
  | [], [], gs, _ => ⟨Step.refl gs, rfl, fun i hi => by simp at hi⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | w :: ws, b :: bs, gs, h => by
    obtain ⟨s1, b1⟩ := bAnd_spec pin h.1 h.1
    obtain ⟨s2, l2, b2⟩ := copyG_spec pin ws bs _ (BitsR.mono h.2 s1)
    rw [bAnd_length] at l2 b2
    refine ⟨s1.trans s2, by simp only [copyG, l2, List.length_cons]; omega, fun i hi => ?_⟩
    cases i with
    | zero => exact (b1.mono s2).cast (by simp)
    | succ i =>
      have := b2 i (by simpa using hi)
      simpa [copyG, Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Copy gates for each of `b` words, in order. -/
def copyOut : (b : Nat) → Words b → Gs → Gs
  | 0, _, gs => gs
  | b + 1, ws, gs => copyOut b (fun i => ws i.succ) (copyG (ws 0) gs)

theorem copyOut_spec (pin : Nat → Bool) : ∀ (b : Nat) (ws : Words b) (V : Fin b → BitVec 64) (gs : Gs),
    (∀ j, WordR pin gs (ws j) (V j)) →
    Step gs (copyOut b ws gs) ∧ (copyOut b ws gs).length = gs.length + 64 * b ∧
      ∀ (j : Fin b) (i : Nat), i < 64 →
        BitR pin (copyOut b ws gs) (gs.length + 64 * j.val + i) ((V j).getLsbD i)
  | 0, _, _, gs, _ => ⟨Step.refl gs, rfl, fun j => j.elim0⟩
  | b + 1, ws, V, gs, h => by
    obtain ⟨s1, l1, b1⟩ := copyG_spec pin (ws 0) _ gs (h 0)
    rw [(h 0).length] at l1 b1
    obtain ⟨s2, l2, b2⟩ := copyOut_spec pin b (fun i => ws i.succ) (fun i => V i.succ) _
      (fun j => (h j.succ).mono s1)
    rw [l1] at l2 b2
    refine ⟨s1.trans s2, by simp only [copyOut, l2]; omega, fun j => ?_⟩
    refine Fin.cases (fun i hi => ?_) (fun j i hi => ?_) j
    · have := (b1 i hi).mono s2
      rw [getD_bitsN _ hi] at this
      simpa [copyOut] using this
    · have := b2 j i hi
      simp only [copyOut, Fin.val_succ]
      rw [show gs.length + 64 * (j.val + 1) + i = gs.length + 64 + 64 * j.val + i by omega]
      exact this

/-! ## The circuit of a region -/

/-- Input word `i` is the wires `64 * i, …, 64 * i + 63`. -/
def inputWords (a : Nat) : Words a := fun i => wireWord (fun j => 64 * i.val + j)

/-- `64 * a` input gates, the constants `true` and `false`, the gates of the region, and one
copy gate per output wire. -/
def regionGates {a b : Nat} (r : Region a b) : Gs :=
  let t := bConst true (List.replicate (64 * a) Gate.inp)
  let f := bConst false t.2
  let res := lowerRegion ⟨t.1, f.1⟩ r (inputWords a) f.2
  copyOut b res.1 res.2

def regionCircuit {a b : Nat} (r : Region a b) : Circuit :=
  { gates := regionGates r, nOut := 64 * b }

/-- The descriptor of a region. -/
def compileRegion {a b : Nat} (r : Region a b) : CanonicalDescriptor :=
  circuitDescriptor (regionCircuit r)

/-- A cheap structural bound on the number of gate rows. -/
def regionCost {a b : Nat} (r : Region a b) : Nat := 64 * a + 2 + gateCost r + 64 * b

/-- Bit `w % 64` of word `w / 64`: the bits of a vector of words in row order. -/
def regionPin {n : Nat} (v : Fin n → Nat) : Nat → Bool := fun w =>
  if h : w / 64 < n then (v ⟨w / 64, h⟩).testBit (w % 64) else false

/-- The public column, one entry per row of the table: the bits of `ins` on the first
`64 * a` rows, the bits of `outs` on the last `64 * b` gate rows, and `0` elsewhere. -/
def publicColumn {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) : List Nat :=
  let c := regionCircuit r
  let base := c.gates.length - 64 * b
  (List.range (nRows c)).map fun row =>
    if row < 64 * a then (regionPin ins row).toNat
    else if base ≤ row then (regionPin outs (row - base)).toNat
    else 0

/-- Public column: bits of `ins` on the input rows, bits of `outs` on the output rows. -/
def regionStatement {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) :
    TableAssignment :=
  fun _ _ row => Fp61.ofNat ((publicColumn r ins outs).getD row 0)

/-- The committed columns of the honest witness of a region on the inputs `ins`. -/
def regionWitnessColumns {a b : Nat} (r : Region a b) (ins : Fin a → Nat) : List (String × List Nat) :=
  witnessColumns (regionCircuit r) (regionPin ins)

/-- The honest witness: the entries of `regionWitnessColumns`. -/
def regionWitness {a b : Nat} (r : Region a b) (ins : Fin a → Nat) : TableAssignment :=
  witnessOf (regionCircuit r) (regionPin ins)

/-! ## What the circuit computes -/

theorem regionPin_word {n : Nat} (v : Fin n → Nat) (i : Fin n) (j : Nat) (hj : j < 64) :
    regionPin v (64 * i.val + j) = (v i).testBit j := by
  have h1 : (64 * i.val + j) / 64 = i.val := by omega
  have h2 : (64 * i.val + j) % 64 = j := by omega
  simp only [regionPin, h1, h2, i.isLt, ↓reduceDIte]

theorem replicate_inp_wf (n : Nat) : GatesWF (List.replicate n Gate.inp) := by
  intro r h
  simp [Gate.WFAt]

theorem replicate_inp_bitR (pin : Nat → Bool) (n w : Nat) (hw : w < n) :
    BitR pin (List.replicate n Gate.inp) w (pin w) := by
  have hl : w < (List.replicate n Gate.inp).length := by simpa using hw
  refine ⟨hl, ?_⟩
  unfold bv
  rw [evalGates_getD pin _ w hl]
  simp only [List.getElem_replicate, Gate.val, List.length_take, evalGates_length,
    List.length_replicate]
  rw [Nat.min_eq_left (Nat.le_of_lt hw)]

theorem inputWords_spec {a : Nat} (ins : Fin a → Nat) (i : Fin a) :
    WordR (regionPin ins) (List.replicate (64 * a) Gate.inp) (inputWords a i)
      (BitVec.ofNat 64 (ins i)) := by
  refine wireWord_spec (fun j hj => ?_)
  refine (replicate_inp_bitR (regionPin ins) (64 * a) (64 * i.val + j)
    (by have := i.isLt; omega)).cast ?_
  rw [regionPin_word ins i j hj, BitVec.getLsbD_ofNat]
  simp [hj]

/-- The gate list of a word region: its shape, its size, and the values of its input and
output rows on the inputs `ins`. -/
theorem regionGates_facts {a b : Nat} (r : Region a b) (hr : r.IsWord) (ins : Fin a → Nat)
    (hin : ∀ i, ins i < W64) :
    (∃ e, regionGates r = List.replicate (64 * a) Gate.inp ++ e ∧ ∀ g ∈ e, g ≠ Gate.inp) ∧
    GatesWF (regionGates r) ∧
    (regionGates r).length ≤ regionCost r ∧
    64 * a + 2 + 64 * b ≤ (regionGates r).length ∧
    (∀ w, w < 64 * a → bv (regionPin ins) (regionGates r) w = regionPin ins w) ∧
    (∀ d, d < 64 * b → bv (regionPin ins) (regionGates r) ((regionGates r).length - 64 * b + d) =
      regionPin (r.eval ins) d) ∧
    ∀ j, r.eval ins j < W64 := by
  obtain ⟨st, bt⟩ := bConst_spec (regionPin ins) true (List.replicate (64 * a) Gate.inp)
  obtain ⟨sf, bf⟩ := bConst_spec (regionPin ins) false (bConst true (List.replicate (64 * a) Gate.inp)).2
  have lt := bConst_length true (List.replicate (64 * a) Gate.inp)
  have lf := bConst_length false (bConst true (List.replicate (64 * a) Gate.inp)).2
  have s0 := st.trans sf
  have hk : ConstsR (regionPin ins) (bConst false (bConst true (List.replicate (64 * a) Gate.inp)).2).2
      ⟨(bConst true (List.replicate (64 * a) Gate.inp)).1,
        (bConst false (bConst true (List.replicate (64 * a) Gate.inp)).2).1⟩ := ⟨bt.mono sf, bf⟩
  obtain ⟨s1, w1, v1, l1⟩ := lowerRegion_spec r hr (inputWords a) ins _ hk hin
    (fun i => (inputWords_spec ins i).mono s0)
  obtain ⟨s2, l2, b2⟩ := copyOut_spec (regionPin ins) b _ _ _ w1
  have sAll := s0.trans (s1.trans s2)
  have hlen := Step.length_le s1
  rw [lf, lt, List.length_replicate] at l1 hlen
  have hfin : regionGates r = copyOut b _ _ := rfl
  rw [← hfin] at l2 b2 sAll
  generalize List.length (lowerRegion _ r _ _).2 = L at l1 hlen l2 b2
  refine ⟨sAll.ext, sAll.wf (replicate_inp_wf _), by unfold regionCost; omega, by omega,
    fun w hw => ((replicate_inp_bitR (regionPin ins) (64 * a) w hw).mono sAll).2, fun d hd => ?_, v1⟩
  have hj : d / 64 < b := by omega
  have := (b2 ⟨d / 64, hj⟩ (d % 64) (Nat.mod_lt _ (by decide))).2
  rw [show (regionGates r).length - 64 * b + d = L + 64 * (d / 64) + d % 64 by omega, this,
    BitVec.getLsbD_ofNat]
  simp [regionPin, hj, Nat.mod_lt d (show 0 < 64 by decide)]

/-- The circuit of a word region within the row bound is well formed and fits the table. -/
theorem regionCircuit_wf_fit {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24) :
    GatesWF (regionCircuit r).gates ∧ (regionCircuit r).gates.length ≤ 2 ^ 24 := by
  obtain ⟨_, hwf, hcost, _⟩ := regionGates_facts r hr (fun _ => 0) (fun _ => by decide)
  exact ⟨hwf, Nat.le_trans hcost hfit⟩

/-- The descriptor of a word region within the row bound passes the schema validator. -/
theorem compileRegion_valid {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24) :
    validateDescriptor (compileRegion r) = .ok () := by
  obtain ⟨h1, h2⟩ := regionCircuit_wf_fit r hr hfit
  exact circuitDescriptor_valid (regionCircuit r) h1 h2

/-! ## The statement on input and output rows -/

theorem publicColumn_get {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat)
    (row : Nat) (hrow : row < nRows (regionCircuit r)) :
    regionStatement r ins outs "g" "pub" row =
      Fp61.ofNat (if row < 64 * a then (regionPin ins row).toNat
        else if (regionGates r).length - 64 * b ≤ row then
          (regionPin outs (row - ((regionGates r).length - 64 * b))).toNat
        else 0) := by
  simp only [regionStatement, publicColumn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hrow, Option.map_some, Option.getD_some]
  rfl

theorem inp_row_lt {a : Nat} {gs e : Gs} (hgs : gs = List.replicate (64 * a) Gate.inp ++ e)
    (he : ∀ g ∈ e, g ≠ Gate.inp) {row : Nat} (h : gs[row]? = some Gate.inp) : row < 64 * a := by
  apply Classical.byContradiction
  intro hn
  rw [hgs, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hn)] at h
  exact he _ (List.mem_of_getElem? h) rfl

theorem isPub_out (c : Circuit) (row : Nat) (h1 : row < c.gates.length)
    (h2 : c.gates.length - c.nOut ≤ row) : c.isPub row = true := by
  simp [Circuit.isPub, h1, h2]

theorem isPub_cases (c : Circuit) (row : Nat) (h : c.isPub row = true) :
    row < c.gates.length ∧ (c.gates[row]? = some Gate.inp ∨ c.gates.length - c.nOut ≤ row) := by
  simpa [Circuit.isPub] using h

theorem bit_inj {x y : Bool} (h : bit x = bit y) : x = y := by
  revert h; cases x <;> cases y <;> decide

/-- **Soundness.** On a word region within the row bound, a satisfying assignment for the
statement of the words `ins` and `outs` forces `outs` to be the region's value on `ins`. -/
theorem compileRegion_sound {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64)
    (wit : TableAssignment) (hsat : Sat (compileRegion r) (regionStatement r ins outs) wit) :
    outs = r.eval ins := by
  obtain ⟨⟨e, hgs, he⟩, hwf, hcost, hlen, _, hOut, hlt⟩ := regionGates_facts r hr ins hin
  have hN := length_le_nRows (regionCircuit r)
  have hN' : (regionGates r).length ≤ nRows (regionCircuit r) := hN
  have hpub := circuitDescriptor_sound (regionCircuit r) hwf (Nat.le_trans hcost hfit)
    (regionStatement r ins outs) wit (regionPin ins) (fun row hrow => by
      have h1 := inp_row_lt hgs he hrow
      rw [publicColumn_get r ins outs row (by omega), ite_eq_left h1]; rfl) hsat
  funext j
  apply (ofNat_inj (hout j) (hlt j)).mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd : 64 * j.val + i < 64 * b := by have := j.isLt; omega
  have hrow : (regionGates r).length - 64 * b + (64 * j.val + i) < (regionGates r).length := by omega
  have hp := hpub ((regionGates r).length - 64 * b + (64 * j.val + i))
    (isPub_out (regionCircuit r) _ hrow (by show (regionGates r).length - 64 * b ≤ _; omega))
  rw [publicColumn_get r ins outs _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hp
  have hv : ((regionCircuit r).eval (regionPin ins)).getD
      ((regionGates r).length - 64 * b + (64 * j.val + i)) false =
      regionPin (r.eval ins) (64 * j.val + i) := hOut _ hd
  rw [hv, show (regionGates r).length - 64 * b + (64 * j.val + i) - ((regionGates r).length - 64 * b) =
    64 * j.val + i by omega] at hp
  have := bit_inj hp
  rw [regionPin_word outs j i hi, regionPin_word (r.eval ins) j i hi] at this
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, this]

/-- **Completeness.** On a word region within the row bound, the honest witness satisfies the
statement of the words `ins` and the region's value on them. -/
theorem compileRegion_complete {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) :
    Sat (compileRegion r) (regionStatement r ins (r.eval ins)) (regionWitness r ins) := by
  obtain ⟨⟨e, hgs, he⟩, hwf, hcost, hlen, hIn, hOut, _⟩ := regionGates_facts r hr ins hin
  have hN : (regionGates r).length ≤ nRows (regionCircuit r) := length_le_nRows (regionCircuit r)
  refine circuitDescriptor_complete (regionCircuit r) hwf (Nat.le_trans hcost hfit) _ _ ?_
  intro row hp
  obtain ⟨hrow, hp⟩ := isPub_cases _ _ hp
  have hrow' : row < (regionGates r).length := hrow
  rw [publicColumn_get r ins _ row (by omega)]
  by_cases h1 : row < 64 * a
  · rw [ite_eq_left h1]
    exact congrArg bit (hIn row h1).symm
  · have h2 : (regionGates r).length - 64 * b ≤ row := by
      rcases hp with hp | hp
      · exact absurd (inp_row_lt hgs he hp) h1
      · exact hp
    rw [ite_eq_right h1, ite_eq_left h2]
    have := hOut (row - ((regionGates r).length - 64 * b)) (by omega)
    rw [show (regionGates r).length - 64 * b + (row - ((regionGates r).length - 64 * b)) = row by omega]
      at this
    exact congrArg bit this.symm

/-! ## Teeth -/

/-- A circuit's descriptor without the gate tying public rows to the public column. -/
def noPubGate (c : Circuit) : CanonicalDescriptor :=
  { circuitDescriptor c with
    polyGates := [{ name := "gate_eval", table := "g", expr := evalGateExpr }] }

/-- Without the public-row gate the honest witness satisfies every statement. -/
theorem noPubGate_accepts (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub : TableAssignment) (pin : Nat → Bool) : Sat (noPubGate c) pub (witnessOf c pin) := by
  refine And.intro (fun g hg => ?_) (And.intro (fun p hp => ?_)
    (And.intro (fun b hb => nomatch hb) (fun b hb => nomatch hb)))
  · obtain rfl : g = { name := "gate_eval", table := "g", expr := evalGateExpr } :=
      List.mem_singleton.mp hg
    show polyGateSat (circuitDescriptor c) pub (witnessOf c pin)
      { name := "gate_eval", table := "g", expr := evalGateExpr } = true
    refine (polyGateSat_eval_iff c pub _).mpr (fun r hr => ?_)
    rw [wit_o c pin _ r hr, wit_x c pin _ r hr, wit_y c pin _ r hr]
    exact witness_gate_row c hwf pin r
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact pullX_complete c hwf hfit pub pin
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact pullY_complete c hwf hfit pub pin
      · cases hp

/-- A region's descriptor without the public-row gate is satisfied by the honest witness
whatever the statement. -/
theorem noPubGate_region_accepts {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (hfit : regionCost r ≤ 2 ^ 24) (pub : TableAssignment) (ins : Fin a → Nat) :
    Sat (noPubGate (regionCircuit r)) pub (regionWitness r ins) := by
  obtain ⟨h1, h2⟩ := regionCircuit_wf_fit r hr hfit
  exact noPubGate_accepts (regionCircuit r) h1 h2 pub (regionPin ins)

/-- Two inputs, their conjunction, and one public output row copying it. -/
def andCircuit : Circuit := { gates := [.inp, .inp, .and 0 1, .and 2 2], nOut := 1 }

/-- Public column with both inputs `1` and the given claimed output. -/
def andPub (out : Bool) : TableAssignment := fun _ _ r =>
  if r = 0 ∨ r = 1 then bit true else if r = 3 then bit out else Fp61.ofNat 0

/-- Evaluated in the kernel on a four-row table: with inputs `1, 1` the honest witness is accepted
for the output `1` and rejected for the claimed output `0`, and dropping the public-row gate
accepts the false claim. -/
#tooth tooth_and_wrong_output_rejected :
    checkSatBool (circuitDescriptor andCircuit) (andPub true)
        (witnessOf andCircuit fun _ => true) = true ∧
    checkSatBool (circuitDescriptor andCircuit) (andPub false)
        (witnessOf andCircuit fun _ => true) = false ∧
    checkSatBool (noPubGate andCircuit) (andPub false) (witnessOf andCircuit fun _ => true) = true := by
  decide +kernel

/-- `2 + 3` as a region. -/
def addRegion : Region 2 1 := .prim .add
def addIns : Fin 2 → Nat := fun i => if i.val = 0 then 2 else 3

theorem addIns_lt (i : Fin 2) : addIns i < W64 := by
  unfold addIns; split <;> decide

/-- No witness satisfies the compiled descriptor of `2 + 3` for the claimed output `6`. -/
#tooth tooth_wrong_sum_rejected :
    ∀ wit : TableAssignment,
      ¬ Sat (compileRegion addRegion) (regionStatement addRegion addIns fun _ => 6) wit := by
  intro wit hsat
  have h := congrFun (compileRegion_sound addRegion trivial (by decide) addIns addIns_lt (fun _ => 6)
    (fun _ => (by decide : (6 : Nat) < W64)) wit hsat) ⟨0, by decide⟩
  have h5 : addRegion.eval addIns ⟨0, by decide⟩ = 5 := rfl
  exact absurd (show (6 : Nat) = 5 from h.trans h5) (by decide)

/-- The same false statement is satisfied once the public-row gate is removed. -/
#tooth tooth_wrong_sum_accepted_without_pub_gate :
    Sat (noPubGate (regionCircuit addRegion)) (regionStatement addRegion addIns fun _ => 6)
      (regionWitness addRegion addIns) :=
  noPubGate_region_accepts addRegion trivial (by decide) _ addIns

theorem regionCircuit_const_W64 : regionCircuit (.const W64) = regionCircuit (.const 0) := by
  have h : BitVec.ofNat 64 W64 = BitVec.ofNat 64 0 := by decide
  simp only [regionCircuit, regionGates, lowerRegion, h]

/-- `IsWord` is needed: the constant `2 ^ 64` is not a word region, its descriptor is the
descriptor of the constant `0`, and the statement with the word `0` as output is satisfied
although the region evaluates to `2 ^ 64`. -/
#tooth tooth_nonword_const_breaks_soundness :
    ¬ (Region.const W64).IsWord ∧
    ∃ outs : Fin 1 → Nat, (∀ j, outs j < W64) ∧
      Sat (compileRegion (.const W64)) (regionStatement (.const W64) (fun i => i.elim0) outs)
        (regionWitness (.const 0) fun i => i.elim0) ∧
      outs ≠ (Region.const W64).eval fun i => i.elim0 := by
  refine ⟨fun h => Nat.lt_irrefl _ h, fun _ => 0, fun _ => (by decide : (0 : Nat) < W64), ?_, fun h => ?_⟩
  · have hc := compileRegion_complete (.const 0) (show (0 : Nat) < W64 by decide) (by decide)
      (fun i => i.elim0) (fun i => i.elim0)
    have e1 : compileRegion (.const W64) = compileRegion (.const 0) :=
      congrArg circuitDescriptor regionCircuit_const_W64
    have e2 : regionStatement (.const W64) (fun i : Fin 0 => i.elim0) (fun _ => 0) =
        regionStatement (.const 0) (fun i : Fin 0 => i.elim0) (fun _ => 0) := by
      unfold regionStatement publicColumn
      rw [regionCircuit_const_W64]
    rw [e1, e2]
    exact hc
  · exact absurd (show (0 : Nat) = W64 from congrFun h ⟨0, by decide⟩) (by decide)

end Dsig.Compiler.RegionDescriptor
