import Dsig.Compiler.RegionDescriptor.Circuit
import Dsig.Ir.LogUpBridge

/-! # `Dsig.Compiler.RegionDescriptor.Descriptor` — gate circuits as descriptors

`circuitDescriptor c` is one table `g` with a row per wire. Row `r` commits the wire value `o`
and copies `x`, `y` of its two operands. Preprocessed columns hold the gate: the operand wire
ids `xi`, `yi`, the coefficients of `o + qm·x·y = qc + ql·(x + y) + qa·x·y`, the flag `qg` that
the row is a gate, and the flag `ip` that the row is public. Every coefficient is `0`, `1` or
`2`: `and` is `qa = 1`; `xor` is `ql = 1, qm = 2`; `or` is `ql = 1, qm = 1`; `not x` reads `x` on
both operands and is `qc = 1, qm = 1`. Two LogUp pulls read `(xi, x)` and `(yi, y)` from the pairs
`(idx, o)` of the same table, so an operand copy is the value of the wire it names. A public row
has `o = pub`.

`circuitDescriptor_sound`: a satisfying assignment whose public column holds the input bits
holds the circuit's value on every public row. `circuitDescriptor_complete`: the honest witness
`witnessOf`, read out of the column lists `witnessColumns`, satisfies the descriptor for the
public column of the circuit's values. `circuitDescriptor_valid`: the descriptor passes
`validateDescriptor`. All three are for well-formed circuits of at most `2 ^ 24` gates. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Table size -/

def rowsLogFrom (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if n ≤ 2 ^ k then k else rowsLogFrom n f (k + 1)

/-- The least `k ≥ 1` with `n ≤ 2 ^ k`. -/
def rowsLog (n : Nat) : Nat := rowsLogFrom n n 1

theorem le_two_pow_rowsLogFrom (n : Nat) : ∀ (f k : Nat), n ≤ f + k → n ≤ 2 ^ rowsLogFrom n f k
  | 0, k, h => by
    show n ≤ 2 ^ k
    exact Nat.le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
  | f + 1, k, h => by
    unfold rowsLogFrom
    split
    · assumption
    · exact le_two_pow_rowsLogFrom n f (k + 1) (by omega)

theorem rowsLogFrom_le (n m : Nat) (hm : n ≤ 2 ^ m) : ∀ (f k : Nat), k ≤ m → rowsLogFrom n f k ≤ m
  | 0, _, h => h
  | f + 1, k, h => by
    unfold rowsLogFrom
    split
    · exact h
    · rename_i hn
      have : k ≠ m := fun e => hn (e ▸ hm)
      exact rowsLogFrom_le n m hm f (k + 1) (by omega)

theorem le_rowsLog (n : Nat) : n ≤ 1 <<< rowsLog n := by
  rw [Nat.one_shiftLeft]
  exact le_two_pow_rowsLogFrom n n 1 (by omega)

theorem rowsLog_le (n m : Nat) (hm : n ≤ 2 ^ m) (h1 : 1 ≤ m) : rowsLog n ≤ m :=
  rowsLogFrom_le n m hm n 1 h1

/-! ## The descriptor -/

def bit (b : Bool) : Fp61 := Fp61.ofNat b.toNat

def qgOf : Option Gate → Nat
  | none | some .inp => 0
  | some _ => 1

def qcOf : Option Gate → Nat
  | some (.const b) => b.toNat
  | some (.not _) => 1
  | _ => 0

def qlOf : Option Gate → Nat
  | some (.xor _ _) | some (.or _ _) => 1
  | _ => 0

def qaOf : Option Gate → Nat
  | some (.and _ _) => 1
  | _ => 0

def qmOf : Option Gate → Nat
  | some (.xor _ _) => 2
  | some (.or _ _) | some (.not _) => 1
  | _ => 0

/-- First operand wire of row `r`; the row itself when the gate has none. -/
def xiOf (r : Nat) : Option Gate → Nat
  | some (.and x _) | some (.xor x _) | some (.or x _) | some (.not x) => x
  | _ => r

/-- Second operand wire of row `r`. A `not` gate repeats its operand. -/
def yiOf (r : Nat) : Option Gate → Nat
  | some (.and _ y) | some (.xor _ y) | some (.or _ y) => y
  | some (.not x) => x
  | _ => r

/-- Whether row `r` holding gate `g` is public, in a circuit of `len` gates with `nOut` outputs. -/
def ipOf (len nOut : Nat) (r : Nat) (g : Option Gate) : Nat :=
  (g.isSome && (g == some Gate.inp || decide (len - nOut ≤ r))).toNat

def nRowsBit (c : Circuit) : Nat := 1 <<< rowsLog c.gates.length

def xiAt (c : Circuit) (r : Nat) : Nat := xiOf r c.gates[r]?
def yiAt (c : Circuit) (r : Nat) : Nat := yiOf r c.gates[r]?
def ipAt (c : Circuit) (r : Nat) : Nat := (c.isPub r).toNat

/-- The gate of every row of the table: the circuit's gates, then no gate on the padding. -/
def rowGates (c : Circuit) : List (Option Gate) :=
  c.gates.map some ++ List.replicate (nRowsBit c - c.gates.length) none

/-- A preprocessed column: `f r g` on every row `r` holding gate `g`. -/
def colVals (c : Circuit) (f : Nat → Option Gate → Nat) : List Nat :=
  (rowGates c).zipIdx.map fun p => f p.2 p.1

def gTable (c : Circuit) : EmitTable :=
  { name := "g"
    logRows := rowsLog c.gates.length
    columns := [
      .committed "o", .committed "x", .committed "y", .committed "mx", .committed "my",
      .pubCol "pub",
      .preprocessedIndex "idx",
      .preprocessedValues "qg" (colVals c fun _ g => qgOf g),
      .preprocessedValues "qc" (colVals c fun _ g => qcOf g),
      .preprocessedValues "ql" (colVals c fun _ g => qlOf g),
      .preprocessedValues "qa" (colVals c fun _ g => qaOf g),
      .preprocessedValues "qm" (colVals c fun _ g => qmOf g),
      .preprocessedValues "xi" (colVals c xiOf),
      .preprocessedValues "yi" (colVals c yiOf),
      .preprocessedValues "ip" (colVals c (ipOf c.gates.length c.nOut))
    ] }

/-- `qg · ((o + qm·x·y) − (qc + ql·(x + y) + qa·x·y))`. -/
def evalGateExpr : EmitExpr :=
  .mul [.col "qg", .sub (.add [.col "o", .mul [.col "qm", .col "x", .col "y"]])
    (.add [.col "qc", .mul [.col "ql", .add [.col "x", .col "y"]],
      .mul [.col "qa", .col "x", .col "y"]])]

/-- `ip · (o − pub)`. -/
def pubGateExpr : EmitExpr := .mul [.col "ip", .sub (.col "o") (.col "pub")]

def pullX : EmitLogUpPull :=
  { name := "wire_x", source := "g", target := "g", selector := .const 1, multiplicity := "mx"
    sourceTuple := [.col "xi", .col "x"], targetTuple := [.col "idx", .col "o"] }

def pullY : EmitLogUpPull :=
  { name := "wire_y", source := "g", target := "g", selector := .const 1, multiplicity := "my"
    sourceTuple := [.col "yi", .col "y"], targetTuple := [.col "idx", .col "o"] }

def circuitDescriptor (c : Circuit) : CanonicalDescriptor :=
  { tables := [gTable c]
    polyGates := [
      { name := "gate_eval", table := "g", expr := evalGateExpr },
      { name := "gate_pub", table := "g", expr := pubGateExpr }
    ]
    logupPulls := [pullX, pullY]
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- The public column agrees with the wire values on every public row. -/
def PubMatches (c : Circuit) (pub : TableAssignment) (vals : List Bool) : Prop :=
  ∀ r, c.isPub r = true → pub "g" "pub" r = bit (vals.getD r false)

/-! ## Reading the table -/

theorem length_le_nRowsBit (c : Circuit) : c.gates.length ≤ nRowsBit c := le_rowsLog _

theorem rowGates_length (c : Circuit) : (rowGates c).length = nRowsBit c := by
  have := length_le_nRowsBit c
  simp [rowGates]; omega

theorem rowGates_get (c : Circuit) (r : Nat) (hr : r < nRowsBit c) : (rowGates c)[r]? = some c.gates[r]? := by
  unfold rowGates
  by_cases h : r < c.gates.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp only [List.length_map, List.getElem?_replicate]
    rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]

theorem colVals_length (c : Circuit) (f : Nat → Option Gate → Nat) : (colVals c f).length = nRowsBit c := by
  simp [colVals, rowGates_length]

theorem colVals_get (c : Circuit) (r : Nat) (f : Nat → Option Gate → Nat) (hr : r < nRowsBit c) :
    (colVals c f)[r]?.getD 0 = f r c.gates[r]? := by
  simp [colVals, List.getElem?_zipIdx, rowGates_get c r hr]

theorem colVals_eq_map (c : Circuit) (f : Nat → Option Gate → Nat) :
    colVals c f = (List.range (nRowsBit c)).map fun r => f r c.gates[r]? := by
  apply List.ext_getElem?
  intro r
  by_cases hr : r < nRowsBit c
  · have h := colVals_get c r f hr
    have hl : r < (colVals c f).length := by rw [colVals_length]; exact hr
    rw [List.getElem?_eq_getElem hl] at h ⊢
    simp only [Option.getD_some] at h
    simp [h, hr]
  · rw [List.getElem?_eq_none (by rw [colVals_length]; omega),
      List.getElem?_eq_none (by simp; omega)]

theorem ipOf_eq (c : Circuit) (r : Nat) : ipOf c.gates.length c.nOut r c.gates[r]? = ipAt c r := by
  unfold ipOf ipAt Circuit.isPub
  by_cases h : r < c.gates.length
  · simp [h]
  · simp [h]

section Columns

variable {d : CanonicalDescriptor} (c : Circuit) (pub wit : TableAssignment) (r : Nat)

theorem col_o : evalEmitColAt (d := d) pub wit (gTable c) r "o" = wit "g" "o" r := rfl
theorem col_x : evalEmitColAt (d := d) pub wit (gTable c) r "x" = wit "g" "x" r := rfl
theorem col_y : evalEmitColAt (d := d) pub wit (gTable c) r "y" = wit "g" "y" r := rfl
theorem col_mx : evalEmitColAt (d := d) pub wit (gTable c) r "mx" = wit "g" "mx" r := rfl
theorem col_my : evalEmitColAt (d := d) pub wit (gTable c) r "my" = wit "g" "my" r := rfl
theorem col_pub : evalEmitColAt (d := d) pub wit (gTable c) r "pub" = pub "g" "pub" r := rfl
theorem col_idx : evalEmitColAt (d := d) pub wit (gTable c) r "idx" = Fp61.ofNat r := rfl

theorem col_qg (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qg" = Fp61.ofNat (qgOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun _ g => qgOf g)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qc (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qc" = Fp61.ofNat (qcOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun _ g => qcOf g)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_ql (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "ql" = Fp61.ofNat (qlOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun _ g => qlOf g)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qa (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qa" = Fp61.ofNat (qaOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun _ g => qaOf g)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qm (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qm" = Fp61.ofNat (qmOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun _ g => qmOf g)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_xi (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "xi" = Fp61.ofNat (xiAt c r) := by
  show Fp61.ofNat ((colVals c xiOf)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]; rfl
theorem col_yi (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "yi" = Fp61.ofNat (yiAt c r) := by
  show Fp61.ofNat ((colVals c yiOf)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]; rfl
theorem col_ip (hr : r < nRowsBit c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "ip" = Fp61.ofNat (ipAt c r) := by
  show Fp61.ofNat ((colVals c (ipOf c.gates.length c.nOut))[r]?.getD 0) = _
  rw [colVals_get c r _ hr, ipOf_eq]

end Columns

/-- The product term `qm·x·y` as `evalEmitExpr` computes it inside a sum. -/
def prodTerm (q x y : Fp61) : Fp61 := add (mul q (mul x (mul y one))) zero

/-- The right-hand side `qc + ql·(x + y) + qa·x·y`. -/
def rhsPoly (qc ql qa x y : Fp61) : Fp61 :=
  add qc (add (mul ql (mul (add x (add y zero)) one)) (prodTerm qa x y))

/-- The gate polynomial as `evalEmitExpr` computes it. -/
def gatePoly (qg qc ql qa qm o x y : Fp61) : Fp61 :=
  mul qg (mul (sub (add o (prodTerm qm x y)) (rhsPoly qc ql qa x y)) one)

def pubPoly (ip o p : Fp61) : Fp61 := mul ip (mul (sub o p) one)

theorem evalGateExpr_eval (env : String → Fp61) :
    evalEmitExpr env evalGateExpr =
      gatePoly (env "qg") (env "qc") (env "ql") (env "qa") (env "qm") (env "o") (env "x")
        (env "y") := rfl

theorem pubGateExpr_eval (env : String → Fp61) :
    evalEmitExpr env pubGateExpr = pubPoly (env "ip") (env "o") (env "pub") := rfl

/-! ## Field facts -/

theorem ofNat_zero_eq : Fp61.ofNat 0 = (zero : Fp61) := rfl
theorem ofNat_one_eq : Fp61.ofNat 1 = (one : Fp61) := rfl

/-- The output an active gate forces: `qc + ql·(x + y) + qa·x·y − qm·x·y`. -/
def solve (qc ql qa qm x y : Fp61) : Fp61 := sub (rhsPoly qc ql qa x y) (prodTerm qm x y)

theorem add_eq_iff_eq_sub (o t s : Fp61) : add o t = s ↔ o = sub s t := by
  constructor
  · intro h
    rw [← h, sub_eq_add_neg, add_assoc, add_right_neg, add_zero]
  · intro h
    rw [h]; exact sub_add_cancel s t

theorem gatePoly_active {qc ql qa qm o x y : Fp61}
    (h : gatePoly (Fp61.ofNat 1) qc ql qa qm o x y = Fp61.ofNat 0) :
    o = solve qc ql qa qm x y := by
  unfold gatePoly at h
  rw [ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq] at h
  exact (add_eq_iff_eq_sub _ _ _).mp (eq_of_sub_eq_zero h)

theorem gatePoly_of_eq {qc ql qa qm o x y : Fp61} (h : o = solve qc ql qa qm x y) :
    gatePoly (Fp61.ofNat 1) qc ql qa qm o x y = Fp61.ofNat 0 := by
  unfold gatePoly
  rw [(add_eq_iff_eq_sub _ _ _).mpr h, ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq]
  exact sub_self _

theorem gatePoly_inactive (qc ql qa qm o x y : Fp61) :
    gatePoly (Fp61.ofNat 0) qc ql qa qm o x y = Fp61.ofNat 0 := by
  unfold gatePoly
  rw [ofNat_zero_eq, zero_mul]

theorem pubPoly_active {o p : Fp61} (h : pubPoly (Fp61.ofNat 1) o p = Fp61.ofNat 0) : o = p := by
  unfold pubPoly at h
  rw [ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq] at h
  exact eq_of_sub_eq_zero h

theorem solve_const (b : Bool) (x y : Fp61) :
    solve (Fp61.ofNat b.toNat) (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 0) x y = bit b := by
  unfold solve rhsPoly prodTerm
  simp only [ofNat_zero_eq, zero_mul, add_zero, sub_zero]
  rfl

theorem solve_and (a b : Bool) :
    solve (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 1) (Fp61.ofNat 0) (bit a) (bit b) =
      bit (a && b) := by
  cases a <;> cases b <;> decide

theorem solve_xor (a b : Bool) :
    solve (Fp61.ofNat 0) (Fp61.ofNat 1) (Fp61.ofNat 0) (Fp61.ofNat 2) (bit a) (bit b) =
      bit (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem solve_or (a b : Bool) :
    solve (Fp61.ofNat 0) (Fp61.ofNat 1) (Fp61.ofNat 0) (Fp61.ofNat 1) (bit a) (bit b) =
      bit (a || b) := by
  cases a <;> cases b <;> decide

theorem solve_not (a : Bool) :
    solve (Fp61.ofNat 1) (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 1) (bit a) (bit a) =
      bit (!a) := by
  cases a <;> decide

/-! ## What a satisfying assignment says row by row -/

theorem nRowsBit_lt_p61 (c : Circuit) (hfit : c.gates.length ≤ 2 ^ 24) : nRowsBit c < p61 := by
  have h := rowsLog_le c.gates.length 24 hfit (by decide)
  have h2 : 2 ^ rowsLog c.gates.length ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) h
  have h3 : (2 : Nat) ^ 24 < p61 := by decide
  unfold nRowsBit
  rw [Nat.one_shiftLeft]
  omega

theorem find_gTable (c : Circuit) :
    (circuitDescriptor c).tables.find? (fun t => t.name == "g") = some (gTable c) := rfl

theorem polyGateSat_eval_iff (c : Circuit) (pub wit : TableAssignment) :
    polyGateSat (circuitDescriptor c) pub wit
        { name := "gate_eval", table := "g", expr := evalGateExpr } = true ↔
      ∀ r, r < nRowsBit c →
        gatePoly (Fp61.ofNat (qgOf c.gates[r]?)) (Fp61.ofNat (qcOf c.gates[r]?))
          (Fp61.ofNat (qlOf c.gates[r]?)) (Fp61.ofNat (qaOf c.gates[r]?))
          (Fp61.ofNat (qmOf c.gates[r]?)) (wit "g" "o" r) (wit "g" "x" r) (wit "g" "y" r) =
          Fp61.ofNat 0 := by
  have hdef : polyGateSat (circuitDescriptor c) pub wit
      { name := "gate_eval", table := "g", expr := evalGateExpr } =
      (List.range (nRowsBit c)).all fun r =>
        evalEmitExpr (evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r) evalGateExpr ==
          Fp61.ofNat 0 := rfl
  rw [hdef, List.all_eq_true]
  constructor
  · intro h r hr
    have := beq_iff_eq.mp (h r (List.mem_range.mpr hr))
    rwa [evalGateExpr_eval, col_qg c pub wit r hr, col_qc c pub wit r hr, col_ql c pub wit r hr,
      col_qa c pub wit r hr, col_qm c pub wit r hr, col_o, col_x, col_y] at this
  · intro h r hr
    have hr' := List.mem_range.mp hr
    rw [beq_iff_eq, evalGateExpr_eval, col_qg c pub wit r hr', col_qc c pub wit r hr',
      col_ql c pub wit r hr', col_qa c pub wit r hr', col_qm c pub wit r hr', col_o, col_x, col_y]
    exact h r hr'

theorem polyGateSat_pub_iff (c : Circuit) (pub wit : TableAssignment) :
    polyGateSat (circuitDescriptor c) pub wit
        { name := "gate_pub", table := "g", expr := pubGateExpr } = true ↔
      ∀ r, r < nRowsBit c →
        pubPoly (Fp61.ofNat (ipAt c r)) (wit "g" "o" r) (pub "g" "pub" r) = Fp61.ofNat 0 := by
  have hdef : polyGateSat (circuitDescriptor c) pub wit
      { name := "gate_pub", table := "g", expr := pubGateExpr } =
      (List.range (nRowsBit c)).all fun r =>
        evalEmitExpr (evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r) pubGateExpr ==
          Fp61.ofNat 0 := rfl
  rw [hdef, List.all_eq_true]
  constructor
  · intro h r hr
    have := beq_iff_eq.mp (h r (List.mem_range.mpr hr))
    rwa [pubGateExpr_eval, col_ip c pub wit r hr, col_o, col_pub] at this
  · intro h r hr
    have hr' := List.mem_range.mp hr
    rw [beq_iff_eq, pubGateExpr_eval, col_ip c pub wit r hr', col_o, col_pub]
    exact h r hr'

theorem xiAt_lt (c : Circuit) (hwf : GatesWF c.gates) (r : Nat) (hr : r < nRowsBit c) :
    xiAt c r < nRowsBit c := by
  unfold xiAt
  by_cases h : r < c.gates.length
  · have hw := hwf r h
    rw [List.getElem?_eq_getElem h]
    cases hg : c.gates[r] <;> rw [hg] at hw <;> simp only [xiOf, Gate.WFAt] at hw ⊢ <;> omega
  · rw [List.getElem?_eq_none (by omega)]
    exact hr

theorem yiAt_lt (c : Circuit) (hwf : GatesWF c.gates) (r : Nat) (hr : r < nRowsBit c) :
    yiAt c r < nRowsBit c := by
  unfold yiAt
  by_cases h : r < c.gates.length
  · have hw := hwf r h
    rw [List.getElem?_eq_getElem h]
    cases hg : c.gates[r] <;> rw [hg] at hw <;> simp only [yiOf, Gate.WFAt] at hw ⊢ <;> omega
  · rw [List.getElem?_eq_none (by omega)]
    exact hr

/-- The first pull makes every `x` the value of the wire `xi` names. -/
theorem pullX_row (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub wit : TableAssignment)
    (h : logupPullSat (circuitDescriptor c) pub wit pullX = true) (r : Nat) (hr : r < nRowsBit c) :
    wit "g" "x" r = wit "g" "o" (xiAt c r) := by
  have hN := nRowsBit_lt_p61 c hfit
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (find_gTable c) (find_gTable c)
    (show 1 <<< (gTable c).logRows < p61 from hN) h r hr rfl
  have htup' : [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "o"] =
      [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "xi",
        evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "x"] := htup
  rw [col_idx, col_o, col_xi c pub wit r hr, col_x] at htup'
  simp only [List.cons.injEq, and_true] at htup'
  have hx := xiAt_lt c hwf r hr
  have hj' : j < nRowsBit c := hj
  have e := fp61_ofNat_inj_lt (by omega) (by omega) htup'.1
  rw [← e]
  exact htup'.2.symm

theorem pullY_row (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub wit : TableAssignment)
    (h : logupPullSat (circuitDescriptor c) pub wit pullY = true) (r : Nat) (hr : r < nRowsBit c) :
    wit "g" "y" r = wit "g" "o" (yiAt c r) := by
  have hN := nRowsBit_lt_p61 c hfit
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (find_gTable c) (find_gTable c)
    (show 1 <<< (gTable c).logRows < p61 from hN) h r hr rfl
  have htup' : [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "o"] =
      [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "yi",
        evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "y"] := htup
  rw [col_idx, col_o, col_yi c pub wit r hr, col_y] at htup'
  simp only [List.cons.injEq, and_true] at htup'
  have hy := yiAt_lt c hwf r hr
  have hj' : j < nRowsBit c := hj
  have e := fp61_ofNat_inj_lt (by omega) (by omega) htup'.1
  rw [← e]
  exact htup'.2.symm

theorem ipAt_of_isPub {c : Circuit} {r : Nat} (h : c.isPub r = true) : ipAt c r = 1 := by
  simp [ipAt, h]

theorem isPub_lt {c : Circuit} {r : Nat} (h : c.isPub r = true) : r < c.gates.length := by
  simp only [Circuit.isPub, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem isPub_inp {c : Circuit} {r : Nat} (h : c.gates[r]? = some Gate.inp) : c.isPub r = true := by
  have hr : r < c.gates.length := by
    rcases Nat.lt_or_ge r c.gates.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  have e : c.gates[r] = Gate.inp := by
    rw [List.getElem?_eq_getElem hr] at h
    exact Option.some.inj h
  simp [Circuit.isPub, hr, e]

/-- In a satisfying assignment every wire column entry is the bit the circuit computes. -/
theorem sat_wire_values (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub wit : TableAssignment) (pin : Nat → Bool)
    (hin : ∀ r, c.gates[r]? = some Gate.inp → pub "g" "pub" r = bit (pin r))
    (hsat : Sat (circuitDescriptor c) pub wit) :
    ∀ r, r < c.gates.length → wit "g" "o" r = bit ((c.eval pin).getD r false) := by
  have hGate := (polyGateSat_eval_iff c pub wit).mp (hsat.1 _ List.mem_cons_self)
  have hPub := (polyGateSat_pub_iff c pub wit).mp
    (hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hX := pullX_row c hwf hfit pub wit (hsat.2.1 pullX List.mem_cons_self)
  have hY := pullY_row c hwf hfit pub wit
    (hsat.2.1 pullY (List.mem_cons_of_mem _ List.mem_cons_self))
  have hle := length_le_nRowsBit c
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hrN : r < nRowsBit c := by omega
    have hg := hGate r hrN
    have hx := hX r hrN
    have hy := hY r hrN
    have hw := hwf r hr
    have hval := evalGates_getD pin c.gates r hr
    have hlen : ((evalGates pin c.gates).take r).length = r := by
      rw [List.length_take, evalGates_length]; omega
    have hopt : c.gates[r]? = some c.gates[r] := List.getElem?_eq_getElem hr
    unfold Circuit.eval
    rw [hval]
    unfold xiAt at hx
    unfold yiAt at hy
    rw [hopt] at hg hx hy
    cases hgr : c.gates[r] with
    | inp =>
      rw [hgr] at hopt
      have hp := hPub r hrN
      rw [ipAt_of_isPub (isPub_inp hopt)] at hp
      rw [pubPoly_active hp, hin r hopt]
      simp only [Gate.val, hlen]
    | const b =>
      rw [hgr] at hg
      rw [gatePoly_active hg]
      exact solve_const b _ _
    | and x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact solve_and _ _
    | xor x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact solve_xor _ _
    | or x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact solve_or _ _
    | not x =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw' : x < r := hw
      rw [gatePoly_active hg, hx, hy, ih x hw' (by omega)]
      simp only [Gate.val, take_getD _ hw']
      exact solve_not _

/-- **Soundness.** If the descriptor is satisfied and the public column holds the input bits
`pin` on the input rows, then on every public row it holds the bit the circuit computes. -/
theorem circuitDescriptor_sound (c : Circuit) (hwf : GatesWF c.gates)
    (hfit : c.gates.length ≤ 2 ^ 24) (pub wit : TableAssignment) (pin : Nat → Bool)
    (hin : ∀ r, c.gates[r]? = some Gate.inp → pub "g" "pub" r = bit (pin r))
    (hsat : Sat (circuitDescriptor c) pub wit) :
    PubMatches c pub (c.eval pin) := by
  intro r hp
  have hr := isPub_lt hp
  have hPub := (polyGateSat_pub_iff c pub wit).mp
    (hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h := hPub r (Nat.lt_of_lt_of_le hr (length_le_nRowsBit c))
  rw [ipAt_of_isPub hp] at h
  rw [← pubPoly_active h]
  exact sat_wire_values c hwf hfit pub wit pin hin hsat r hr

/-! ## The honest witness -/

/-- Occurrence counts of the values below `n` in one pass. -/
def tally (n : Nat) (xs : List Nat) : Array Nat :=
  xs.foldl (fun cnt i => cnt.modify i (· + 1)) (Array.replicate n 0)

theorem tally_foldl (xs : List Nat) : ∀ (cnt : Array Nat) (r : Nat), r < cnt.size →
    (xs.foldl (fun cnt i => cnt.modify i (· + 1)) cnt)[r]?.getD 0 = cnt[r]?.getD 0 + xs.count r := by
  induction xs with
  | nil => intro cnt r _; simp
  | cons x xs ih =>
    intro cnt r hr
    rw [List.foldl_cons, ih _ r (by simpa using hr)]
    by_cases h : x = r
    · subst h; simp [hr, Array.getElem_modify]; omega
    · simp [hr, h, Array.getElem_modify]

theorem tally_get (n : Nat) (xs : List Nat) (r : Nat) (hr : r < n) :
    (tally n xs)[r]?.getD 0 = xs.count r := by
  unfold tally
  rw [tally_foldl xs _ r (by simpa using hr)]
  simp [hr]

/-- The committed columns of the honest witness, one entry per row of the table: `o` is the
wire's bit, `x` and `y` are the bits of the wires `xi` and `yi` name, and `mx`, `my` count the
rows that name each wire. -/
def witnessColumns (c : Circuit) (pin : Nat → Bool) : List (String × List Nat) :=
  let vals := evalGatesA pin c.gates
  let xs := colVals c xiOf
  let ys := colVals c yiOf
  let rows := List.range (nRowsBit c)
  let mx := tally (nRowsBit c) xs
  let my := tally (nRowsBit c) ys
  [("o", rows.map fun r => (vals[r]?.getD false).toNat),
   ("x", xs.map fun i => (vals[i]?.getD false).toNat),
   ("y", ys.map fun i => (vals[i]?.getD false).toNat),
   ("mx", rows.map fun r => mx[r]?.getD 0),
   ("my", rows.map fun r => my[r]?.getD 0)]

/-- The honest witness: the entries of `witnessColumns`. -/
def witnessOf (c : Circuit) (pin : Nat → Bool) : TableAssignment := fun _ col r =>
  match (witnessColumns c pin).lookup col with
  | some vals => Fp61.ofNat (vals.getD r 0)
  | none => Fp61.ofNat 0

theorem count_colVals (c : Circuit) (f : Nat → Option Gate → Nat) (r : Nat) :
    (colVals c f).count r = ((List.range (nRowsBit c)).filter fun i => f i c.gates[i]? == r).length := by
  rw [colVals_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

section Witness

variable (c : Circuit) (pin : Nat → Bool) (t : String) (r : Nat)

theorem witnessOf_o : witnessOf c pin t "o" r = Fp61.ofNat (((List.range (nRowsBit c)).map fun r =>
    ((evalGatesA pin c.gates)[r]?.getD false).toNat).getD r 0) := rfl
theorem witnessOf_x : witnessOf c pin t "x" r = Fp61.ofNat (((colVals c xiOf).map fun i =>
    ((evalGatesA pin c.gates)[i]?.getD false).toNat).getD r 0) := rfl
theorem witnessOf_y : witnessOf c pin t "y" r = Fp61.ofNat (((colVals c yiOf).map fun i =>
    ((evalGatesA pin c.gates)[i]?.getD false).toNat).getD r 0) := rfl
theorem witnessOf_mx : witnessOf c pin t "mx" r = Fp61.ofNat (((List.range (nRowsBit c)).map fun r =>
    (tally (nRowsBit c) (colVals c xiOf))[r]?.getD 0).getD r 0) := rfl
theorem witnessOf_my : witnessOf c pin t "my" r = Fp61.ofNat (((List.range (nRowsBit c)).map fun r =>
    (tally (nRowsBit c) (colVals c yiOf))[r]?.getD 0).getD r 0) := rfl

variable (hr : r < nRowsBit c)
include hr

theorem wit_o : witnessOf c pin t "o" r = bit ((c.eval pin).getD r false) := by
  simp [witnessOf_o, hr, bit, List.getD_eq_getElem?_getD, evalGatesA_getD, Circuit.eval]
theorem wit_x : witnessOf c pin t "x" r = bit ((c.eval pin).getD (xiAt c r) false) := by
  simp [witnessOf_x, colVals_eq_map, hr, bit, List.getD_eq_getElem?_getD, xiAt, evalGatesA_getD,
    Circuit.eval]
theorem wit_y : witnessOf c pin t "y" r = bit ((c.eval pin).getD (yiAt c r) false) := by
  simp [witnessOf_y, colVals_eq_map, hr, bit, List.getD_eq_getElem?_getD, yiAt, evalGatesA_getD,
    Circuit.eval]
theorem wit_mx : witnessOf c pin t "mx" r =
    Fp61.ofNat ((List.range (nRowsBit c)).filter fun i => xiAt c i == r).length := by
  have h := count_colVals c xiOf r
  simp [witnessOf_mx, hr, List.getD_eq_getElem?_getD, tally_get _ _ r hr, h, xiAt]
theorem wit_my : witnessOf c pin t "my" r =
    Fp61.ofNat ((List.range (nRowsBit c)).filter fun i => yiAt c i == r).length := by
  have h := count_colVals c yiOf r
  simp [witnessOf_my, hr, List.getD_eq_getElem?_getD, tally_get _ _ r hr, h, yiAt]

end Witness

theorem witness_gate_row (c : Circuit) (hwf : GatesWF c.gates) (pin : Nat → Bool) (r : Nat) :
    gatePoly (Fp61.ofNat (qgOf c.gates[r]?)) (Fp61.ofNat (qcOf c.gates[r]?))
      (Fp61.ofNat (qlOf c.gates[r]?)) (Fp61.ofNat (qaOf c.gates[r]?))
      (Fp61.ofNat (qmOf c.gates[r]?)) (bit ((c.eval pin).getD r false))
      (bit ((c.eval pin).getD (xiAt c r) false)) (bit ((c.eval pin).getD (yiAt c r) false)) =
      Fp61.ofNat 0 := by
  by_cases hr : r < c.gates.length
  · have hw := hwf r hr
    have hval := evalGates_getD pin c.gates r hr
    have hopt : c.gates[r]? = some c.gates[r] := List.getElem?_eq_getElem hr
    unfold Circuit.eval xiAt yiAt
    rw [hval, hopt]
    cases hgr : c.gates[r] with
    | inp => exact gatePoly_inactive _ _ _ _ _ _ _
    | const b => exact gatePoly_of_eq (solve_const b _ _).symm
    | and x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (solve_and _ _).symm
    | xor x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (solve_xor _ _).symm
    | or x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (solve_or _ _).symm
    | not x =>
      rw [hgr] at hw
      have hw1 : x < r := hw
      simp only [Gate.val, take_getD _ hw1, xiOf, yiOf]
      exact gatePoly_of_eq (solve_not _).symm
  · rw [List.getElem?_eq_none (by omega)]
    exact gatePoly_inactive _ _ _ _ _ _ _

theorem witness_pub_row (c : Circuit) (pub : TableAssignment) (pin : Nat → Bool)
    (hpub : PubMatches c pub (c.eval pin)) (r : Nat) :
    pubPoly (Fp61.ofNat (ipAt c r)) (bit ((c.eval pin).getD r false)) (pub "g" "pub" r) =
      Fp61.ofNat 0 := by
  unfold pubPoly ipAt
  cases hp : c.isPub r with
  | true => rw [hpub r hp, sub_self, zero_mul, mul_zero]; rfl
  | false => exact zero_mul _

theorem pullX_complete (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub : TableAssignment) (pin : Nat → Bool) :
    logupPullSat (circuitDescriptor c) pub (witnessOf c pin) pullX = true := by
  have hN := nRowsBit_lt_p61 c hfit
  let rawRows : List (List Fp61) :=
    (List.range (nRowsBit c)).map fun j => [Fp61.ofNat j, bit ((c.eval pin).getD j false)]
  have hlen : rawRows.length = nRowsBit c := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length),
      rawRows[j] = [Fp61.ofNat j, bit ((c.eval pin).getD j false)] := by
    intro j hj; simp [rawRows]
  refine logupPullSat_complete_of_rawRows rawRows (find_gTable c) (find_gTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    simp only [List.cons.injEq, and_true] at h
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) h.1
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "o"] = _
    rw [col_idx, col_o, wit_o c pin _ j (hlen ▸ hj)]
  · intro j hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "mx" = _
    rw [col_mx, wit_mx c pin _ j hj]
    congr 2
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have htup : evalEmitTuple
        (evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i)
        pullX.sourceTuple =
        [Fp61.ofNat (xiAt c i), bit ((c.eval pin).getD (xiAt c i) false)] := by
      show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i "xi",
        evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i "x"] = _
      rw [col_xi c pub _ i hi', col_x, wit_x c pin _ i hi']
    have hsel : (evalEmitExpr
        (evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i)
        pullX.selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, htup, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, List.cons.injEq, and_true]
    constructor
    · intro e; rw [e]; exact ⟨rfl, rfl⟩
    · intro h
      exact fp61_ofNat_inj_lt (by have := xiAt_lt c hwf i hi'; omega)
        (by have : j < nRowsBit c := hj; omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "xi",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "x"] ∈ rawRows
    rw [col_xi c pub _ r hr, col_x, wit_x c pin _ r hr]
    exact List.mem_map.mpr ⟨xiAt c r, List.mem_range.mpr (xiAt_lt c hwf r hr), rfl⟩

theorem pullY_complete (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub : TableAssignment) (pin : Nat → Bool) :
    logupPullSat (circuitDescriptor c) pub (witnessOf c pin) pullY = true := by
  have hN := nRowsBit_lt_p61 c hfit
  let rawRows : List (List Fp61) :=
    (List.range (nRowsBit c)).map fun j => [Fp61.ofNat j, bit ((c.eval pin).getD j false)]
  have hlen : rawRows.length = nRowsBit c := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length),
      rawRows[j] = [Fp61.ofNat j, bit ((c.eval pin).getD j false)] := by
    intro j hj; simp [rawRows]
  refine logupPullSat_complete_of_rawRows rawRows (find_gTable c) (find_gTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    simp only [List.cons.injEq, and_true] at h
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) h.1
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "o"] = _
    rw [col_idx, col_o, wit_o c pin _ j (hlen ▸ hj)]
  · intro j hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "my" = _
    rw [col_my, wit_my c pin _ j hj]
    congr 2
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have htup : evalEmitTuple
        (evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i)
        pullY.sourceTuple =
        [Fp61.ofNat (yiAt c i), bit ((c.eval pin).getD (yiAt c i) false)] := by
      show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i "yi",
        evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i "y"] = _
      rw [col_yi c pub _ i hi', col_y, wit_y c pin _ i hi']
    have hsel : (evalEmitExpr
        (evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) i)
        pullY.selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, htup, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, List.cons.injEq, and_true]
    constructor
    · intro e; rw [e]; exact ⟨rfl, rfl⟩
    · intro h
      exact fp61_ofNat_inj_lt (by have := yiAt_lt c hwf i hi'; omega)
        (by have : j < nRowsBit c := hj; omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "yi",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "y"] ∈ rawRows
    rw [col_yi c pub _ r hr, col_y, wit_y c pin _ r hr]
    exact List.mem_map.mpr ⟨yiAt c r, List.mem_range.mpr (yiAt_lt c hwf r hr), rfl⟩

/-- **Completeness.** When the public column holds the circuit's values on the public rows, the
honest witness satisfies the descriptor. -/
theorem circuitDescriptor_complete (c : Circuit) (hwf : GatesWF c.gates)
    (hfit : c.gates.length ≤ 2 ^ 24) (pub : TableAssignment) (pin : Nat → Bool)
    (hpub : PubMatches c pub (c.eval pin)) :
    Sat (circuitDescriptor c) pub (witnessOf c pin) := by
  have hnoBus : ∀ b ∈ (circuitDescriptor c).linmemBuses,
      linmemBusSat (circuitDescriptor c) pub (witnessOf c pin) b = true := by
    intro b hb; cases hb
  have hnoBound : ∀ bb ∈ (circuitDescriptor c).beforeBounds,
      beforeBoundSat (circuitDescriptor c) pub (witnessOf c pin) bb = true := by
    intro bb hb; cases hb
  refine And.intro (fun g hg => ?_) (And.intro (fun p hp => ?_) (And.intro hnoBus hnoBound))
  · rcases List.mem_cons.mp hg with rfl | hg
    · refine (polyGateSat_eval_iff c pub _).mpr (fun r hr => ?_)
      rw [wit_o c pin _ r hr, wit_x c pin _ r hr, wit_y c pin _ r hr]
      exact witness_gate_row c hwf pin r
    · rcases List.mem_cons.mp hg with rfl | hg
      · refine (polyGateSat_pub_iff c pub _).mpr (fun r hr => ?_)
        rw [wit_o c pin _ r hr]
        exact witness_pub_row c pub pin hpub r
      · cases hg
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact pullX_complete c hwf hfit pub pin
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact pullY_complete c hwf hfit pub pin
      · cases hp

/-! ## The descriptor passes the schema validator -/

theorem le_rowsLogFrom (n : Nat) : ∀ (f k : Nat), k ≤ rowsLogFrom n f k
  | 0, k => Nat.le_refl k
  | f + 1, k => by
    unfold rowsLogFrom
    split
    · exact Nat.le_refl k
    · exact Nat.le_trans (Nat.le_succ k) (le_rowsLogFrom n f (k + 1))

theorem one_le_rowsLog (n : Nat) : 1 ≤ rowsLog n := le_rowsLogFrom n n 1

theorem colVals_lt (c : Circuit) (f : Nat → Option Gate → Nat) (B : Nat)
    (h : ∀ r, r < nRowsBit c → f r c.gates[r]? < B) : ∀ x ∈ colVals c f, x < B := by
  intro x hx
  rw [colVals_eq_map] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact h r (List.mem_range.mp hr)

theorem qgOf_lt (g : Option Gate) : qgOf g < p61 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [qgOf] <;> decide
theorem qlOf_lt (g : Option Gate) : qlOf g < p61 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [qlOf] <;> decide
theorem qaOf_lt (g : Option Gate) : qaOf g < p61 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [qaOf] <;> decide
theorem qmOf_lt (g : Option Gate) : qmOf g < p61 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [qmOf] <;> decide
theorem qcOf_lt (g : Option Gate) : qcOf g < p61 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [qcOf] <;> first | decide | (rename_i b; cases b <;> decide)
theorem ipOf_lt (len nOut r : Nat) (g : Option Gate) : ipOf len nOut r g < p61 := by
  unfold ipOf
  generalize (g.isSome && (g == some Gate.inp || decide (len - nOut ≤ r))) = b
  cases b <;> decide

section
variable (c : Circuit)
theorem gate_eval_valid : exprValidOn (gTable c) evalGateExpr = true := rfl
theorem gate_pub_valid : exprValidOn (gTable c) pubGateExpr = true := rfl
theorem gate_eval_degree : exprDegree evalGateExpr = 4 := rfl
theorem gate_pub_degree : exprDegree pubGateExpr = 2 := rfl
theorem findTable_g : findTable (circuitDescriptor c) "g" = some (gTable c) := rfl
theorem sel_valid : affineValidOn (gTable c) (.const 1) = true := rfl
theorem sel_unit : isUnitNumerator (circuitDescriptor c) (gTable c) (.const 1) = true := rfl
theorem mx_col : (findColumn (gTable c) "mx").isSome = true := rfl
theorem my_col : (findColumn (gTable c) "my").isSome = true := rfl
theorem tup_xi : tupleValidOn (gTable c) [.col "xi", .col "x"] = true := rfl
theorem tup_yi : tupleValidOn (gTable c) [.col "yi", .col "y"] = true := rfl
theorem tup_idx : tupleValidOn (gTable c) [.col "idx", .col "o"] = true := rfl
theorem cd_tables : (circuitDescriptor c).tables = [gTable c] := rfl
theorem cd_polyGates : (circuitDescriptor c).polyGates = [
      { name := "gate_eval", table := "g", expr := evalGateExpr },
      { name := "gate_pub", table := "g", expr := pubGateExpr }] := rfl
theorem cd_pulls : (circuitDescriptor c).logupPulls = [pullX, pullY] := rfl
theorem cd_buses : (circuitDescriptor c).linmemBuses = [] := rfl
theorem cd_bounds : (circuitDescriptor c).beforeBounds = [] := rfl
theorem cd_keccak : (circuitDescriptor c).keccakCalls = [] := rfl
theorem gTable_name : (gTable c).name = "g" := rfl
theorem gTable_logRows : (gTable c).logRows = rowsLog c.gates.length := rfl
theorem gTable_columns : (gTable c).columns = [
      .committed "o", .committed "x", .committed "y", .committed "mx", .committed "my",
      .pubCol "pub",
      .preprocessedIndex "idx",
      .preprocessedValues "qg" (colVals c fun _ g => qgOf g),
      .preprocessedValues "qc" (colVals c fun _ g => qcOf g),
      .preprocessedValues "ql" (colVals c fun _ g => qlOf g),
      .preprocessedValues "qa" (colVals c fun _ g => qaOf g),
      .preprocessedValues "qm" (colVals c fun _ g => qmOf g),
      .preprocessedValues "xi" (colVals c xiOf),
      .preprocessedValues "yi" (colVals c yiOf),
      .preprocessedValues "ip" (colVals c (ipOf c.gates.length c.nOut))] := rfl
end


/-- The descriptor of a well-formed circuit of at most `2 ^ 24` gates passes `validateDescriptor`. -/
theorem circuitDescriptor_valid (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) :
    validateDescriptor (circuitDescriptor c) = .ok () := by
  have h1 := one_le_rowsLog c.gates.length
  have h2 := rowsLog_le c.gates.length 24 hfit (by decide)
  have hN := nRowsBit_lt_p61 c hfit
  have hlen : ∀ f, (colVals c f).length = 1 <<< rowsLog c.gates.length := colVals_length c
  have v1 := eq_true (colVals_lt c (fun _ g => qgOf g) p61 (fun _ _ => qgOf_lt _))
  have v2 := eq_true (colVals_lt c (fun _ g => qcOf g) p61 (fun _ _ => qcOf_lt _))
  have v3 := eq_true (colVals_lt c (fun _ g => qlOf g) p61 (fun _ _ => qlOf_lt _))
  have v4 := eq_true (colVals_lt c (fun _ g => qaOf g) p61 (fun _ _ => qaOf_lt _))
  have v5 := eq_true (colVals_lt c (fun _ g => qmOf g) p61 (fun _ _ => qmOf_lt _))
  have v6 := eq_true (colVals_lt c xiOf p61 (fun r hr => Nat.lt_trans (xiAt_lt c hwf r hr) hN))
  have v7 := eq_true (colVals_lt c yiOf p61 (fun r hr => Nat.lt_trans (yiAt_lt c hwf r hr) hN))
  have v8 := eq_true (colVals_lt c (ipOf c.gates.length c.nOut) p61 (fun _ _ => ipOf_lt _ _ _ _))
  simp +decide [validateDescriptor, validateTable, cd_tables, cd_polyGates, cd_pulls, cd_buses, cd_bounds,
    cd_keccak, gTable_name, gTable_logRows, gTable_columns, EmitColumn.name, h1, h2, hlen, v1, v2, v3, v4, v5,
    v6, v7, v8, findTable_g, gate_eval_valid, gate_pub_valid, sel_valid, sel_unit, mx_col, my_col,
    tup_xi, tup_yi, tup_idx, pullX, pullY]
  rfl

end Dsig.Compiler.RegionDescriptor
