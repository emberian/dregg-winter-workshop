import PanZk.Compile.Dsig
import PanZk.Compile.Circuit

/-! # Gate circuits as dsig descriptors

`circuitDescriptor c` is one table `g` with a row per wire. Row `r` commits the wire value `o`
and copies `x`, `y` of its two operands. Preprocessed columns hold the gate: the operand wire
ids `xi`, `yi`, the coefficients of `o = qc + qx·x + qy·y + qxy·x·y`, the flag `qg` that the row
is a gate, and the flag `ip` that the row is public. Two LogUp pulls read `(xi, x)` and
`(yi, y)` from the pairs `(idx, o)` of the same table, so an operand copy is the value of the
wire it names. A public row has `o = pub`.

`circuitDescriptor_sound`: a satisfying assignment whose public column holds the input bits
holds the circuit's value on every public row. `circuitDescriptor_complete`: the honest witness
`witnessOf` satisfies the descriptor for the public column of the circuit's values. -/

namespace PanZk.Compile

open Dsig.Piop
open Dsig.Ir
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Wire values as a list -/

theorem evalGates_append (pin : Nat → Bool) (a b : List Gate) :
    evalGates pin (a ++ b) =
      b.foldl (fun acc g => acc ++ [g.val pin acc]) (evalGates pin a) := by
  simp [evalGates, List.foldl_append]

theorem foldl_gate_prefix (pin : Nat → Bool) : ∀ (gs : List Gate) (acc : List Bool),
    ∃ ext, gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
    obtain ⟨ext, h⟩ := foldl_gate_prefix pin gs (acc ++ [g.val pin acc])
    exact ⟨g.val pin acc :: ext, by simp [List.foldl_cons, h]⟩

theorem evalGates_take (pin : Nat → Bool) (gs : List Gate) (r : Nat) (h : r ≤ gs.length) :
    (evalGates pin gs).take r = evalGates pin (gs.take r) := by
  obtain ⟨ext, he⟩ := foldl_gate_prefix pin (gs.drop r) (evalGates pin (gs.take r))
  have hsplit : evalGates pin gs = evalGates pin (gs.take r) ++ ext := by
    rw [← he, ← evalGates_append, List.take_append_drop]
  have hlen : (evalGates pin (gs.take r)).length = r := by
    rw [evalGates_length, List.length_take]; omega
  rw [hsplit, List.take_left' hlen]

/-- Wire `r` is the value of gate `r` on the wires before it. -/
theorem evalGates_getD (pin : Nat → Bool) (gs : List Gate) (r : Nat) (h : r < gs.length) :
    (evalGates pin gs).getD r false = (gs[r]).val pin ((evalGates pin gs).take r) := by
  have h1 := evalGates_take pin gs (r + 1) (by omega)
  have h2 := evalGates_take pin gs r (by omega)
  have hsucc : gs.take (r + 1) = gs.take r ++ [gs[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [hsucc, evalGates_append_singleton, ← h2] at h1
  have hlen : ((evalGates pin gs).take r).length = r := by
    rw [List.length_take, evalGates_length]; omega
  have hget : ((evalGates pin gs).take (r + 1))[r]? =
      some ((gs[r]).val pin ((evalGates pin gs).take r)) := by
    rw [h1, List.getElem?_append_right (by omega), hlen]; simp
  rw [List.getElem?_take_of_lt (by omega)] at hget
  simp [List.getD_eq_getElem?_getD, hget]

theorem take_getD (vals : List Bool) {x r : Nat} (h : x < r) :
    (vals.take r).getD x false = vals.getD x false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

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

def qxOf : Option Gate → Nat
  | some (.xor _ _) | some (.or _ _) => 1
  | some (.not _) => p61 - 1
  | _ => 0

def qyOf : Option Gate → Nat
  | some (.xor _ _) | some (.or _ _) => 1
  | _ => 0

def qxyOf : Option Gate → Nat
  | some (.and _ _) => 1
  | some (.xor _ _) => p61 - 2
  | some (.or _ _) => p61 - 1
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

def nRows (c : Circuit) : Nat := 1 <<< rowsLog c.gates.length

def xiAt (c : Circuit) (r : Nat) : Nat := xiOf r c.gates[r]?
def yiAt (c : Circuit) (r : Nat) : Nat := yiOf r c.gates[r]?
def ipAt (c : Circuit) (r : Nat) : Nat := (c.isPub r).toNat

/-- A preprocessed column: `f r` on every row. -/
def colVals (c : Circuit) (f : Nat → Nat) : List Nat := (List.range (nRows c)).map f

def gTable (c : Circuit) : EmitTable :=
  { name := "g"
    logRows := rowsLog c.gates.length
    columns := [
      .committed "o", .committed "x", .committed "y", .committed "mx", .committed "my",
      .pubCol "pub",
      .preprocessedIndex "idx",
      .preprocessedValues "qg" (colVals c fun r => qgOf c.gates[r]?),
      .preprocessedValues "qc" (colVals c fun r => qcOf c.gates[r]?),
      .preprocessedValues "qx" (colVals c fun r => qxOf c.gates[r]?),
      .preprocessedValues "qy" (colVals c fun r => qyOf c.gates[r]?),
      .preprocessedValues "qxy" (colVals c fun r => qxyOf c.gates[r]?),
      .preprocessedValues "xi" (colVals c (xiAt c)),
      .preprocessedValues "yi" (colVals c (yiAt c)),
      .preprocessedValues "ip" (colVals c (ipAt c))
    ] }

/-- `qg · (o − (qc + qx·x + qy·y + qxy·x·y))`. -/
def evalGateExpr : EmitExpr :=
  .mul [.col "qg", .sub (.col "o")
    (.add [.col "qc", .mul [.col "qx", .col "x"], .mul [.col "qy", .col "y"],
      .mul [.col "qxy", .col "x", .col "y"]])]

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

section Columns

variable {d : CanonicalDescriptor} (c : Circuit) (pub wit : TableAssignment) (r : Nat)

theorem col_o : evalEmitColAt (d := d) pub wit (gTable c) r "o" = wit "g" "o" r := rfl
theorem col_x : evalEmitColAt (d := d) pub wit (gTable c) r "x" = wit "g" "x" r := rfl
theorem col_y : evalEmitColAt (d := d) pub wit (gTable c) r "y" = wit "g" "y" r := rfl
theorem col_mx : evalEmitColAt (d := d) pub wit (gTable c) r "mx" = wit "g" "mx" r := rfl
theorem col_my : evalEmitColAt (d := d) pub wit (gTable c) r "my" = wit "g" "my" r := rfl
theorem col_pub : evalEmitColAt (d := d) pub wit (gTable c) r "pub" = pub "g" "pub" r := rfl
theorem col_idx : evalEmitColAt (d := d) pub wit (gTable c) r "idx" = Fp61.ofNat r := rfl

theorem colVals_get (f : Nat → Nat) (hr : r < nRows c) : (colVals c f)[r]?.getD 0 = f r := by
  simp [colVals, List.getElem?_range hr]

theorem col_qg (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qg" = Fp61.ofNat (qgOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun r => qgOf c.gates[r]?)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qc (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qc" = Fp61.ofNat (qcOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun r => qcOf c.gates[r]?)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qx (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qx" = Fp61.ofNat (qxOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun r => qxOf c.gates[r]?)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qy (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qy" = Fp61.ofNat (qyOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun r => qyOf c.gates[r]?)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_qxy (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "qxy" = Fp61.ofNat (qxyOf c.gates[r]?) := by
  show Fp61.ofNat ((colVals c fun r => qxyOf c.gates[r]?)[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_xi (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "xi" = Fp61.ofNat (xiAt c r) := by
  show Fp61.ofNat ((colVals c (xiAt c))[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_yi (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "yi" = Fp61.ofNat (yiAt c r) := by
  show Fp61.ofNat ((colVals c (yiAt c))[r]?.getD 0) = _
  rw [colVals_get c r _ hr]
theorem col_ip (hr : r < nRows c) :
    evalEmitColAt (d := d) pub wit (gTable c) r "ip" = Fp61.ofNat (ipAt c r) := by
  show Fp61.ofNat ((colVals c (ipAt c))[r]?.getD 0) = _
  rw [colVals_get c r _ hr]

end Columns

/-- The gate polynomial as `evalEmitExpr` computes it. -/
def gatePoly (qg qc qx qy qxy o x y : Fp61) : Fp61 :=
  mul qg (mul (sub o (add qc (add (mul qx (mul x one)) (add (mul qy (mul y one))
    (add (mul qxy (mul x (mul y one))) zero))))) one)

def pubPoly (ip o p : Fp61) : Fp61 := mul ip (mul (sub o p) one)

theorem evalGateExpr_eval (env : String → Fp61) :
    evalEmitExpr env evalGateExpr =
      gatePoly (env "qg") (env "qc") (env "qx") (env "qy") (env "qxy") (env "o") (env "x")
        (env "y") := rfl

theorem pubGateExpr_eval (env : String → Fp61) :
    evalEmitExpr env pubGateExpr = pubPoly (env "ip") (env "o") (env "pub") := rfl

/-! ## Field facts -/

theorem ofNat_zero_eq : Fp61.ofNat 0 = (zero : Fp61) := rfl
theorem ofNat_one_eq : Fp61.ofNat 1 = (one : Fp61) := rfl

/-- The right-hand side of an active gate. -/
def rhsPoly (qc qx qy qxy x y : Fp61) : Fp61 :=
  add qc (add (mul qx (mul x one)) (add (mul qy (mul y one)) (add (mul qxy (mul x (mul y one))) zero)))

theorem gatePoly_active {qc qx qy qxy o x y : Fp61}
    (h : gatePoly (Fp61.ofNat 1) qc qx qy qxy o x y = Fp61.ofNat 0) :
    o = rhsPoly qc qx qy qxy x y := by
  unfold gatePoly at h
  rw [ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq] at h
  exact eq_of_sub_eq_zero h

theorem gatePoly_of_eq {qc qx qy qxy o x y : Fp61} (h : o = rhsPoly qc qx qy qxy x y) :
    gatePoly (Fp61.ofNat 1) qc qx qy qxy o x y = Fp61.ofNat 0 := by
  unfold gatePoly
  rw [h, ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq]
  exact sub_self _

theorem gatePoly_inactive (qc qx qy qxy o x y : Fp61) :
    gatePoly (Fp61.ofNat 0) qc qx qy qxy o x y = Fp61.ofNat 0 := by
  unfold gatePoly
  rw [ofNat_zero_eq, zero_mul]

theorem pubPoly_active {o p : Fp61} (h : pubPoly (Fp61.ofNat 1) o p = Fp61.ofNat 0) : o = p := by
  unfold pubPoly at h
  rw [ofNat_one_eq, one_mul, mul_one, ofNat_zero_eq] at h
  exact eq_of_sub_eq_zero h

theorem rhs_const (b : Bool) (x y : Fp61) :
    rhsPoly (Fp61.ofNat b.toNat) (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 0) x y = bit b := by
  unfold rhsPoly
  simp only [ofNat_zero_eq, zero_mul, add_zero]
  rfl

theorem rhs_and (a b : Bool) :
    rhsPoly (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 0) (Fp61.ofNat 1) (bit a) (bit b) =
      bit (a && b) := by
  cases a <;> cases b <;> decide

theorem rhs_xor (a b : Bool) :
    rhsPoly (Fp61.ofNat 0) (Fp61.ofNat 1) (Fp61.ofNat 1) (Fp61.ofNat (p61 - 2)) (bit a) (bit b) =
      bit (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem rhs_or (a b : Bool) :
    rhsPoly (Fp61.ofNat 0) (Fp61.ofNat 1) (Fp61.ofNat 1) (Fp61.ofNat (p61 - 1)) (bit a) (bit b) =
      bit (a || b) := by
  cases a <;> cases b <;> decide

theorem rhs_not (a : Bool) :
    rhsPoly (Fp61.ofNat 1) (Fp61.ofNat (p61 - 1)) (Fp61.ofNat 0) (Fp61.ofNat 0) (bit a) (bit a) =
      bit (!a) := by
  cases a <;> decide

/-! ## What a satisfying assignment says row by row -/

theorem nRows_lt_p61 (c : Circuit) (hfit : c.gates.length ≤ 2 ^ 24) : nRows c < p61 := by
  have h := rowsLog_le c.gates.length 24 hfit (by decide)
  have h2 : 2 ^ rowsLog c.gates.length ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) h
  have h3 : (2 : Nat) ^ 24 < p61 := by decide
  unfold nRows
  rw [Nat.one_shiftLeft]
  omega

theorem length_le_nRows (c : Circuit) : c.gates.length ≤ nRows c := le_rowsLog _

theorem find_gTable (c : Circuit) :
    (circuitDescriptor c).tables.find? (fun t => t.name == "g") = some (gTable c) := rfl

theorem polyGateSat_eval_iff (c : Circuit) (pub wit : TableAssignment) :
    polyGateSat (circuitDescriptor c) pub wit
        { name := "gate_eval", table := "g", expr := evalGateExpr } = true ↔
      ∀ r, r < nRows c →
        gatePoly (Fp61.ofNat (qgOf c.gates[r]?)) (Fp61.ofNat (qcOf c.gates[r]?))
          (Fp61.ofNat (qxOf c.gates[r]?)) (Fp61.ofNat (qyOf c.gates[r]?))
          (Fp61.ofNat (qxyOf c.gates[r]?)) (wit "g" "o" r) (wit "g" "x" r) (wit "g" "y" r) =
          Fp61.ofNat 0 := by
  have hdef : polyGateSat (circuitDescriptor c) pub wit
      { name := "gate_eval", table := "g", expr := evalGateExpr } =
      (List.range (nRows c)).all fun r =>
        evalEmitExpr (evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r) evalGateExpr ==
          Fp61.ofNat 0 := rfl
  rw [hdef, List.all_eq_true]
  constructor
  · intro h r hr
    have := beq_iff_eq.mp (h r (List.mem_range.mpr hr))
    rwa [evalGateExpr_eval, col_qg c pub wit r hr, col_qc c pub wit r hr, col_qx c pub wit r hr,
      col_qy c pub wit r hr, col_qxy c pub wit r hr, col_o, col_x, col_y] at this
  · intro h r hr
    have hr' := List.mem_range.mp hr
    rw [beq_iff_eq, evalGateExpr_eval, col_qg c pub wit r hr', col_qc c pub wit r hr',
      col_qx c pub wit r hr', col_qy c pub wit r hr', col_qxy c pub wit r hr', col_o, col_x, col_y]
    exact h r hr'

theorem polyGateSat_pub_iff (c : Circuit) (pub wit : TableAssignment) :
    polyGateSat (circuitDescriptor c) pub wit
        { name := "gate_pub", table := "g", expr := pubGateExpr } = true ↔
      ∀ r, r < nRows c →
        pubPoly (Fp61.ofNat (ipAt c r)) (wit "g" "o" r) (pub "g" "pub" r) = Fp61.ofNat 0 := by
  have hdef : polyGateSat (circuitDescriptor c) pub wit
      { name := "gate_pub", table := "g", expr := pubGateExpr } =
      (List.range (nRows c)).all fun r =>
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

theorem xiAt_lt (c : Circuit) (hwf : GatesWF c.gates) (r : Nat) (hr : r < nRows c) :
    xiAt c r < nRows c := by
  unfold xiAt
  by_cases h : r < c.gates.length
  · have hw := hwf r h
    rw [List.getElem?_eq_getElem h]
    cases hg : c.gates[r] <;> rw [hg] at hw <;> simp only [xiOf, Gate.WFAt] at hw ⊢ <;> omega
  · rw [List.getElem?_eq_none (by omega)]
    exact hr

theorem yiAt_lt (c : Circuit) (hwf : GatesWF c.gates) (r : Nat) (hr : r < nRows c) :
    yiAt c r < nRows c := by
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
    (h : logupPullSat (circuitDescriptor c) pub wit pullX = true) (r : Nat) (hr : r < nRows c) :
    wit "g" "x" r = wit "g" "o" (xiAt c r) := by
  have hN := nRows_lt_p61 c hfit
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (find_gTable c) (find_gTable c)
    (show 1 <<< (gTable c).logRows < p61 from hN) h r hr rfl
  have htup' : [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "o"] =
      [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "xi",
        evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "x"] := htup
  rw [col_idx, col_o, col_xi c pub wit r hr, col_x] at htup'
  simp only [List.cons.injEq, and_true] at htup'
  have hx := xiAt_lt c hwf r hr
  have hj' : j < nRows c := hj
  have e := fp61_ofNat_inj_lt (by omega) (by omega) htup'.1
  rw [← e]
  exact htup'.2.symm

theorem pullY_row (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub wit : TableAssignment)
    (h : logupPullSat (circuitDescriptor c) pub wit pullY = true) (r : Nat) (hr : r < nRows c) :
    wit "g" "y" r = wit "g" "o" (yiAt c r) := by
  have hN := nRows_lt_p61 c hfit
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (find_gTable c) (find_gTable c)
    (show 1 <<< (gTable c).logRows < p61 from hN) h r hr rfl
  have htup' : [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "idx",
      evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) j "o"] =
      [evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "yi",
        evalEmitColAt (d := circuitDescriptor c) pub wit (gTable c) r "y"] := htup
  rw [col_idx, col_o, col_yi c pub wit r hr, col_y] at htup'
  simp only [List.cons.injEq, and_true] at htup'
  have hy := yiAt_lt c hwf r hr
  have hj' : j < nRows c := hj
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
  have hle := length_le_nRows c
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hrN : r < nRows c := by omega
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
      exact rhs_const b _ _
    | and x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact rhs_and _ _
    | xor x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact rhs_xor _ _
    | or x y =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      rw [gatePoly_active hg, hx, hy, ih x hw1 (by omega), ih y hw2 (by omega)]
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2]
      exact rhs_or _ _
    | not x =>
      rw [hgr] at hg hx hy hw
      simp only [xiOf, yiOf] at hx hy
      have hw' : x < r := hw
      rw [gatePoly_active hg, hx, hy, ih x hw' (by omega)]
      simp only [Gate.val, take_getD _ hw']
      exact rhs_not _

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
  have h := hPub r (Nat.lt_of_lt_of_le hr (length_le_nRows c))
  rw [ipAt_of_isPub hp] at h
  rw [← pubPoly_active h]
  exact sat_wire_values c hwf hfit pub wit pin hin hsat r hr

/-! ## The honest witness -/

/-- The honest witness: `o` is the wire's bit, `x` and `y` are the bits of the wires `xi` and
`yi` name, and `mx`, `my` count the rows that name each wire. -/
def witnessOf (c : Circuit) (pin : Nat → Bool) : TableAssignment := fun _ col r =>
  if col = "o" then bit ((c.eval pin).getD r false)
  else if col = "x" then bit ((c.eval pin).getD (xiAt c r) false)
  else if col = "y" then bit ((c.eval pin).getD (yiAt c r) false)
  else if col = "mx" then
    Fp61.ofNat ((List.range (nRows c)).filter fun i => xiAt c i == r).length
  else if col = "my" then
    Fp61.ofNat ((List.range (nRows c)).filter fun i => yiAt c i == r).length
  else Fp61.ofNat 0

section Witness

variable (c : Circuit) (pin : Nat → Bool) (t : String) (r : Nat)

theorem wit_o : witnessOf c pin t "o" r = bit ((c.eval pin).getD r false) := by
  simp [witnessOf]
theorem wit_x : witnessOf c pin t "x" r = bit ((c.eval pin).getD (xiAt c r) false) := by
  simp [witnessOf]
theorem wit_y : witnessOf c pin t "y" r = bit ((c.eval pin).getD (yiAt c r) false) := by
  simp [witnessOf]
theorem wit_mx : witnessOf c pin t "mx" r =
    Fp61.ofNat ((List.range (nRows c)).filter fun i => xiAt c i == r).length := by
  simp [witnessOf]
theorem wit_my : witnessOf c pin t "my" r =
    Fp61.ofNat ((List.range (nRows c)).filter fun i => yiAt c i == r).length := by
  simp [witnessOf]

end Witness

theorem witness_gate_row (c : Circuit) (hwf : GatesWF c.gates) (pin : Nat → Bool) (r : Nat) :
    gatePoly (Fp61.ofNat (qgOf c.gates[r]?)) (Fp61.ofNat (qcOf c.gates[r]?))
      (Fp61.ofNat (qxOf c.gates[r]?)) (Fp61.ofNat (qyOf c.gates[r]?))
      (Fp61.ofNat (qxyOf c.gates[r]?)) (bit ((c.eval pin).getD r false))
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
    | const b => exact gatePoly_of_eq (rhs_const b _ _).symm
    | and x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (rhs_and _ _).symm
    | xor x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (rhs_xor _ _).symm
    | or x y =>
      rw [hgr] at hw
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      simp only [Gate.val, take_getD _ hw1, take_getD _ hw2, xiOf, yiOf]
      exact gatePoly_of_eq (rhs_or _ _).symm
    | not x =>
      rw [hgr] at hw
      have hw1 : x < r := hw
      simp only [Gate.val, take_getD _ hw1, xiOf, yiOf]
      exact gatePoly_of_eq (rhs_not _).symm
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
  have hN := nRows_lt_p61 c hfit
  let rawRows : List (List Fp61) :=
    (List.range (nRows c)).map fun j => [Fp61.ofNat j, bit ((c.eval pin).getD j false)]
  have hlen : rawRows.length = nRows c := by simp [rawRows]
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
    rw [col_idx, col_o, wit_o]
  · intro j hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "mx" = _
    rw [col_mx, wit_mx]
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
      rw [col_xi c pub _ i hi', col_x, wit_x]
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
        (by have : j < nRows c := hj; omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "xi",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "x"] ∈ rawRows
    rw [col_xi c pub _ r hr, col_x, wit_x]
    exact List.mem_map.mpr ⟨xiAt c r, List.mem_range.mpr (xiAt_lt c hwf r hr), rfl⟩

theorem pullY_complete (c : Circuit) (hwf : GatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (pub : TableAssignment) (pin : Nat → Bool) :
    logupPullSat (circuitDescriptor c) pub (witnessOf c pin) pullY = true := by
  have hN := nRows_lt_p61 c hfit
  let rawRows : List (List Fp61) :=
    (List.range (nRows c)).map fun j => [Fp61.ofNat j, bit ((c.eval pin).getD j false)]
  have hlen : rawRows.length = nRows c := by simp [rawRows]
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
    rw [col_idx, col_o, wit_o]
  · intro j hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) j "my" = _
    rw [col_my, wit_my]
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
      rw [col_yi c pub _ i hi', col_y, wit_y]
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
        (by have : j < nRows c := hj; omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "yi",
      evalEmitColAt (d := circuitDescriptor c) pub (witnessOf c pin) (gTable c) r "y"] ∈ rawRows
    rw [col_yi c pub _ r hr, col_y, wit_y]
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
    · refine (polyGateSat_eval_iff c pub _).mpr (fun r _ => ?_)
      rw [wit_o, wit_x, wit_y]
      exact witness_gate_row c hwf pin r
    · rcases List.mem_cons.mp hg with rfl | hg
      · refine (polyGateSat_pub_iff c pub _).mpr (fun r _ => ?_)
        rw [wit_o]
        exact witness_pub_row c pub pin hpub r
      · cases hg
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact pullX_complete c hwf hfit pub pin
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact pullY_complete c hwf hfit pub pin
      · cases hp

/-! ## A concrete circuit: validity and teeth -/

/-- Two inputs, their conjunction, and one public output row copying it. -/
def andCircuit : Circuit := { gates := [.inp, .inp, .and 0 1, .and 2 2], nOut := 1 }

theorem andCircuit_wf : GatesWF andCircuit.gates := by
  intro r h
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    simp only [andCircuit, List.length_cons, List.length_nil] at h; omega
  rcases hr with rfl | rfl | rfl | rfl <;> simp [andCircuit, Gate.WFAt]

/-- The emitted descriptor passes dsig's schema validator and encodes canonically. -/
theorem andCircuit_valid :
    (validateDescriptor (circuitDescriptor andCircuit)).isOk = true ∧
      Dsig.Emit.Dcbor.WF (encodeDescriptor (circuitDescriptor andCircuit)) := by
  decide

/-- Public column with both inputs `1` and the given claimed output. -/
def andPub (out : Bool) : TableAssignment := fun _ _ r =>
  if r = 0 ∨ r = 1 then bit true else if r = 3 then bit out else Fp61.ofNat 0

/-- The descriptor without the gate tying public rows to the public column. -/
def mutantNoPubGate : CanonicalDescriptor :=
  { circuitDescriptor andCircuit with
    polyGates := [{ name := "gate_eval", table := "g", expr := evalGateExpr }] }

/-- With inputs `1, 1` the honest witness is accepted for the output `1` and rejected for the
claimed output `0`; dropping the public-row gate accepts the false claim. -/
#tooth tooth_wrong_output_rejected :
    checkSatBool (circuitDescriptor andCircuit) (andPub true)
        (witnessOf andCircuit fun _ => true) = true ∧
    checkSatBool (circuitDescriptor andCircuit) (andPub false)
        (witnessOf andCircuit fun _ => true) = false ∧
    checkSatBool mutantNoPubGate (andPub false) (witnessOf andCircuit fun _ => true) = true := by
  decide

/-- No witness at all satisfies the descriptor for the false claim `1 ∧ 1 = 0`. -/
#tooth tooth_wrong_output_unsat :
    ∀ wit : TableAssignment, ¬ Sat (circuitDescriptor andCircuit) (andPub false) wit := by
  intro wit hsat
  have h := circuitDescriptor_sound andCircuit andCircuit_wf (by decide) (andPub false) wit
    (fun _ => true) (fun r hr => by
      have hr' : r = 0 ∨ r = 1 := by
        rcases r with _ | _ | _ | _ | r
        · exact .inl rfl
        · exact .inr rfl
        · cases hr
        · cases hr
        · cases hr
      rcases hr' with rfl | rfl <;> rfl) hsat 3 (by decide)
  revert h
  decide

end PanZk.Compile
