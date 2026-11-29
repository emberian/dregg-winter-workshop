import Dsig.Compiler.RegionDescriptor.WordDescriptor

/-! # `Dsig.Compiler.RegionDescriptor.WordWitness` — the honest witness of a word circuit

`wWitnessColumns c pin` lists every committed column of `wDescriptor c` on the inputs `pin`:
the limbs, operand halves, carries and flags of each row of `w`, the operand multiplicities,
and the range multiplicities of `r`. `witnessOfW` reads them as a `TableAssignment`.
`wDescriptor_complete`: this witness satisfies the descriptor whenever the public columns hold
the circuit's values. `wDescriptor_valid`: the descriptor passes `validateDescriptor`. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The words and flags of one honest row. -/
structure WRowV where
  o : Nat
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  c0 : Nat
  c1 : Nat
  e : Nat

/-- Carry out of the low halves of `a + b`. -/
def carry0 (a b : Nat) : Nat := (a % 4294967296 + b % 4294967296) / 4294967296
/-- Carry out of the high halves of `a + b`. -/
def carry1 (a b : Nat) : Nat := (a / 4294967296 + b / 4294967296 + carry0 a b) / 4294967296

/-- The honest row `r` holding gate `g`, given the wire values `V`. -/
def wRowV (g : Option WGate) (V : Nat → Nat) (r : Nat) : WRowV :=
  let o := V r
  let x := V (wxi r g)
  let y := V (wyi r g)
  let z := V (wzi r g)
  match g with
  | some (.add _ _) => { o, x, y, z, t := 0, c0 := carry0 x y, c1 := carry1 x y, e := 0 }
  | some (.sub _ _) => { o, x, y, z, t := 0, c0 := carry0 o y, c1 := carry1 o y, e := 0 }
  | some (.ltu _ _) =>
    { o, x, y, z, t := evalBOp .sub x y, c0 := carry0 (evalBOp .sub x y) y,
      c1 := carry1 (evalBOp .sub x y) y, e := 0 }
  | some (.mux _ _ _) =>
    { o, x, y, z, t := z - 1, c0 := ((z - 1) % 4294967296 + 1) / 4294967296, c1 := 0,
      e := if z = 0 then 1 else 0 }
  | _ => { o, x, y, z, t := 0, c0 := 0, c1 := 0, e := 0 }

/-- Column `xs` as multiplicities: how many entries equal each row index below `n`. -/
def tallyCol (n : Nat) (xs : List Nat) : List Nat :=
  let t := tally n xs
  (List.range n).map fun r => t[r]?.getD 0

/-- Every committed column, as `(table, column, values)`. -/
def wWitnessColumns (c : WCircuit) (pin : Nat → Nat) : List (String × String × List Nat) :=
  let vals := evalWA pin c.gates
  let V := fun i => vals[i]?.getD 0
  [
    ("w", "o0", wColVals c fun r g => (fun v : WRowV => v.o % 65536) (wRowV g V r)),
    ("w", "o1", wColVals c fun r g => (fun v : WRowV => v.o / 65536 % 65536) (wRowV g V r)),
    ("w", "o2", wColVals c fun r g => (fun v : WRowV => v.o / 4294967296 % 65536) (wRowV g V r)),
    ("w", "o3", wColVals c fun r g => (fun v : WRowV => v.o / 281474976710656 % 65536) (wRowV g V r)),
    ("w", "t0", wColVals c fun r g => (fun v : WRowV => v.t % 65536) (wRowV g V r)),
    ("w", "t1", wColVals c fun r g => (fun v : WRowV => v.t / 65536 % 65536) (wRowV g V r)),
    ("w", "t2", wColVals c fun r g => (fun v : WRowV => v.t / 4294967296 % 65536) (wRowV g V r)),
    ("w", "t3", wColVals c fun r g => (fun v : WRowV => v.t / 281474976710656 % 65536) (wRowV g V r)),
    ("w", "xlo", wColVals c fun r g => (fun v : WRowV => v.x % 4294967296) (wRowV g V r)),
    ("w", "xhi", wColVals c fun r g => (fun v : WRowV => v.x / 4294967296 % 4294967296) (wRowV g V r)),
    ("w", "ylo", wColVals c fun r g => (fun v : WRowV => v.y % 4294967296) (wRowV g V r)),
    ("w", "yhi", wColVals c fun r g => (fun v : WRowV => v.y / 4294967296 % 4294967296) (wRowV g V r)),
    ("w", "zlo", wColVals c fun r g => (fun v : WRowV => v.z % 4294967296) (wRowV g V r)),
    ("w", "zhi", wColVals c fun r g => (fun v : WRowV => v.z / 4294967296 % 4294967296) (wRowV g V r)),
    ("w", "c0", wColVals c fun r g => (fun v : WRowV => v.c0) (wRowV g V r)),
    ("w", "c1", wColVals c fun r g => (fun v : WRowV => v.c1) (wRowV g V r)),
    ("w", "e", wColVals c fun r g => (fun v : WRowV => v.e) (wRowV g V r)),
    ("w", "mx", tallyCol (wRows c) (wColVals c wxi)),
    ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
    ("w", "mz", tallyCol (wRows c) (wColVals c wzi)),
    ("r", "mo0", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.o % 65536) (wRowV g V r))),
    ("r", "mo1", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.o / 65536 % 65536) (wRowV g V r))),
    ("r", "mo2", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.o / 4294967296 % 65536) (wRowV g V r))),
    ("r", "mo3", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.o / 281474976710656 % 65536) (wRowV g V r))),
    ("r", "mt0", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.t % 65536) (wRowV g V r))),
    ("r", "mt1", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.t / 65536 % 65536) (wRowV g V r))),
    ("r", "mt2", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.t / 4294967296 % 65536) (wRowV g V r))),
    ("r", "mt3", tallyCol 65536 (wColVals c fun r g => (fun v : WRowV => v.t / 281474976710656 % 65536) (wRowV g V r)))]

/-- The honest witness: the entries of `wWitnessColumns`. -/
def witnessOfW (c : WCircuit) (pin : Nat → Nat) : TableAssignment := fun t col r =>
  match (wWitnessColumns c pin).find? (fun e => e.1 == t && e.2.1 == col) with
  | some e => Fp61.ofNat (e.2.2.getD r 0)
  | none => Fp61.ofNat 0

/-- The wire values of the circuit as a function. -/
def wV (c : WCircuit) (pin : Nat → Nat) : Nat → Nat := fun i => (c.eval pin).getD i 0

theorem wVals_eq (c : WCircuit) (pin : Nat → Nat) :
    (fun i => (evalWA pin c.gates)[i]?.getD 0) = wV c pin := by
  funext i; exact evalWA_getD pin c.gates i

theorem wV_lt (c : WCircuit) (pin : Nat → Nat) (i : Nat) : wV c pin i < 18446744073709551616 :=
  evalW_lt pin c.gates i

/-! ## Arithmetic of halves and limbs -/

theorem limbs_eq (v : Nat) :
    v % 65536 + 65536 * (v / 65536 % 65536) = v % 4294967296 ∧
      v / 4294967296 % 65536 + 65536 * (v / 281474976710656 % 65536) = v / 4294967296 % 4294967296 := by
  constructor <;> omega

/-- `a + b = s + 2^64·carry`, by halves. -/
theorem sum_halves (a b s : Nat) (hs : s = (a + b) % 18446744073709551616)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    a % 4294967296 + b % 4294967296 = s % 4294967296 + 4294967296 * carry0 a b ∧
      a / 4294967296 % 4294967296 + b / 4294967296 % 4294967296 + carry0 a b =
        s / 4294967296 % 4294967296 + 4294967296 * carry1 a b := by
  subst hs
  unfold carry1 carry0
  constructor <;> omega

theorem sub_back (x y o : Nat) (hx : x < 18446744073709551616) (_hy : y < 18446744073709551616)
    (ho : o = (x % 18446744073709551616 + (18446744073709551616 - y % 18446744073709551616)) %
      18446744073709551616) : x = (o + y) % 18446744073709551616 := by
  omega

/-- The carry out of `(x − y) + y` is the borrow of `x − y`. -/
theorem borrow_carry (x y t : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616)
    (ht : t = (x % 18446744073709551616 + (18446744073709551616 - y % 18446744073709551616)) %
      18446744073709551616) : (x < y → carry1 t y = 1) ∧ (¬ x < y → carry1 t y = 0) := by
  subst ht
  unfold carry1 carry0
  constructor <;> intro h <;> omega

theorem pred_halves (z : Nat) (hz : z ≠ 0) (hlt : z < 18446744073709551616) :
    (z - 1) % 4294967296 + 1 = z % 4294967296 + 4294967296 * (((z - 1) % 4294967296 + 1) / 4294967296) ∧
      (z - 1) / 4294967296 % 4294967296 + ((z - 1) % 4294967296 + 1) / 4294967296 =
        z / 4294967296 % 4294967296 := by
  constructor <;> omega

theorem const_halves (k : Nat) :
    k % 18446744073709551616 % 4294967296 = k % 4294967296 ∧
      k % 18446744073709551616 / 4294967296 % 4294967296 = k / 4294967296 % 4294967296 := by
  constructor <;> omega

section Honest

variable (c : WCircuit) (pin : Nat → Nat) (pub : TableAssignment)

local notation "Z" => rowZ (d := wDescriptor c) pub (witnessOfW c pin) (wTable c)

theorem wCell_get (cell : WRowV → Nat) (r : Nat) (hr : r < wRows c) :
    Fp61.ofNat ((wColVals c fun r g => cell (wRowV g (fun i => (evalWA pin c.gates)[i]?.getD 0) r)).getD r 0) =
      Fp61.ofNat (cell (wRowV c.gates[r]? (wV c pin) r)) := by
  rw [List.getD_eq_getElem?_getD, wColVals_get c r _ hr, wVals_eq]

theorem carry0_le (a b : Nat) : carry0 a b ≤ 1 := by unfold carry0; omega
theorem carry1_le (a b : Nat) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    carry1 a b ≤ 1 := by unfold carry1 carry0; omega

theorem wRowV_flags (g : Option WGate) (V : Nat → Nat) (hV : ∀ i, V i < 18446744073709551616) (r : Nat) :
    (wRowV g V r).c0 ≤ 1 ∧ (wRowV g V r).c1 ≤ 1 ∧ (wRowV g V r).e ≤ 1 := by
  have hs : ∀ a b, evalBOp .sub a b < 18446744073709551616 := fun a b => evalBOp_lt _ _ _
  rcases g with _ | g
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · cases g <;> simp only [wRowV] <;>
      first
        | exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        | exact ⟨carry0_le _ _, carry1_le _ _ (hV _) (hV _), Nat.zero_le _⟩
        | exact ⟨carry0_le _ _, carry1_le _ _ (hs _ _) (hV _), Nat.zero_le _⟩
        | (refine ⟨?_, Nat.zero_le _, ?_⟩
           · omega
           · split <;> omega)

/-- The committed cells of row `r` of the honest witness, as integers. -/
theorem wHonest_row (r : Nat) (hr : r < wRows c) :
    Z r "o0" = ((fun v : WRowV => v.o % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "o1" = ((fun v : WRowV => v.o / 65536 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "o2" = ((fun v : WRowV => v.o / 4294967296 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "o3" = ((fun v : WRowV => v.o / 281474976710656 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "t0" = ((fun v : WRowV => v.t % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "t1" = ((fun v : WRowV => v.t / 65536 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "t2" = ((fun v : WRowV => v.t / 4294967296 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "t3" = ((fun v : WRowV => v.t / 281474976710656 % 65536) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "xlo" = ((fun v : WRowV => v.x % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "xhi" = ((fun v : WRowV => v.x / 4294967296 % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "ylo" = ((fun v : WRowV => v.y % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "yhi" = ((fun v : WRowV => v.y / 4294967296 % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "zlo" = ((fun v : WRowV => v.z % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "zhi" = ((fun v : WRowV => v.z / 4294967296 % 4294967296) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "c0" = ((fun v : WRowV => v.c0) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "c1" = ((fun v : WRowV => v.c1) (wRowV c.gates[r]? (wV c pin) r) : Nat) ∧
    Z r "e" = ((fun v : WRowV => v.e) (wRowV c.gates[r]? (wV c pin) r) : Nat) := by
  obtain ⟨f0, f1, f2⟩ := wRowV_flags c.gates[r]? (wV c pin) (wV_lt c pin) r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "o0") (wCell_get c pin (fun v => v.o % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "o1") (wCell_get c pin (fun v => v.o / 65536 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "o2") (wCell_get c pin (fun v => v.o / 4294967296 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "o3") (wCell_get c pin (fun v => v.o / 281474976710656 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "t0") (wCell_get c pin (fun v => v.t % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "t1") (wCell_get c pin (fun v => v.t / 65536 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "t2") (wCell_get c pin (fun v => v.t / 4294967296 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "t3") (wCell_get c pin (fun v => v.t / 281474976710656 % 65536) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "xlo") (wCell_get c pin (fun v => v.x % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "xhi") (wCell_get c pin (fun v => v.x / 4294967296 % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "ylo") (wCell_get c pin (fun v => v.y % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "yhi") (wCell_get c pin (fun v => v.y / 4294967296 % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "zlo") (wCell_get c pin (fun v => v.z % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "zhi") (wCell_get c pin (fun v => v.z / 4294967296 % 4294967296) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "c0") (wCell_get c pin (fun v => v.c0) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "c1") (wCell_get c pin (fun v => v.c1) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)
  · exact rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
      (col := "e") (wCell_get c pin (fun v => v.e) r hr)
      (by show _ < 2287828610704211969; dsimp only; omega)

/-- The gates other than the two public-row gates. -/
def wGatesCore : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi, gMuxZLo, gMuxZHi, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi]

theorem wGates_eq : wGates = wGatesCore ++ [gPubLo, gPubHi] := rfl

theorem polyGateSat_of_evalZ {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {g : EmitPolyGate} {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == g.table) = some t)
    (h : ∀ r, r < 1 <<< t.logRows → evalZ (rowZ pub w t r) g.expr = 0) : polyGateSat d pub w g = true := by
  unfold polyGateSat
  rw [ht]
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro r hr
  rw [evalEmitExpr_row, h r hr, ofNat_eq_ofInt]
  rfl

theorem wRowV_o (g : Option WGate) (V : Nat → Nat) (r : Nat) : (wRowV g V r).o = V r := by
  rcases g with _ | g
  · rfl
  · cases g <;> rfl

theorem bool_zero (n : Nat) (h : n ≤ 1) : (n : Int) * ((((1 : Nat) : Int) - n) * 1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> rfl

set_option hygiene false in
/-- Split on the gate and close the integer identity of each. -/
local macro "wfin" : tactic => `(tactic|
  (rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    simp only [gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo,
      gLtuOHi, gMuxZLo, gMuxZHi, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, wGate,
      sumEq, lo2, evalZ, evalZAdd, evalZMul, f_o0, f_o1, f_o2, f_o3, f_t0, f_t1, f_t2, f_t3, f_xlo, f_xhi, f_ylo, f_yhi, f_zlo, f_zhi, f_c0, f_c1, f_e,
      qa, qs, ql, qm, qc, kl, kh] <;>
    (clear f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh; omega)))

/-- On the honest witness every gate other than the public-row gates is an integer identity. -/
theorem wHonest_core (hwf : WGatesWF c.gates) (r : Nat) (hr : r < wRows c) :
    ∀ g ∈ wGatesCore, evalZ (Z r) g.expr = 0 := by
  intro g hg
  obtain ⟨f_o0, f_o1, f_o2, f_o3, f_t0, f_t1, f_t2, f_t3, f_xlo, f_xhi, f_ylo, f_yhi, f_zlo, f_zhi, f_c0, f_c1, f_e⟩ := wHonest_row c pin pub r hr
  obtain ⟨qa, qs, ql, qm, qc, kl, kh, _⟩ := wSel c pub (witnessOfW c pin) r hr
  have hb : ∀ i, (evalW pin c.gates).getD i 0 < 18446744073709551616 := evalW_lt pin c.gates
  simp only [wGatesCore, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨fl0, fl1, fl2⟩ := wRowV_flags c.gates[r]? (wV c pin) (wV_lt c pin) r
  rcases hg with rfl | rfl | rfl | hg
  · simp only [gBoolC0, mkBoolGate, evalZ, evalZMul, f_c0]
    exact bool_zero _ fl0
  · simp only [gBoolC1, mkBoolGate, evalZ, evalZMul, f_c1]
    exact bool_zero _ fl1
  · simp only [gBoolE, mkBoolGate, evalZ, evalZMul, f_e]
    exact bool_zero _ fl2
  clear fl0 fl1 fl2
  rcases hgr : c.gates[r]? with _ | gt
  · rw [hgr] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
    simp only [wRowV, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
    wfin
  · obtain ⟨hr', hg'⟩ := List.getElem?_eq_some_iff.mp hgr
    have hw := hwf r hr'
    have hval := evalW_getD pin c.gates r hr'
    rw [hg'] at hw hval
    rw [hgr] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
    have hbr := hb r
    cases gt with
    | inp =>
      simp only [wRowV, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      wfin
    | const k =>
      simp only [wRowV, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wV, WCircuit.eval, W32] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      simp only [WGate.val, W64] at hval
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      have L := limbs_eq (k % 18446744073709551616)
      have K := const_halves k
      wfin
    | add x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have L := limbs_eq ((evalW pin c.gates).getD r 0)
      have S := sum_halves _ _ _ hval (hb x) (hb y)
      wfin
    | sub x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have L := limbs_eq ((evalW pin c.gates).getD r 0)
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hval) hbr (hb y)
      wfin
    | ltu x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2] at hval
      have hT : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) <
          18446744073709551616 := evalBOp_lt _ _ _
      have hTe : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) =
          ((evalW pin c.gates).getD x 0 % 18446744073709551616 +
            (18446744073709551616 - (evalW pin c.gates).getD y 0 % 18446744073709551616)) %
              18446744073709551616 := rfl
      have L := limbs_eq ((evalW pin c.gates).getD r 0)
      have L' := limbs_eq (evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0))
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hTe) hT (hb y)
      have B := borrow_carry _ _ _ (hb x) (hb y) hTe
      have hbx := hb x
      have hby := hb y
      simp only [evalBOp, W64] at hval
      by_cases hlt : (evalW pin c.gates).getD x 0 % 18446744073709551616 <
          (evalW pin c.gates).getD y 0 % 18446744073709551616 <;>
        simp only [hlt, ↓reduceIte] at hval <;>
        generalize evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) = T at * <;>
        clear hTe <;>
        wfin
    | mux z x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_xlo f_xhi f_ylo f_yhi f_zlo f_zhi f_c0 f_c1 f_e qa qs ql qm qc kl kh
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2.1, take_getD_w _ hw.2.2] at hval
      by_cases hz0 : (evalW pin c.gates).getD z 0 = 0
      · simp only [hz0, ↓reduceIte, ne_eq, not_true_eq_false] at f_e f_t0 f_t1 f_t2 f_t3 f_c0 f_zlo f_zhi hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        have L := limbs_eq ((evalW pin c.gates).getD y 0)
        wfin
      · simp only [hz0, ↓reduceIte, ne_eq, not_false_eq_true] at f_e hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        have L := limbs_eq ((evalW pin c.gates).getD x 0)
        have L' := limbs_eq ((evalW pin c.gates).getD z 0 - 1)
        have P := pred_halves _ hz0 (hb z)
        wfin

/-- On the honest witness the public-row gates hold when the public columns hold the values. -/
theorem wHonest_pub (hpub : PubMatchesW c pub (c.eval pin)) (r : Nat) (hr : r < wRows c) :
    evalZ (Z r) gPubLo.expr = 0 ∧ evalZ (Z r) gPubHi.expr = 0 := by
  obtain ⟨f_o0, f_o1, f_o2, f_o3, _⟩ := wHonest_row c pin pub r hr
  have qi := (wSel c pub (witnessOfW c pin) r hr).2.2.2.2.2.2.2
  have hb : wV c pin r < 18446744073709551616 := wV_lt c pin r
  rw [wip_eq] at qi
  simp only [wRowV_o] at f_o0 f_o1 f_o2 f_o3
  cases hp : c.isPub r with
  | false =>
    rw [hp] at qi
    simp only [gPubLo, gPubHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qi, Bool.toNat_false]
    constructor <;> omega
  | true =>
    rw [hp] at qi
    obtain ⟨p1, p2⟩ := hpub r hp
    have v1 : Z r "plo" = (wV c pin r % 4294967296 : Nat) :=
      rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
        (col := "plo") p1 (by show _ < 2287828610704211969; omega)
    have v2 : Z r "phi" = (wV c pin r / 4294967296 : Nat) :=
      rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
        (col := "phi") p2 (by show _ < 2287828610704211969; omega)
    simp only [gPubLo, gPubHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qi, Bool.toNat_true, v1, v2,
      f_o0, f_o1, f_o2, f_o3]
    constructor <;> omega

theorem tallyCol_getD (n : Nat) (xs : List Nat) (j : Nat) (hj : j < n) :
    (tallyCol n xs).getD j 0 = xs.count j := by
  simp [tallyCol, List.getD_eq_getElem?_getD, hj, tally_get n xs j hj]

theorem wRowV_xyz (g : Option WGate) (V : Nat → Nat) (r : Nat) :
    (wRowV g V r).x = V (wxi r g) ∧ (wRowV g V r).y = V (wyi r g) ∧ (wRowV g V r).z = V (wzi r g) := by
  rcases g with _ | g
  · exact ⟨rfl, rfl, rfl⟩
  · cases g <;> exact ⟨rfl, rfl, rfl⟩

/-- A range pull holds on the honest witness for a column whose cells are below `65536`. -/
theorem wRange_complete (nm col m : String) (cell : WRowV → Nat)
    (hsrc : ∀ i, i < wRows c → evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i col =
      Fp61.ofNat (cell (wRowV c.gates[i]? (wV c pin) i)))
    (hm : ∀ j, evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) rTable j m =
      Fp61.ofNat ((tallyCol 65536 (wColVals c fun r g =>
        cell (wRowV g (fun i => (evalWA pin c.gates)[i]?.getD 0) r))).getD j 0))
    (hlt : ∀ v : WRowV, cell v < 65536) :
    logupPullSat (wDescriptor c) pub (witnessOfW c pin) (rangePull nm col m) = true := by
  have hp : (65536 : Nat) < p61 := by decide
  let rawRows : List (List Fp61) := (List.range 65536).map fun j => [Fp61.ofNat j]
  have hlen : rawRows.length = 65536 := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] = [Fp61.ofNat j] := by
    intro j hj; simp [rawRows]
  refine logupPullSat_complete_of_rawRows (p := rangePull nm col m) rawRows (find_wTable c)
    (find_rTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) (List.head_eq_of_cons_eq h)
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    rfl
  · intro j hj
    have hj6 : j < 65536 := hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj6
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) rTable j m = _
    rw [hm j, tallyCol_getD _ _ j hj6, wVals_eq, count_wColVals]
    refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    have htup : evalEmitTuple
        (evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i)
        (rangePull nm col m).sourceTuple = [Fp61.ofNat (cell (wRowV c.gates[i]? (wV c pin) i))] := by
      show [evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i col] = _
      rw [hsrc i hi']
    have hsel : (evalEmitExpr
        (evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i)
        (rangePull nm col m).selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, htup, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, List.cons.injEq, and_true]
    constructor
    · intro e; rw [e]
    · intro h
      exact fp61_ofNat_inj_lt (by have := hlt (wRowV c.gates[i]? (wV c pin) i); omega) (by omega) h
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) r col] ∈ rawRows
    rw [hsrc r hr]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hlt _), rfl⟩

/-- A wire pull holds on the honest witness. -/
theorem wWire_complete (hfit : c.gates.length ≤ 2 ^ 24) (nm xi cl ch m : String)
    (f : Nat → Option WGate → Nat)
    (hxi : ∀ i, evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i xi =
      Fp61.ofNat ((wColVals c f)[i]?.getD 0))
    (hlt : ∀ r, r < wRows c → f r c.gates[r]? < wRows c)
    (hlo : ∀ i, i < wRows c → evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i cl =
      Fp61.ofNat (wV c pin (f i c.gates[i]?) % 4294967296))
    (hhi : ∀ i, i < wRows c → evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i ch =
      Fp61.ofNat (wV c pin (f i c.gates[i]?) / 4294967296 % 4294967296))
    (hm : ∀ j, evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) j m =
      Fp61.ofNat ((tallyCol (wRows c) (wColVals c f)).getD j 0)) :
    logupPullSat (wDescriptor c) pub (witnessOfW c pin) (wirePull nm xi cl ch m) = true := by
  have hN := wRows_lt_p61 c hfit
  let rawRows : List (List Fp61) := (List.range (wRows c)).map fun j =>
    [Fp61.ofNat j, Fp61.ofNat (wV c pin j % 4294967296), Fp61.ofNat (wV c pin j / 4294967296 % 4294967296)]
  have hlen : rawRows.length = wRows c := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] =
      [Fp61.ofNat j, Fp61.ofNat (wV c pin j % 4294967296),
        Fp61.ofNat (wV c pin j / 4294967296 % 4294967296)] := by
    intro j hj; simp [rawRows]
  have hsrcT : ∀ i, i < wRows c → evalEmitTuple
      (evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i)
      (wirePull nm xi cl ch m).sourceTuple =
      [Fp61.ofNat (f i c.gates[i]?), Fp61.ofNat (wV c pin (f i c.gates[i]?) % 4294967296),
        Fp61.ofNat (wV c pin (f i c.gates[i]?) / 4294967296 % 4294967296)] := by
    intro i hi
    show [evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i xi,
      evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i cl,
      evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i ch] = _
    rw [hxi i, wColVals_get c i f hi, hlo i hi, hhi i hi]
  refine logupPullSat_complete_of_rawRows (p := wirePull nm xi cl ch m) rawRows (find_wTable c)
    (find_wTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) (List.head_eq_of_cons_eq h)
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    have hjN : j < wRows c := by rw [← hlen]; exact hj
    rw [hraw j hj, evalEmitTuple_row]
    obtain ⟨f0, f1, f2, f3, rest⟩ := wHonest_row c pin pub j hjN
    clear rest
    simp only [wRowV_o] at f0 f1 f2 f3
    have L := limbs_eq (wV c pin j)
    simp only [wirePull, lo2, List.map, evalZ, evalZAdd, evalZMul, f0, f1, f2, f3,
      wIdx_get c pub (witnessOfW c pin) j (by omega), List.cons.injEq, and_true]
    clear f0 f1 f2 f3
    refine ⟨(ofNat_eq_ofInt _).symm, ?_, ?_⟩ <;> rw [ofNat_eq_ofInt] <;> congr 1 <;> omega
  · intro j hj
    have hjN : j < wRows c := hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hjN
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) j m = _
    rw [hm j, tallyCol_getD _ _ j hjN, count_wColVals]
    refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    have hsel : (evalEmitExpr
        (evalEmitColAt (d := wDescriptor c) pub (witnessOfW c pin) (wTable c) i)
        (wirePull nm xi cl ch m).selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, hsrcT i hi', Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, List.cons.injEq, and_true]
    constructor
    · intro e; rw [e]; exact ⟨rfl, rfl, rfl⟩
    · intro h
      exact fp61_ofNat_inj_lt (by have := hlt i hi'; omega) (by omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    rw [hsrcT r hr]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hlt r hr), rfl⟩

attribute [irreducible] tallyCol

set_option maxRecDepth 8192 in
/-- **Completeness.** When the public columns hold the halves of the circuit's values on the
public rows, the honest witness satisfies the descriptor. -/
theorem wDescriptor_complete (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (hpub : PubMatchesW c pub (c.eval pin)) :
    Sat (wDescriptor c) pub (witnessOfW c pin) := by
  refine And.intro (fun g hg => ?_) (And.intro (fun p hp => ?_)
    (And.intro (fun b hb => nomatch hb) (fun b hb => nomatch hb)))
  · have hg' : g ∈ wGatesCore ++ [gPubLo, gPubHi] := wGates_eq ▸ hg
    rcases List.mem_append.mp hg' with h | h
    · have ht : g.table = "w" := by
        simp only [wGatesCore, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> rfl
      exact polyGateSat_of_evalZ (t := wTable c) (by rw [ht]; exact find_wTable c)
        (fun r hr => wHonest_core c pin pub hwf r hr g h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact polyGateSat_of_evalZ (t := wTable c) (find_wTable c)
          (fun r hr => (wHonest_pub c pin pub hpub r hr).1)
      · exact polyGateSat_of_evalZ (t := wTable c) (find_wTable c)
          (fun r hr => (wHonest_pub c pin pub hpub r hr).2)
  · have hx := fun r hr => wxi_lt c hwf r hr
    have hp' : p ∈ wPulls := hp
    simp only [wPulls, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wWire_complete c pin pub hfit "wire_x" "xi" "xlo" "xhi" "mx" wxi (fun _ => rfl)
        (fun r hr => (hx r hr).1)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.x % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).1] at h; exact h)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.x / 4294967296 % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).1] at h; exact h)
        (fun _ => rfl)
    · exact wWire_complete c pin pub hfit "wire_y" "yi" "ylo" "yhi" "my" wyi (fun _ => rfl)
        (fun r hr => (hx r hr).2.1)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.y % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).2.1] at h; exact h)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.y / 4294967296 % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).2.1] at h; exact h)
        (fun _ => rfl)
    · exact wWire_complete c pin pub hfit "wire_z" "zi" "zlo" "zhi" "mz" wzi (fun _ => rfl)
        (fun r hr => (hx r hr).2.2)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.z % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).2.2] at h; exact h)
        (fun i hi => by
          have h := wCell_get c pin (fun v => v.z / 4294967296 % 4294967296) i hi
          rw [(wRowV_xyz _ _ _).2.2] at h; exact h)
        (fun _ => rfl)
    · exact wRange_complete c pin pub "range_o0" "o0" "mo0" (fun v => v.o % 65536)
        (fun i hi => wCell_get c pin (fun v => v.o % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_o1" "o1" "mo1" (fun v => v.o / 65536 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.o / 65536 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_o2" "o2" "mo2" (fun v => v.o / 4294967296 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.o / 4294967296 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_o3" "o3" "mo3" (fun v => v.o / 281474976710656 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.o / 281474976710656 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_t0" "t0" "mt0" (fun v => v.t % 65536)
        (fun i hi => wCell_get c pin (fun v => v.t % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_t1" "t1" "mt1" (fun v => v.t / 65536 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.t / 65536 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_t2" "t2" "mt2" (fun v => v.t / 4294967296 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.t / 4294967296 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))
    · exact wRange_complete c pin pub "range_t3" "t3" "mt3" (fun v => v.t / 281474976710656 % 65536)
        (fun i hi => wCell_get c pin (fun v => v.t / 281474976710656 % 65536) i hi) (fun _ => rfl)
        (fun v => Nat.mod_lt _ (by decide))

end Honest

end Dsig.Compiler.RegionDescriptor
