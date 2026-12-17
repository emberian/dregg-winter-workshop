import Dsig.Curves.FieldProg

/-!
# `Dsig.Curves.Edwards` — edwards25519 point addition and doubling as field programs

Points are in extended twisted Edwards coordinates `(X : Y : Z : T)` with `x = X/Z`, `y = Y/Z`,
`x y = T/Z`, on `-x^2 + y^2 = 1 + d x^2 y^2`. The formulas are those of RFC 8032 section 5.1.4
(addition, with `k = 2 d`) and of Hisil–Wong–Carter–Dawson `dbl-2008-hwcd` for `a = -1`
(doubling), the doubling `ed25519-dalek` and `curve25519-dalek` use.

`addProg` and `dblProg` are `FieldProg` programs; `addProg_eval` and `dblProg_eval` state that
they compute `edAdd` and `edDbl`. With `FieldProg.compile_sound` this is the statement about
the emitted rows.
-/

namespace Dsig.Curves.Edwards

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg

set_option autoImplicit false

/-- `d = -121665 / 121666 mod p`. -/
def dNat : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
/-- `2 d mod p`. -/
def d2Nat : Nat := 16295367250680780974490674513165176452449235426866156013048779062215315747161

example : (dNat * 121666 + 121665) % p = 0 := by decide
example : d2Nat = 2 * dNat % p := by decide

abbrev F := Fin p

/-- A point in extended coordinates. -/
structure Pt where
  X : F
  Y : F
  Z : F
  T : F
  deriving DecidableEq, Repr

def Pt.toList (P : Pt) : List F := [P.X, P.Y, P.Z, P.T]

/-- RFC 8032 `point_add`. -/
def edAdd (P Q : Pt) : Pt :=
  let A := (P.Y - P.X) * (Q.Y - Q.X)
  let B := (P.Y + P.X) * (Q.Y + Q.X)
  let C := P.T * Q.T * Fin.ofNat p d2Nat
  let zz := P.Z * Q.Z
  let D := zz + zz
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  ⟨E * F, G * H, F * G, E * H⟩

/-- `dbl-2008-hwcd` with `a = -1`. -/
def edDbl (P : Pt) : Pt :=
  let A := P.X * P.X
  let B := P.Y * P.Y
  let zz := P.Z * P.Z
  let C := zz + zz
  let H := A + B
  let xy := P.X + P.Y
  let E := H - xy * xy
  let G := A - B
  let F := C + G
  ⟨E * F, G * H, F * G, E * H⟩

/-! ## Programs -/

/-- Inputs: registers `0..3` = `P`, `4..7` = `Q`. Output registers `23, 24, 26, 25` are
`X3, Y3, Z3, T3`. -/
def addProg : List FOp :=
  [ .sub 1 0, .sub 5 4, .mul 8 9,            -- 8, 9, 10 = A
    .add 1 0, .add 5 4, .mul 11 12,          -- 11, 12, 13 = B
    .const d2Nat, .mul 3 7, .mul 15 14,      -- 14 = 2d, 15, 16 = C
    .mul 2 6, .add 17 17,                    -- 17, 18 = D
    .sub 13 10, .sub 18 16, .add 18 16, .add 13 10,   -- 19 E, 20 F, 21 G, 22 H
    .mul 19 20, .mul 21 22, .mul 19 22, .mul 20 21 ]  -- 23 X3, 24 Y3, 25 T3, 26 Z3

/-- Input: registers `0..3` = `P`. Output registers `14, 15, 17, 16` are `X3, Y3, Z3, T3`. -/
def dblProg : List FOp :=
  [ .mul 0 0, .mul 1 1, .mul 2 2, .add 6 6,  -- 4 A, 5 B, 6, 7 C
    .add 4 5, .add 0 1, .mul 9 9, .sub 8 10, -- 8 H, 9, 10, 11 E
    .sub 4 5, .add 7 12,                     -- 12 G, 13 F
    .mul 11 13, .mul 12 8, .mul 11 8, .mul 13 12 ]  -- 14 X3, 15 Y3, 16 T3, 17 Z3

theorem addProg_wf : ProgWF 8 addProg := by decide
theorem dblProg_wf : ProgWF 4 dblProg := by decide

theorem addProg_eval (w : Nat → BitVec 64) (P Q : Pt) :
    let vs := evalProg w (P.toList ++ Q.toList) addProg
    ⟨vs.getD 23 0, vs.getD 24 0, vs.getD 26 0, vs.getD 25 0⟩ = edAdd P Q := by
  simp only [evalProg, evalOp, addProg, Pt.toList, edAdd, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    List.append_assoc]

theorem dblProg_eval (w : Nat → BitVec 64) (P : Pt) :
    let vs := evalProg w P.toList dblProg
    ⟨vs.getD 14 0, vs.getD 15 0, vs.getD 17 0, vs.getD 16 0⟩ = edDbl P := by
  simp only [evalProg, evalOp, dblProg, Pt.toList, edDbl, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    List.append_assoc]

end Dsig.Curves.Edwards
