import Dsig.Emit.MlDsa65Descriptor

/-!
# Falsifiers of `mldsa65_verify`

Each falsifier is a small descriptor built from the gates and pulls of `mlDsa65Descriptor` (the same
definitions, on a table of one to four rows), a witness that breaks exactly one constraint family,
and an evaluated check (`#guard`, run by the evaluator) that the descriptor rejects it while the
descriptor with that family removed accepts it:

* `exGate` (the exact row behind `|z| < gamma1 - beta`): `z = gamma1 - beta`, carried by a
  quotient `1` on the exact row `8 zs + 3144`;
* the butterfly multiplier: a butterfly computed with `zeta 2` on a row whose program says `zeta 1`;
* `h_weight`: a running hint weight `omega + 1`;
* `h_k`: one flipped bit of `w1` between the `h` row and the sponge input;
* `st_le`: a candidate byte `208 > cur = 207` claimed accepted.

The full descriptor is too large for the evaluator (`m` alone has `2^16` rows); on it the same
facts are theorems (`z_bound`, `ntt_rows`, `h_weight`, `h_k`, `st_row`).
-/
namespace Dsig.Emit.MlDsa.Falsifiers

open Dsig.Ir Dsig.Piop Dsig.Emit.MlDsa

set_option autoImplicit false

/-- Bit `j` of `v` in the column `pfx ++ j`, for `j < n`; `none` for other columns. -/
def bitCol (pfx : String) (n v : Nat) (col : String) : Option Fp61 :=
  ((List.range n).find? fun j => col == s!"{pfx}{j}").map fun j => Fp61.ofNat ((v >>> j) % 2)

/-- A witness from a per-row list of named values and bit groups. -/
def mkWit (cells : String → Nat → Option Fp61) : TableAssignment := fun _ col r =>
  (cells col r).getD (Fp61.ofNat 0)

/-! ## The row machine -/

/-- One machine row: its value, quotient and the read values and multiplicities. -/
structure MRow where
  v : Nat := 0
  k : Nat := 0
  x : Nat := 0
  y : Nat := 0
  mx : Nat := 0
  my : Nat := 0

def mCells (rows : List MRow) (col : String) (r : Nat) : Option Fp61 :=
  let row := rows.getD r {}
  (bitCol "v" 23 row.v col).orElse fun _ => (bitCol "k" 24 row.k col).orElse fun _ =>
    if col == "x" then some (Fp61.ofNat row.x) else if col == "y" then some (Fp61.ofNat row.y)
    else if col == "mx" then some (Fp61.ofNat row.mx) else if col == "my" then some (Fp61.ofNat row.my)
    else none

def noPub : TableAssignment := fun _ _ _ => Fp61.ofNat 0

/-- `|z| = gamma1 - beta`: the free row holds `zs = 2 (gamma1 - beta) - 1`, the exact row `8 zs + 3144`
    overflows 23 bits and is carried with quotient `1`. -/
def zProg (a : Nat) : MemRow :=
  if a = 0 then { fx := 1, kc := 3144 } else if a = 2 then { op := 1, ex := 1, ax := 0, ay := 1, zp := 8 }
  else {}

def zEdge : Nat := 2 * (gamma1 - beta) - 1

#guard zEdge = 2 * (gamma1 - beta - 1) + 1 && 8 * zEdge + 3144 = q + 8191

def zWit : TableAssignment := mkWit (mCells [
  { v := 3144, mx := 1 }, { v := zEdge, my := 1 }, { v := 8191, k := 1, x := 3144, y := zEdge }, {}])

def noExGate (L : Nat) (prog : Nat → MemRow) : CanonicalDescriptor :=
  { memDescriptor L prog with polyGates := memBoolGates ++ [opGate, fxGate, zrGate] }

#guard checkSatBool (memDescriptor 2 zProg) noPub zWit = false
#guard checkSatBool (noExGate 2 zProg) noPub zWit = true

-- The production program's first-layer butterflies of operand `0` multiply by `zeta 1` (upper half)
-- and `q - zeta 1` (lower half), and a last-layer pair by `zeta 128`, as Algorithm 41 says.
#guard (mlProg (nttAddr 0 1 0)).zp == zeta 1 && (mlProg (nttAddr 0 1 128)).zp == q - zeta 1 &&
  (mlProg (nttAddr 0 8 0)).zp == zeta 128 && (mlProg (nttAddr 0 8 1)).zp == q - zeta 128 &&
  (mlProg (nttAddr 0 1 0)).ay == nttAddr 0 0 128

/-- A butterfly `x + zeta(1) y` computed with `zeta(2)`; the honest multiplier is the production
    program's, `(mlProg (nttAddr 0 1 0)).zp`. -/
def bfProg (z : Nat) (a : Nat) : MemRow := if a = 2 then { op := 1, ax := 0, ay := 1, zp := z } else {}

def bfWit : TableAssignment := mkWit (mCells [
  { v := 1, mx := 1 }, { v := 1, my := 1 }, { v := (1 + zeta 2) % q, x := 1, y := 1 }, {}])

#guard zeta 1 != zeta 2
#guard checkSatBool (memDescriptor 2 (bfProg (mlProg (nttAddr 0 1 0)).zp)) noPub bfWit = false
#guard checkSatBool (memDescriptor 2 (bfProg (zeta 2))) noPub bfWit = true

/-! ## The hint weight -/

def weightTable : EmitTable :=
  { name := "h", logRows := 0
    columns := (eBits ++ ["acc"]).map .committed ++ [.preprocessedValues "last" [1]] }

def weightDesc (withGate : Bool) : CanonicalDescriptor :=
  { tables := [weightTable]
    polyGates := boolGatesOf "h" eBits ++ (if withGate then [g_h_weight] else [])
    logupPulls := [], linmemBuses := [], beforeBounds := [], keccakCalls := [] }

def weightWit : TableAssignment :=
  mkWit fun col _ => if col == "acc" then some (Fp61.ofNat (omega + 1)) else bitCol "e" 6 0 col

#guard checkSatBool (weightDesc true) noPub weightWit = false
#guard checkSatBool (weightDesc false) noPub weightWit = true
-- No value of the six `e` bits rescues `acc = omega + 1`.
#guard (List.range 64).all fun e =>
  !checkSatBool (weightDesc true) noPub
    (mkWit fun col _ => if col == "acc" then some (Fp61.ofNat (omega + 1)) else bitCol "e" 6 e col)

/-! ## One flipped bit of `w1` -/

def w1Desc (withPull : Bool) : CanonicalDescriptor :=
  { tables := [
      { name := "h", logRows := 0
        columns := [.committed "o0", .preprocessedValues "live" [1], .preprocessedValues "ka0" [0]] },
      { name := "kin", logRows := 0
        columns := [.committed "blk", .committed "mw0", .preprocessedIndex "i"] }]
    polyGates := []
    logupPulls := if withPull then [pullIdx "h_k0" "h" "kin" "live" "mw0" (c "ka0") [c "o0"] [c "blk"]] else []
    linmemBuses := [], beforeBounds := [], keccakCalls := [] }

#guard (pullIdx "h_k0" "h" "kin" "live" "mw0" (c "ka0") [c "o0"] [c "blk"]) ∈ hPulls

def w1Wit : TableAssignment := mkWit fun col _ =>
  if col == "o0" then some (Fp61.ofNat 1) else if col == "blk" then some (Fp61.ofNat 0)
  else if col == "mw0" then some (Fp61.ofNat 1) else none

#guard checkSatBool (w1Desc true) noPub w1Wit = false
#guard checkSatBool (w1Desc false) noPub w1Wit = true

/-! ## A rejected SampleInBall candidate claimed accepted -/

def leTable : EmitTable :=
  { name := "st", logRows := 0
    columns := (stBytes ++ stDl ++ ["le", "cur"]).map .committed }

def leDesc (withGate : Bool) : CanonicalDescriptor :=
  { tables := [leTable]
    polyGates := boolGatesOf "st" (stBytes ++ stDl ++ ["le"]) ++ (if withGate then [g_st_le] else [])
    logupPulls := [], linmemBuses := [], beforeBounds := [], keccakCalls := [] }

def leWit (dl : Nat) : TableAssignment := mkWit fun col _ =>
  if col == "cur" then some (Fp61.ofNat (256 - tau)) else if col == "le" then some (Fp61.ofNat 1)
  else (bitCol "b" 8 (256 - tau + 1) col).orElse fun _ => bitCol "dl" 9 dl col

#guard checkSatBool (leDesc true) noPub (leWit 0) = false
#guard checkSatBool (leDesc false) noPub (leWit 0) = true
-- No value of the nine `dl` bits makes `le = 1` hold for `208 > 207`.
#guard (List.range 512).all fun dl => !checkSatBool (leDesc true) noPub (leWit dl)

end Dsig.Emit.MlDsa.Falsifiers
