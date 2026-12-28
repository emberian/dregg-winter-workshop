import Dsig.Sheetpan.Fibers

/-!
# `Dsig.Sheetpan.Weight`: the ring-switching weight of a table at the coins

The verifier's weight of a claim at the coins `r` is
`sum_(i < 320) c_i prod_j (1 + r_j + z_j ^ (2 ^ i))`
(`BinPcsVerify.frobEval`), `z` the claim's word coordinates and `c` the ring
coefficients. The rows take sixteen lanes of twenty exponents: lane `l` holds
`z_j ^ (2 ^ (20 l))`, each lane's from the lane before by twenty squarings,
and the products over `j` for the exponents `20 l + i`.

Segments: `0` the weight's, `1` the one that holds the coefficients and the
coins, `2` the one that holds the point. Parameters: `0` the region's lane
variables; `1` the cell of `c_0`; `2` the word of `z_0`, a cell apart; `3` the
word of the first coin, one every 64 words; `4` whether the weight closes the
sum-check here, with `5` the cell of the last claim and `6` the word of the
final polynomial's value; `7` the schedule. With `4` zero the weight is left
in `cell dim` of the coins' block. `Dsig.Sheetpan.WeightSound` states both.
-/

namespace Dsig.Sheetpan.Weight

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)

set_option autoImplicit false

def lanes : Nat := 16
/-- Exponents of a lane. -/
def powers : Nat := 20

/-- Word coordinates of the claim: the folds and the final variables. -/
def dim (s : Sched) : Nat := s.steps + 9

variable (n : Nat)

/-- Slots of a lane: the coefficients, the coordinates, the products, the sum. -/
def pointAt (j : Nat) : Nat := powers + j
def productAt (i j : Nat) : Nat := powers + n + i * n + j
def sumAt : Nat := powers + n + powers * n
/-- The last eight slots of the first lanes hold the coins, and after them
    the last claim or the weight, and the final value. -/
def global (i : Nat) : TTerm := { slot := .lit (504 + i % 8), lane := .fixed (.lit (i / 8)) }
def globalWord (i : Nat) : Nat := ((i / 8) * 512 + 504 + i % 8) * 8

def copyOf (src : Nat) (base : Ex) (stride : Nat) (to' count : Nat) : TLink :=
  { srcSeg := .lit src, srcBase := base, srcStride := .lit stride, dstSeg := 0, dstBase := .lit to', dstStride := 3,
    count := .lit count, pairs := ofList ((List.range 5).map fun i => (.lit i, .lit i)) }

def coeffLink (l : Nat) : TLink := copyOf 1 ((P 1 + .lit (l * powers)) * 8) 3 (l * 512 * 8) powers
def pointLink : TLink := copyOf 2 (P 2) 3 (powers * 8) n
def coinLink (b : Nat) : TLink := copyOf 1 (P 3 + .lit (64 * (8 * b))) 6 (globalWord (8 * b)) (min (n - 8 * b) 8)
def claimLink : TLink := copyOf 1 (P 5 * 8) 3 (globalWord n) 1
def valueLink : TLink := copyOf 1 (P 6) 3 (globalWord (n + 1)) 1

/-- A coordinate of a lane is the one of the lane before, squared twenty times. -/
def advanceRow (j : Nat) : TRow :=
  { start := 1, count := .lit (lanes - 1), a := lin [], b := lin [],
    c := lin [{ slot := .lit (pointAt j) }, { slot := .lit (pointAt j), frob := .lit powers, lane := .shift 0 1 }], dst := some 0 }

/-- The product over the first `j + 1` coordinates for exponent `i`. -/
def productRow (i j : Nat) : TRow :=
  { start := 0, count := .lit lanes, a := lin [{ slot := .lit (if j = 0 then i else productAt n i (j - 1)) }],
    b := lin [global j, { slot := .lit (pointAt j), frob := .lit i }] Forest.one, c := lin [{ slot := .lit (productAt n i j) }],
    dst := some 0 }

def sumRow : TRow :=
  { start := 0, count := .lit lanes, a := lin [], b := lin [],
    c := lin ({ slot := .lit (sumAt n) } :: (List.range powers).map fun i => { slot := .lit (productAt n i (n - 1)) }), dst := some 0 }

def total : TLin := lin ((List.range lanes).map fun l => { slot := .lit (sumAt n), lane := .fixed (.lit l) })
/-- The weight times the final value is the last claim. -/
def closeRow : TRow := { start := 0, count := 1, a := total n, b := lin [global (n + 1)], c := lin [global n] }
def leaveRow : TRow := { start := 0, count := 1, a := total n, b := lin [] Forest.one, c := lin [global n], dst := some 0 }

def rows : List TRow :=
  (List.range n).map advanceRow ++ ((List.range powers).flatMap fun i => (List.range n).map (productRow n i)) ++ [sumRow n]

def weightItems : Tmpl :=
  .app (ofList (((List.range lanes).map coeffLink ++ [pointLink n] ++ (List.range ((n + 7) / 8)).map (coinLink n)).map .link))
    (.app (.when (P 4) (.app (.one (.link (claimLink n))) (.one (.link (valueLink n)))))
      (.one (.region { seg := 0, laneVars := P 0, slotVars := 9,
                       rows := .app (ofList (rows n)) (.app (.when (P 4) (.one (closeRow n))) (.when (1 - P 4) (.one (leaveRow n)))) })))

def weight : Tmpl := bySched (P 7) fun s => weightItems (dim s)

end Dsig.Sheetpan.Weight
