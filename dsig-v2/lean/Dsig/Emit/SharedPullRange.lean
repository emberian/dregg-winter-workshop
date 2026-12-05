import Dsig.Ir.LogUpBridge
import Dsig.Ir.SatFast

/-! # `Dsig.Emit.SharedPullRange`: two tables range-checked by one multiplicity column

A LogUp pull with two source terms over different tables: the selected rows of `a.x` and every
row of `b.y` are looked up in the 8-row range table `rng.v = 0, …, 7`, balanced against the one
multiplicity column `rng.m`. With a pull per source table, `rng` would need two multiplicity
columns.

`sharedPullRangeDescriptor` is emitted to `crates/dsig-piop/descriptors/shared_pull_range.dsig.cbor`
for the Rust prove/verify tests of the same construct. The `#guard`s below run `checkSatBool` on
the honest assignment and on one-cell mutations, each named by what it changes.
-/
namespace Dsig.Emit.SharedPull

open Dsig.Ir Dsig.Piop

def sharedPullRangeDescriptor : CanonicalDescriptor where
  tables := [
    { name := "a", logRows := 2, columns := [.committed "x", .committed "s"] },
    { name := "b", logRows := 2, columns := [.committed "y"] },
    { name := "rng", logRows := 3, columns := [.preprocessedIndex "v", .committed "m"] }]
  polyGates := [mkBoolGate "s_bool" "a" "s"]
  logupPulls := [{
    name := "range_3", source := "a", target := "rng", selector := .col "s",
    multiplicity := "m", sourceTuple := [.col "x"], targetTuple := [.col "v"],
    extraSources := [⟨"b", .const 1, [.col "y"]⟩] }]
  linmemBuses := []
  beforeBounds := []
  keccakCalls := []

/-- The descriptor with the second source term dropped: the same multiplicity column then has to
count `a.x` alone. -/
def withoutSecondSource : CanonicalDescriptor :=
  { sharedPullRangeDescriptor with
    logupPulls := sharedPullRangeDescriptor.logupPulls.map ({ · with extraSources := [] }) }

/-- Columns of the honest assignment: `a.x = [1, 5, 7, 9]` with row 3 unselected (`9` is out of
range and not looked up), `b.y = [0, 5, 3, 7]`, and `rng.m` counting `1, 5, 7` from `a` and
`0, 5, 3, 7` from `b`. -/
def honestCols (ax as by_ m : List Nat) : FinAssign :=
  ⟨[("a", "x", ax.map Fp61.ofNat), ("a", "s", as.map Fp61.ofNat), ("b", "y", by_.map Fp61.ofNat),
    ("rng", "m", m.map Fp61.ofNat)]⟩

def honestA : List Nat := [1, 5, 7, 9]
def honestS : List Nat := [1, 1, 1, 0]
def honestB : List Nat := [0, 5, 3, 7]
def honestM : List Nat := [1, 1, 0, 1, 0, 2, 0, 2]

def accepts (d : CanonicalDescriptor) (ax as by_ m : List Nat) : Bool :=
  let w := (honestCols ax as by_ m).toAssign
  checkSatBool d w w

#guard (validateDescriptor sharedPullRangeDescriptor).isOk
#guard decodeDescriptorBytes (encodeDescriptorBytes sharedPullRangeDescriptor) ==
  some sharedPullRangeDescriptor

-- The honest assignment holds.
#guard accepts sharedPullRangeDescriptor honestA honestS honestB honestM

-- `a.x[1] = 8`, out of the range `0 .. 7`, on a selected row.
#guard !accepts sharedPullRangeDescriptor [1, 8, 7, 9] honestS honestB honestM
-- `b.y[0] = 8`, out of range, on the second source table.
#guard !accepts sharedPullRangeDescriptor honestA honestS [8, 5, 3, 7] honestM
-- The same with every in-range value counted (`a`: 1, 5, 7; `b`: 5, 3, 7): only the unmatched
-- `8` is wrong, so a checker that dropped out-of-range rows of the second table would accept it.
#guard !accepts sharedPullRangeDescriptor honestA honestS [8, 5, 3, 7] [0, 1, 0, 1, 0, 2, 0, 2]
-- The honest columns with the multiplicities of `a` alone: a checker that skipped the second
-- source term would accept it.
#guard !accepts sharedPullRangeDescriptor honestA honestS honestB [0, 1, 0, 0, 0, 1, 0, 1]
-- `rng.m[5] = 1` where `5` occurs twice.
#guard !accepts sharedPullRangeDescriptor honestA honestS honestB [1, 1, 0, 1, 0, 1, 0, 2]
-- `rng.m[3] = 2` where `3` occurs once (a multiplicity one too high).
#guard !accepts sharedPullRangeDescriptor honestA honestS honestB [1, 1, 0, 2, 0, 2, 0, 2]
-- Selecting the unselected out-of-range row `a.x[3] = 9`.
#guard !accepts sharedPullRangeDescriptor honestA [1, 1, 1, 1] honestB honestM
-- A selector of `2` (the booleanity gate and the pull's own 0/1 check both refuse it).
#guard !accepts sharedPullRangeDescriptor honestA [2, 1, 1, 0] honestB honestM
-- Without the booleanity gate, a selector of `2` whose weight the multiplicities do match
-- (`rng.m[1] = 2`) is refused by the pull's own `0`/`1` check alone.
#guard accepts { sharedPullRangeDescriptor with polyGates := [] } honestA honestS honestB honestM
#guard !accepts { sharedPullRangeDescriptor with polyGates := [] } honestA [2, 1, 1, 0] honestB
  [1, 2, 0, 1, 0, 2, 0, 2]
-- The multiplicities count both tables: without the second source term they do not balance,
-- and the multiplicities of `a` alone do.
#guard !accepts withoutSecondSource honestA honestS honestB honestM
#guard accepts withoutSecondSource honestA honestS honestB [0, 1, 0, 0, 0, 1, 0, 1]

/-- The honest assignment satisfies the descriptor (`checkSatBool_iff_sat`). -/
theorem honest_sat :
    Sat sharedPullRangeDescriptor (honestCols honestA honestS honestB honestM).toAssign
      (honestCols honestA honestS honestB honestM).toAssign :=
  (checkSatBool_iff_sat _ _ _).mp (by decide)

/-- The pull's source rows, `4 + 4`, are fewer than `p61`, the hypothesis of
`logupPullSat_sound_source_row`. -/
theorem range_3_source_rows :
    pullSourceRows sharedPullRangeDescriptor (sharedPullRangeDescriptor.logupPulls.head (by decide))
      = 8 := by decide

end Dsig.Emit.SharedPull
