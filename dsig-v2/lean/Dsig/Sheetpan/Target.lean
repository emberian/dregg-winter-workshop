import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.Target`: the inner target of the unified prefix

The rows `dsig-sheetpan` registers in its `main` segment to combine the
final claims of the child's structured regions into the target its inner
sum-check must meet, written by Horner's rule in the mixer `alpha`:

    acc   = alpha * coeffs + cw
    acc   = alpha * (alpha * (alpha * acc + ind) + read) + tval     (with the lookup)
    acc   = alpha * acc
    acc   = alpha * acc + (a_k + gamma_k * (b_k + gamma_k * c_k))   for each triple k
    total = alpha ^ np * acc + correction

All values are cells of `main`, one per 512-bit slot, addressed by slot
number `i` (lane `i / 512`, slot `i % 512` of a region of 16 lanes). The
triples come in the order the Rust passes them: the byte-extension finals
last to first, then the word finals last to first. `gamma_k` is
`gammaBe` for the first `nBe` triples and `gammaW` after. `np ≥ 1` is the
number of the child's prior claims, which take the powers `alpha ^ 0` to
`alpha ^ (np - 1)` of the same Horner sum (`Dsig.Sheetpan.Claims`); its
power is a chain of `np - 1` products after the total's slot.

`Dsig.Sheetpan.TargetSound.total_eq` states what every satisfying table holds.

Segment 0 of the piece is `main`, segment 1 the claims segment.
-/

namespace Dsig.Sheetpan.Target

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gen.Ex

set_option autoImplicit false

/-- The slot of the correction; the rows use the slots after it. -/
def base : Nat := 7500
/-- The registered child has at most this many final triples. -/
def maxTriples : Nat := 128

/-! Parameter words: `0` lookup (nonzero for the 29-variable profile),
`1` alpha, `2` gammaW, `3` gammaBe, `4` read, `5` tval, `6` number of
triples, `7` how many of them are byte-extension finals, `8` cw, `9` coeffs,
`10` the lookup's indicator target, `11` the claims word receiving the
total, `12` np, then `a, b, c` of each triple. -/

def P (i : Nat) : Ex := .param (.lit i)
def v (i : Nat) : Ex := .var i

/-- Slot `i` of `main`, squared `frob` times. -/
def atT (i : Ex) (frob : Ex := 0) : TTerm := { slot := i % 512, frob, lane := .fixed (i / 512) }

def single (t : TTerm) : TLin := { terms := [t] }

/-- `dst = a * b + c`. -/
def gate (a b c : TTerm) (dst : Ex) : TRow :=
  { start := 0, count := 1, a := single a, b := single b,
    c := { terms := [c, atT dst], sort := true }, dst := some 1 }

/-- Three slots for the lookup terms when there is a lookup, else none. -/
def look : Ex := .ite (P 0) 3 0
def cell (j : Nat) : Ex := .param (12 + 3 * v 0 + lit j)
def gammaT : Ex := .ite (.lt (v 0) (P 7)) (P 3) (P 2)

def first : TRow := gate (atT (P 1)) (atT (P 9)) (atT (P 8)) (lit (base + 1))

def lookRow : TRow :=
  gate (atT (P 1)) (atT (lit (base + 1) + v 0))
    (atT (.param (.ite (.lt (v 0) 1) 10 (.ite (.lt (v 0) 2) 4 5)))) (lit (base + 2) + v 0)

def lookups : Many TRow := .when (P 0) (.range 3 (.one lookRow))

def scale : TRow :=
  { start := 0, count := 1, a := single (atT (P 1)), b := single (atT (lit (base + 1) + look)),
    c := { terms := [atT (lit (base + 2) + look)], sort := true }, dst := some 0 }

def at3 (j : Nat) : Ex := lit (base + j) + look + 3 * v 0

/-- Triple `k = v 0`: the inner sum, the triple, and the next accumulator. -/
def innerRow : TRow := gate (atT gammaT) (atT (cell 3)) (atT (cell 2)) (at3 3)
def tripleRow : TRow := gate (atT gammaT) (atT (at3 3)) (atT (cell 1)) (at3 4)
def accRow : TRow := gate (atT (P 1)) (atT (at3 2)) (atT (at3 4)) (at3 5)

def triple : Many TRow := .app (.one innerRow) (.app (.one tripleRow) (.one accRow))

/-- The slot of the total. -/
def resultT : Ex := lit (base + 3) + look + 3 * P 6

/-- `alpha ^ (i + 2)` for `i < np - 1`, after the total. -/
def powCell (i : Ex) : Ex := resultT + 1 + i

/-- `dst = a * b`. -/
def mul (a b : TTerm) (dst : Ex) : TRow :=
  { start := 0, count := 1, a := single a, b := single b, c := { terms := [atT dst], sort := true },
    dst := some 0 }

/-- `alpha ^ (i + 2)` for `i = v 0`. -/
def powRow : TRow := mul (atT (P 1)) (atT (.ite (v 0) (powCell (v 0 - 1)) (P 1))) (powCell (v 0))

/-- The slot of `alpha ^ np`. -/
def powNp : Ex := .ite (P 12 - 1) (powCell (P 12 - 2)) (P 1)

def last : TRow :=
  gate (atT powNp) (atT (lit (base + 2) + look + 3 * P 6)) (atT (lit base)) resultT

def region : TRegion :=
  { seg := 0, laneVars := 4, slotVars := 9, tailEnd := some 0,
    rows := .app (.one first) (.app lookups (.app (.one scale)
      (.app (.range (P 6) triple) (.app (.range (P 12 - 1) (.one powRow)) (.one last))))) }

/-- The total also lands in the claims segment, which writes it itself. -/
def link : TLink :=
  { srcSeg := 0, srcBase := 8 * resultT, dstSeg := 1, dstBase := P 11,
    pairs := .range 5 (.one (v 0, v 0)), copy := false }

def template : Tmpl := .app (.one (.region region)) (.one (.link link))

end Dsig.Sheetpan.Target
