import Dsig.Sheetpan.Weight

/-!
# `Dsig.Sheetpan.Pool`: one opening of several tables, and what it reads of each

One opening of `n = 2 ^ k` tables has one stream, recorded in the first
table's data segment, whose rows combine the tables: `Forest.head` their
claims and weights, `Forest.fibers` their folded fibers. Each other table has
its lanes, its weight and its fibers in segments of its own. The pieces here
are those rows with the links that bring them the other tables' values:

* `head`: the claim `sigma_i` of every other table, then `Forest.head`.
  Segments: `i` the data of table `i`. Parameters: those of `Forest.head`,
  then for each table `i` the word of its `sigma_i` in its data.
* `last`: the claim after the last round, in the cell that `Forest.head`
  checks. Segment `0`; parameters `0` its cell, `1` that cell.
* `weightIn`: the weight of one table. Segments `0` its weight segment, `1` the
  first table's data; parameters `0` the cell of `W_i`, `1` the schedule.
* `fibers`: every other table's stage-0 folds and the index weights, then
  `Forest.fibers`. Segments: `i` the fibers of table `i`, `n` the one that
  holds the index weights. Parameters: those of `Forest.fibers`, then `7` the
  word of `e_0`, a cell apart, and at `8 + i` the word variables of a lane of
  table `i`'s fibers.

`Dsig.Sheetpan.PoolSound` states what they bring.
-/

namespace Dsig.Sheetpan.Pool

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P v nT k)

set_option autoImplicit false

/-- `n` extension elements, five words each. -/
def carry (src base stride dst target step n : Ex) (copy : Bool) : TLink :=
  { srcSeg := src, srcBase := base, srcStride := stride, dstSeg := dst, dstBase := target, dstStride := step,
    count := n, pairs := ofList ((List.range 5).map fun i => (.lit i, .lit i)), copy }

/-- `sigma_i` for `i = v 0 + 1`. -/
def sigmaIn : TLink :=
  carry (v 0 + 1) (.param (5 + 3 * k + 2 * nT + (v 0 + 1))) 3 0 (8 * Forest.sigma (v 0 + 1)) 3 1 true
def head : Tmpl := .app (.range (nT - 1) (.one (.link sigmaIn))) Forest.head

/-- A single element's links keep the strides `3` the key was registered with. -/
def last : Tmpl := .one (.link (carry 0 (8 * P 0) 3 0 (8 * P 1) 3 1 true))

def weightIn : Tmpl := bySched (P 1) fun s =>
  .one (.link (carry 0 (.lit (Weight.globalWord (Weight.dim s))) 3 1 (8 * P 0) 3 1 false))

/-- The folds of table `i = v 0 + 1`. -/
def foldsIn : TLink :=
  carry (v 0 + 1) (8 * P 4) (.param (8 + (v 0 + 1))) 0 (8 * (P 5 + v 0)) 11 (P 0) true
def indexIn : TLink := carry (P 1) (P 7) 3 0 (8 * (256 * P 2 + P 3)) 3 (P 1) true
def fibers : Tmpl :=
  .app (.range (P 1 - 1) (.one (.link foldsIn))) (.app (.one (.link indexIn)) Forest.fibers)

end Dsig.Sheetpan.Pool
