import Dsig.Sheetpan.Fibers

/-!
# `Dsig.Sheetpan.Route`: what the lanes of an opening's draws read of its transcript

A child slot has a lane of 32 words a draw, its route. `route` copies the
draw's raw word from the transcript, writes the draw's place in the tree of
each stage, and gives every lane the root of each tree the slot
authenticates. It also ties the coins on the shared lane of the slot's fiber
segment to the transcript's, and the last stage's fold to the read port of
the final codeword.

Segments: `0` the transcript's data, `1` the route, `2` the fibers, `3` the
read ports, `4` the segment of the table's own root. Parameters: `0` the
number of draws; `1`, `2`, `3` the words of the first raw draw, first coin
and second coin; `4` the word of the first later root; `5` the word of the
table's root in segment 4; `6` the word variables of a fiber lane; `7` the
trees the slot authenticates; `8` the word of its first read port; `9` the
schedule.

Words of a lane: `0` the raw draw, `1 + st` the place in the tree of stage
`st`, `4 + 6 st` its root. `Dsig.Sheetpan.RouteSound` states what a
satisfying table holds.
-/

namespace Dsig.Sheetpan.Route

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P)

set_option autoImplicit false

def span (src : Nat) (base : Ex) (stride : Nat) (dst : Nat) (target step n : Ex) (width : Nat) (copy : Bool) : TLink :=
  { srcSeg := .lit src, srcBase := base, srcStride := .lit stride, dstSeg := .lit dst, dstBase := target,
    dstStride := step, count := n, pairs := ofList ((List.range width).map fun i => (.lit i, .lit i)), copy }

/-- The root of stage `st`'s tree: the table's own, or one the transcript absorbs. -/
def rootLink (st : Nat) : TLink :=
  if st = 0 then span 4 (P 5) 0 1 4 0 1 6 true
  else span 0 (P 4 + .lit (8 * (st - 1))) 0 1 (.lit (4 + 6 * st)) 0 1 6 true
/-- Lane `q + 1` has the root of lane `q`. -/
def chainLink (st : Nat) : TLink :=
  span 1 (.lit (4 + 6 * st)) 5 1 (.lit (4 + 6 * st + 32)) 5 (P 0 - 1) 6 true

def draws : TLink := span 0 (P 1) 0 1 0 5 (P 0) 1 true
def alphas (s : Sched) : TLink :=
  span 0 (P 2) 6 2 (.shl (.lit coins) (P 6) + .lit (8 * alphaAt 0)) 3 (.lit s.steps) 5 false
def betas (s : Sched) : TLink :=
  span 0 (P 3) 3 2 (.shl (.lit coins) (P 6) + .lit (8 * betaAt 0)) 3 (.lit s.steps) 5 false
def lastFold : TLink :=
  { srcSeg := 2, srcBase := .lit (8 * foldAt 2), srcStride := P 6, dstSeg := 3, dstBase := P 8, dstStride := 3,
    count := P 0, pairs := ofList ((List.range 5).map fun i => (.lit i, .lit i)), copy := false }

/-- Bits of the raw draw below those that place it in the tree of stage `st`. -/
def dropped (s : Sched) (st : Nat) : Nat := s.start (st + 1) - s.k0
/-- The height of stage `st`'s tree. -/
def height (s : Sched) (st : Nat) : Nat := s.dom - s.k0 - dropped s st

def placeRow (s : Sched) (st : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [] (2 ^ height s st - 1),
    b := wlin [wt 0 (if dropped s st = 0 then 0 else srl (dropped s st))], c := wlin [wt (1 + st)], dst := some 0 }

def places (s : Sched) : Many TWRow :=
  .app (.one (placeRow s 0)) (.app (.when (.lt 1 (P 7)) (.one (placeRow s 1))) (.when (.lt 2 (P 7)) (.one (placeRow s 2))))

def links (s : Sched) : Many TItem :=
  .app (.one (.link draws)) (.app (.one (.link (alphas s))) (.one (.link (betas s))))
def rootLinks : Many TItem :=
  .app (.app (.one (.link (rootLink 0))) (.one (.link (chainLink 0))))
    (.app (.when (.lt 1 (P 7)) (.app (.one (.link (rootLink 1))) (.one (.link (chainLink 1)))))
      (.when (.lt 2 (P 7)) (.app (.one (.link (rootLink 2))) (.one (.link (chainLink 2))))))

/-- The rows of one slot's route. -/
def route : Tmpl := bySched (P 9) fun s =>
  .app (links s) (.app (.when (.lt 2 (P 7)) (.one (.link lastFold))) (.app rootLinks
    (.one (.word { seg := 1, laneVars := 7, wordVars := 5, rows := places s }))))

end Dsig.Sheetpan.Route
