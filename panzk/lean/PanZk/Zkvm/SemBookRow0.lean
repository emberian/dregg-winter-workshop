import PanZk.Zkvm.SemBookWP

/-! # `PanZk.Zkvm.SemBookRow0` — a book's row-0 calls, made once a run

A row-0 call (`SOp.callRow0 c t ..`) opens its callee's activation at physical row `0` of region
`t`. The executor (`panzk_zkvm::sem_vm`, `SemVmProgram::execute`) refuses one when region `t`'s
row `0` is already laid out ("a row-0 call to region `t`, whose row 0 is already laid out"), so a
run of a book makes at most one row-0 call to each region. `checkBookAnchors` asks that every
chained region be anchored at row `0` on every status-0 run; it does not ask that it be anchored
once, and a book whose entry anchors a table and then calls a region that anchors it again passes
it and cannot run.

`row0Once book entry` is the static condition, and it is conservative: among the regions a run
from `entry` can reach (through static or bounded callees, row-0 calls, adjacent calls of a
region to itself, and every region when some reachable call has a callee the scan does not bound,
`CallScan`), each
row-0 call is issued by the entry, the entry issues one row-0 call to that target, no other
reachable region issues one to it, and no reachable region calls the entry. The entry runs once,
so each target gets one row-0 call. The lane emitters refuse a book that fails it
(`PanZk.WitnessedCall.RecordBook.emitCallBook`, `PanZk.WitnessedCall.Run.emitRunBook`). -/

namespace PanZk.Zkvm.SemBookWP

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-- The calls of a region's operations: `n` the word count so far (each operation appends
`SOp.outs` words), `consts` the static constant wires, `row0` the targets of its row-0 calls (with
multiplicity), `callees` the callees of its other non-adjacent calls that the scan bounds, `self`
whether it makes an adjacent call (its next lane), `dynamic` whether some call's callee is not
bounded. Guards are ignored: a guarded call may run.

A callee is bounded when it is a static constant, or `kb + k` (an `add` of a constant `kb` and a
wire `k`) after a trap under the call's own guard that fires unless `k < m` for a constant `m`
(`requireLtW k m` emits `ltu k m`, `not`, `and g`, `trap`): a status-0 run that makes the call
under guard `g` passed that trap with `g` set, so `k < m` and the callee is one of
`kb, …, kb + m - 1`. `lts`, `nots`, `ands`, `adds` record those operations' operands by wire and
`below` the bounds `(g, k, m)` the traps give. -/
structure CallScan where
  n : Nat
  consts : List (Nat × Nat)
  row0 : List Nat
  callees : List Nat
  self : Bool
  dynamic : Bool
  lts : List (Nat × Nat × Nat) := []
  nots : List (Nat × Nat) := []
  ands : List (Nat × Nat × Nat) := []
  adds : List (Nat × Nat × Nat) := []
  below : List (Nat × Nat × Nat) := []

/-- The callees a non-constant callee wire `k` under guard `c` may name, when the scan bounds it. -/
def boundedCallees (st : CallScan) (c k : Nat) : Option (List Nat) := do
  let (_, x, y) ← st.adds.find? (·.1 == k)
  let kb ← lookupConstNat st.consts x
  let (_, _, m) ← st.below.find? fun b => b.1 == c && b.2.1 == y
  if kb + m ≤ 2 ^ 64 then some ((List.range m).map (kb + ·)) else none

/-- The bound `(g, k, m)` a trap on wire `t` gives: `t = and g b`, `b = not l`, `l = ltu k m` with
`m` a constant. -/
def trapBound (st : CallScan) (t : Nat) : Option (Nat × Nat × Nat) := do
  let (_, g, b) ← st.ands.find? (·.1 == t)
  let (_, l) ← st.nots.find? (·.1 == b)
  let (_, k, mw) ← st.lts.find? (·.1 == l)
  let m ← lookupConstNat st.consts mw
  some (g, k, m)

def stepCallScan (st : CallScan) : SOp → CallScan
  | .const c => { st with n := st.n + 1, consts := (st.n, c.toNat) :: st.consts }
  | .ltu a b => { st with n := st.n + 1, lts := (st.n, a, b) :: st.lts }
  | .not a => { st with n := st.n + 1, nots := (st.n, a) :: st.nots }
  | .and a b => { st with n := st.n + 1, ands := (st.n, a, b) :: st.ands }
  | .add a b => { st with n := st.n + 1, adds := (st.n, a, b) :: st.adds }
  | .trap t => match trapBound st t with
    | some bd => { st with below := bd :: st.below }
    | none => st
  | .callRow0 _ t _ _ _ => { st with n := st.n + 1, row0 := t :: st.row0 }
  | .call c k _ _ _ adj =>
    if adj then { st with n := st.n + 1, self := true }
    else match lookupConstNat st.consts k with
      | some kv => { st with n := st.n + 1, callees := kv :: st.callees }
      | none => match boundedCallees st c k with
        | some ks => { st with n := st.n + 1, callees := ks ++ st.callees }
        | none => { st with n := st.n + 1, dynamic := true }
  | op => { st with n := st.n + op.outs }

def callScan (src : SemSrc) : CallScan :=
  src.ops.foldl stepCallScan { n := 2 + src.ncarry, consts := [], row0 := [], callees := [], self := false, dynamic := false }

/-- The regions a run of `src` may activate. -/
def regionCallees (book : SemBook) (src : SemSrc) : List Nat :=
  let s := callScan src
  s.callees ++ s.row0 ++ (if s.self then [src.regionId] else []) ++
    (if s.dynamic then book.srcs.map SemSrc.regionId else [])

/-- The regions a run from `entry` may activate, `entry` included. -/
def reachableRegions (book : SemBook) (entry : Nat) : List Nat :=
  (List.range book.srcs.length).foldl
    (fun acc _ =>
      (acc ++ book.srcs.flatMap fun s => if acc.contains s.regionId then regionCallees book s else []).eraseDups)
    [entry]

/-- **Every row-0 call of a run from `entry` is the only one to its target.** -/
def row0Once (book : SemBook) (entry : Nat) : Bool :=
  let reach := reachableRegions book entry
  let srcs := book.srcs.filter fun s => reach.contains s.regionId
  let issued := srcs.flatMap fun s => (callScan s).row0.map fun t => (s.regionId, t)
  let entryCalled := srcs.any fun s => (regionCallees book s).contains entry
  issued.all fun (s, t) => s == entry && !entryCalled && (issued.filter (·.2 == t)).length == 1

/-! ## The condition on small books -/

/-- An entry that anchors region 1 at row 0 and then calls region 2. -/
def anchorThenCall : SemSrc := SP.region 0 "anchor_then_call" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let _ ← SP.callRow0 one 1 z z [z]
  let two ← SP.const 2#64
  SP.callC one two z z []

/-- A region that anchors region 1 at row 0 itself. -/
def anchorAgain : SemSrc := SP.region 2 "anchor_again" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  SP.callRow0 one 1 z z [z]

/-- A region that anchors nothing. -/
def plain : SemSrc := SP.region 2 "plain" 1 do
  let one ← SP.const 1#64
  return one

/-- An entry that calls region 2 twice. -/
def callTwice : SemSrc := SP.region 0 "call_twice" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let _ ← SP.callC one two z z []
  SP.callC one two z z []

/-- An entry that anchors region 1, then dispatches by its argument `k`: it requires `k < 2` and
calls region `2 + k`. -/
def anchorThenDispatch : SemSrc := SemM.region 0 "anchor_then_dispatch" 1 (do
  let z ← constW 0#64
  let _ ← callRow0W 1 z z [z]
  let k ← arg0W
  let two ← constW 2#64
  requireLtW k two
  let kb ← constW 2#64
  let callee ← addW kb k
  callW callee z z [])

/-- The dispatch region with no bound on `k`. -/
def anchorThenAnyCall : SemSrc := SemM.region 0 "anchor_then_any_call" 1 (do
  let z ← constW 0#64
  let _ ← callRow0W 1 z z [z]
  let k ← arg0W
  let kb ← constW 2#64
  let callee ← addW kb k
  callW callee z z [])

def plain3 : SemSrc := SP.region 3 "plain3" 1 do
  let one ← SP.const 1#64
  return one

def onceBook : SemBook :=
  { name := "row0_once", hashKind := .turboShake12, rootMode := .retWord, srcs := [anchorThenCall, staticReadsTbl, plain] }

def twiceBook : SemBook :=
  { name := "row0_twice", hashKind := .turboShake12, rootMode := .retWord, srcs := [anchorThenCall, staticReadsTbl, anchorAgain] }

def calleeAnchorsBook : SemBook :=
  { name := "row0_callee", hashKind := .turboShake12, rootMode := .retWord, srcs := [callTwice, staticReadsTbl, anchorAgain] }

def dispatchBook : SemBook :=
  { name := "row0_dispatch", hashKind := .turboShake12, rootMode := .retWord, srcs := [anchorThenDispatch, staticReadsTbl, plain, plain3] }

def anyCallBook : SemBook :=
  { name := "row0_any_call", hashKind := .turboShake12, rootMode := .retWord, srcs := [anchorThenAnyCall, staticReadsTbl, plain, plain3] }

/-- A callee bounded by a trap under the call's guard (`2 + k` with `k < 2`) names regions 2 and 3,
neither the entry: accepted. Without the bound the call may name the entry: refused. -/
example : (callScan anchorThenDispatch).callees = [2, 3] ∧ row0Once dispatchBook 0 = true ∧
    row0Once anyCallBook 0 = false := by
  decide +kernel

/-- The entry anchors region 1 once and calls a region that does not: accepted, while the same
entry calling a region that anchors region 1 again, or an entry calling twice a region that
anchors it, is refused. -/
example : row0Once onceBook 0 = true ∧ row0Once twiceBook 0 = false ∧ row0Once calleeAnchorsBook 0 = false := by
  decide +kernel

end PanZk.Zkvm.SemBookWP
