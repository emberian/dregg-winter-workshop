-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Lower
import SolanaLift.Surface.Expand
import SolanaLift.Surface.Opt
import SolanaLift.Surface.Sink
import SolanaLift.Surface.Color
import SolanaLift.Surface.Layout

/-!
# The compiler

`S.compile` takes a statement to the slots of an sBPF program. The passes are functions of the term and of a `Hints`
that a search fills in: the plans for products and quotients, the loads to make again, the allocation. The search is not
part of what is proved, for the passes are right for all hints.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf Std

set_option autoImplicit false

structure Hints where
  plan : Nat → Plan
  keep : Var → Bool
  zero : Nat → Bool
  alloc : Alloc
  /-- Some variables are in the stack. -/
  stack : Bool := false

/-- `r0` is the untouched zero at the `i`-th `acc` where `z i` says so. -/
def T.zeros (z : Nat → Bool) : T → Nat → T × Nat
  | .ins i k, n => let (k, n) := k.zeros z n; (.ins i k, n)
  | .ite c t e, n => let (t, n) := t.zeros z n; let (e, n) := e.zeros z n; (.ite c t e, n)
  | .join b k, n => let (b, n) := b.zeros z n; let (k, n) := k.zeros z n; (.join b k, n)
  | .loop b, n => let (b, n) := b.zeros z n; (.loop b, n)
  | .sure c k, n => let (k, n) := k.zeros z n; (.sure c k, n)
  | .acc _, n => (.acc (z n), n + 1)
  | t, n => (t, n)

/-- What holds at the start: the runtime puts the input at a fixed address. -/
def atStart : Facts := [.rng vIn 0x400000000 0x400000000, .rng vZ 0 0]

/-- The term with the machine's instructions, each use of a loaded word with a load of its own. -/
def S.first (plan : Nat → Plan) (N : Nat) (s : S) : T :=
  let (t, n) := s.lower (.fail 1) N
  let t := ((t.opt (fun _ => true) atStart).1.trees none)
  -- the passes take new variables from `n` on
  let (t, n, _) := if t.under n then t.expand plan n 0 else (t, n, 0)
  if t.under n then (t.again [] n).1 else t

/-- What the hints on loads and on `r0` do to it, and the stores in their places. -/
def T.second (h : Hints) (t : T) : Option T :=
  (((t.opt h.keep atStart).1.opt h.keep atStart).1.strip.sink [] []).map fun t => (t.zeros h.zero 0).1

/-- The term of a statement whose variables are below `N`, before the allocation. -/
def S.term (h : Hints) (N : Nat) (s : S) : Option T := (s.first h.plan N).second h

/-- The code. -/
def S.tree (h : Hints) (N : Nat) (s : S) : Option A := ((s.term h N).bind (T.compile h.alloc h.stack)).map fun a => a.tidy []

def S.compile (h : Hints) (N : Nat) (s : S) : Option (List (Option Insn)) := (s.tree h N).bind A.text

/-! ## The search for hints -/

namespace Search
open Color

/-- The square root, for a denominator that is a square. -/
def sqrt (n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [0:33] do
    let y := x + 2 ^ (32 - i)
    if y * y ≤ n then x := y
  return x

def splitPlan (A B : Nat) (d : Nat × Nat) : Option Plan :=
  if 0 < d.1 ∧ d.2 * B + d.2 < 2 ^ 64 ∧ (A * B + (d.1 - 1)) / d.1 < 2 ^ 64 then some (.split A B d.1 d.2) else none

/-- The cheapest plan that the bounds allow. -/
def planOf (s : Seen) : Plan :=
  let r := sqrt s.d.1
  -- the guards as weak as they can be: the optimizer may know less than `T.seen`
  if s.a.2 * s.b.2 < 2 ^ 64 then if s.b.2 ≤ s.a.2 then .fit (top / max 1 s.b.2) s.b.2 else .fit s.a.2 (top / max 1 s.a.2)
  else if let some p := splitPlan s.a.2 s.b.2 s.d then p
  else if let some p := splitPlan s.b.2 s.a.2 s.d then .swap p
  else if s.d.1 = s.d.2 ∧ 1 < s.d.1 ∧ r * r = s.d.1 then
    -- up to where the plan is right for operands of this kind
    let c (A : Nat) := A / r * r + r * (A / r) + r + r < 2 ^ 64 ∧ (A * A + (r * r - 1)) / (r * r) < 2 ^ 64
    let A := s.d.1 * 4
    if c A then .root r (min s.a.2 A) (min s.b.2 A) else .wide
  else
    let H := s.d.2
    match (List.range 31).reverse.find? fun s => decide (H * 2 ^ (s + 1) * 2 < 2 ^ 64 ∧ H / 2 ^ (s + 1) * H < 2 ^ 64) with
    | some k => if s.le.1 then .digits (k + 1) s.b.2 H else if s.le.2 then .swap (.digits (k + 1) s.a.2 H) else .wide
    | none => .wide

/-- The denominators of the wide quotients that come after each point, as far as the next one: by its index in the order of
`T.expand`, whether the one after it divides by the same operand. A load is known by its place. -/
def pairs : T → List (Var × (MemWidth × Var × Nat)) → Nat → List (List Opd) → Array Bool → List Opd × Nat × Array Bool
  | .ins i k, F, p, L, a =>
    let F := match i with | .ld x w b o => (x, w, b, o) :: F | .st .. | .sys .. => [] | _ => F
    let (same, here) : (List Opd → Bool) × List Opd := match i with
      | .md _ _ _ _ d => (fun l => l.any fun e => e == d || (match d, e with | .v x, .v y => (F.lookup x).isSome && F.lookup x == F.lookup y | _, _ => false), [d])
      | _ => (fun _ => false, [])
    match i with
    | .md .. | .mulc .. =>
      let (l, q, a) := pairs k F (p + 1) L a
      -- the load of the next denominator comes after this point: compare by place
      let next := l.filterMap fun e => match e with | .v y => (placeOf k y) | _ => none
      let mine := match i with | .md _ _ _ _ (.v x) => F.lookup x | _ => none
      let s := same l || (mine.isSome && next.any fun pl => some pl == mine)
      (if here.isEmpty then l else here, q, a.set! p s)
    | _ => pairs k F p L a
  | .ite _ t e, F, p, L, a =>
    let (l, p, a) := pairs t F p L a
    let (m, p, a) := pairs e F p L a
    (l ++ m, p, a)
  | .join b k, F, p, L, a =>
    -- in the order of `T.expand`: `k` first; what `b` needs is found by going through it once more
    let (l, _, _) := pairs b F 0 L (Array.replicate 1000 false)
    let (m, p, a) := pairs k F p (l :: L) a
    let (_, p, a) := pairs b F p L a
    (m, p, a)
  | .loop b, F, p, L, a => pairs b F p ([] :: L) a
  | .jmp j, _, p, L, a => (L.getD j [], p, a)
  | .sure _ k, F, p, L, a => pairs k F p L a
  | _, _, p, _, a => ([], p, a)
where placeOf : T → Var → Option (MemWidth × Var × Nat)
  | .ins (.ld x w b o) k, y => if x = y then some (w, b, o) else placeOf k y
  | .ins _ k, y => placeOf k y
  | .ite _ t e, y => (placeOf t y).orElse fun _ => placeOf e y
  | .join b k, y => (placeOf k y).orElse fun _ => placeOf b y
  | .loop b, y => placeOf b y
  | .sure _ k, y => placeOf k y
  | _, _ => none

structure State where
  keep : HashSet Var := {}
  slots : HashSet Var := {}
  zero : HashSet Nat := {}

def hintsOf (plans : Array Plan) (st : State) (alloc : Alloc) : Hints :=
  { plan := fun i => plans.getD i .wide, keep := st.keep.contains, zero := st.zero.contains, alloc, stack := st.slots.size > 0 }

def loads : T → HashSet Var → HashSet Var
  | .ins (.ld x ..) k, s => loads k (s.insert x)
  | .ins _ k, s => loads k s
  | .ite _ t e, s => loads e (loads t s)
  | .join b k, s => loads b (loads k s)
  | .loop b, s => loads b s
  | .sure _ k, s => loads k s
  | _, s => s

def accs (t : T) : Nat := (t.zeros (fun _ => false) 0).2

/-- The first instruction that `T.alloc` gives up at, for a message. -/
def why (φ : Alloc) : T → List (List Var) → Option String
  | .ins i k, L => (why φ k L).orElse fun _ =>
    let out := k.live L
    if !((i.code φ out).any fun ms => i.checks φ true out ms) then some s!"{repr i} at {(addVars i.uses i.dest.toList).map fun x => (x, repr (φ x))} out {out.map fun x => (x, repr (φ x))}" else none
  | .ite c t e, L => (why φ t L).orElse fun _ => (why φ e L).orElse fun _ =>
    if ((T.ite c (.jmp 0) (.jmp 1)).alloc φ true [t.live L, e.live L]).isNone then some s!"{repr c}" else none
  | .join b k, L => (why φ b L).orElse fun _ => why φ k (b.live L :: L)
  | .loop b, L => why φ b ((T.loop b).live L :: L)
  | _, _ => none

/-- One attempt; where it fails, what to do about it. -/
def attempt (ld : HashSet Var) (t : T) (st : State) : Except String (Sum Alloc State) := do
  let g := graph st.slots ld.contains t
  let o := recolor g st.slots 60 {}
  if o.stuck.isEmpty then
    let φ := allocOf o (slotsOf g st.slots)
    if (T.compile φ (st.slots.size > 0) t).isSome then return .inl φ
    throw s!"refused, {st.slots.size} in the stack: {(why φ t []).getD "?"}"
  -- one decision: the pressure is within the registers, so there are few of these
  let copy? (x : Var) : Option (Var × Nat) := g.copies.foldl (fun b (y, z, d) =>
    if z == x && !st.keep.contains y && (match b with | some (_, d') => decide (d > d') | none => true) then some (y, d) else b) none
  if let some y := o.stuck.findSome? copy? then return .inr { st with keep := st.keep.insert y.1 }
  let free (x : Var) : Bool := x ≥ 3 && x < 1000000000 && !st.slots.contains x && !g.pinned.contains x
  if let some x := o.stuck.find? free then return .inr { st with slots := st.slots.insert x }
  let near := o.stuck.flatMap fun x => (g.edges.getD x {}).toList
  if let some y := near.findSome? copy? then return .inr { st with keep := st.keep.insert y.1 }
  if let some x := near.find? free then return .inr { st with slots := st.slots.insert x }
  throw "no variable can go to the stack"

def loop (ld : HashSet Var) (term : State → Option T) : Nat → State → Except String (State × Alloc × Nat)
  | 0, _ => throw "too many attempts"
  | n + 1, st => do
    let some t := term st | throw "a store is not where it should be"
    let (_, e) := (evict ld.contains t []).run ⟨st.keep, st.slots⟩
    if e.keep.size > st.keep.size || e.slots.size > st.slots.size then
      return ← loop ld term n { st with keep := e.keep, slots := e.slots }
    match ← attempt ld t st with
    | .inl a => return (st, a, n)
    | .inr st => loop ld term n st

end Search

open Search in
/-- Hints for the statement. -/
def S.search (N : Nat) (s : S) : Except String (Hints × String) := do
  let (t, _) := s.lower (.fail 1) N
  let t := (t.opt (fun _ => true) atStart).1.trees none
  let plans := ((t.seen (fun _ => true) atStart).1.map planOf).toArray
  let (_, _, twice) := pairs t [] 0 [] (Array.replicate 1000 false)
  let plans := plans.mapIdx fun i p => if p == .wide && twice[i]! then Plan.copy p else p
  let base := s.first (fun i => plans.getD i .wide) N
  let ld := loads base {}
  let term (w : State) := base.second (hintsOf plans w fun _ => .reg 0)
  let (w, a, left) ← loop ld term 400 {}
  let some t := term w | throw "no term"
  -- the zero of `r0` where it costs nothing
  let mut w := w
  let mut a := a
  for i in [0:accs t] do
    let w' := { w with zero := w.zero.insert i }
    let t' := (t.zeros w'.zero.contains 0).1
    match attempt ld t' w' with
    | .ok (.inl a') => w := w'; a := a'
    | _ => pure ()
  return (hintsOf plans w a, s!"{400 - left} attempts, {w.keep.size} loads made again, {w.slots.size} variables in the stack, plans {(plans.toList.map fun p => (reprStr p).replace "SolanaLift.Surface.Plan." "")}")

end SolanaLift.Surface
