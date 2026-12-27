-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Proof.Lib.StateTactic

/-!
# The lemma of a call, found by the program that is called

`inv_auto` tries `inv_leaf` at almost every step, and that applies each lemma labelled `inv` in turn until one fits. Several hundred have the label, for a few properties of every function of the runtime, and at most steps none
fits: nearly all the time of a module of such proofs went there. This `inv_leaf` applies in the same order, but leaves out those that are about another program or another property, which are told by the constant at the
head of each (`LeafKey`). A head that is a variable, or a definition that may be unfolded, tells nothing, and such a lemma or goal is not left out. What is proved is checked as before; only the search is shorter.
-/

namespace SolanaLift.Ran
open Lean Meta Elab Tactic

/-- The predicate of a statement about a program, the property and the program, by the constants at their heads; `none` where that does not tell them apart. -/
structure LeafKey where
  pred : Option Name
  prop : Option Name
  prog : Option Name
  deriving Inhabited

partial def LeafKey.head (e : Expr) : MetaM (Option Name) := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let .const n _ := e.getAppFn.consumeMData | return none
  match (← getEnv).getProjectionFnInfo? n with
  | none =>
    if ← isReducible n then return none
    return some n
  | some info =>
    if info.fromClass then return some n
    -- A field of a structure that is written out is what stands there.
    let e' ← whnfR e
    if e'.getAppFn.isConstOf n then return some n
    LeafKey.head e'

/-- Of a statement without its quantifiers. -/
def LeafKey.of (e : Expr) : MetaM LeafKey := do
  let e := (← whnfR (← instantiateMVars e)).consumeMData
  let args := e.getAppArgs
  let pred ← LeafKey.head e
  -- Where the property is among the arguments, and the program.
  let places : Option (Nat × Option Nat × Nat) :=
    if pred == some ``Svm.Inv then some (5, some 3, 4)
    else if pred == some ``Svm.InvAt || pred == some ``Svm.OkAt then some (6, some 3, 5)
    else if pred == some ``Svm.Reads then some (5, none, 3)
    else none
  let some (size, prop, prog) := places | return ⟨pred, none, none⟩
  if args.size != size then return ⟨pred, none, none⟩
  let program ← LeafKey.head args[prog]!
  let some i := prop | return ⟨pred, none, program⟩
  return ⟨pred, ← LeafKey.head args[i]!, program⟩

def LeafKey.fits (a b : LeafKey) : Bool := go a.pred b.pred && go a.prop b.prop && go a.prog b.prog
where go : Option Name → Option Name → Bool
  | some x, some y => x == y
  | _, _ => true

def leafKeyOf (n : Name) : MetaM LeafKey := withReducible do
  let (_, _, e) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels n))
  LeafKey.of e

/-- The first `names.size` of the labelled lemmas, by the program of each: with its place among them, for they are tried in their order. -/
structure LeafIndex where
  names : Array Name := #[]
  byProg : Std.HashMap Name (Array (Nat × Name × LeafKey)) := {}
  /-- Those whose program tells nothing. -/
  any : Array (Nat × Name × LeafKey) := #[]
  deriving Inhabited

def LeafIndex.add (x : LeafIndex) (n : Name) (k : LeafKey) : LeafIndex :=
  let entry := (x.names.size, n, k)
  match k.prog with
  | some p => { x with names := x.names.push n, byProg := x.byProg.insert p ((x.byProg.getD p #[]).push entry) }
  | none => { x with names := x.names.push n, any := x.any.push entry }

initialize leafIndex : IO.Ref LeafIndex ← IO.mkRef {}

/-- An index that has these lemmas at its beginning. Theorems are proved side by side, so it may have been taken further by one that comes later. -/
def indexFor (names : Array Name) : MetaM LeafIndex := do
  let old ← leafIndex.get
  let common := min old.names.size names.size
  let same := common == 0 || old.names[common - 1]! == names[common - 1]!
  let mut x : LeafIndex := if same then old else {}
  if x.names.size < names.size then
    for n in names.extract x.names.size names.size do
      x := x.add n (← leafKeyOf n)
    leafIndex.set x
  return x

/-- The lemmas that may be about the statement with this key, in their order. -/
def LeafIndex.candidates (x : LeafIndex) (size : Nat) (key : LeafKey) : Array Name :=
  let l := match key.prog with
    | some p => (x.byProg.getD p #[]) ++ x.any
    | none => x.byProg.fold (fun l _ a => l ++ a) x.any
  ((l.filter fun e => e.1 < size && key.fits e.2.2).qsort fun a b => a.1 < b.1).map (·.2.1)

@[no_fallback]
elab_rules : tactic
  | `(tactic| inv_leaf) => withMainContext do
    let g ← getMainGoal
    let key ← withReducible do LeafKey.of (← g.getType)
    let names ← labelled `inv
    for n in (← indexFor names).candidates names.size key do
      let s ← saveState
      try
        let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels n))
        let mut rest : List MVarId := []
        for g' in gs do
          if ← g'.isAssigned then continue
          try g'.assumption catch _ => rest := rest ++ [g']
        replaceMainGoal rest
        return
      catch _ => s.restore
    throwError "inv_leaf: no lemma labelled `inv` applies"

end SolanaLift.Ran
