-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentWords
import PanZk.Zkvm.TransparentTables

/-! Fixed incidence matrices for the word-only receiver. A row and word
index each have low and high coordinates. Equal low matrices at different
high coordinates cost one dot product. A permutation check includes the
side, shift, and multiplicity of every term. No grouping data is read from
the proof. -/

namespace PanZk.Zkvm.TransparentHidingBlocks
open Dsig.BinField
open PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentRows
open TransparentMults (eqTable)
set_option autoImplicit false

abbrev Pair := Nat × Nat
abbrev Atom := Pair × Pair × Pair
abbrev Box := List Pair × List Pair
abbrev Plan := List (Pair × List Box)

def split (p : Pair) (row word : Nat) : Atom :=
  (p, (row % 128, word % 128), row / 128, word / 128)

def term (t : Term) : Atom := split (t.2.1, t.2.2.1) t.2.2.2 t.1
def konst (c : Const) : Atom := split (c.2.1, c.1) c.2.2 0

def expand (p : Plan) : List Atom :=
  p.flatMap fun (k,bs) => bs.flatMap fun (ls,hs) =>
    ls.flatMap fun l => hs.map fun h => (k,l,h)

def before (a b : Pair) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
def order (x y : Atom) : Bool :=
  if x.1 != y.1 then before x.1 y.1 else
  if x.2.2 != y.2.2 then before x.2.2 y.2.2 else before x.2.1 y.2.1

/-- Keep discovery order for deterministic emission. Hash maps are
indices only. Their iteration order is never used. -/
def collect {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : List (α × List β) := Id.run do
  let mut pos : Std.HashMap α Nat := {}
  let mut groups : Array (α × List β) := #[]
  for (k,v) in xs do
    if let some j := pos[k]? then
      groups := groups.modify j fun g => (g.1, v :: g.2)
    else
      pos := pos.insert k groups.size
      groups := groups.push (k,[v])
  return groups.toList

def propose (xs : List Atom) : Plan :=
  (collect xs).map fun (k,ps) =>
    let byHigh := collect (ps.map fun (l,h) => (h,l))
    let byPattern := collect (byHigh.map fun (h,ls) => (ls.mergeSort before,h))
    (k, byPattern.map fun (ls,hs) => (ls, hs.mergeSort before))

def plan (xs : List Atom) : Plan :=
  let p := propose xs
  if (expand p).mergeSort order == xs.mergeSort order then p
  else xs.map fun (k,l,h) => (k,[([l],[h])])

theorem plan_perm (xs : List Atom) : (expand (plan xs)).Perm xs := by
  unfold plan
  dsimp only
  split
  · next h =>
    have he := eq_of_beq h
    exact ((List.mergeSort_perm _ order).symm.trans (he ▸ List.mergeSort_perm xs order))
  · unfold expand
    simp [List.flatMap_map, Function.comp_def]

variable {F : ChallengeField}

/-- Name a reusable product. The extra zero coefficient ensures that a
shared value survives the inlining of single-use forms in machine.lower. -/
def share (x : V) : VM F V := lin 0 [(x,1),(x,0)]

def matrix (row word : Nat → V) (ps : List Pair) : VM F V :=
  sumOver (fun ij => do share (← mul (row ij.1) (word ij.2))) ps

def boxes (lo hi : Nat → V) (wl wh : Nat → V) (bs : List Box) : VM F V :=
  sumOver (fun b => do mul (← matrix lo wl b.1) (← matrix hi wh b.2)) bs

def run (r w : List V) (weight : Pair → VM F V) (p : Plan) : VM F V := do
  let z ← const 0
  let lo := (← eqTable (r.take 7)).toArray
  let hi := (← eqTable (r.drop 7)).toArray
  let wl := (← eqTable (w.take 7)).toArray
  let wh := (← eqTable (w.drop 7)).toArray
  sumOver (fun g => do
    mul (← boxes (lo.getD · z) (hi.getD · z) (wl.getD · z) (wh.getD · z) g.2) (← weight g.1)) p

def evaluate (ts : List Term) (cs : List Const) (r rho : List V) (γ γ2 : V) : VM F (V × V) := do
  let side := TransparentWords.sideWeight γ γ2
  let bits := (← eqTable (r.take 6)).toArray
  let k ← run (r.drop 6) [] (fun p => do
    sided side p.2 (← sumAt (bits.getD · 0) (bitsOf p.1))) (plan (cs.map konst))
  let p := plan (ts.map term)
  let forms ← TransparentWords.shiftForms (p.map fun x => x.1.1) (r.take 6) (rho.take 6)
  let w ← run (r.drop 6) (rho.drop 6) (fun k => sided side k.2 ((forms.lookup k.1).getD 0)) p
  return (k,w)

#assert_std_axioms plan_perm
end PanZk.Zkvm.TransparentHidingBlocks
