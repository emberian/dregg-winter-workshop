-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgSlab

/-! # `Dsig.Compiler.RvsdgRewrite`: a rewriter that writes its own certificate

`simplify` is an optimizer for `checkEqSatCert`: it rewrites the templates of a region's outputs by the rules
of `SlottedStepRule` until none applies and returns the region of the result with the chain of steps for each
output. Nothing here is trusted: `RvsdgSlab.ofPolicy` uses the result only when the checker accepts it.

Beside identities and constants it takes common factors out of sums and differences
(`a * c + b * c = (a + b) * c`), which is what costs: in a slab circuit a multiplication is a row of the integer
multiplier and two words, an addition one row. A batch valued at one price needs one multiplication. -/

namespace Dsig.Compiler.RvsdgRewrite

open Dsig.Piop
open CommRingOps

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

variable {R : Type} [CommRingOps R] [DecidableEq R]

abbrev Tm (R : Type) := SlottedTemplate R
abbrev Rule (R : Type) := SlottedStepRule R

/-- One rule at the root, tried in order; the caller keeps it only if `checkSlottedStep` does. -/
def rootCandidates : Tm R → List (Rule R × Tm R)
  | .add (.const a) (.const b) => [(.constFoldAdd, .const (add a b))]
  | .sub (.const a) (.const b) => [(.constFoldSub, .const (sub a b))]
  | .mul (.const a) (.const b) => [(.constFoldMul, .const (mul a b))]
  | .add a b =>
    [(.addZeroRight, a), (.addZeroLeft, b)] ++
    match a, b with
    | .mul x c, .mul y d =>
      if c = d then [(.factorAddMul, .mul (.add x y) c)]
      else if c = y then [(.congrAdd .refl .mulComm, .add a (.mul d y))]
      else if x = d then [(.congrAdd .mulComm .refl, .add (.mul c x) b)]
      else if x = y then [(.congrAdd .mulComm .mulComm, .add (.mul c x) (.mul d y))]
      else []
    | .scale c x, .scale d y => [(.factorAddScale, .scale (add c d) x), (.factorAddCoeff, .scale c (.add x y))]
    | _, _ => []
  | .sub a b =>
    [(.subZero, a), (.subSelfPure, .const zero)] ++
    match a, b with
    | .mul x c, .mul y d =>
      if c = d then [(.factorSubMul, .mul (.sub x y) c)]
      else if c = y then [(.congrSub .refl .mulComm, .sub a (.mul d y))]
      else if x = d then [(.congrSub .mulComm .refl, .sub (.mul c x) b)]
      else if x = y then [(.congrSub .mulComm .mulComm, .sub (.mul c x) (.mul d y))]
      else []
    | .scale c x, .scale _ y => [(.factorSubCoeff, .scale c (.sub x y))]
    | _, _ => []
  | .mul a b =>
    [(.mulZeroRightPure, .const zero), (.mulZeroLeftPure, .const zero), (.mulOneRight, a), (.mulOneLeft, b)] ++
    match a, b with
    | .const c, x | x, .const c => [(.mulConstToScale, .scale c x)]
    | _, _ => []
  | .scale c a =>
    [(.scaleOne, a), (.scaleZeroPure, .const zero)] ++
    match a with
    | .scale d x => [(.scaleFuse, .scale (mul c d) x)]
    | _ => []
  | .gammaMux _ f t => [(.gammaConstFalse, f), (.gammaConstTrue, t), (.gammaSameArms, f)]
  | _ => []

def rootStep? (env : RvsdgEnv R) (t : Tm R) : Option (Rule R × Tm R) :=
  (rootCandidates t).find? fun c => checkSlottedStep env c.1 t c.2

/-- One step somewhere in the term, children first. -/
def step? (env : RvsdgEnv R) (t : Tm R) : Option (Rule R × Tm R) :=
  let two := fun (a b : Tm R) (ra rb : Option (Rule R × Tm R)) (k : Tm R → Tm R → Tm R) (c : Rule R → Rule R → Rule R) =>
    match ra, rb with
    | none, none => none
    | _, _ =>
      let x := ra.getD (.refl, a)
      let y := rb.getD (.refl, b)
      some (c x.1 y.1, k x.2 y.2)
  let inner := match t with
    | .slot _ | .const _ => none
    | .add a b => two a b (step? env a) (step? env b) .add .congrAdd
    | .sub a b => two a b (step? env a) (step? env b) .sub .congrSub
    | .mul a b => two a b (step? env a) (step? env b) .mul .congrMul
    | .prim2 id a b => two a b (step? env a) (step? env b) (.prim2 id) .congrPrim2
    | .scale c a => (step? env a).map fun r => (.congrScale r.1, .scale c r.2)
    | .prim1 id a => (step? env a).map fun r => (.congrPrim1 r.1, .prim1 id r.2)
    | .lutQuery tid a => (step? env a).map fun r => (.congrLut r.1, .lutQuery tid r.2)
    | .gammaMux s f t =>
      match step? env s, step? env f, step? env t with
      | none, none, none => none
      | rs, rf, rt =>
        let x := rs.getD (.refl, s)
        let y := rf.getD (.refl, f)
        let z := rt.getD (.refl, t)
        some (.congrGamma x.1 y.1 z.1, .gammaMux x.2 y.2 z.2)
  match inner with
  | some r => some r
  | none => rootStep? env t

/-- Steps from `t` until none applies, at most `fuel`. -/
def chain (env : RvsdgEnv R) : Nat → Tm R → List (Rule R × Tm R)
  | 0, _ => []
  | fuel + 1, t => match step? env t with
    | some r => r :: chain env fuel r.2
    | none => []

/-! ## A region for the templates -/

/-- Nodes so far, with the port of each term that has one. -/
structure Out (R : Type) where
  nodes : Array (RvsdgNode R) := #[]
  count : Nat := 0
  seen : List (Tm R × PortRef R) := []

def Out.push (o : Out R) (t : Tm R) (n : RvsdgNode R) : Out R × PortRef R :=
  ({ nodes := o.nodes.push n, count := o.count + 1, seen := (t, .node o.count) :: o.seen }, .node o.count)

/-- The port of `t`, sharing equal terms. An arm of a conditional is a region over all `n` inputs. -/
def emit (n : Nat) (o : Out R) (t : Tm R) : Out R × PortRef R :=
  match o.seen.find? fun p => decide (p.1 = t) with
  | some p => (o, p.2)
  | none => match t with
    | .slot i => (o, .input i)
    | .const c => (o, .const c)
    | .add a b => let r := emit n o a; let q := emit n r.1 b; q.1.push (.add a b) (.simple (.add r.2 q.2))
    | .sub a b => let r := emit n o a; let q := emit n r.1 b; q.1.push (.sub a b) (.simple (.sub r.2 q.2))
    | .mul a b => let r := emit n o a; let q := emit n r.1 b; q.1.push (.mul a b) (.simple (.mul r.2 q.2))
    | .prim2 id a b =>
      let r := emit n o a; let q := emit n r.1 b; q.1.push (.prim2 id a b) (.simple (.coprocCall id [r.2, q.2]))
    | .scale c a => let r := emit n o a; r.1.push (.scale c a) (.simple (.scale c r.2))
    | .lutQuery tid a => let r := emit n o a; r.1.push (.lutQuery tid a) (.simple (.lutQuery tid r.2))
    | .prim1 id a => let r := emit n o a; r.1.push (.prim1 id a) (.simple (.coprocCall id [r.2]))
    | .gammaMux s f g =>
      let r := emit n o s
      let x := emit n {} f
      let y := emit n {} g
      r.1.push (.gammaMux s f g) (.gamma r.2 ((List.range n).map .input) none
        [.mk n none x.1.nodes.toList [x.2] none, .mk n none y.1.nodes.toList [y.2] none])

def regionOf (n : Nat) (ts : List (Tm R)) : RvsdgRegion R :=
  let r := ts.foldl (fun (a : Out R × List (PortRef R)) t =>
    let q := emit n a.1 t
    (q.1, q.2 :: a.2)) ({}, [])
  .mk n none r.1.nodes.toList r.2.reverse none

/-- The region simplified, with its certificate; the region itself when it has no templates. -/
def simplify (env : RvsdgEnv R) (r : RvsdgRegion R) : RvsdgRegion R × EqSatCert R :=
  match regionToSlotted r with
  | none => (r, ⟨[]⟩)
  | some ts =>
    let cs := ts.map (chain env 1000)
    (regionOf r.numInputs ((ts.zip cs).map fun p => (p.2.getLast?.map (·.2)).getD p.1), ⟨cs⟩)

end Dsig.Compiler.RvsdgRewrite
