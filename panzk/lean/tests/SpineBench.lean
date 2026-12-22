import PanZk.ZkLean.SpineCert
import PanZk.ZkLean.SlabWitness

open PanZk.ZkLean PanZk.ZkLean.SpineCert

def theory : TCtx := ⟨Env.empty, []⟩
def propTy := Expr.sort .zero

-- H : ∀ P₁ … Pₖ : Prop, (Q^n P₁ → Q^n P₁), applied to X,Y,…,Y.
-- A local hypothesis deliberately isolates application from its derivation.
def exampleBlock (k n : Nat) (allVars : Bool := false) : LCtx × Block × Expr := Id.run do
  let repeated (x : Expr) := Nat.repeat (fun t => Expr.app (.fvar 1) t) n x
  -- Under a new arrow the next parameter has the same de Bruijn
  -- index as the previous one had outside it.
  let source := fun (d : Nat) =>
    let i := k - 1 + d
    if allVars then Nat.repeat (Expr.forallE (.bvar i)) (k-1) (.bvar i) else .bvar i
  let body := Expr.forallE (repeated (source 0)) (repeated (source 1))
  let P := Nat.repeat (Expr.forallE propTy) k body
  let Γ := [LDecl.cdecl 4 P, .cdecl 3 propTy, .cdecl 2 propTy, .cdecl 1 (.forallE propTy propTy)]
  let args := TyCert.fvar 2 :: List.replicate (k-1) (.fvar 3)
  let goal := repeated (if allVars && k > 1 then
    .forallE (.fvar 2) (Nat.repeat (Expr.forallE (.fvar 3)) (k-2) (.fvar 3))
    else .fvar 2)
  return (Γ, ⟨.fvar 4, args⟩, .forallE goal goal)

def controls : Bool := Id.run do
  let (Γ,b,g) := exampleBlock 3 1
  let valid := accepts theory Γ g b
  let wrong := accepts theory Γ g { b with args := b.args.reverse }
  let missing := accepts theory Γ g { b with args := b.args.drop 1 }
  let unused := check theory Γ { b with args := [.fvar 2,.sort .zero,.fvar 3] }
  let ctx : LCtx := [.cdecl 4 (.forallE propTy (.forallE (.bvar 0) (.bvar 1))),
    .cdecl 3 (.fvar 2), .cdecl 2 propTy, .cdecl 1 propTy]
  let dependent := accepts theory ctx (.fvar 2) ⟨.fvar 4,[.fvar 2,.fvar 3]⟩
  let inconsistent := check theory ctx ⟨.fvar 4,[.fvar 1,.fvar 3]⟩
  return valid && !wrong && !missing && unused.isNone && dependent && inconsistent.isNone

#guard controls

def timed (f : Unit → Option (Expr × Expr)) : IO Nat := do
  let mut times := #[]
  for _ in [:11] do
    let start ← IO.monoNanosNow
    let some (_, ty) := f () | throw (IO.userError "unexpected rejection")
    if !(ty matches .forallE ..) then throw (IO.userError "wrong result shape")
    times := times.push ((← IO.monoNanosNow) - start)
  return (times.qsort (· < ·))[5]!

def main : IO Unit := do
  -- Existing direct Slab layout at the public census sizes. These are
  -- capacity controls, not statements or proofs in that older encoding.
  for sh in [SlabEmit.ZkLeanShape.mk 4 9 10 0 0 0, SlabEmit.ZkLeanShape.mk 5 14 15 0 0 0] do
    IO.println s!"direct Slab {sh.numWords} words; {17+sh.awF} words/fact; reads {SlabEmit.factProg.rdTotal sh.tables}"
  for allVars in [false, true] do
   for (k,n) in [(1,128), (8,64), (16,64), (32,128), (64,256), (64,1024)] do
    let (Γ,b,g) := exampleBlock k n allVars
    let some c := lower theory Γ b | throw (IO.userError "cannot lower")
    let some r := check theory Γ b | throw (IO.userError "cannot check")
    unless r.2 = g && checkTy theory Γ c == some r do throw (IO.userError "disagree")
    let mut rows := "skipped"
    if k ≤ 16 then
      let walk : SlabEmit.Prover.M (Nat × Nat) := do
        let G := Prover.CertGraph.ofTree c
        let j ← SlabEmit.Prover.tyRow theory.env G (← SlabEmit.Prover.ctxRow Γ) G.root
        return (j.A, ← SlabEmit.Prover.exprRow g)
      match walk.run {} with
      | .error msg => throw (IO.userError msg)
      | .ok ((t,h),s) =>
        unless t == h do throw (IO.userError "wrong flattened type")
        rows := s!"{s.opMemo.size} OP / {s.priv.size} facts"
    let fast ← timed (fun _ => check theory Γ b)
    let ordinary ← timed (fun _ => checkTy theory Γ c)
    IO.println s!"all={allVars} k={k} n={n} ordinary={ordinary}ns spine={fast}ns {rows}"
