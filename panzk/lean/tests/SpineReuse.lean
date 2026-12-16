import PanZk.ZkLean.SharedCert
import ZkLeanUpgradeEmit

/-! Use the upgrade emitter's actual two strong-floor declarations,
environment admission and certificates. Both roots must survive a single
cold replay. No reflection cuts or extra trusted constants. -/
namespace PanZk.SpineReuseTest

open ZkLean ZkLean.ProofCompiler ZkLean.SharedCert ZkLean.LeanExport

private def requireOk (b : Bool) (label : String) : IO Unit := do
  unless b do throw (IO.userError label)

-- One reduction on the left function and one on the right argument.
-- Moving either token to a different application path must fail replay.
private def scriptsOk : Bool := Id.run do
  let env : TCtx := ⟨Env.empty, []⟩
  let A := Expr.sort .zero
  let B := Expr.sort (.succ .zero)
  let c := ConvCert.congApp (.beta A (.bvar 0) A) (.symm (.beta A (.bvar 0) B))
  let some (l,r) := checkConv env [] c | return false
  let j := guidedFallback env [] c l r
  let badPath := GuidedJoinCert.join [.appR .headBeta] [.appR .headBeta] (.app A B)
  return j.cost < convCertCost c && checkGuidedJoin env [] j l r &&
    !(checkGuidedJoin env [] j l l) && !(checkGuidedJoin env [] badPath l r)

#guard scriptsOk

-- Existing compiledCertCost counts directed reductions, regardless of the
-- depth of the path to a redex. Also charge every nested path constructor.
private def paths (xs : List RedStep) : Nat :=
  xs.foldl (fun acc x => acc + (x.cost - 1)) 0

private def joinPaths : GuidedJoinCert → Nat
  | .join l r _ | .sortJoin l r | .constLevelsJoin l r => paths l + paths r
  | .appJoin l r f a => paths l + paths r + joinPaths f + joinPaths a
  | .kernelConv _ => 0

private def sortPaths : SortJoinCert → Nat
  | .steps s => paths s
  | .kernelConv _ => 0

private def extraPaths : CompiledRule → Nat
  | .spine s => s.args.foldl (fun acc a => match a with
      | .explicit _ j => acc + joinPaths j
      | .erased => acc) (joinPaths s.piJoin + joinPaths s.resJoin)
  | .convJoin _ j | .proj _ _ _ j _ => joinPaths j
  | .lam _ _ s _ => sortPaths s
  | .letE _ _ s _ j _ => sortPaths s + joinPaths j
  | .forallE _ _ s _ t => sortPaths s + sortPaths t
  | _ => 0

private def withPaths (d : CompiledCert) : Nat :=
  d.steps.foldl (fun acc s => acc + extraPaths s.rule) (compiledCertCost d)

open ZkLean.Slab ZkLean.SlabEmit ZkLean.SlabEmit.Prover

#assert_std_axioms compactConv_checked

private def holdsAt (ρ : Sym → Nat) (a : Atom) : Bool :=
  letI : Decidable (a.holds ρ) := by cases a <;> simp only [Atom.holds] <;> infer_instance
  decide (a.holds ρ)

/-- Replay the selected private fact program, including the final goal.
The generated programs pin free addresses in dependency order. -/
private def factsOk (f : SlabEmit.Prover.Flat) : Bool := Id.run do
  for i in [f.shape.pubF:f.F.size] do
    let p := if i+1 == f.F.size then goalProg else factProg
    let some k := f.kF[i]?.join | return false
    let some atoms := p.kinds[k]? | return false
    let row := f.F[i]!
    let value := fun (ra : Array Nat) (x : Sym) => match x with
      | .me => i
      | .c n => n
      | .f j => row[j]!
      | .ra j => ra[j]!
      | .rd slot j =>
        if slot < 8 then f.F[row[slot+1]!]![j]!
        else if slot < 12 then f.E[ra[slot-8]!]![j]!
        else f.L[ra[slot-8]!]![j]!
    let mut ra := Array.replicate 6 0
    unless p.common.all (holdsAt (value ra)) do return false
    for a in atoms do
      if let .eq (.ra j) src := a then
        let h := value ra src
        if h ≥ (if j < 4 then f.E.size else f.L.size) then return false
        ra := ra.set! j h
    unless atoms.all (holdsAt (value ra)) do return false
  return true

private def checkEmission (x : Exported) (cert : TyCert) (name : String) : IO Unit := do
  let base ← ok "original" (flatten x.env x.goal cert 0 x.pubSpecs)
  let best ← ok "selected" (flattenUpgrade x cert)
  requireOk (best.liveFacts < base.liveFacts && best.pubIo == base.pubIo) "unexpected Slab layout"
  if name == "floor_self" then
    requireOk (best.shape.bitsF ≤ 12 && best.shape.numWords < base.shape.numWords) "lost padding gain"
  requireOk (factsOk best) "private fact replay failed"
  let forged := best.F.modify (best.F.size - 1) (fun row => row.set! 2 (best.F.size - 1))
  requireOk (!(factsOk { best with F := forged })) "cyclic goal premise"
  let bad := TyCert.conv cert (.trans (.refl (.sort .zero)) (.refl x.goal))
  requireOk (!(flatten x.env x.goal bad 0 x.pubSpecs true).isOk) "broken chain with correct target"
  IO.println s!"{name} Slab facts {base.liveFacts} -> {best.liveFacts}, words {base.shape.numWords} -> {best.shape.numWords}"

private def measure (x : Exported) (name : String) : IO CompiledCert := do
  let env : TCtx := ⟨x.env, []⟩
  let cert ← ok "certify" (certify x)
  checkEmission x cert name
  let before := compileBeforeExact env (.empty env) cert x.goal
  let d := compileTyCert env cert x.goal
  requireOk (4 * compiledCertCost d ≤ compiledCertCost (rawBaselineCert env cert))
    "conversion scripts regressed"
  requireOk (ChecksCompiledCert env [] d x.goal) "compiled certificate refused"
  requireOk (checkedRoot env (.empty env) d == checkedRoot env (.empty env) before)
    "changed root judgment"
  requireOk (d.steps.length < before.steps.length && compiledCertCost d < compiledCertCost before)
    "no exact sharing"
  IO.println s!"{name} before exact sharing {before.steps.length}/{compiledCertCost before}, after {d.steps.length}/{compiledCertCost d}"
  IO.println s!"including paths {withPaths before} -> {withPaths d}"
  return d

#eval do
  let lenv ← Lean.importModules #[{module := `PanZk.ZkLean.UpgradeFloor}] {}
  let x ← ok "floor" (exportStatement lenv floorIface selfPriv (pfx "floor_self") fuel)
  let y ← ok "upgrade" (exportStatement lenv floorIface newPriv (pfx "floor_upgraded") fuel)
  requireOk (x.env == y.env && x.goal != y.goal) "expected distinct goals over one floor"
  let weak ← ok "weak" (exportStatement lenv weakIface weakPriv (pfx "bad_weak_refined") fuel)
  checkEmission weak (← ok "weak cert" (certify weak)) "bad_weak_refined"
  let dx ← measure x "floor_self"
  let dy ← measure y "floor_upgraded"
  let env : TCtx := ⟨x.env, []⟩
  let p : Prefix env (.empty env) := empty
  let some a := advance p dx.steps | throw (IO.userError "first replay failed")
  let some b := link? a dy y.goal | throw (IO.userError "cannot link upgrade")
  let some c := link? b.next dx x.goal | throw (IO.userError "cannot reuse first certificate")
  let steps := dx.steps ++ b.suffix.steps ++ c.suffix.steps
  let roots := [dx.rootNode, b.suffix.rootNode, c.suffix.rootNode]
  let some cold := advance p steps | throw (IO.userError "cold replay failed")
  requireOk (accepts cold roots [x.goal, y.goal, x.goal]) "cold goals refused"
  requireOk (cold.slots == c.next.slots) "incremental replay differs"
  requireOk (b.suffix.steps.length < dy.steps.length) "no cross-root reuse"
  requireOk (c.suffix.steps.isEmpty && c.suffix.rootNode == dx.rootNode) "repeated export missed"
  requireOk (!(accepts cold roots [y.goal, x.goal, x.goal])) "swapped goals accepted"
  requireOk (link? a dy x.goal).isNone "linked wrong goal"
  requireOk (link? a { dy with rootNode := dy.steps.length } y.goal).isNone "bad root accepted"
  let bad := CompiledNode.mk [] y.goal (.convJoin 0 (.join [] [] y.goal))
  requireOk (link? a ⟨[bad], 0⟩ y.goal).isNone "cyclic local reference accepted"
  IO.println s!"upgrade suffix {b.suffix.steps.length}/{compiledCertCost b.suffix}, repeated floor {c.suffix.steps.length}/{compiledCertCost c.suffix}"

end PanZk.SpineReuseTest
