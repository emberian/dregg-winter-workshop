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

private def measure (x : Exported) (name : String) : IO CompiledCert := do
  let env : TCtx := ⟨x.env, []⟩
  let cert ← ok "certify" (certify x)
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
