import PanZk.ZkLean.SharedCert
import ZkLeanUpgradeEmit

/-! Use the upgrade emitter's actual two strong-floor declarations,
environment admission and certificates. Both roots must survive a single
cold replay. No reflection cuts or extra trusted constants. -/
namespace PanZk.SpineReuseTest

open ZkLean ZkLean.ProofCompiler ZkLean.SharedCert ZkLean.LeanExport ZkLean.ExportFiles

private def requireOk (b : Bool) (label : String) : IO Unit := do
  unless b do throw (IO.userError label)

open ZkLean.SlabEmit ZkLean.SlabEmit.Prover

/-- A certificate of the exported statement; `flatten` checks it, step by step and row by row. -/
private def certify (x : Exported) : Except String Prover.CertGraph := do
  let some c := ZkLean.Prover.proveM x.env [] fuel [] x.proof x.goal
    | throw "no certificate that the proof has the goal's type"
  return c

/-- The tables of the emitter's certificate satisfy their row programs (`flatten` evaluates them), and
altered tables and certificates are refused. -/
private def checkEmission (x : Exported) (cert : Prover.CertGraph) (name : String) : IO Unit := do
  let f ← ok "flatten" (flatten x.env x.goal cert 0 x.pubSpecs)
  requireOk (statementOk f.shape x.env f.pubWords) "public statement refused"
  let forged := f.F.modify (f.F.size - 1) (fun row => row.set! 2 (f.F.size - 1))
  requireOk ({ f with F := forged }).replay.isSome "cyclic goal premise"
  let n := cert.nodes.size
  let bad : Prover.CertGraph := ⟨cert.nodes ++ #[.inl (.sort .zero), .inr (.refl n), .inr (.refl cert.root),
    .inr (.trans (n + 1) (n + 2)), .inl (.conv cert.root (n + 3))], n + 4⟩
  requireOk (!(flatten x.env x.goal bad 0 x.pubSpecs).isOk) "broken chain with correct target"
  IO.println s!"{name} Slab facts {f.liveFacts}, words {f.shape.numWords}"

/-- Compile the export. The certificate is a graph whose tree is too large to walk, so the
baseline is `lowerShared`, not `rawBaselineCert`. -/
private def measure (x : Exported) (name : String) : IO CompiledCert := do
  let env : TCtx := ⟨x.env, []⟩
  let cert ← ok "certify" (certify x)
  checkEmission x cert name
  let some base := lowerShared env cert | throw (IO.userError "no baseline table")
  let some d := compileShared env (.empty env) cert x.goal | throw (IO.userError "not compiled")
  requireOk (ChecksCompiledCert env [] d x.goal) "compiled certificate refused"
  requireOk (compiledCertCost d < compiledCertCost base) "nothing saved over the baseline"
  IO.println s!"{name} baseline {base.steps.length}/{compiledCertCost base}, compiled {d.steps.length}/{compiledCertCost d}"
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
  let bad := CompiledNode.mk [] y.goal (.convJoin 0 0)
  requireOk (link? a ⟨[bad], 0⟩ y.goal).isNone "cyclic local reference accepted"
  IO.println s!"upgrade suffix {b.suffix.steps.length}/{compiledCertCost b.suffix}, repeated floor {c.suffix.steps.length}/{compiledCertCost c.suffix}"

end PanZk.SpineReuseTest
