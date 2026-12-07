import PanZk.ZkLean.SlabWitness
import PanZk.ZkLean.Teeth

/-! `ZkLeanSlabEmit OUTDIR`: write `zklean_default.{slbc,zlprog,zlwit}` for the example statement
`∀ n : Nat, @Eq.{1} Nat (Nat.rec.{1} (fun _ => Nat) n (fun _ ih => Nat.succ ih) Nat.zero) n`,
proved by `fun n => @Eq.refl.{1} Nat n` (one `ι` step, three `β` steps, under a binder), and check
the statement with `statementOk`. -/

open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover

def natT : Expr := .const 1 []
def zeroE : Expr := .const 2 []
def succE : Expr := .const 3 []
def one : Level := .succ .zero
def motive : Expr := .lam natT natT
def minorS : Expr := .lam natT (.lam natT (.app succE (.bvar 0)))
def recApp : Expr := Expr.mkApps (.const 4 [one]) [motive, .bvar 0, minorS, zeroE]
def goal : Expr := .forallE natT (Expr.mkApps (.const 10 [one]) [natT, recApp, .bvar 0])
def pf : Expr := .lam natT (Expr.mkApps (.const 11 [one]) [natT, .bvar 0])

def fuel : Nat := 60

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  let env := Teeth.E
  let some c := Prover.infer env [] fuel [] pf | throw (IO.userError "no typing certificate")
  let some (_, ty) := checkTy ⟨env, []⟩ [] c | throw (IO.userError "certificate refused")
  let some cc := Prover.defeqC env fuel [] ty goal | throw (IO.userError "no conversion")
  let cert := TyCert.conv c cc
  unless checkTy ⟨env, []⟩ [] cert == some (pf, goal) do throw (IO.userError "checker refuses")
  let f ← match flatten env goal cert with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let sh := f.shape
  unless statementOk sh env f.pubWords do throw (IO.userError "statementOk refuses")
  IO.println s!"shape {repr sh}"
  IO.println s!"rows L {f.L.size} E {f.E.size} F {f.F.size}; numWords {sh.numWords}"
  let circ := zkLeanSlabCircuit sh
  IO.println s!"blocks {circ.blocks.length}: {circ.blocks.map (fun b => (b.count, b.templateAndRows.length, b.templateShoutReads.length))} (count, template AND rows, template reads); flat andRows {circ.andRows.length} mulRows {circ.mulRows.length} reads {circ.shoutReads.length}"
  IO.FS.writeBinFile s!"{out}/zklean_default.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc circ)
  IO.FS.writeFile s!"{out}/zklean_default.zlprog" (zlprog sh)
  IO.FS.writeFile s!"{out}/zklean_default.zlwit" (zlwit f)
  return 0
