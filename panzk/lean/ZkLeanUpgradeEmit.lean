import PanZk.ZkLean.LeanExport
import PanZk.ZkLean.ProofCompiler
import PanZk.ZkLean.UpgradeFloor

/-! `ZkLeanUpgradeEmit [--check] OUTDIR`: export the bushel upgrade gate of `PanZk.ZkLean.UpgradeFloor`
through ZkLean and write, for each statement, its circuit (`SLBC` v2), row programs (`ZLPROG` v2),
witness tables (`ZLWIT` v1) and public words alone (`ZLPUB` v1, what a verifier needs besides
the circuit), and for each floor its interface prefix (`ZLFACE` v1):

* `zklean_upgrade.*`: `FloorStatement newCode` (refines the floor and keeps every tab live),
  proved by `floor_upgraded`; the batch lemma and the refinement and liveness proofs are private;
* `zklean_upgrade_floorref.*`: `FloorStatement floorCode`, the floor's own behaviour as code,
  proved by `floor_self`: the same floor, another code, another statement;
* `zklean_upgrade_weak.*`: `WeakFloorStatement badCode`, the floor without its expiry guard,
  proved by `bad_weak_refined`;
* `zklean_floor.zlface`, `zklean_floor_weak.zlface`: the public prefix every statement over the
  floor (over the weakened floor) starts with, and the constant at the head of its goal.

The declarations are read from the environment the Lean kernel checked (`importModules`), lowered
by `PanZk.ZkLean.LeanExport`, and re-admitted by the ZkLean kernel. Each statement is checked with
`statementOk` against its environment before anything is written, and the two statements over the
floor must share its interface prefix. Four forged proofs must be refused by ZkLean or the run
fails: the new code's proof offered for the dead code and for the regression, the regression's
weak-floor proof offered for the floor, and the dead code's refinement proof paired with the new
code's liveness proof.

With `--check` nothing is written: every `.zlwit`, `.zlpub` and `.zlface` file must already exist
in OUTDIR with exactly the bytes that would be written, otherwise the run fails. These are the
files `panzk-zkvm` ships in `crates/panzk-zkvm/artifacts`:

    lake env lean -M 8000 --run ZkLeanUpgradeEmit.lean --check ../crates/panzk-zkvm/artifacts -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport

def pfx (s : String) : Name := `PanZk.ZkLean.UpgradeFloor ++ s.toName

/-- The public interface of a floor: what its statement is built from, and the kernel vocabulary
a proof may use. -/
def kernelIface : List Name :=
  [``Eq, ``rfl, ``congrArg, ``Or, ``And, ``Exists, ``Nat, pfx "Phase", pfx "Tab", pfx "Op",
   pfx "Act", pfx "Code"]

def floorIface : List Name := kernelIface ++ [pfx "FloorStatement"]
def weakIface : List Name := kernelIface ++ [pfx "WeakFloorStatement"]

def newPriv : List Name := ["batch_agrees", "newLive_allowed", "newStep_refines", "newStep_live"].map pfx
def selfPriv : List Name := ["floorCode_refines", "floorCode_live"].map pfx
def weakPriv : List Name :=
  ["batch_agrees", "badLive_allowed", "badStep_refines_weak", "badStep_live"].map pfx
/-- For the forged proofs: everything outside the floor's interface is private. -/
def forgedPriv : List Name :=
  newPriv ++ weakPriv ++ ["floor_upgraded", "bad_weak_refined", "deadStep_refines", "WeakRefines",
    "WeakFloorAllows", "weakRef", "weakExpired", "WeakFloorStatement"].map pfx

/-- `Code.mk a₁ a₂ a₃ a₄` as a Lean term. -/
def codeE (acts : List String) : Lean.Expr :=
  Lean.mkAppN (.const (pfx "Code.mk") []) (acts.map (fun a => Lean.Expr.const (pfx s!"Act.{a}") [])).toArray

def statementE (head : String) (acts : List String) : Lean.Expr := .app (.const (pfx head) []) (codeE acts)

def fuel : Nat := 300

def certify (x : Exported) : Except String TyCert := do
  let some c := Prover.inferL x.env [] true fuel [] x.proof | throw "no typing certificate"
  let some (_, ty) := checkTy ⟨x.env, []⟩ [] c | throw "certificate refused"
  let some cc := Prover.convC x.env true fuel [] ty x.goal | throw "the proof's type is not the goal"
  let cert := TyCert.conv c cc
  unless checkTy ⟨x.env, []⟩ [] cert == some (x.proof, x.goal) do throw "checker refuses"
  return cert

def ok {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- The ZkLean id of a declared constant. -/
def idOf (x : Exported) (n : Name) : IO Nat :=
  match x.order.find? (·.1 == n) with
  | some (_, i) => pure i
  | none => throw (IO.userError s!"{n} is not declared")

/-- Accept compaction only if both concrete layout and live fact count fit the original budgets.
Only a candidate with the identical public statement can replace the baseline. -/
def flattenUpgrade (x : Exported) (cert : TyCert) : Except String PanZk.ZkLean.SlabEmit.Prover.Flat := do
  let base ← flatten x.env x.goal cert 0 x.pubSpecs
  let simple := ProofCompiler.elimScaffolding ⟨x.env, []⟩ [] cert
  let .ok cand := flatten x.env x.goal simple 0 x.pubSpecs (compact := true) | return base
  if cand.pubIo == base.pubIo && cand.shape.numWords ≤ base.shape.numWords &&
      cand.liveFacts ≤ base.liveFacts then return cand
  return base

/-- Write `bytes` to `path`, or in check mode require the file to hold exactly `bytes`. -/
def put (check : Bool) (path : String) (bytes : ByteArray) : IO Unit := do
  if check then
    unless (← System.FilePath.pathExists path) do throw (IO.userError s!"{path} is missing")
    unless (← IO.FS.readBinFile path).data == bytes.data do
      throw (IO.userError s!"{path} differs from the Lean export")
  else
    IO.FS.writeBinFile path bytes

def emit (check : Bool) (out stem : String) (x : Exported) :
    IO PanZk.ZkLean.SlabEmit.Prover.Flat := do
  let cert ← ok stem (certify x)
  let f ← ok stem (flattenUpgrade x cert)
  let sh := f.shape
  unless statementOk sh x.env f.pubWords do throw (IO.userError s!"{stem}: statementOk refuses")
  let nPad := f.F.size - f.liveFacts
  let nPriv := f.liveFacts - sh.pubF - 1
  let kinds := f.kF.toList.filterMap id
  let count := fun (k : List PanZk.ZkLean.Slab.Atom) =>
    let i := (PanZk.ZkLean.Flat.factKinds.idxOf? k).getD 0
    kinds.filter (· == i) |>.length
  IO.println s!"{stem}: {x.order.size} declared constants, {x.pubSpecs.size} public facts"
  IO.println s!"{stem}: shape {repr sh}"
  IO.println s!"{stem}: rows L {f.L.size} E {f.E.size} F {f.F.size} (private fact rows {nPriv}, padding {nPad}); keep rows {count PanZk.ZkLean.Flat.kOpKeep} + {count PanZk.ZkLean.Flat.kOpAbsKeep}; pubIo {f.pubIo.size} words; numWords {sh.numWords}"
  unless check do
    let circ := zkLeanSlabCircuit sh
    IO.FS.writeBinFile s!"{out}/{stem}.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc circ)
    IO.FS.writeFile s!"{out}/{stem}.zlprog" (zlprog sh)
  put check s!"{out}/{stem}.zlwit" (zlwit f).toUTF8
  put check s!"{out}/{stem}.zlpub"
    (s!"ZLPUB 1\npubio {f.pubIo.size}" ++ String.join (f.pubIo.toList.map (fun v => s!" {v}")) ++ "\n").toUTF8
  return f

/-- A forged proof of `goal` must be refused. -/
def refuse (lenv : Environment) (iface : List Name) (what : String) (goal pf : Lean.Expr) : IO Unit := do
  let forged ← ok s!"export forged ({what})" (exportTerm lenv iface forgedPriv goal pf fuel)
  match certify forged with
  | .ok _ => throw (IO.userError s!"ZkLean accepted {what}")
  | .error e => IO.println s!"{what}: refused ({e})"

def thmValue (lenv : Environment) (n : String) : IO Lean.Expr := do
  let some (.thmInfo t) := lenv.find? (pfx n) | throw (IO.userError s!"{n}")
  return t.value

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let out := (args.filter (· != "--check")).headD "."
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := `PanZk.ZkLean.UpgradeFloor }] {} (trustLevel := 1024)
  let good ← ok "export" (exportStatement lenv floorIface newPriv (pfx "floor_upgraded") fuel)
  let self ← ok "export floor code" (exportStatement lenv floorIface selfPriv (pfx "floor_self") fuel)
  let weak ← ok "export weak" (exportStatement lenv weakIface weakPriv (pfx "bad_weak_refined") fuel)
  let dead := ["refuse", "refuse", "refuse", "refuse"]
  let bad := ["spendOne", "close", "spendBatch", "spendOne"]
  let upgraded ← thmValue lenv "floor_upgraded"
  let badWeak ← thmValue lenv "bad_weak_refined"
  refuse lenv floorIface "the new code's proof offered for the dead code"
    (statementE "FloorStatement" dead) upgraded
  refuse lenv floorIface "the new code's proof offered for the regression"
    (statementE "FloorStatement" bad) upgraded
  refuse lenv floorIface "the regression's weak-floor proof offered for the floor"
    (statementE "FloorStatement" bad) badWeak
  refuse lenv floorIface "the dead code's refinement with the new code's liveness"
    (statementE "FloorStatement" dead)
    (Lean.mkAppN (.const ``And.intro [])
      #[.app (.const (pfx "Refines") []) (.app (.const (pfx "evalStep") []) (codeE dead)),
        .app (.const (pfx "Live") []) (.app (.const (pfx "evalStep") []) (codeE dead)),
        .const (pfx "deadStep_refines") [], .const (pfx "newStep_live") []])
  let fg ← emit check out "zklean_upgrade" good
  let fs ← emit check out "zklean_upgrade_floorref" self
  let fw ← emit check out "zklean_upgrade_weak" weak
  let head ← idOf good (pfx "FloorStatement")
  let face := zlface fg head
  unless zlface fs (← idOf self (pfx "FloorStatement")) == face do
    throw (IO.userError "the two statements over the floor do not share its interface prefix")
  unless fg.pubIo != fs.pubIo do throw (IO.userError "two codes, one statement")
  put check s!"{out}/zklean_floor.zlface" face.toUTF8
  put check s!"{out}/zklean_floor_weak.zlface"
    (zlface fw (← idOf weak (pfx "WeakFloorStatement"))).toUTF8
  return 0
