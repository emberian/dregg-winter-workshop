-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierEnv
import PanZk.ZkLean.LeanExport
import PanZk.ZkLean.EnvExport
import PanZk.ZkLean.EnvGrounded
import PanZk.ZkLean.HolographicVault
import PanZk.ZkLean.ParetoRatchetFloor
import PanZk.ZkLean.SlbcRowTerm
import PanZk.ZkLean.SlbcUpgradeFloor
import PanZk.ZkLean.UpgradeFloor
import PanZk.ZkLean.VkRefinement
import PanZk.ZkLean.WordRatchetFloor

/-! `zolean-genesis-emit [--check] OUTDIR`: the environment roots and goal hashes that receivers of `.zolean` proofs pin, computed by
`PanZk.ZkLean.HolographicEnv` (TurboSHAKE over the Lean definitions of `Env` and `Expr`).

For each interface the public constants are lowered from the Lean environment, each admitted by `checkDecl`; the entries published of them pass
`entriesOk`; and definitions only mention earlier constants (`EnvGrounded.ordered`). Written:

* `zolean_genesis.txt`: `env NAME MARKED DEPTH COUNT ROOT48`, one line for each interface and each set of marked constructors a receiver uses, and
  `goal NAME LABEL HASH48` for statements over it;
* `zolean_statement_vectors.txt`: every leaf under every root (`leaf …`), expressions of every form with their hashes (`expr …`), and the root
  (`export …`) of each interface as `panzk_zkvm::zolean_export` builds it from
* `zolean_genesis_NAME.export` (lean4export 0.1.4), beside `zolean_genesis_NAME.ndjson` (3.1.0) for `con-ron` and `nanoda`: the environment itself.

With `--check` nothing is written and every file must hold exactly these bytes. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.LeanExport
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.HolographicEnv

namespace ZoleanGenesis

def ok {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def put (check : Bool) (path text : String) : IO Unit := do
  if check then
    unless (← System.FilePath.pathExists path) do throw (IO.userError s!"{path} is missing")
    unless (← IO.FS.readFile path) == text do throw (IO.userError s!"{path} differs from the Lean export")
  else IO.FS.writeFile path text

/-! ## Text -/

/-- A word as eight little-endian bytes. -/
def hexWord (w : BitVec 64) : String := String.join ((List.range 8).map fun i => ((w >>> (8 * i)).setWidth 8).toHex)
def hex32 (h : Hash256) : String := hexWord h.1 ++ hexWord h.2.1 ++ hexWord h.2.2.1 ++ hexWord h.2.2.2
def hex48 (d : Digest48) : String := hex32 d.lo ++ hexWord d.w4 ++ hexWord d.w5

def commas (xs : List Nat) : String := if xs.isEmpty then "-" else ",".intercalate (xs.map toString)

def lvlTokens : ZLevel → String
  | .zero => " 0"
  | .succ u => " S" ++ lvlTokens u
  | .max a b => " M" ++ lvlTokens a ++ lvlTokens b
  | .imax a b => " I" ++ lvlTokens a ++ lvlTokens b
  | .param p => s!" P {p}"

/-- Prefix notation. -/
def tokens : ZExpr → String
  | .bvar i => s!" b {i}"
  | .fvar i => s!" x {i}"
  | .sort u => " s" ++ lvlTokens u
  | .const c us => s!" c {c} {us.length}" ++ String.join (us.map lvlTokens)
  | .app f a => " a" ++ tokens f ++ tokens a
  | .lam f a => " l" ++ tokens f ++ tokens a
  | .forallE f a => " p" ++ tokens f ++ tokens a
  | .letE t v b => " t" ++ tokens t ++ tokens v ++ tokens b
  | .lit (.natVal n) => s!" n {n}"
  | .proj s i e => s!" j {s} {i}" ++ tokens e

/-! ## Environments -/

/-- An environment that says only which constants are constructors: it decides the marks in the hashes. -/
def marking (ctors : List Nat) : Env := ⟨ctors.map fun c => ⟨c, [], .sort .zero, .ctor 0 0 0 0⟩, none⟩

/-- `Ctor` for a marked constructor, and otherwise no claim. -/
def faceKind (ctors : List Nat) (ci : ConstInfo) : BitVec 64 := if ctors.contains ci.name then 3#64 else 0#64

/-- The kind of each declaration, as the export loader writes it. -/
def declKind (ci : ConstInfo) : BitVec 64 :=
  match ci.kind with
  | .defn _ => 1#64 | .thm _ => 0#64 | .induct _ => 2#64 | .ctor .. => 3#64 | .recursor _ => 4#64

def numeral : Nat → ZLevel
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- The levels the export loader publishes a constant at. -/
def loaderGrid : Nat → List (List ZLevel)
  | 0 => [[]]
  | 1 => (List.range 3).map fun u => [numeral u]
  | 2 => (List.range 3).flatMap fun u => (List.range 3).map fun v => [numeral u, numeral v]
  | 3 => (List.range 2).flatMap fun u => (List.range 2).flatMap fun v => (List.range 2).map fun w => [numeral u, numeral v, numeral w]
  | k => [List.replicate k .zero, List.replicate k (.succ .zero)]

/-- One entry with its hashes, as a line for `HolographicEnv::build`. -/
def leafLine (H : Sponge64) (en : EnvEntry) : String :=
  let n := fun (w : BitVec 64) => toString w.toNat
  match en with
  | .typing c kind _ bd => s!"typing {c} {bd.arity} {n kind} {hex32 (bd.commit H)}"
  | .delta c _ _ _ bd => s!"delta {c} {bd.arity} {hex32 (bd.commit H)}"
  | .schema r k w _ _ _ bd =>
    s!"schema {r} {k} {bd.arity} {n (w &&& 0xFFFF#64)} {n ((w >>> 16) &&& 0xFFFF#64)} {n ((w >>> 32) &&& 0xFFFF#64)} {n (w >>> 48)} {hex32 (bd.commit H)}"
  | .nat a z s p m => s!"nat {a} {z} {s} {p} {m}"
  | .sub _ h => s!"sub {hex32 h}"
  | .pad => "pad"

/-- `declare` for the constants of `iface`, and then the goals. -/
def lower (lenv : Environment) (iface : List Name) (goals : List (String × Lean.Expr)) :
    Except String (Env × List (Name × Nat) × List (String × ZExpr)) :=
  let run : M (Env × List (Name × Nat) × List (String × ZExpr)) := do
    for n in iface do let _ ← declare n
    modify fun s => { s with sealed := true }
    let gs ← goals.mapM fun (l, g) => return (l, ← trExpr (LParams.ofNames []) [] 0 g)
    let s ← get
    return (s.env, s.order.toList, gs)
  (run.run (lenv, { priv := [], fuel := 6000 })).run' {}

structure Interface where
  stem : String
  iface : List Name
  /-- The sets of constructors that receivers mark. -/
  marks : List (List Name) := [[]]
  goals : List (String × Lean.Expr) := []

/-! ## The interfaces and statements of the receivers -/

def upgrade : Name := `PanZk.ZkLean.UpgradeFloor
def refine : Name := `PanZk.ZkLean.VkRefinement
def vault : Name := `PanZk.ZkLean.VaultFloor
def ratchet : Name := `PanZk.ZkLean.ParetoRatchetFloor
def agile : Name := `PanZk.ZkLean.AgileVerifier
def words : Name := `PanZk.ZkLean.WordRatchetFloor
def slbc : Name := `PanZk.ZkLean.SlbcUpgradeFloor
def slbcRows : Name := `PanZk.ZkLean.SlbcRowFloor

def codeE (acts : List String) : Lean.Expr :=
  Lean.mkAppN (.const (upgrade ++ `Code.mk) []) (acts.map fun a => .const (upgrade ++ `Act ++ a.toName) []).toArray

def natE : Nat → Lean.Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (natE n)

open PanZk.ZkLean.VaultFloor (Bits) in
def bitsE : Bits → Lean.Expr
  | .nil => .const ``Bits.nil []
  | .b0 b => .app (.const ``Bits.b0 []) (bitsE b)
  | .b1 b => .app (.const ``Bits.b1 []) (bitsE b)
def numE (n : Nat) : Lean.Expr := .app (.const ``PanZk.ZkLean.VaultFloor.num []) (bitsE (PanZk.ZkLean.VaultFloor.bitsOf n))

/-- The statement of a private theorem at `args`; the proofs it takes do not occur in it. -/
def statementOf (lenv : Environment) (thm : Name) (args : List Lean.Expr) : IO Lean.Expr := do
  let some ci := lenv.find? thm | throw (IO.userError s!"no theorem {thm}")
  let mut t := ci.type
  let mut args := args
  let mut all := #[]
  repeat
    let .forallE _ _ b _ := t | break
    all := all.push (args.headD (.const ``True.intro []))
    args := args.tail
    t := b
  return t.instantiateRev all

def interfaces (lenv : Environment) : IO (List Interface) := do
  let floorKernel : List Name := [``Eq, ``rfl, ``congrArg, ``Or, ``And, ``Exists, ``Nat, upgrade ++ `Phase, upgrade ++ `Tab, upgrade ++ `Op,
    upgrade ++ `Act, upgrade ++ `Code]
  let codes := [("new", ["spendOne", "close", "spendBatch", "refuse"]), ("floor", ["spendOne", "close", "spendIter", "refuse"]),
    ("dead", ["refuse", "refuse", "refuse", "refuse"])]
  let about := fun (head : Name) => codes.map fun (l, acts) => (l, Lean.Expr.app (.const (upgrade ++ head) []) (codeE acts))
  let upgradeCtors : List Name := (upgrade ++ `Code.mk) :: ["refuse", "close", "spendOne", "spendBatch", "spendIter"].map fun a => upgrade ++ `Act ++ a.toName
  let refineKernel : List Name := [``Eq, ``rfl, ``congrArg, ``And, ``Or, ``Exists, ``True, ``Nat, ``Option]
  let isqrt ← statementOf lenv (refine ++ `Proofs.isqrt_admitted) []
  let debit ← statementOf lenv (refine ++ `Proofs.debit_admitted) [natE 64, natE 3]
  let vaultKernel : List Name := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, vault ++ `num]
  let fixed ← statementOf lenv (vault ++ `Proofs.fixed_admitted) [numE 1000, numE 3, numE 17, numE 20]
  let split ← statementOf lenv (vault ++ `Proofs.split_admitted) [numE 1000, numE 5, numE 4, numE 20]
  let over ← statementOf lenv (vault ++ `Proofs.over_admitted) [numE 1000, numE 20, numE 21]
  let dead ← statementOf lenv (vault ++ `Proofs.dead_weak_admitted) [numE 1000, numE 20]
  let steps ← statementOf lenv (ratchet ++ `Proofs.steps_ratchets) [numE 1000, numE 5, numE 2, numE 4, numE 20]
  let regress ← statementOf lenv (ratchet ++ `Proofs.regress_weak) [numE 1000, numE 5, numE 4, numE 20]
  let lots ← statementOf lenv (words ++ `Proofs.two_lots) []
  let feeless ← statementOf lenv (slbc ++ `Proofs.feeless) [bitsE (PanZk.ZkLean.VaultFloor.bitsOf 5000000), natE 9]
  let granted ← statementOf lenv (slbcRows ++ `Proofs.granted) [natE 2]
  let rowGoal := fun c => PanZk.ZkLean.SlbcRowTerm.claimE granted.appArg!.getAppArgs[0]! 2 (PanZk.ZkLean.SlbcRows.offerOf 2 c)
  let none : Lean.Expr := .const (agile ++ `Lbls.nil) []
  let direct ← statementOf lenv (agile ++ `Proofs.direct_admitted) [none]
  let moved ← statementOf lenv (agile ++ `Proofs.migrate_a_b) []
  let same ← statementOf lenv (agile ++ `Proofs.pareto_a_b) []
  return [
    { stem := "floor", iface := floorKernel ++ [upgrade ++ `FloorStatement], marks := [[], upgradeCtors], goals := about `FloorStatement },
    { stem := "floor_weak", iface := floorKernel ++ [upgrade ++ `WeakFloorStatement], marks := [[], upgradeCtors], goals := about `WeakFloorStatement },
    { stem := "vkrefine", iface := refineKernel ++ [refine ++ `VkAdmits], goals := [("isqrt", isqrt), ("debit64", debit)] },
    { stem := "vkrefine_weak", iface := refineKernel ++ [refine ++ `WeakVkAdmits] },
    { stem := "vaultfloor", iface := vaultKernel ++ [vault ++ `VaultAdmits], goals := [("fixed", fixed), ("split", split), ("over", over)] },
    { stem := "vaultfloor_weak", iface := vaultKernel ++ [vault ++ `WeakVaultAdmits], goals := [("dead", dead)] },
    { stem := "ratchet", iface := vaultKernel ++ [ratchet ++ `Ratchets], goals := [("steps", steps)] },
    { stem := "ratchet_weak", iface := vaultKernel ++ [ratchet ++ `WeakRatchets], goals := [("regress", regress)] },
    { stem := "word_ratchet", iface := vaultKernel ++ [words ++ `WordRatchets], goals := [("two_lots", lots)] },
    { stem := "slbc_upgrade", iface := vaultKernel ++ [slbc ++ `SlbcAdmits], goals := [("feeless", feeless)] },
    { stem := "slbc_rows", iface := vaultKernel ++ [slbcRows ++ `RowAdmits],
      goals := [("granted", granted), ("withheld", rowGoal PanZk.ZkLean.SlbcRows.withheld.circuit.base), ("shifts", rowGoal PanZk.ZkLean.SlbcRowTerm.shifts)] },
    -- One environment for the five statement formers of `zklean-agile-emit`.
    { stem := "agile", iface := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, vault ++ `num] ++
        [`AdmitsVerifier, `CagedVerifier, `Refines, `Migrates, `ParetoEquiv].map (agile ++ ·),
      goals := [("direct", direct), ("migrate_a_b", moved), ("pareto_a_b", same)] }]

/-! ## Expressions of every form -/

def samples : List (List Nat × ZExpr) :=
  let p := fun (n : Nat) => PanZk.ZkLean.Level.param n
  let c := fun (n : Nat) (us : List ZLevel) => PanZk.ZkLean.Expr.const n us
  let b := PanZk.ZkLean.Expr.bvar
  [([], b 0), ([], b 65534), ([], .fvar 0), ([], .fvar 2147483651),
   ([], .sort .zero), ([], .sort (.succ (.imax (p 0) (.max (p 1) (.succ .zero))))), ([], .sort (.imax (.succ .zero) .zero)), ([], .sort (p 4294967295)),
   ([], c 7 []), ([7], c 7 []), ([7], c 7 [.zero]), ([], c 281474976710656 [p 0, .succ (p 0), .max (p 1) .zero]),
   ([7, 8], .app (c 7 []) (c 8 [])), ([7], .app (c 7 []) (c 8 [])), ([7, 8], .app (.app (c 7 []) (c 8 [])) (c 7 [])),
   ([], .app (.fvar 3) (b 2)), ([], .lam (c 1 []) (b 0)), ([], .lam (b 4) (b 3)), ([7], .lam (c 7 []) (c 7 [])),
   ([], .forallE (.sort (p 0)) (.forallE (b 0) (b 1))), ([], .forallE (.sort .zero) (.app (b 0) (b 5))),
   ([], .letE (c 1 []) (.lit (.natVal 5)) (.app (b 0) (b 1))), ([], .letE (.sort (p 2)) (.fvar 9) (b 0)),
   ([], .lit (.natVal 0)), ([], .lit (.natVal 18446744073709551615)),
   ([], .proj 5 1 (b 2)), ([7], .proj 7 4294967296 (c 7 [])), ([], .proj 9 0 (.app (.fvar 1) (.sort (p 0))))]

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let out := (args.filter (· != "--check")).headD "."
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := upgrade }, { module := refine }, { module := vault }, { module := ratchet }, { module := agile }, { module := words }, { module := slbc }, { module := slbcRows }] {} (trustLevel := 1024)
  let mut genesis := #["ZLGENESIS 1"]
  let mut vectors := #["ZLVECTORS 1"]
  for (ctors, e) in samples do
    vectors := vectors.push s!"expr {hex32 (exprHash ts12 (marking ctors) e)} {commas ctors}{tokens e}"
  let H := ts12
  for i in ← interfaces lenv do
    let (env, order, goals) ← ok i.stem (lower lenv i.iface i.goals)
    let ids := order.map (·.2)
    unless PanZk.ZkLean.EnvGrounded.ordered env.consts do throw (IO.userError s!"{i.stem}: a constant comes before one it is defined by")
    unless env.consts.all (ids.contains ·.name) && ids.length == env.consts.length do throw (IO.userError s!"{i.stem}: a constant is not published")
    if i.stem == "vaultfloor" then
      unless env == PanZk.ZkLean.VaultFloorEnv.env && ids == PanZk.ZkLean.HolographicVault.order do
        throw (IO.userError "the interface is not the one of HolographicVault")
    if i.stem == "agile" then
      unless env == PanZk.ZkLean.AgileVerifierEnv.env do throw (IO.userError "the interface is not AgileVerifierEnv.env")
    for marks in i.marks do
      let ctors ← marks.mapM fun n => match order.lookup n with | some c => pure c | none => throw (IO.userError s!"{n} is not declared")
      let entries := entriesOf (faceKind ctors) zeroOne env ids
      unless entriesOk env entries do throw (IO.userError s!"{i.stem}: an entry is not true of the environment")
      let env₀ := marking ctors
      let root := holographicEnvRoot H env₀ entries
      let line := s!"{i.stem} {commas ctors} {tableDepth entries.length} {entries.length} {hex48 root}"
      genesis := genesis.push s!"env {line}"
      vectors := vectors.push s!"table {line}"
      for en in entries do vectors := vectors.push s!"leaf {leafLine H (en.canon H env₀)}"
      for (label, g) in goals do
        genesis := genesis.push s!"goal {i.stem} {commas ctors} {label} {hex48 (holographicGoalHash H env₀ g)}"
        vectors := vectors.push s!"goal {i.stem} {label} {hex32 (exprHash H env₀ g)} {commas ctors}{tokens g}"
    -- The environment as the export loader numbers and publishes it.
    let env' := EnvExport.renumber env ids
    let ids' := List.range' 1 ids.length
    let entries := entriesOf declKind loaderGrid env' ids'
    unless entriesOk env' entries do throw (IO.userError s!"{i.stem}: a renumbered entry is not true of its environment")
    let nat := match order.lookup ``Nat, order.lookup ``Nat.zero, order.lookup ``Nat.succ with
      | some n, some z, some s => let f := fun c => ids.idxOf c + 1; [EnvEntry.nat (f n) (f z) (f s) 0xFFFFFFF1 0xFFFFFFF2]
      | _, _, _ => []
    let entries := nat ++ entries
    vectors := vectors.push s!"export {i.stem} {entries.length} {hex48 (holographicEnvRoot H .empty entries)}"
    let (text, ndjson) ← ok i.stem (EnvExport.exportEnv env order)
    put check s!"{out}/zolean_genesis_{i.stem}.export" text
    put check s!"{out}/zolean_genesis_{i.stem}.ndjson" ndjson
    IO.println s!"{i.stem}: {ids.length} constants, each admitted by checkDecl"
  put check s!"{out}/zolean_genesis.txt" (String.join (genesis.toList.map (· ++ "\n")))
  put check s!"{out}/zolean_statement_vectors.txt" (String.join (vectors.toList.map (· ++ "\n")))
  return 0

end ZoleanGenesis

def main (args : List String) : IO UInt32 := ZoleanGenesis.main args
