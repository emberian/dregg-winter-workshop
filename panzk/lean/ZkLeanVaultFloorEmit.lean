import PanZk.ZkLean.LeanExport
import PanZk.ZkLean.VaultFloor

/-! `zklean-vaultfloor-emit [--check] OUTDIR`: export the treasury floor's statements
(`PanZk.ZkLean.VaultFloor`) through ZkLean. For each statement its witness tables (`ZLWIT` v1) and public
words (`ZLPUB` v1), for each interface its public prefix (`ZLFACE` v1) and the ids of its constants
(`ZLNAMES` v1):

* `zklean_vaultfloor_fixed.*`: the circuit that releases 3 units, for the floor of 20 units;
* `zklean_vaultfloor_split.*`: the circuit of four payments of up to 5 units each, for the same floor;
* `zklean_vaultfloor_over.*`: the circuit that goes one lamport over that floor, for the floor of 21 units;
* `zklean_vaultfloor_dead_weak.*`: `WeakVaultAdmits` of the circuit nobody satisfies, for the floor of 20 units,
  over the interface without liveness;
* `zklean_vaultfloor{,_weak}.{zlface,zlnames}`.

A unit is 1,000 lamports. Every constant of the two namespaces `Proofs` is private. Before anything is written
each statement is checked with `statementOk`, all statements over one interface must share its prefix and its
ids, and ZkLean must refuse the proofs of the fixed circuit and of the other floor offered for the circuit that
goes over, and the proof without liveness offered for the statement with it. With `--check` nothing is written:
every file must exist with exactly these bytes. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport

namespace VaultFloorEmit

def ns : Name := `PanZk.ZkLean.VaultFloor
def refine : Name := `PanZk.ZkLean.VkRefinement

/-- Lamports in a unit, the floor's units, and the units of the fixed amount and of one payment. -/
def unit : Nat := 1000
def cap : Nat := 20
def amount : Nat := 3
def share : Nat := 5
def payments : Nat := 4

def fuel : Nat := 6000

def iface (former : Name) : List Name :=
  [``Eq, ``rfl, ``congrArg, ``And, ``Or, ``Exists, ``True, ``Nat, ``Option] ++ [former]

/-- Every definition and theorem of the two namespaces `Proofs`. -/
def privNames (lenv : Environment) : List Name :=
  let all := lenv.constants.fold (init := #[]) fun acc n ci =>
    if ((ns ++ `Proofs).isPrefixOf n || (refine ++ `Proofs).isPrefixOf n) &&
        (ci matches .defnInfo _ | .thmInfo _) then acc.push n else acc
  (all.qsort (fun a b => a.toString < b.toString)).toList

def natE : Nat → Lean.Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (natE n)

def ok {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def idOf (x : Exported) (n : Name) : IO Nat :=
  match x.order.find? (·.1 == n) with
  | some (_, i) => pure i
  | none => throw (IO.userError s!"{n} is not declared")

def put (check : Bool) (path : String) (bytes : ByteArray) : IO Unit := do
  if check then
    unless (← System.FilePath.pathExists path) do throw (IO.userError s!"{path} is missing")
    unless (← IO.FS.readBinFile path).data == bytes.data do
      throw (IO.userError s!"{path} differs from the Lean export")
  else
    IO.FS.writeBinFile path bytes

def zlnames (x : Exported) : String :=
  s!"ZLNAMES 1\n{x.order.size}\n" ++ String.join (x.order.toList.map (fun (n, i) => s!"{n} {i}\n"))

/-- `t` under its first binders, with `args` for them. -/
def instantiate (t : Lean.Expr) (args : Array Lean.Expr) : Lean.Expr :=
  (args.foldl (fun t _ => t.bindingBody!) t).instantiateRev args

/-- The statement and proof of a private theorem at `args`. -/
def instanceOf (lenv : Environment) (thm : String) (args : Array Lean.Expr) : IO (Lean.Expr × Lean.Expr) := do
  let n := ns ++ `Proofs ++ thm.toName
  let some (.thmInfo t) := lenv.find? n | throw (IO.userError s!"no theorem {n}")
  return (instantiate t.type args, Lean.mkAppN (.const n []) args)

/-- `rfl` for a numeral. -/
def rflAt (n : Nat) : Lean.Expr := Lean.mkAppN (.const ``rfl [.succ .zero]) #[.const ``Nat [], natE n]

def refuse (lenv : Environment) (former : Name) (priv : List Name) (what : String) (goal pf : Lean.Expr) : IO Unit := do
  let x ← ok s!"export forged ({what})" (exportTerm lenv (iface former) priv goal pf 60)
  match PanZk.ZkLean.Prover.proveM x.env [] 60 [] x.proof x.goal with
  | some _ => throw (IO.userError s!"ZkLean accepted {what}")
  | none => IO.println s!"{what}: refused"

def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let only := (args.dropWhile (· != "--only")).drop 1 |>.head?
  let out := (args.filter (fun a => !a.startsWith "--" && some a != only)).headD "."
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let priv := privNames lenv
  let strong := ns ++ `VaultAdmits
  let weak := ns ++ `WeakVaultAdmits
  -- The four statements for floors of `cap` units of `unit` lamports.
  let four := fun (unit cap amount share payments : Nat) => do
    let u := natE (unit - 1)
    return (← instanceOf lenv "fixed_admitted" #[u, natE (amount - 1), natE (cap - amount), natE cap, rflAt cap],
      ← instanceOf lenv "split_admitted" #[u, natE (share - 1), natE (payments - 1), natE cap, rflAt cap],
      ← instanceOf lenv "over_admitted" #[u, natE cap],
      ← instanceOf lenv "dead_weak_admitted" #[natE unit, natE cap])
  if only.isNone || only == some "refusals" then
    -- At small numbers: a search that finds no certificate tries every way there is.
    let (fixed, _, over, dead) ← four 1 1 1 1 1
    -- `VaultAdmits (Claim.mk floor vk)`, with the floor of one statement and the circuit of another.
    let claim := fun (g : Lean.Expr) => g.appArg!.getAppArgs
    let of := fun (f vk : Lean.Expr) => Lean.Expr.app (.const strong []) (Lean.mkAppN (.const (ns ++ `Claim.mk) []) #[f, vk])
    let bad := of (claim fixed.1)[0]! (claim over.1)[1]!
    refuse lenv strong priv "the other floor's proof offered for the circuit one lamport over" bad over.2
    refuse lenv strong priv "the fixed circuit's proof offered for the circuit one lamport over" bad fixed.2
    refuse lenv strong (weak :: priv) "the proof without liveness offered for the dead circuit"
      (of (claim dead.1)[0]! (claim dead.1)[1]!) dead.2
  let (fixed, split, over, dead) ← four unit cap amount share payments
  let mut faces : List (Name × String × String) := []
  for (stem, former, goal, pf) in
      [("fixed", strong, fixed), ("split", strong, split), ("over", strong, over), ("dead_weak", weak, dead)] do
    unless only.all (· == stem) do continue
    let x ← ok s!"export {stem}" (exportTerm lenv (iface former) priv goal pf fuel)
    let f ← ok stem (proveFlat x.env fuel x.goal x.proof x.pubSpecs)
    unless statementOk f.shape x.env f.pubWords do throw (IO.userError s!"{stem}: statementOk refuses")
    IO.println s!"{stem}: {x.order.size} declared constants, {x.slots.length} private; rows L {f.L.size} E {f.E.size} F {f.F.size} (live facts {f.liveFacts}); pubIo {f.pubIo.size} words"
    put check s!"{out}/zklean_vaultfloor_{stem}.zlwit" (zlwit f).toUTF8
    put check s!"{out}/zklean_vaultfloor_{stem}.zlpub"
      (s!"ZLPUB 1\npubio {f.pubIo.size}" ++ String.join (f.pubIo.toList.map (fun v => s!" {v}")) ++ "\n").toUTF8
    let face := (zlface f (← idOf x former), zlnames x)
    match faces.find? (·.1 == former) with
    | some (_, seen) => unless seen == face do throw (IO.userError s!"{stem} does not share the interface prefix")
    | none =>
      faces := (former, face) :: faces
      let name := if former == strong then "zklean_vaultfloor" else "zklean_vaultfloor_weak"
      put check s!"{out}/{name}.zlface" face.1.toUTF8
      put check s!"{out}/{name}.zlnames" face.2.toUTF8
  return 0

end VaultFloorEmit

def main (args : List String) : IO UInt32 := VaultFloorEmit.run args
