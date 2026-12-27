-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ExportFiles
import PanZk.ZkLean.SlbcRows
import PanZk.ZkLean.SlbcUpgrade
import PanZk.ZkLean.EnvGrounded

/-! `zklean-slbc-upgrade-emit [--check] OUTDIR`: export the two statements about a circuit of words that keeps a floor for less (`PanZk.ZkLean.SlbcUpgradeFloor`, and of any rows
`PanZk.ZkLean.SlbcRowFloor`) through ZkLean.

* `zklean_slbc_upgrade.zlface`, `zklean_slbc_upgrade.zlnames`: the public prefix of every goal, and the ids of the constants;
* `zklean_slbc_upgrade_proofs.export` (`lean4export` 0.1.4): the interface, the private lemmas and the theorem `Export.feeless`, for the cap of five million and a circuit in force of nine rows;
* `zklean_slbc_rows.zlface`, `zklean_slbc_rows.zlnames`, `zklean_slbc_rows_proofs.export`: the same of the statement about rows, with the theorem `Export.granted`;
* `slbc_rows_withheld.slbc`, `slbc_rows_whole.slbc`: the two circuits of `PanZk.ZkLean.SlbcRows` that it is about;
* `slbc_upgrade_charged.slbc`, `slbc_upgrade_feeless.slbc`: the two circuits as `PanZk.ZkLean.SlbcUpgrade.circuit` writes them, which the receiver's own writer has to match.

ZkLean must refuse each proof offered against a circuit in force of no more rows, the first for a circuit that keeps the amount as its fee, and the second for one that grants what is asked for. With `--check` nothing is written: every file must exist with
exactly these bytes. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport
open PanZk.ZkLean.ExportFiles

namespace SlbcUpgradeEmit

def fuel : Nat := 6000

open PanZk.ZkLean.VaultFloor (Bits bitsOf) in
def bitsE : Bits → Lean.Expr
  | .nil => .const ``Bits.nil []
  | .b0 b => .app (.const ``Bits.b0 []) (bitsE b)
  | .b1 b => .app (.const ``Bits.b1 []) (bitsE b)

def natE : Nat → Lean.Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (natE n)

/-- Lamports. -/
def cap : VaultFloor.Bits := VaultFloor.bitsOf 5000000
/-- `2 ^ 64 * 3 / 1000`: three in a thousand. -/
def rate : VaultFloor.Bits := VaultFloor.bitsOf (2 ^ 64 * 3 / 1000)

/-- The interface of the statement `former`, and the theorem `thm` of its module as `Export.thm`. The first forgeries are other claims offered with its proof. -/
def emit (check : Bool) (out stem : String) (ns former : Name) (thm : String) (args : Array Lean.Expr) (forged : Array Lean.Expr → List (String × Array Lean.Expr)) : IO Unit := do
  let iface := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, ``PanZk.ZkLean.VaultFloor.num, former]
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let priv := privNames lenv [ns, `PanZk.ZkLean.VkRefinement]
  let (goal, pf) ← instanceOf lenv ns thm args
  let claim := goal.appArg!.getAppArgs
  unless goal.getAppFn.constName == former && claim.size == 3 do throw (IO.userError s!"{thm} is not about {former}")
  for (what, a) in forged claim do refuse lenv iface priv what (.app (.const former []) (mkAppN goal.appArg!.getAppFn a)) pf 200
  let base ← ok "export the interface" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) fuel)
  unless EnvGrounded.ordered base.env.consts do throw (IO.userError "a constant of the interface comes before one it is defined by")
  let zgoal ← ok "lower the goal" (lowerClosed lenv (closedSt base) [] goal)
  let f ← ok "the public prefix" (emitPubPrefix base.env zgoal base.pubSpecs)
  unless statementOk f.shape base.env f.pubWords do throw (IO.userError "statementOk refuses")
  put check s!"{out}/zklean_{stem}.zlface" (zlface f (← idOf base former)).toUTF8
  put check s!"{out}/zklean_{stem}.zlnames" (zlnames base).toUTF8
  let text ← proofsExport lenv base priv (ns ++ `Export) #[(thm, goal, pf)]
  put check s!"{out}/zklean_{stem}_proofs.export" text.toUTF8
  IO.println s!"{thm}: {base.order.size} declared constants, pubIo {f.pubIo.size} words, {text.utf8ByteSize} bytes of proofs"

/-- An offer with its computed places changed. -/
def withOuts (claim : Array Lean.Expr) (f : Lean.Expr → Lean.Expr) : Array Lean.Expr :=
  let offer := claim[2]!
  claim.set! 2 (mkAppN offer.getAppFn (offer.getAppArgs.modify 1 f))

def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let out := (args.filter (!·.startsWith "--")).headD "."
  for (name, c) in [("upgrade_charged", SlbcUpgrade.circuit (SlbcUpgrade.charged cap rate)), ("upgrade_feeless", SlbcUpgrade.circuit (SlbcUpgrade.feeless cap)),
      ("rows_withheld", SlbcRows.withheld.circuit.base), ("rows_whole", SlbcRows.whole.circuit.base)] do
    put check s!"{out}/slbc_{name}.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c)
  initSearchPath (← findSysroot)
  let gates := `PanZk.ZkLean.SlbcUpgradeFloor
  emit check out "slbc_upgrade" gates (gates ++ `SlbcAdmits) "feeless" #[bitsE cap, natE 9, .const (gates ++ `Proofs.nine) []] fun claim =>
    [("the proof offered against a circuit of eight rows", claim.set! 1 (natE 8)),
      ("the proof offered for the fee in the place of what is paid", withOuts claim fun outs =>
        let a := outs.getAppArgs; let b := a[1]!.getAppArgs
        mkAppN outs.getAppFn #[b[0]!, mkAppN outs.getAppFn #[a[0]!, b[1]!]])]
  let rows := `PanZk.ZkLean.SlbcRowFloor
  emit check out "slbc_rows" rows (rows ++ `RowAdmits) "granted" #[natE 2, .const (rows ++ `Proofs.two) []] fun claim =>
    [("the proof offered against a circuit of one row", claim.set! 1 (natE 1)),
      ("the proof offered for what is asked for in the place of what is granted", withOuts claim fun outs => mkAppN outs.getAppFn (outs.getAppArgs.set! 0 (natE 1)))]
  return 0

end SlbcUpgradeEmit

def main (args : List String) : IO UInt32 := SlbcUpgradeEmit.run args
