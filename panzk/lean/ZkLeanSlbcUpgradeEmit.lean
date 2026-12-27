-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ExportFiles
import PanZk.ZkLean.SlbcUpgrade
import PanZk.ZkLean.EnvGrounded

/-! `zklean-slbc-upgrade-emit [--check] OUTDIR`: export the statement about a circuit of words that keeps a floor for less (`PanZk.ZkLean.SlbcUpgradeFloor`) through ZkLean.

* `zklean_slbc_upgrade.zlface`, `zklean_slbc_upgrade.zlnames`: the public prefix of every goal, and the ids of the constants;
* `zklean_slbc_upgrade_proofs.export` (`lean4export` 0.1.4): the interface, the private lemmas and the theorem `Export.feeless`, for the cap of five million and a circuit in force of nine rows;
* `slbc_upgrade_charged.slbc`, `slbc_upgrade_feeless.slbc`: the two circuits as `PanZk.ZkLean.SlbcUpgrade.circuit` writes them, which the receiver's own writer has to match.

ZkLean must refuse the proof offered against a circuit in force of eight rows, and for a circuit that keeps the amount as its fee. With `--check` nothing is written: every file must exist with
exactly these bytes. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport
open PanZk.ZkLean.ExportFiles

namespace SlbcUpgradeEmit

def ns : Name := `PanZk.ZkLean.SlbcUpgradeFloor
def former : Name := ns ++ `SlbcAdmits
def iface : List Name := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, ``PanZk.ZkLean.VaultFloor.num, former]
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

def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let out := (args.filter (!·.startsWith "--")).headD "."
  put check s!"{out}/slbc_upgrade_charged.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc (SlbcUpgrade.circuit (SlbcUpgrade.charged cap rate)))
  put check s!"{out}/slbc_upgrade_feeless.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc (SlbcUpgrade.circuit (SlbcUpgrade.feeless cap)))
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let priv := privNames lenv [ns, `PanZk.ZkLean.VkRefinement]
  let (goal, pf) ← instanceOf lenv ns "feeless" #[bitsE cap, natE 9, .const (ns ++ `Proofs.nine) []]
  let claim := goal.appArg!.getAppArgs
  unless goal.getAppFn.constName == former && claim.size == 3 do throw (IO.userError "feeless is not about SlbcAdmits")
  let other := fun (a : Array Lean.Expr) => Lean.Expr.app (.const former []) (mkAppN goal.appArg!.getAppFn a)
  refuse lenv iface priv "the proof offered against a circuit of eight rows" (other (claim.set! 1 (natE 8))) pf 200
  let offer := claim[2]!.getAppArgs
  let outs := offer[1]!.getAppArgs
  let swapped := mkAppN offer[1]!.getAppFn #[outs[1]!.getAppArgs[0]!, mkAppN outs[1]!.getAppFn #[outs[0]!, outs[1]!.getAppArgs[1]!]]
  refuse lenv iface priv "the proof offered for the fee in the place of what is paid" (other (claim.set! 2 (mkAppN claim[2]!.getAppFn (offer.set! 1 swapped)))) pf 200
  let base ← ok "export the interface" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) fuel)
  unless EnvGrounded.ordered base.env.consts do throw (IO.userError "a constant of the interface comes before one it is defined by")
  let zgoal ← ok "lower the goal" (lowerClosed lenv (closedSt base) [] goal)
  let f ← ok "the public prefix" (emitPubPrefix base.env zgoal base.pubSpecs)
  unless statementOk f.shape base.env f.pubWords do throw (IO.userError "statementOk refuses")
  put check s!"{out}/zklean_slbc_upgrade.zlface" (zlface f (← idOf base former)).toUTF8
  put check s!"{out}/zklean_slbc_upgrade.zlnames" (zlnames base).toUTF8
  let text ← proofsExport lenv base priv (ns ++ `Export) #[("feeless", goal, pf)]
  put check s!"{out}/zklean_slbc_upgrade_proofs.export" text.toUTF8
  IO.println s!"feeless: {base.order.size} declared constants, pubIo {f.pubIo.size} words, {text.utf8ByteSize} bytes of proofs"
  return 0

end SlbcUpgradeEmit

def main (args : List String) : IO UInt32 := SlbcUpgradeEmit.run args
