-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ExportFiles
import PanZk.ZkLean.WordRatchetFloor
import PanZk.ZkLean.EnvGrounded

/-! `zklean-word-ratchet-emit [--check] OUTDIR`: export the statement about a circuit of 64-bit words and a cheaper one (`PanZk.ZkLean.WordRatchetFloor`) through ZkLean.

* `zklean_word_ratchet.zlface`, `zklean_word_ratchet.zlnames`: the public prefix of every goal, and the ids of the constants;
* `zklean_word_ratchet_two_lots.zlpub`: the public words of the goal about two lots at one price;
* `zklean_word_ratchet_proofs.export` (`lean4export` 0.1.4): the interface, the private lemmas and the theorem `Export.two_lots`. A finder's prover makes the certificate from it, of a goal that names the
  finder (`panzk_zkvm::word_ratchet`).

Every constant of the namespaces `Proofs` is private. ZkLean must refuse the proof offered for another output and for the circuits the other way round. With `--check` nothing is written: every file must
exist with exactly these bytes. -/

open Lean
open PanZk.ZkLean
open PanZk.ZkLean.SlabEmit
open PanZk.ZkLean.SlabEmit.Prover
open PanZk.ZkLean.LeanExport
open PanZk.ZkLean.ExportFiles

namespace WordRatchetEmit

def ns : Name := `PanZk.ZkLean.WordRatchetFloor
def former : Name := ns ++ `WordRatchets
def iface : List Name := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat, ``PanZk.ZkLean.VaultFloor.num, former]
def fuel : Nat := 6000

/-- That `2 ^ n` is not zero, from its bits. -/
def powE : Nat → Lean.Expr × Lean.Expr
  | 0 => let nil := .const ``VaultFloor.Bits.nil []; (.app (.const ``VaultFloor.Bits.b1 []) nil, .app (.const ``VaultFloor.Proofs.pos_b1 []) nil)
  | n + 1 => let (b, p) := powE n; (.app (.const ``VaultFloor.Bits.b0 []) b, mkAppN (.const ``VaultFloor.Proofs.pos_b0 []) #[b, p])

def run (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let out := (args.filter (!·.startsWith "--")).headD "."
  initSearchPath (← findSysroot)
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let priv := privNames lenv [ns, `PanZk.ZkLean.ParetoRatchetFloor, `PanZk.ZkLean.VaultFloor, `PanZk.ZkLean.VkRefinement]
  let (goal, pf) ← instanceOf lenv ns "two_lots" #[(powE 64).2]
  let step := goal.appArg!.getAppArgs
  unless goal.getAppFn.constName == former && step.size == 6 do throw (IO.userError "two_lots is not about WordRatchets")
  let other := fun (a : Array Lean.Expr) => Lean.Expr.app (.const former []) (mkAppN goal.appArg!.getAppFn a)
  refuse lenv iface priv "the proof offered for the low word of the first lot" (other (step.set! 1 (step[0]!))) pf 200
  refuse lenv iface priv "the proof offered for the way back" (other #[step[0]!, step[1]!, step[4]!, step[5]!, step[2]!, step[3]!]) pf 200
  let base ← ok "export the interface" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) fuel)
  unless EnvGrounded.ordered base.env.consts do throw (IO.userError "a constant of the interface comes before one it is defined by")
  let zgoal ← ok "lower the goal" (lowerClosed lenv (closedSt base) [] goal)
  let f ← ok "the public prefix" (emitPubPrefix base.env zgoal base.pubSpecs)
  unless statementOk f.shape base.env f.pubWords do throw (IO.userError "statementOk refuses")
  put check s!"{out}/zklean_word_ratchet.zlface" (zlface f (← idOf base former)).toUTF8
  put check s!"{out}/zklean_word_ratchet.zlnames" (zlnames base).toUTF8
  put check s!"{out}/zklean_word_ratchet_two_lots.zlpub" (zlpub f).toUTF8
  let text ← proofsExport lenv base priv (ns ++ `Export) #[("two_lots", goal, pf)]
  put check s!"{out}/zklean_word_ratchet_proofs.export" text.toUTF8
  IO.println s!"two_lots: {base.order.size} declared constants, pubIo {f.pubIo.size} words, {text.utf8ByteSize} bytes of proofs"
  return 0

end WordRatchetEmit

def main (args : List String) : IO UInt32 := WordRatchetEmit.run args
