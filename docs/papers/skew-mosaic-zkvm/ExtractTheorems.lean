-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Trjitt, docs/paper/ExtractTheorems.lean.
import Lean

/-! One inventory for the article, in appendix order. All quotations come
from imported declarations. An executable wrapper reruns the frontend
with Lake's module map for the split RvLift namespace. -/
open Lean Meta

namespace MosaicPaper

def targets : Array (String × Name × Name) := #[
  ("Stitch", `Dsig.Compiler.SkewMosaic, `Dsig.Compiler.SkewMosaic.stitchSkew),
  ("Coverage", `Dsig.Compiler.SkewMosaic, `Dsig.Compiler.SkewMosaic.run_of_coverage),
  ("Meaning", `SolanaLift.Surface.ToSkewMosaic, `SolanaLift.Surface.Program.compileSkewMosaic_iff_meaning),
  ("Clock", `Dsig.Compiler.SkewLoop, `Dsig.Compiler.SkewLoop.single_clock),
  ("Single", `SolanaLift.Surface.ToSkewMosaic, `SolanaLift.Surface.Skew.Loop.single_iff_sat),
  ("Memory", `SolanaLift.Surface.ToSkewMosaic, `SolanaLift.Surface.Program.skew_twist_iff),
  ("History", `SolanaLift.Surface.SkewMemory, `SolanaLift.Surface.Skew.Memory.TwistSat.valid),
  ("Loaded", `SolanaLift.Surface.ToSkewMosaic, `SolanaLift.Surface.Program.initial_skew_iff),
  ("Projection", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.mosaicSubcube_projection_eq),
  ("Split", `Dsig.Compiler.VirtualMosaic, `Dsig.Compiler.VirtualMosaic.virtual_subcube_claim_split_exact),
  ("Collision", `Dsig.Compiler.VirtualMosaic, `Dsig.Compiler.VirtualMosaic.collision_bound),
  ("Layout", `Dsig.Compiler.VirtualMosaic, `Dsig.Compiler.VirtualMosaic.virtualMosaic_sat_sound),
  ("Register", `SolanaLift.Cfg.ReceiverPorts, `SolanaLift.Cfg.checkCfgKey_emitted),
  ("Schedule", `SolanaLift.Cfg.Superblock, `SolanaLift.Cfg.runCfg_eq),
  ("Cross", `SolanaLift.Cfg.Handover, `SolanaLift.Cfg.cross_sound),
  ("Target", `SolanaLift.Refine.Step, `SolanaLift.Refine.callx_target),
  ("Span", `SolanaLift.Cfg.ReceiverMemory, `SolanaLift.Cfg.Receiver.spanTape_eq),
  ("Reads", `SolanaLift.Cfg.ReceiverMemory, `SolanaLift.Cfg.Receiver.MemoryOK.span_reads),
  ("Bytes", `SolanaLift.Cfg.ReceiverMemory, `SolanaLift.Cfg.Receiver.MemoryOK.bytes),
  ("Mapped", `SolanaLift.Cfg.Sound, `SolanaLift.Cfg.sbpfCfg_receiver_refines_svm),
  ("Path", `RvLift.Cfg.Sound, `RvLift.Cfg.cfgKey_path_independent),
  ("Block", `RvLift.Cfg.RegionSound, `RvLift.Cfg.superblock_compile_sound),
  ("Fallback", `RvLift.Cfg.FallbackSound, `RvLift.Cfg.r_step_sound),
  ("Load", `RvLift.Cfg.ByteMem, `RvLift.Cfg.byteLoad_sound),
  ("Store", `RvLift.Cfg.ByteMem, `RvLift.Cfg.byteStore_sound),
  ("Frames", `RvLift.Cfg.Sound, `RvLift.Cfg.cfgCircuit_halts_sound),
  ("Halts", `RvLift.Cfg.Received, `RvLift.Cfg.cfgReceived_halts_of_parse)
]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The statement of `decl`, and the axioms behind it. -/
def statement (env : Environment) (decl : Name) (opens : List Name) : IO (String × Array Name) := do
  let opts := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
  let ctx : Core.Context := { fileName := "<extract>", fileMap := .ofString "", options := opts, openDecls := opens.map (.simple · []), maxHeartbeats := 0 }
  let act : CoreM (String × Array Name) := do
    let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
    return (sig.fmt.pretty 90, ← collectAxioms decl)
  match ← (act.run ctx { env }).toIO' with
  | .ok (r, _) => return r
  | .error e => throw <| IO.userError s!"{decl}: {← e.toMessageData.toString}"

def extract (env : Environment) : IO Unit := do
  let mut rows := #[]
  for (label, mod, decl) in targets do
    let some (.thmInfo _) := env.find? decl | throw <| IO.userError s!"not a theorem: {decl}"
    let some i := env.getModuleIdxFor? decl | throw <| IO.userError s!"no module: {decl}"
    unless env.header.moduleNames[i.toNat]! == mod do
      throw <| IO.userError s!"{decl} does not belong to {mod}"
    let (sig, axs) ← statement env decl [decl.getPrefix, mod, `Dsig.Piop, `Dsig.BinField, `Dsig.Spine]
    for ax in axs do
      unless allowed.contains ax do throw <| IO.userError s!"{decl} depends on {ax}"
    rows := rows.push <| Json.mkObj [
      ("label", toJson label), ("module", toJson mod.toString), ("name", toJson decl.toString),
      ("signature", toJson ("theorem " ++ sig)), ("axioms", toJson ((axs.map toString).qsort (· < ·)))]
  let modules := env.header.moduleNames.filter fun m =>
    ![`Lean, `Init, `Std, `Lake, `ExtractTheorems, `PaperBench].contains m.getRoot
  IO.println ("THEOREMS " ++ (Json.mkObj [("theorems", toJson rows),
    ("modules", toJson ((modules.map toString).qsort (· < ·)))]).compress)

end MosaicPaper

def main : IO Unit := do
  let r ← IO.Process.output {
    cmd := "lake", args := #["--log-level=error", "lean", "PaperImports.lean"] }
  unless r.exitCode == 0 do throw <| IO.userError (r.stdout ++ r.stderr)
  IO.print r.stdout
