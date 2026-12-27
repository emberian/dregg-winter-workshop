import Lean
import Dsig.Logic.WfsWorked
import Dsig.Logic.WfsLevels
import Dsig.Logic.WfsBuckets
import Dsig.Logic.WfsUnroll
import Dsig.Logic.WfsWitness
import Dsig.Certs.RankedReasonsSlabEmit

/-!
# Appendix A

Static imports supply the compiled declarations and the pretty printer. Every
entry is a resolved constant name. Verify the defining module and the axiom
closure before sending a signature to the typesetter. No source-text parsing.
-/

open Lean Meta Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank

namespace WfsPaper

def groups : List (Name × List Name) := [
  (`Dsig.Logic.WfsSingleProof,
    [``wfsSingleRank_iff, ``wfsSingleRank_gamma_iff, ``modelRank_spec, ``SingleRankCert.toDual,
     ``ofDual, ``generate_spec, ``canonicalRanks_spec]),
  (`Dsig.Logic.WfsCompress, [``compress_getD, ``compress_spec, ``compress_cost]),
  (`Dsig.Logic.WfsSingleCheck, [``checkSingle_iff_wf, ``checkSingle_eq_fast,
     ``checkSingleProfile_eq, ``checkSingle_visits]),
  (`Dsig.Logic.WfsSingleRank, [``checkSingle_exact, ``checkSingle_generate, ``checkSingle_generateFromArrays]),
  (`Dsig.Logic.WfsDualRank, [``wfs_dualRank_iff, ``borrow64Row_sat_iff,
     ``borrow64Eq_lt_iff, ``borrow64Eq_le_iff, ``computeBorrow64_spec,
     ``emitWfsDualRankCircuit_wf, ``emitWfsDualRankCircuit_decode]),
  (`Dsig.Logic.WfsComplete, [``emitWfsDualRankCircuit_complete, ``emitWfsDualRankCircuit_sat_iff]),
  (`Dsig.Logic.WfsSingleCircuit, [``emitWfsSingleRankCircuit_wf, ``emitWfsSingleRankCircuit_decode,
     ``emitWfsSingleRankCircuit_complete]),
  (`Dsig.Logic.WfsSingleRank, [``emitWfsSingleRankCircuit_sat_iff, ``emitWfsSingleRankCircuit_rank_iff]),
  (`Dsig.Logic.WfsSingleSize, [``emitWfsSingleRankCircuit_size, ``emitWfsDualRankCircuit_size, ``ruleArenaLen_least]),
  (`Dsig.Certs.RankedReasonsSlabEmit,
    [``Dsig.Certs.RankedReasonsSlabEmit.emitWfsTripleRankCircuit_size]),
  (`Dsig.Logic.WfsChunks, [``Chunks.chunked_eq]),
  (`Dsig.Logic.WfsFlat, [``checkSingleFlat_iff_wf, ``checkDualFlat_iff_wf, ``checkTripleFlat_iff_wf,
    ``flat_examples]),
  (`Dsig.Logic.WfsLevels, [``checkSingleFlat_exact, ``checkDualFlat_exact, ``triple_single,
    ``checkTripleFlat_exact, ``blocker_example]),
  (`Dsig.Logic.WfsSolver, [``FlatProgram.ready_iff, ``reference_ok, ``solveAndCertify_complete,
    ``solveAndCertify_sound, ``solver_example, ``stratified_example]),
  (`Dsig.Logic.WfsBuckets, [``Solver.buckets_size, ``Solver.buckets_get, ``Solver.buckets_spec,
    ``Solver.buckets_accept, ``Solver.buckets_example]),
  (`Dsig.Logic.WfsSccChain, [``singleSccChain_stronglyConnected, ``singleSccChain_guard,
    ``singleSccChain_iterate, ``singleSccChain_rounds, ``singleSccChain_tight, ``singleSccChain_example]),
  (`Dsig.Logic.WfsUnroll, [``Unroll.layer_eval, ``Unroll.reduct_unroll_size, ``Unroll.unroll_eval,
    ``Unroll.chain_dimensions, ``Unroll.singleSccChain_cost, ``Unroll.cost_example]),
  (`Dsig.Logic.WfsWitness, [``emitWfsSingleRankCircuit_eval_witness, ``witness_example]),
  (`Dsig.Logic.WfsRounds, [``rounds_le, ``rounds_model, ``negChain_rounds, ``negChain_tight]),
  (`Dsig.Logic.WfsSingleExamples, [``selfLoop_needs_u_rank, ``positiveCycle_forces_false,
     ``negativeCycle_forces_undefined, ``factChain_tight]),
  (`Dsig.Logic.WfsWorked, [``Worked.accepts, ``Worked.canonical, ``Worked.rejects,
     ``Worked.fixpoints, ``Worked.stable])]

def entry (mod decl : Name) : CoreM Json := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? decl | throwError "missing theorem {decl}"
  let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} is not defined in {mod}"
  let axs := (← collectAxioms decl).qsort (toString · < toString ·)
  for ax in axs do
    unless Dsig.Tactics.StdAxioms.standardAxioms.contains ax do
      throwError "{decl} depends on {ax}"
  let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
  return Json.mkObj [("module", toJson mod.toString), ("name", toJson decl.toString),
    ("axioms", toJson (axs.map toString)), ("signature", toJson (sig.fmt.pretty 94))]

set_option maxHeartbeats 0 in
run_cmd do
  let mut rows := #[]
  for (mod, decls) in groups do
    for decl in decls do rows := rows.push (← Lean.Elab.Command.liftCoreM (entry mod decl))
  IO.println ("WFS_THEOREMS " ++ (toJson rows).compress)

end WfsPaper
