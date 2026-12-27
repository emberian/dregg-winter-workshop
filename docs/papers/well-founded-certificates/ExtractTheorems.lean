import Lean
import Dsig.Logic.WfsWorked
import Dsig.Logic.WfsLevels
import Dsig.Logic.WfsBuckets
import Dsig.Logic.WfsUnroll
import Dsig.Logic.WfsWitness
import Dsig.Logic.WfsNonGround
import Dsig.Logic.WfsAlternating

/-!
# Appendix A

Static imports supply the compiled declarations and the pretty printer. Every
entry is a resolved constant name. Verify the defining module and the axiom
closure before sending a signature to the typesetter. No source-text parsing.
-/

open Lean Meta Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank

open Dsig.Logic.WfsNonGround Dsig.Logic.WfsAlternating Dsig.Logic.WfsAlternating.CSR

namespace WfsPaper

def groups : List (Name × List Name) := [
  (`Dsig.Logic.WfsSingleProof,
    [``wfsSingleRank_iff, ``wfsSingleRank_gamma_iff, ``modelRank_spec, ``SingleRankCert.toDual,
     ``ofDual, ``generate_spec, ``canonicalRanks_spec]),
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
  (`Dsig.Logic.WfsChunks, [``Chunks.chunked_eq]),
  (`Dsig.Logic.WfsFlat, [``checkSingleFlat_iff_wf]),
  (`Dsig.Logic.WfsLevels, [``checkSingleFlat_exact]),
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
  (`Dsig.Logic.WfsNonGround, [
    ``instances_indexed, ``numberRows_lookup, ``plan_eq, ``activeProgram_indexed,
    ``safe_iff, ``valid_iff, ``mem_matchPos_iff, ``mem_instances_iff, ``findFact_eq,
    ``capacity_eq, ``envelope_least, ``full_range, ``full_substitutions, ``full_grounding_iff, ``checkCore_iff,
    ``fallback_ok, ``certify_ok, ``shift_bound, ``lift_certificate, ``check_sound,
    ``solver_complete, ``solver_none, ``solver_sound, ``subHerbrand_exact, ``domain_independent]),
  (`Dsig.Logic.WfsAlternating, [
    ``least_unique, ``presents_reduct, ``mixed_monotone, ``alternating_exact, ``mixed_exact, ``visits,
    ``win_gamma, ``dung_gamma, ``defense_gamma, ``game_exact, ``dung_exact,
    ``game_rows, ``dung_rows, ``checkRows_iff, ``checkRows_layout, ``checkRows_visits,
    ``checkGame_iff, ``checkArg_iff,
    ``checkGame_exact, ``checkArg_exact, ``thapa_draw_iff, ``example_accepts]),
  (`Dsig.Logic.WfsWorked, [``Worked.accepts, ``Worked.canonical, ``Worked.rejects,
     ``Worked.fixpoints, ``Worked.stable])]

set_option maxHeartbeats 0 in
#assert_std_axioms wfsSingleRank_iff wfsSingleRank_gamma_iff modelRank_spec SingleRankCert.toDual
  ofDual generate_spec canonicalRanks_spec checkSingle_iff_wf
  checkSingle_eq_fast checkSingleProfile_eq checkSingle_visits checkSingle_exact
  checkSingle_generate checkSingle_generateFromArrays wfs_dualRank_iff borrow64Row_sat_iff
  borrow64Eq_lt_iff borrow64Eq_le_iff computeBorrow64_spec emitWfsDualRankCircuit_wf
  emitWfsDualRankCircuit_decode emitWfsDualRankCircuit_complete emitWfsDualRankCircuit_sat_iff emitWfsSingleRankCircuit_wf
  emitWfsSingleRankCircuit_decode emitWfsSingleRankCircuit_complete emitWfsSingleRankCircuit_sat_iff emitWfsSingleRankCircuit_rank_iff
  emitWfsSingleRankCircuit_size emitWfsDualRankCircuit_size ruleArenaLen_least Chunks.chunked_eq
  checkSingleFlat_iff_wf checkSingleFlat_exact FlatProgram.ready_iff reference_ok
  solveAndCertify_complete solveAndCertify_sound solver_example stratified_example
  Solver.buckets_size Solver.buckets_get Solver.buckets_spec Solver.buckets_accept
  Solver.buckets_example singleSccChain_stronglyConnected singleSccChain_guard singleSccChain_iterate
  singleSccChain_rounds singleSccChain_tight singleSccChain_example Unroll.layer_eval
  Unroll.reduct_unroll_size Unroll.unroll_eval Unroll.chain_dimensions Unroll.singleSccChain_cost
  Unroll.cost_example emitWfsSingleRankCircuit_eval_witness witness_example rounds_le
  rounds_model negChain_rounds negChain_tight selfLoop_needs_u_rank
  positiveCycle_forces_false negativeCycle_forces_undefined factChain_tight instances_indexed numberRows_lookup plan_eq activeProgram_indexed safe_iff
  valid_iff mem_matchPos_iff mem_instances_iff findFact_eq
  capacity_eq envelope_least full_range full_substitutions full_grounding_iff
  checkCore_iff fallback_ok certify_ok shift_bound
  lift_certificate check_sound solver_complete solver_none
  solver_sound subHerbrand_exact domain_independent least_unique presents_reduct
  mixed_monotone alternating_exact mixed_exact visits
  win_gamma dung_gamma defense_gamma game_exact
  dung_exact game_rows dung_rows checkRows_iff checkRows_layout checkRows_visits
  checkGame_iff checkArg_iff checkGame_exact checkArg_exact
  thapa_draw_iff example_accepts Worked.accepts Worked.canonical
  Worked.rejects Worked.fixpoints Worked.stable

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
