import Lean
import Dsig.Logic.FixpointUnification
import Dsig.Logic.FixpointWorked
import Dsig.Logic.OpenFixCoherence
import Dsig.Logic.ParityCartesianCircuit
import Dsig.Logic.WfsSccChain
import Dsig.Logic.WfsSingleExamples
import Dsig.Logic.WfsSingleSize
import Dsig.Logic.WfsAlternating

/-!
# Appendix A

The compiled declarations under each formal result of the article. For every
name the program finds the theorem, the module that defines it and the axioms
it depends on, and prints the signature with Lean's own printer.
-/

open Lean Meta
open Dsig.Logic Dsig.Kripke Dsig.Datalog.Positive Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank Dsig.Logic.WfsNonGround
open Dsig.Logic.SimplicialNerveCocycle Dsig.Logic.OpenFixDoubleCat Dsig.Logic.BilatticeAft Dsig.Logic.ParitySinglePerm
open Dsig.Logic.CartesianOpenFixDecompile Dsig.Logic.WfsAlternating Dsig.Logic.WfsLoglinearJoin Dsig.Logic.ParityCartesianCircuit
open Dsig.Logic.AggregateSingleRank Dsig.Logic.FixpointWorked Dsig.Logic.FixpointUnification

namespace FixpointPaper

def groups : List (Nat × Name × List Name) := [
  (1, `Dsig.Logic.SimplicialNerveCocycle, [`tropical_2_cocycle, `argMax_spec, `stack_spec, `stack_operations,
    `CartesianSpine.interval_dominance, `CartesianSpine.unique, `CartesianSpine.build_checked]),
  (2, `Dsig.Logic.ParitySinglePerm, [`winner_iff, `solveParityCertifying_complete, `winners_unique,
    `rank_injective, `limsup_winner, `cycle_max, `positional_determinacy]),
  (3, `Dsig.Logic.ParitySinglePerm, [`linear_cost, `ladder_separation, `ladder_dense]),
  (4, `Dsig.Logic.ModalMuParityBridge, [`evalModal_iff_gameModels, `modal_evalModal_certification]),
  (5, `Dsig.Logic.CartesianOpenFixDecompile, [`coherence_tfae, `decompile_roundTrip, `flatten_checked,
    `parser_operations, `shuntingYard_eq_argMaxTree, `shuntingYard_eq_checkedSpine, `checkRank_linear, `winning_regions]),
  (6, `Dsig.Logic.OpenFixDoubleCat, [`compV_assoc, `vcomp2_assoc, `hcomp2_idV2, `idH2_compV, `middle_four_interchange,
    `assocL_assocR, `assocR_assocL, `leftUnitor_natural, `rightUnitor_natural, `tensorSq_vcomp2]),
  (6, `Dsig.Logic.OpenFixCoherence, [`assoc_natural, `pentagon, `triangle, `unit_relays, `unit_not_invertible]),
  (7, `Dsig.Logic.OpenFixDoubleCat, [`cert_every_cycle_even_max, `cert_no_odd_limsup, `cert_hcomp_linear,
    `pasteRanksCounted_steps_eq, `cert_trace_guarded, `cert_pullback_iso]),
  (7, `Dsig.Logic.CartesianOpenFixDecompile, [`diagram_cert]),
  (8, `Dsig.Logic.FixpointUnification, [`wfs_modal, `formula_alternates, `frame_size, `wfs_parity_certification,
    `certificates_agree]),
  (9, `Dsig.Logic.AggregateSingleRank, [`aggSingleRank_iff, `checkAggSingleFlat_iff, `checkAggSingleFlat_exact,
    `checkAggSingleFlat_visits, `solver_flat, `signed_shift, `normalToAgg_cert_iff, `normalToAgg_model]),
  (10, `Dsig.Logic.BilatticeAft, [`finite_bilattice, `fundamental, `lax_change_of_base]),
  (11, `Dsig.Logic.AggregateSingleRank, [`Quorum.exists_equivalent, `Quorum.exponential_separation]),
  (12, `Dsig.Logic.WfsSingleRank, [`wfsSingleRank_iff, `wfsSingleRank_gamma_iff, `factChain_tight,
    `singleSccChain_stronglyConnected, `singleSccChain_rounds, `singleSccChain_tight,
    `solveAndCertify_complete, `solveAndCertify_sound]),
  (12, `Dsig.Logic.WfsAlternating, [`CSR.checkGame_exact, `CSR.checkArg_exact]),
  (13, `Dsig.Logic.AggregateSingleRank, [`Tropical.tropical_exact, `Tropical.checkTropical_spec,
    `Tropical.quantitative_tie_breaking]),
  (14, `Dsig.Logic.WfsLoglinearJoin, [`checkTableLoglinear_iff, `checkTableLoglinear_steps_le,
    `mem_joinSortedCounted_iff, `joinSortedCounted_comparisons_le]),
  (14, `Dsig.Logic.WfsNonGround, [`solver_complete, `solver_sound]),
  (15, `Dsig.Logic.WfsLoglinearJoin, [`guardedTableCert_exact, `guardedTableCert_sound, `sparse_complement_separation]),
  (16, `Dsig.Logic.ParityCartesianCircuit, [`circuit_exact, `witness_sat, `circuit_counts, `circuit_linear, `circuit_wf]),
  (16, `Dsig.Logic.ModalMuParityBridge, [`modal_circuit_evalModal_exact]),
  (16, `Dsig.Logic.WfsSingleRank, [`emitWfsSingleRankCircuit_sat_iff, `emitWfsSingleRankCircuit_rank_iff,
    `emitWfsSingleRankCircuit_size, `ruleArenaLen_least]),
  (17, `Dsig.Logic.ParitySinglePerm, [`missing_interval, `wrong_apex]),
  (17, `Dsig.Logic.CartesianOpenFixDecompile, [`weak_right_crossing]),
  (17, `Dsig.Logic.OpenFixDoubleCat, [`odd_trace_refutation]),
  (17, `Dsig.Logic.ModalMuParityBridge, [`non_wf_frame_diverges, `unclosed_neg_diverges]),
  (17, `Dsig.Logic.AggregateSingleRank, [`Boundaries.true_descent_strict, `Boundaries.positive_block_needs_ties,
    `Boundaries.undefined_descent_strict, `Boundaries.negative_cycle_ties, `Boundaries.closure_required,
    `Tropical.zero_cycle_spurious]),
  (17, `Dsig.Logic.WfsLoglinearJoin, [`unguarded_omission_unsound]),
  (18, `Dsig.Logic.FixpointWorked, [`game_rows, `game_accepted, `game_refused, `game_term, `game_term_regions,
    `frame_value, `rules_accepted, `rules_solved, `table_accepted])]

def entry (result : Nat) (space short : Name) : CoreM Json := do
  let env ← getEnv
  let decl := space ++ short
  let some (.thmInfo _) := env.find? decl | throwError "missing theorem {decl}"
  let some idx := env.getModuleIdxFor? decl | throwError "{decl} has no module"
  let axs := (← collectAxioms decl).qsort (toString · < toString ·)
  for ax in axs do
    unless Dsig.Tactics.StdAxioms.standardAxioms.contains ax do
      throwError "{decl} depends on {ax}"
  let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
  return Json.mkObj [("result", toJson result), ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
    ("name", toJson decl.toString), ("short", toJson short.toString), ("axioms", toJson (axs.map toString)),
    ("signature", toJson (sig.fmt.pretty 96))]

set_option maxHeartbeats 0 in
run_cmd do
  let mut rows := #[]
  for (result, space, decls) in groups do
    for decl in decls do rows := rows.push (← Lean.Elab.Command.liftCoreM (entry result space decl))
  IO.println ("THEOREMS " ++ (toJson rows).compress)

end FixpointPaper
