import Dsig.Tactics.StdAxioms
import Coordination
import Coverage
import Disclosure
import Dispatch
import Exit
import Explain
import Finish
import Journal
import Live
import Message
import Portfolio
import Remedy

/-! Every theorem of the compiler depends only on the three standard axioms; anything else fails the build. -/

#assert_std_axioms Coordination.separate Coordination.unaffected Coordination.adjacent_swap
  Coordination.continue_after_swap Coordination.local_single Coordination.Tab.settle_local
  Coordination.Tab.roll_local Coordination.Tab.expire_local Coordination.Tab.settle_roll
#assert_std_axioms Coverage.pins_ext Coverage.recheck_exact Coverage.stale_rejected Coverage.lost_coverage
  Coverage.shortfall_zero
#assert_std_axioms Disclosure.safe_action Disclosure.blocked Disclosure.valid_iff Disclosure.subsets_iff
  Disclosure.cheapest_spec Disclosure.optimal Disclosure.impossible
#assert_std_axioms Dispatch.demand_perm Dispatch.cutoff_bound Dispatch.ordered Dispatch.meets_of_cutoffs
  Dispatch.scan_exact Dispatch.earliest_exact Dispatch.witness_exact Dispatch.report_exact
  Dispatch.accepted_exact Dispatch.cleanup_untimed Dispatch.accepted_perm
#assert_std_axioms Exit.support Exit.minimum_exact Exit.required_exact Exit.one_role Exit.quote_exact
#assert_std_axioms Explain.local_cost Explain.clear_exact Explain.explain_exact Explain.agrees_with_compiler
  Explain.check_sound Explain.explain_checked
#assert_std_axioms Finish.finish_exact Finish.request_exact Finish.complete_exact Finish.revoked
  Finish.changed_response
#assert_std_axioms Journal.window_exact Journal.size_append Journal.paid Journal.amortized Journal.due_again
  Journal.step_due Journal.obligations
#assert_std_axioms Live.sound Live.changed Live.registered_sound
#assert_std_axioms Message.cell_iff Message.lookup_exact Message.unseen Message.table_optimal Message.witness
  Message.rows_exact
#assert_std_axioms Portfolio.honors_iff Portfolio.peak_le Portfolio.reserve_exact Portfolio.sharp
  Portfolio.restrict Portfolio.reserve_mono Portfolio.fund_exact
#assert_std_axioms Remedy.feasible_exact Remedy.checked Remedy.catalog_bound Remedy.compiler_agrees
  Remedy.consumed Remedy.no_retry Remedy.admitted Remedy.suggestion_safe Remedy.replay_refused
