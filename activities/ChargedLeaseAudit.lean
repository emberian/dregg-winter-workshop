import Dsig.Tactics.StdAxioms
import ChargedLease

open ChargedLease
#assert_std_axioms bound_iff matches_iff ack_iff charged_iff park_iff charge_iff
  result_unique select_iff lower_iff fallback read_only lifecycle
  selection_history effects_match_head at_most_once settled_restart high_payment
  debit_requires_selection low_payment collectable
