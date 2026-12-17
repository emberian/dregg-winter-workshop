import Dsig.Tactics.StdAxioms
import Coordination.Settlement
import Coordination.Waterfall
import Coordination.Reserve
import Coordination.Denominations
import Coordination.Clearing
import Coordination.Mandates
import Coordination.JointPrivacy

/-! Default Lake audit for the market, issuer and wallet models. -/
open Coordination
#assert_std_axioms Settlement.deliver
#assert_std_axioms Journal.recovery
#assert_std_axioms Journal.no_second_credit
#assert_std_axioms Application.global_conservation
#assert_std_axioms Application.word_bound
#assert_std_axioms Circuit.greatest
#assert_std_axioms Circuit.fromAdmissions
#assert_std_axioms Advance.spendable
#assert_std_axioms Advance.exact
#assert_std_axioms Waterfall.budget_exact
#assert_std_axioms Waterfall.constant_with_refund
#assert_std_axioms Clearing.restart
#assert_std_axioms Clearing.withdrawal
#assert_std_axioms Clearing.Blocking.sparse
#assert_std_axioms Mandates.Book.issue_from_tape
#assert_std_axioms Mandates.Price.pair
#assert_std_axioms Reserve.release_and_serve
#assert_std_axioms Reserve.maximal Reserve.funded_continuations
#assert_std_axioms Denominations.sharp
#assert_std_axioms Denominations.Counts.exact_privacy
#assert_std_axioms JointPrivacy.compose
#assert_std_axioms JointPrivacy.Deferred.adaptive
#assert_std_axioms Application.fixes_roster Application.standing_iff Application.joint_iff
#assert_std_axioms Circuit.sound Circuit.seals Circuit.conserve
#assert_std_axioms Clearing.solve Clearing.Stack.greatest Clearing.Blocking.bounded_exposure
#assert_std_axioms Mandates.compile_iff Mandates.offline_iff Mandates.Book.tight_iff
#assert_std_axioms Reserve.common_peak Reserve.minimum_slack Reserve.approve_iff
#assert_std_axioms Waterfall.senior_exact Waterfall.priority Waterfall.recovered
#assert_std_axioms Denominations.sound Denominations.complete Denominations.Counts.leakage
#assert_std_axioms JointPrivacy.certificate_iff JointPrivacy.Deferred.pooled
