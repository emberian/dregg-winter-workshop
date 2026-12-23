import Dsig.Tactics.StdAxioms
import Retention
import RetainActivity

/-! The retention theorems depend only on the three standard axioms; anything else fails the build. -/

#assert_std_axioms Retention.eligible_iff Retention.select_sound Retention.select_minimal
  Retention.select_none_iff
#assert_std_axioms ReceiptActivity.projected ReceiptActivity.suspended ReceiptActivity.conflict
  ReceiptActivity.roots_insufficient
#assert_std_axioms RetainActivity.prerequisites RetainActivity.reader_success
  RetainActivity.protected_dispatch
