import Dsig.Tactics.StdAxioms
import Statement

open Statement
#assert_std_axioms read_iff conserves refund receipt_alone_insufficient higher_receipt prior_receipt
  reconcile
