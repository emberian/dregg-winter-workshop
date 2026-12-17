import Dsig.Tactics.StdAxioms
import Projection
import AccountXof
import BankFooter

/-! The bank gate's theorems use only the workshop's standard axioms (`#assert_std_axioms` fails
the build otherwise). -/

#assert_std_axioms AccountXof.no_carry AccountXof.add_lanes
#assert_std_axioms AccountXof.rot7 AccountXof.rot8 AccountXof.rot12 AccountXof.rot16
#assert_std_axioms BankFooter.block_binds BankMix.checked BankMix.coordinate
#assert_std_axioms Projection.canonical Projection.publication_or_relation
#assert_std_axioms ImageBook.reobserve ImageBook.first_branch CodePath.replace_balance
