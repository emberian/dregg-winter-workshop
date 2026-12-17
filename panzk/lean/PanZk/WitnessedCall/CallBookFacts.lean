import PanZk.WitnessedCall.CallBook
import PanZk.Zkvm.SemBookFactsCache

/-! # `PanZk.WitnessedCall.CallBookFacts` — the call book's region facts and its anchor gate

`callFacts`: the facts of the call book's 44 regions, each checked by the kernel over its own
region (`book_facts`), and `callFacts_eq : callBook.srcs.map factsOf = callFacts`.
`callBook_anchors` decides the anchor gate over them; the run book (`RunSound.runBook_anchors`),
whose regions are the call book's and two more, reuses `callFacts_eq` and evaluates only its own
two regions. -/

namespace PanZk.WitnessedCall.Call

open PanZk.WitnessedCall.RecordBook (callBook ridCall)
open PanZk.Zkvm.SemBookWP

book_facts callFacts := callBook

/-- **The call book passes the anchor gate at `call_root`**, decided over its regions' facts
(`SemBookFacts.checkBookAnchors_eq_facts`, `callFacts_eq`), which compile no region. -/
theorem callBook_anchors : checkBookAnchors callBook ridCall = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts, callFacts_eq]
  decide +kernel

end PanZk.WitnessedCall.Call

#assert_std_axioms PanZk.WitnessedCall.Call.callFacts_eq PanZk.WitnessedCall.Call.callBook_anchors
