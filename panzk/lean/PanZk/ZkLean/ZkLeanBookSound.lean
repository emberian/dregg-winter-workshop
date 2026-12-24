import PanZk.ZkLean.ZkLeanCheckTableSound
import PanZk.ZkLean.ZkLeanStructuralSound
import PanZk.ZkLean.ZkLeanDefeqSound
import PanZk.ZkLean.ZkLeanInductiveSound
import PanZk.ZkLean.ZkLeanKernelRefine
import PanZk.ZkLean.ZkLeanRefusals
import PanZk.ZkLean.ZkLeanTraceSound

/-!
# `PanZk.ZkLean.ZkLeanBookSound`: soundness of `zkLeanSemBook`

* What each region checks: `ZkLeanRegions{Lookup,Level,Expr,Merkle,Bus,Cite,Nat,Reflect,Root}`,
  `ZkLeanCheckTableSound`, `ZkLeanStructuralSound` (`R_9`, `R_10`), `ZkLeanDefeqSound` (`R_11`),
  `ZkLeanInductiveSound` (`R_17` to `R_23`); malformed rows that trap: `ZkLeanRefusals`.
* The rule rows are rules of the typing judgment: `ZkLeanKernelRefine`.
* The whole run: `ZkLeanRun`, `ZkLeanTablesOk`, `ZkLeanFacts` (every derived fact denotes, by induction on
  rank), `ZkLeanWholeBook` (`zkLeanSemBook_regions_sound`), `ZkLeanTraceSound` (from a committed trace).
-/
