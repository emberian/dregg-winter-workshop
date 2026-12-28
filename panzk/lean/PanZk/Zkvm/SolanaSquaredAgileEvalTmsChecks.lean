-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalTms
import Dsig.Tooth

/-! # Mode 3 source controls with explicit replies and exact call logs -/

namespace PanZk.Zkvm.SolanaSquared.Agile.EvalChecks

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

private def finish (packed tag result status : Word) : Bool :=
  let log : List (Query × Reply) := [(.read 510#64, [tag, 0#64])]
  decide (evalSrc auxLoopSrc packed 510#64 1#64 [200#64, 702#64, 99#64, 88#64]
    (log.map Prod.snd) = ⟨result, 0#64, status, log⟩)

#guard finish 3#64 17#64 0#64 0#64
#guard finish 15#64 17#64 3#64 0#64
#guard finish 15#64 19#64 0#64 2#64

/-- The child replies here are explicit. A changed high limb has to stop
the parent before the recursive call. On success the next activation
must see the same tape, the next array element and the incremented count. -/
private def oneItem (packed next result top : Word) (ok : Bool) : Bool :=
  let log : List (Query × Reply) := [
    (.read 500#64, [18#64, 0#64]), (.read 501#64, [400#64, 510#64]),
    (.alloc [(200#64, 0#64), (0#64, 0#64)], [600#64]),
    (.call 14#64 400#64 600#64 2#64 [], [604#64, 1#64, 0#64]),
    (.read 604#64, [608#64, 0#64]), (.read 608#64, [7#64, 8#64]), (.read 609#64, [9#64, 10#64]),
    (.read 700#64, [7#64, 8#64]), (.read 701#64, [9#64, top])]
  let run := fun (l : List (Query × Reply)) =>
    evalSrc auxLoopSrc packed 500#64 3#64 [200#64, 700#64, 99#64, 88#64] (l.map Prod.snd)
  if ok then
    let full := log ++ [(.call 16#64 next 510#64 1#64 [200#64, 702#64, 99#64, 88#64], [result, 0#64, 0#64])]
    finish next 17#64 result 0#64 && decide (run full = ⟨result, 0#64, 0#64, full⟩)
  else decide (run log = ⟨0#64, 1#64, 2#64, log⟩)

#guard oneItem 3#64 7#64 1#64 10#64 true
#guard oneItem 3#64 7#64 1#64 11#64 false
#guard oneItem 0xffffffffffffffff#64 3#64 0#64 10#64 true

#tooth mode3_wraps :
    ((((0xffffffffffffffff#64 >>> 2) + 1#64) <<< 2) ||| 3#64) = 3#64 := by decide

/-- The abstract state model supplies the same tape at every index. The
book returns zero outside the eight headers, even for a nonempty state. -/
#tooth nonzero_state_is_not_all_tapes :
    ∀ (mem : Heap) (tb : Word) (s : Nat → Nat) (i : Nat), s i ≠ 0 → evalTape mem tb ≠ own s := by
  intro mem tb s i nz e
  have h := congrFun (congrFun e 8) i
  exact nz h.symm

#assert_std_axioms mode3_wraps nonzero_state_is_not_all_tapes

end PanZk.Zkvm.SolanaSquared.Agile.EvalChecks
