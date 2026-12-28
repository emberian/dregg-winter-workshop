-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalSpec
import Dsig.Tooth

/-! # Source controls for the Agile interpreter

These run the emitted sources with explicit replies. Each expected log includes
the addresses, selected child and state passed to it. The controls for null
pointers exercise each of the two traps in `set` separately.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

namespace EvalChecks

private def stateLog : List (Query × Reply) :=
  [(.read 100#64, [200#64, 0#64]), (.read 101#64, [300#64, 0#64])]

private def childState (cursor : Word) : Query × Reply :=
  (.alloc [(200#64, 0#64), (cursor, 0#64)], [600#64])

private def runCode (log : List (Query × Reply)) (result status : Word) : Bool :=
  decide (evalSrc evalCodeSrc 400#64 100#64 2#64 [] (log.map Prod.snd) =
    ⟨result, 0#64, status, log⟩)

/-- The term is a zero literal. Its allocated value, followed by the return
pair, supplies the two pointers consumed by the parent. -/
private def zeroTerm (vp : Word) : Bool :=
  let log : List (Query × Reply) := [
    (.read 600#64, [200#64, 0#64]), (.read 601#64, [300#64, 0#64]),
    (.read 500#64, [0#64, 0#64]), (.read 502#64, [0#64, 0#64]), (.read 503#64, [0#64, 0#64]),
    (.alloc [(0#64, 0#64), (0#64, 0#64)], [vp]), (.alloc [(vp, 300#64)], [604#64])]
  decide (evalSrc evalTmSrc 500#64 600#64 1#64 [] (log.map Prod.snd) = ⟨604#64, 0#64, 0#64, log⟩)

private def setZero (vp nr : Word) (ok : Bool) : Bool :=
  let log : List (Query × Reply) := stateLog ++ [
    (.read 400#64, [13#64, 0#64]), (.read 401#64, [500#64, 0#64]), childState 300#64,
    (.call 14#64 500#64 600#64 1#64 [], [604#64, 0#64, 0#64]),
    (.read 604#64, [vp, 300#64]), (.alloc [(vp, 0#64)], [nr])]
  zeroTerm vp && if ok then runCode (log ++ [(.alloc [(nr, 300#64)], [612#64])]) 612#64 0#64
    else runCode log 0#64 2#64

#guard setZero 608#64 610#64 true
#guard setZero 0#64 610#64 false
#guard setZero 608#64 0#64 false

/-- Mode 1 on the register just pushed by `setZero`. A value read through
a nonnull pointer can be zero. An empty stack skips both heap reads. -/
private def getZero (rp vp : Word) : Bool :=
  let carry := [0#64, 0#64, 0#64, 0#64]
  let lookup : List (Query × Reply) :=
    if rp = 0#64 then [] else [(.read rp, [vp, 0#64])]
  let reads : List (Query × Reply) :=
    if vp = 0#64 then [] else [(.read 608#64, [0#64, 0#64]), (.read 609#64, [0#64, 0#64])]
  let log : List (Query × Reply) := [
    (.read 100#64, [200#64, rp]), (.read 101#64, [300#64, 0#64]),
    (.read 510#64, [1#64, 0#64]), (.call 16#64 1#64 rp 1#64 carry, [vp, 0#64, 0#64])] ++
    reads ++ [(.alloc [(0#64, 0#64), (0#64, 0#64)], [620#64]), (.alloc [(620#64, 300#64)], [622#64])]
  decide (evalSrc auxLoopSrc 1#64 rp 1#64 carry (lookup.map Prod.snd) = ⟨vp, 0#64, 0#64, lookup⟩) &&
    decide (evalSrc evalTmSrc 510#64 100#64 2#64 [] (log.map Prod.snd) = ⟨622#64, 0#64, 0#64, log⟩)

#guard getZero 610#64 608#64
#guard getZero 0#64 0#64

/-- The high limb of a tape number or index cannot be dropped. The fallback
load deliberately reads a nonzero word. Only the in-range read may return it. -/
private def tapeRead (tHi iHi header address expected : Word) : Bool :=
  let log : List (Query × Reply) := stateLog ++ [
    (.read 400#64, [2#64, 0#64]), (.read 401#64, [500#64, 510#64]),
    childState 300#64, (.call 14#64 500#64 600#64 2#64 [], [604#64, 1#64, 0#64]),
    (.read 604#64, [608#64, 300#64]), (.read 608#64, [7#64, tHi]), (.read 609#64, [0#64, 0#64]),
    childState 300#64, (.call 14#64 510#64 600#64 1#64 [], [614#64, 0#64, 0#64]),
    (.read 614#64, [618#64, 300#64]), (.read 618#64, [1#64, iHi]), (.read 619#64, [0#64, 0#64]),
    (.read header, [800#64, 2#64]), (.read address, [42#64, 0#64]),
    (.read (address ^^^ 1#64), [0#64, 0#64]),
    (.alloc [(expected, 0#64), (0#64, 0#64)], [620#64]), (.alloc [(620#64, 300#64)], [622#64])]
  decide (evalSrc evalTmSrc 400#64 100#64 3#64 [] (log.map Prod.snd) = ⟨622#64, 0#64, 0#64, log⟩)

#guard tapeRead 0#64 0#64 207#64 802#64 42#64
#guard tapeRead 1#64 0#64 200#64 802#64 0#64
#guard tapeRead 0#64 1#64 207#64 800#64 0#64

/-- The child of the positive assertion also succeeds as a standalone call
to region 15. Its tag cannot identify a code node (see `tt_is_not_code`). -/
private def trueFormula : Bool :=
  let log : List (Query × Reply) := [
    (.read 600#64, [200#64, 0#64]), (.read 601#64, [300#64, 0#64]),
    (.read 500#64, [9#64, 0#64]), (.alloc [(1#64, 300#64)], [604#64])]
  decide (evalSrc evalCodeSrc 500#64 600#64 1#64 [] (log.map Prod.snd) = ⟨604#64, 0#64, 0#64, log⟩)

#guard trueFormula

/-- A successful child returning false still traps at the assertion. -/
private def assertReply (flag : Word) (ok : Bool) : Bool :=
  let log : List (Query × Reply) := stateLog ++ [
    (.read 400#64, [14#64, 0#64]), (.read 401#64, [500#64, 0#64]), childState 300#64,
    (.call 15#64 500#64 600#64 1#64 [], [604#64, 0#64, 0#64]), (.read 604#64, [flag, 300#64])]
  if ok then runCode (log ++ [(.alloc [(0#64, 300#64)], [612#64])]) 612#64 0#64
  else runCode log 0#64 2#64

#guard assertReply 1#64 true
#guard assertReply 0#64 false
#guard assertReply 2#64 false

/-- The selector consumes exactly one hint and calls only the selected side. -/
private def selected (pick child : Word) : Bool :=
  runCode (stateLog ++ [
    (.read 400#64, [12#64, 0#64]), (.read 401#64, [500#64, 510#64]),
    (.read 300#64, [pick, 0#64]), childState 301#64,
    (.call 15#64 child 600#64 1#64 [], [604#64, 0#64, 0#64]),
    (.read 604#64, [1#64, 301#64]), (.alloc [(1#64, 301#64)], [612#64])]) 612#64 0#64

#guard selected 1#64 500#64
#guard selected 0#64 510#64

/-- A loop body receives the previous iteration's stack. The continuation
carries the body's new registers, updated hint and unchanged code pointer. -/
private def loopOnce : Bool :=
  let log : List (Query × Reply) := [
    (.read 100#64, [200#64, 610#64]), (.read 101#64, [300#64, 400#64]),
    (.alloc [(200#64, 610#64), (300#64, 0#64)], [600#64]),
    (.call 15#64 400#64 600#64 2#64 [], [612#64, 1#64, 0#64]), (.read 612#64, [620#64, 301#64]),
    (.alloc [(200#64, 620#64), (301#64, 400#64)], [630#64]),
    (.call 16#64 0#64 630#64 1#64 [0#64, 0#64, 0#64, 0#64], [640#64, 0#64, 0#64])]
  decide (evalSrc auxLoopSrc 4#64 100#64 3#64 [0#64, 0#64, 0#64, 0#64] (log.map Prod.snd) =
    ⟨640#64, 0#64, 0#64, log⟩)

#guard loopOnce

/-- A register index at the first excluded value aliases register zero. -/
#tooth register_count_wraps :
    ((BitVec.ofNat 64 (2 ^ 62) <<< 2) ||| 1#64) = 1#64 := by decide

/-- Tag 9 can return true in region 15 but cannot stand for any code. -/
#tooth tt_is_not_code :
    ∀ {mem : Heap} {p : Word}, (mem p).1 = 9#64 → ∀ c : Code, ¬ CodeAt mem p c := by
  intro mem p h c
  cases c <;> simp [CodeAt, h]

#assert_std_axioms register_count_wraps tt_is_not_code

end EvalChecks
end PanZk.Zkvm.SolanaSquared.Agile
