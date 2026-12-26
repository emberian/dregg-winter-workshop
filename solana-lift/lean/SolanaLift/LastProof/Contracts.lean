-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Placed
import SolanaLift.LastProof.Sim
import SolanaLift.LastProof.StepsStraight
import SolanaLift.LastProof.StepsLoops
import SolanaLift.LastProof.StepsShift

/-!
# Contracts of the verifier's steps, for either entry function

`verifier_tail` fixes the function table independently of the number of
cuts. The composition theorem takes the query functions as a group so that
`stepOk_queries` supplies all of them at once for the generated verifier.
-/

namespace SolanaLift.LastProof

open SolanaLift.Asm

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- The row contract, uniformly over the placed query functions. -/
def QueryContracts (E : Env) (fs : List Code) : Prop :=
  ∀ f i cap at_ final w second, StepOk E fs (.queries f i cap at_ final w second)

private theorem by_tail (E : Env) (fs qs suffix parts : List Code)
    (ht : fs.tail = fixedFns E.ends ++ qs ++ suffix ++ parts)
    (q : QueryContracts E fs) (st : Step) (hs : st.isPart = false) : StepOk E fs st := by
  have field : HasField fs := ⟨tail_fixed ht (k := 0) (by decide), tail_fixed ht (k := 18) (by decide),
    tail_fixed ht (k := 1) (by decide), tail_fixed ht (k := 2) (by decide)⟩
  cases st with
  | op => exact stepOk_op E field _ _ _ _
  | round => exact stepOk_round E field _ _ _ _ _
  | word => exact stepOk_word E (tail_fixed ht (k := 16) (by decide)) _ _ _
  | number => exact stepOk_number E fs _ _
  | copy => exact stepOk_copy E fs _ _
  | same => exact stepOk_same E fs _ _
  | take => exact stepOk_take E (tail_fixed ht (k := 10) (by decide)) _ _
  | canon => exact stepOk_canon E (tail_fixed ht (k := 5) (by decide)) _ _
  | challenge => exact stepOk_challenge E (tail_fixed ht (k := 12) (by decide)) _
  | next => exact stepOk_next E (tail_fixed ht (k := 11) (by decide))
  | eqTable => exact stepOk_eqTable E field (tail_fixed ht (k := 6) (by decide)) _ _ _
  | monomials => exact stepOk_monomials E field (tail_fixed ht (k := 7) (by decide)) _ _ _
  | dot => exact stepOk_dot E field (tail_fixed ht (k := 4) (by decide)) _ _ _ _
  | shift => exact stepOk_shift E field _ _ _ _ _
  | eqPowers => exact stepOk_eqPowers E field (tail_fixed ht (k := 9) (by decide)) _ _ _ _ _
  | setPool => exact stepOk_setPool E fs _
  | name => exact stepOk_name E fs _
  | grind => exact stepOk_grind E fs _
  | queries => exact q _ _ _ _ _ _ _
  | part => cases hs
  | poolEnd => exact stepOk_poolEnd E fs
  | mark => exact stepOk_mark E fs

/-- The functions that the emitted verifier actually calls have the contracts
used by both the one-call and multi-call simulations. -/
theorem verifier_contracts (p : Plan) (cap : ByteArray)
    (q : QueryContracts (envOf p cap false) (verifier p cap).functions) :
    ∀ st, st.isPart = false → StepOk (envOf p cap false) (verifier p cap).functions st :=
  by
    have h := verifier_tail p cap false
    generalize (verifier p cap false).functions = fs at q h ⊢
    unfold envOf at q ⊢
    generalize built p cap false = b at q h ⊢
    exact by_tail ⟨p, b.1.2⟩ fs b.1.1 [roundF (p.nch + 1), roundF 5, shiftF] b.2.parts.toList h q

#assert_std_axioms SolanaLift.LastProof.verifier_contracts

end SolanaLift.LastProof
