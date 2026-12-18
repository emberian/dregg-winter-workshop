import Dsig.Verifier.IntMulCReceiveRun
import Dsig.Spine.IntMulSound.Sound

/-! # Soundness of the compiled multiplier receiver

`receive_count`: the multiplier's composed soundness theorem (`Plan.chain_count'`, from
`Plan.chain_sound`) as a statement about `IntMulC.receive`, the definition
`IntMulCo::verify_in` runs compiled. A statement that passes `planOk` and a committed segment
with a row whose product does not hold: for every strategy and every duplicate-free challenge
set `S`, at most `errorNumerator · |S|^(N-1)` of the `|S|^N` challenge tuples make `receive`
accept with true evaluation claims (`recvAccepts`).
-/

namespace Dsig.Verifier.IntMulCReceiveSound

open Dsig.Spine.IntMulSound Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCDyn Dsig.Verifier.IntMulCWords
open Dsig.Verifier.IntMulCReceiveRun
open Dsig.Spine.IntMulExponent (HasOrder errorNumerator)
open Dsig.Compiler.SlabSum (order)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The evaluation claims read from the end of a result list: the segment value, the mask value,
`θ ++ ρ_w` (`6 + m` entries) and `θ ++ ρ_m` (`6 + mm` entries), as `IntMulCo::verify_in` reads
them. -/
def readFinal (m mm : Nat) (s : List F) : Final F :=
  let k := s.length - (2 + (6 + m) + (6 + mm))
  (s.getD k zero, s.getD (k + 1) zero, (s.drop (k + 2)).take (6 + m), (s.drop (k + 2 + (6 + m))).take (6 + mm))

theorem readFinal_eq (m mm : Nat) (pre X Y : List F) (a b : F) (hX : X.length = 6 + m) (hY : Y.length = 6 + mm) :
    readFinal m mm (pre ++ [a, b] ++ X ++ Y) = (a, b, X, Y) := by
  unfold readFinal
  dsimp only
  have hk : (pre ++ [a, b] ++ X ++ Y).length - (2 + (6 + m) + (6 + mm)) = pre.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hX, hY]; omega
  rw [hk, show pre ++ [a, b] ++ X ++ Y = pre ++ (a :: b :: (X ++ Y)) by simp]
  have e1 : (pre ++ a :: b :: (X ++ Y)).getD pre.length zero = a := by
    rw [← Nat.add_zero pre.length, getD_mid]; rfl
  have e2 : (pre ++ a :: b :: (X ++ Y)).getD (pre.length + 1) zero = b := by
    rw [getD_mid]; rfl
  have e3 : (pre ++ a :: b :: (X ++ Y)).drop (pre.length + 2) = X ++ Y := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show pre.length + 2 - pre.length = 2 by omega]
    rfl
  have e4 : (pre ++ a :: b :: (X ++ Y)).drop (pre.length + 2 + (6 + m)) = Y := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show pre.length + 2 + (6 + m) - pre.length = (6 + m) + 2 by omega]
    exact List.drop_left' hX
  rw [e1, e2, e3, e4, List.take_left' hX, ← hY, List.take_length]

/-- **The compiled receiver accepts with true evaluation claims**: `receive` from the empty token
holds, and the claims read from the end of its list are the committed segment's and mask's
extensions at their points (`Plan.finalOut`). -/
noncomputable def recvAccepts (env : Env F) (seg : Nat → BitVec 64) (mbit : Nat → Bool) : Bool :=
  (IntMulC.receive (H := Model env) (t0 env)).ok
    && (decode env.w).finalOut seg mbit
      (readFinal (decode env.w).m (decode env.w).mm (IntMulC.receive (H := Model env) (t0 env)).s)

theorem recvAccepts_eq (env : Env F) (hP : IntMulC.planOk (Model env) = true) (seg : Nat → BitVec 64)
    (mbit : Nat → Bool) (hch : env.ch.length = ((decode env.w).chain seg env.g env.basis mbit).N) :
    recvAccepts env seg mbit
      = ((decode env.w).chain seg env.g env.basis mbit).accepts ((decode env.w).finalOut seg mbit) env.P () env.ch := by
  obtain ⟨hok, hb⟩ := receive_chain hP seg mbit hch
  unfold recvAccepts Red.accepts
  cases hr : ((decode env.w).chain seg env.g env.basis mbit).run env.P () env.ch with
  | none =>
    have : (IntMulC.receive (H := Model env) (t0 env)).ok = false := by
      cases h : (IntMulC.receive (H := Model env) (t0 env)).ok
      · rfl
      · have := hok.1 h; rw [hr] at this; cases this
    rw [this, Bool.false_and]
  | some b =>
    obtain ⟨_, hX, hY, pre, hs⟩ := hb b hr
    rw [hok.2 (by rw [hr]; rfl), Bool.true_and, hs, readFinal_eq _ _ _ _ _ _ _ hX hY]

/-- **The compiled multiplier receiver is sound.** Let the statement words `env.w` pass `planOk`,
the field have characteristic two (`h2`) and the generator `env.g` have order `2^bits - 1`
(`hord`), and let the committed words `seg` leave some row of some group unsatisfied in the field
of `bits` bits (`hbad`: the statement is false). Then for every strategy `env.P` and every
duplicate-free challenge set `S`, at most `errorNumerator n m mm kb G K D0 D1 · |S|^(N-1)` of
the `|S|^N` challenge tuples make `IntMulC.receive` accept with evaluation claims that the
committed segment and mask satisfy (`recvAccepts`), for every committed mask `mbit` and basis.

What stays assumed and who discharges it:
* `hP`: the receiver itself (`IntMulCo::batch` refuses a statement that fails
  `intmul_lean::plan_ok`, the compiled `IntMulC.planOk`).
* `h2`, `hb`, `hord`: the challenge field (`receive_count_field`: `ChallengeField.char2`,
  `bits_pos`, `generator_hasOrder` for the receiver's generator, as in `chain_count_field`).
* `recvAccepts`' claims are discharged by the polynomial commitment's openings of the segment
  and the mask at `(θ, ρ_w)` and `(θ, ρ_m)`, outside this theorem.
* The model: this is `receive` over `IntMulCSound.model` (field arithmetic, the strategy's
  messages, the challenges); the Rust runs the same definition compiled (`im_receive`, through
  the `IntMulC.Ops` externs `dsig_slab::intmul_lean` implements), and that the externs compute
  the model's operations is a correspondence these files do not prove. -/
theorem receive_count (env : Env F) (h2 : Char2 F) {bits : Nat} (hb : 0 < bits)
    (hord : HasOrder env.g (order bits))
    (hP : IntMulC.planOk (Model env) = true) (seg : Nat → BitVec 64) (mbit : Nat → Bool)
    (hbad : ∃ g, g < (decode env.w).G ∧ ∃ x, x < ((decode env.w).grp g).count ∧
      ¬ (((decode env.w).grp g).row x).Sat bits seg)
    (S : List F) (hS : S.Nodup) :
    ((tuples S ((decode env.w).chain seg env.g env.basis mbit).N).filter
        (fun rs => recvAccepts { env with ch := rs } seg mbit)).length
      ≤ errorNumerator (decode env.w).n (decode env.w).m (decode env.w).mm (decode env.w).kb (decode env.w).G
          (decode env.w).K (decode env.w).D0 (decode env.w).D1
        * S.length ^ (((decode env.w).chain seg env.g env.basis mbit).N - 1) := by
  have hc := (decode env.w).chain_count' seg env.g env.basis mbit h2 hb hord (planOk_OK hP) hbad S hS env.P
  refine Nat.le_trans (Nat.le_of_eq ?_) hc
  congr 1
  apply List.filter_congr
  intro rs hrs
  exact recvAccepts_eq { env with ch := rs } hP seg mbit (tuples_length S _ rs hrs)

open Dsig.BinField (ChallengeField) in
/-- **`receive_count` over a challenge field with its generator** (`bin320`: `GF(2^320)`, `1 + XY`;
`bin192`: `GF(2^192)`, `X^3 + Z`): the field's characteristic and the generator's order
discharged by the field; what remains is `planOk`, the false statement (rows meant in the field
of `F.bits` bits), the challenge set, and the commitment's openings and the extern
correspondence named in `receive_count`. -/
theorem receive_count_field (F : ChallengeField) (env : Env F.E) (hg : env.g = F.generator)
    (hP : IntMulC.planOk (Model env) = true) (seg : Nat → BitVec 64) (mbit : Nat → Bool)
    (hbad : ∃ g, g < (decode env.w).G ∧ ∃ x, x < ((decode env.w).grp g).count ∧
      ¬ (((decode env.w).grp g).row x).Sat F.bits seg)
    (S : List F.E) (hS : S.Nodup) :
    ((tuples S ((decode env.w).chain seg env.g env.basis mbit).N).filter
        (fun rs => recvAccepts { env with ch := rs } seg mbit)).length
      ≤ errorNumerator (decode env.w).n (decode env.w).m (decode env.w).mm (decode env.w).kb (decode env.w).G
          (decode env.w).K (decode env.w).D0 (decode env.w).D1
        * S.length ^ (((decode env.w).chain seg env.g env.basis mbit).N - 1) :=
  receive_count env F.char2 F.bits_pos (by rw [hg]; exact F.generator_hasOrder) hP seg mbit hbad S hS

end Dsig.Verifier.IntMulCReceiveSound

#assert_std_axioms Dsig.Verifier.IntMulCReceiveSound.receive_count Dsig.Verifier.IntMulCReceiveSound.receive_count_field
  Dsig.Verifier.IntMulCReceiveSound.recvAccepts_eq
  Dsig.Verifier.IntMulCReceiveSound.readFinal_eq
