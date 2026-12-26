-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.ArxCSlotRel
import Dsig.Verifier.IntMulCReceiveSound

/-! # The multiplier's contribution to an ARX slot

The descriptor supplies the four word addresses of each product pair. A row
of the decoded multiplier plan at those addresses is a congruence. Both sides
fit in 128 bits, so it fixes both advice words. A bad slot therefore incurs
the receiver's existing error bound, even when the two ops share a row. -/

namespace Dsig.Verifier.ArxCSlotRel

open Dsig.Compiler Dsig.Compiler.SlabSum Dsig.Spine.IntMulSound
open Dsig.Verifier.ArxCSlots Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCReceiveSound Dsig.Spine.IntMulExponent
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

variable (p : Arx.Prog 64) (inp adv : List (BitVec 64)) (seg : Nat → BitVec 64)
  (plan : Plan)

/- The slot-to-segment wiring in `ArxProgram::mul_pairs`. For a high
op the same row is read at the preceding low advice offset. Only addresses
and copies are required here. Neither product equality is a layout fact. -/
variable (wired : ∀ o, o < p.ops.length → ∀ i j,
    (p.ops.getD o (.copy 0) = .mul i j ∨ p.ops.getD o (.copy 0) = .mulhi i j) →
    ∃ g, g < plan.G ∧ ∃ x, x < (plan.grp g).count ∧ ∃ a b lo hi,
      (plan.grp g).row x = SumRow.product [a] [b] [lo, hi] ∧
      seg a = (Arx.linOps inp adv (p.ops.take o)).getD i 0 ∧
      seg b = (Arx.linOps inp adv (p.ops.take o)).getD j 0 ∧
      adv.getD (advAt p.ops o) 0 =
        (if p.ops.getD o (.copy 0) = .mul i j then seg lo else seg hi))

include wired in
theorem mulAdvice_of_rows {bits : Nat} (width : 129 ≤ bits)
    (sat : ∀ g, g < plan.G → ∀ x, x < (plan.grp g).count → ((plan.grp g).row x).Sat bits seg) :
    MulAdviceOk p inp adv := by
  intro o ho i j op
  obtain ⟨g, hg, x, hx, a, b, lo, hi, row, ha, hb, out⟩ := wired o ho i j op
  have hr := sat g hg x hx
  rw [row] at hr
  have prod := SumRow.product_sound (by simp; omega) (by simp; omega) hr
  simp only [wordsVal_cons, wordsVal_nil, Nat.mul_zero, Nat.add_zero, ha, hb] at prod
  obtain ⟨low, high⟩ := Arx.mulPair_ok _ _ _ _ prod
  rcases op with op | op
  · rw [out, if_pos op, op]
    exact low
  · rw [out, op, if_neg (by simp)]
    exact high

include wired in
/-- If any product advice is false, accepting with true opening claims
is confined to the multiplier's bad challenges. -/
theorem receive_count_bad_advice (F : Dsig.BinField.ChallengeField) (width : 129 ≤ F.bits)
    (env : IntMulCSound.Env F.E) (hg : env.g = F.generator)
    (hp : IntMulC.planOk (IntMulCSound.Model env) = true) (hd : decode env.w = plan)
    (mbit : Nat → Bool) (S : List F.E) (hS : S.Nodup) (bad : ¬ MulAdviceOk p inp adv) :
    ((tuples S (plan.chain seg env.g env.basis mbit).N).filter
      (fun rs => recvAccepts { env with ch := rs } seg mbit)).length ≤
      errorNumerator plan.n plan.m plan.mm plan.kb plan.G plan.K plan.D0 plan.D1 *
        S.length ^ ((plan.chain seg env.g env.basis mbit).N - 1) := by
  subst plan
  refine receive_count_field F env hg hp seg mbit ?_ S hS
  exact Classical.byContradiction fun h =>
    bad (mulAdvice_of_rows p inp adv seg _ wired width fun g h1 x h2 =>
      Classical.byContradiction fun h3 => h ⟨g, h1, x, h2, h3⟩)

#assert_std_axioms mulAdvice_of_rows receive_count_bad_advice

end Dsig.Verifier.ArxCSlotRel
