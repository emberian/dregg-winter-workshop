-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.NativePaymentSound
import Dreggference.Evm.P3PaymentEffects
import Dreggference.Evm.P3SoundnessBudget
import Dreggference.Evm.P3WitnessSwap

/-!
From one fixed committed table to the vault's cash decision. The alternative
routes use the same payment semantics and different algebraic schedules.
The statement is fixed before the random tape. The proof covers a cash-out
of one real input and one dummy from the delivered historical root.

We require that satisfying every compiled gate decodes to a valid opening
of this statement. This requirement is about deterministic circuit semantics,
independent of the prover strategy and opening verifier. The latter can make
errors and is charged separately. No Fiat–Shamir reduction is assumed here.
-/
namespace Dreggference.Evm.P3Settlement
set_option autoImplicit false
open P3PaymentEffects NativePaymentSound P3GateField P3SoundnessBudget
open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinZkPlan

def width (r : Relation) : Nat := r.gateVars
def cost : Relation → Nat
  | .s03 => 137
  | .exitP => 125

theorem schedules (r : Relation) :
    draws (width r) = r.outer ∧ numerator (width r) = cost r := by
  cases r <;> decide

variable {c : Scheme} {s t u : Vault} {p x : Statement} {receipt : Receipt}
    {P : Program F} {z : Nat → F}

/-- Charge only successful cash calls. All application guards still run.
The verifier has already absorbed x. The call is evaluated only at x. -/
def pays (r : Relation) (c : Scheme) (u : Vault) (x : Statement)
    (P : Program F) (A : Strategy F) (O : Opening F) (coins : List F) :=
  (cash c (fun _ => authenticated P A O (width r) coins) u x true).isSome

theorem cash_check {verify : Statement → Bool} (success : (cash c verify u x true).isSome = true) :
    CashCheck c verify x := by
  unfold cash at success
  split at success
  · rename_i h
    obtain ⟨a,b,d,e,f,g,i,j⟩ := h
    exact ⟨a,b,d,e,f,g,i,j⟩
  · contradiction

theorem wrong_amount (r : Relation) (law : Laws P z (width r))
    (A : Strategy F) (O : Opening F)
    (send : Delivered c s t p) (wallet : Recovered c p receipt)
    (root : x.root = t.current) (burn : x.nf0 = receipt.burn c s)
    (decode : (∀ i, i < 2^(width r) → defect P z i = zero) →
      ∃ w, Opens c x w ∧ Binding c s t receipt w)
    (wrong : x.amount.toNat ≠ receipt.note.amount.toNat) :
    ((tuples elems r.outer).filter (pays r c u x P A O)).length * 2^192 ≤
      cost r * (2^192)^r.outer +
      ((tuples elems r.outer).filter (falseOpening z O (width r))).length * 2^192 := by
  by_cases bad : ∃ i, i < 2^(width r) ∧ defect P z i ≠ zero
  · have bound := prefix_or_pcs two nodup_elems law A O bad
    rw [length_elems, (schedules r).1, (schedules r).2] at bound
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) bound
    intro coins _ success
    exact (cash_check (u := u) (x := x) (c := c)
      (verify := fun _ => authenticated P A O (width r) coins) success).verified
  · obtain ⟨w, op, bind⟩ := decode (fun i hi => Classical.byContradiction
      fun he => bad ⟨i,hi,he⟩)
    have none : ∀ coins, pays r c u x P A O coins = false := by
      intro coins
      cases h : pays r c u x P A O coins with
      | false => rfl
      | true =>
        have hc := cash_check (u := u) (x := x) (c := c)
          (verify := fun _ => authenticated P A O (width r) coins) h
        exact (wrong (authentic send wallet root burn hc op bind).2.2.2).elim
    rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp [none a])]
    simp

/-- Separate, conditional RBR route. A full-tape interactive count is
insufficient for this step. The prefix cover and reductions are inputs. -/
theorem everyday80 {s : Shape} {g : Game s} {r : Relation} {L : Nat} {pcs : Frac}
    (red : Reductions g r .everyday80) (cover : Covered g r elems L pcs)
    (list : L ≤ 2641896) (inner : pcs ≤ cap .everyday80 s.rounds) :
    g.rom ≤ Frac.twoNeg 104 ∧ g.qrom ≤ Frac.twoNeg 80 :=
  everyday red nodup_elems length_elems cover list inner

end Dreggference.Evm.P3Settlement
#print axioms Dreggference.Evm.P3Settlement.wrong_amount
#print axioms Dreggference.Evm.P3Settlement.everyday80
