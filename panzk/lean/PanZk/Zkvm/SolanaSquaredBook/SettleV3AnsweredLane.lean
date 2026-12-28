-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Answered
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lanes
import PanZk.Zkvm.SolanaSquaredBook.SettleV3DirectoryProgram

/-!
# The lane that folds the directory's records

`answeredProgAt r dir` is a lane a record over the same cells that the record lanes of the settle books walk (`recordAt`). It puts each record for the account `dir` on a chain and passes the
others by, and returns where the chain ends. A settle book calls it with the chain that the directory's account has before the batch, and compares the end with the one after it.

`answered_region`: it meets its contract at any number `r` of any book.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- Carried: a chain (`0..3`). Returned is its end over the records for `dir` among the `n` from `p`. -/
def answeredC (H : Comp) (Q : Asked) (dir : Dg) : RegionContract := fun mem p n cs ret => cs.length = 6 ∧
  ChainIn H Q (dgAt cs 0) (answersOf (addressed dir (recordsAt mem n.toNat p))) ∧
    recAt mem ret = chainFrom H (dgAt cs 0) (answersOf (addressed dir (recordsAt mem n.toNat p)))

theorem addressed_cons (dir : Dg) (r : Record) (rs : List Record) :
    answersOf (addressed dir (r :: rs)) = (if r.recipient = dir then r.answerBlocks else []) ++ answersOf (addressed dir rs) := by
  by_cases h : r.recipient = dir <;> simp [addressed, h, answersOf]

set_option maxHeartbeats 2000000 in
theorem answered_region {H : Comp} {Q : Asked} {sponge : SpongeRel} {book : SemBook} (K : BookContracts book) {r : Nat} (small : r < 2 ^ 64) (dir : Dg)
    (is : K r = answeredC H Q dir) (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge K (answeredSrcAt r dir) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  clear hvc
  show SemBWP mem sponge (ContractCallOk K mem) V _ true _ es₁ (answeredProgAt r dir) (fun o _ _ => K r mem a0 a1 cs (V o.id))
  rw [is]
  unfold answeredProgAt
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  bstep one o1
  bstep zero _z1
  bstep self k1
  bstep more m1
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  sv3a_read sq posted r0
  bstep p₁ q1
  bfrag sv3a_readPair (by wlt) with mint i1
  bstep p₃ q3
  sv3a_read amount kd r3
  bstep p₄ q4
  bfrag sv3a_readPair (by wlt) with refund i4
  bstep p₆ q6
  bfrag sv3a_readPair (by wlt) with recipient i6
  bstep p₈ q8
  bfrag sv3a_readPair (by wlt) with payload i8
  bstep d0 c0
  bstep d1 c1
  bstep d2 c2
  bstep d3 c3
  bfrag eqD_bwp (by dlt) (by dlt) with mine w0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with t w1
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with a' w2
  bstep n' n2
  bstep p' n3
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro next _ _ _ ⟨_, _, c, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (allocD_bwp (x := dwAt 2) ⟨by wlt, by wlt, by wlt, by wlt⟩).weaken ?_
  intro e _ _ _ ⟨_, _, x1⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  rw [en] at m1 n2
  rw [m1, maskOf_getLsbD_zero] at ho
  unfold answeredC
  refine ⟨hcs, ?_⟩
  rw [ho, ← ha]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨trivial, x1 tt⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    obtain ⟨j, hj, hj'⟩ := step_down z
    have c := c tt rfl
    dsimp only at c
    rw [k1, show (BitVec.ofNat 64 r).toNat = r by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt small, is] at c
    have hn' : (V n'.id).toNat = j := by rw [n2, o1]; exact hj'
    have hp' : V p'.id = a0 + 10#64 := by rw [n3, ep]
    have next : ChainIn H Q (a'.v V) (answersOf (addressed dir (recordsAt mem (V n'.id).toNat (V p'.id)))) ∧
        recAt mem (V next.id) = chainFrom H (a'.v V) (answersOf (addressed dir (recordsAt mem (V n'.id).toNat (V p'.id)))) := c.2
    rw [hn', hp'] at next
    -- The words are those of the record.
    obtain ⟨R, hR⟩ : ∃ R, R = recordAt mem a0 := ⟨_, rfl⟩
    have rsq : V sq.id = R.seq := by rw [hR, (r0 tt).1, ep]; rfl
    have rpo : V posted.id = R.posted := by rw [hR, (r0 tt).2, ep]; rfl
    have rmi : mint.v V = R.mint := by rw [hR, i1 tt, q1, ep]; rfl
    have ram : V amount.id = R.amount := by rw [hR, (r3 tt).1, q3, ep]; rfl
    have rkd : V kd.id = R.kindDec := by rw [hR, (r3 tt).2, q3, ep]; rfl
    have rre : refund.v V = R.refund := by rw [hR, i4 tt, q4, ep]; rfl
    have rto : recipient.v V = R.recipient := by rw [hR, i6 tt, q6, ep]; rfl
    have rpa : payload.v V = R.payload := by rw [hR, i8 tt, q8, ep]; rfl
    have list : recordsAt mem (j + 1) a0 = R :: recordsAt mem j (a0 + 10#64) := by rw [hR]; rfl
    have blocks : [mint, refund, payload, (⟨sq, posted, amount, kd⟩ : DW)].map (DW.v V) = R.answerBlocks := by
      simp only [List.map_cons, List.map_nil, dwv, rmi, rre, rpa, rsq, rpo, ram, rkd, Record.answerBlocks]
    have vd : DW.v V ⟨d0, d1, d2, d3⟩ = dir := Dg.ext c0 c1 c2 c3
    rw [rto, vd] at w0
    rw [w0] at w2
    have w1 := w1 tt
    rw [blocks] at w1
    rw [hj, list, addressed_cons]
    by_cases mine_ : R.recipient = dir
    · rw [decide_eq_true mine_, ite_eq_left rfl, w1.1] at w2
      rw [w2] at next
      rw [ite_eq_left mine_, chainFrom_append]
      exact ⟨ChainIn.append.2 ⟨w1.2, next.1⟩, next.2⟩
    · rw [decide_eq_false mine_, ite_eq_right (by decide)] at w2
      rw [w2] at next
      rw [ite_eq_right mine_, List.nil_append]
      exact next

#assert_std_axioms answered_region

end PanZk.Zkvm.SolanaSquared.Book
