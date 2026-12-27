-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCustodyLayouts

/-!
# What settlement writes in a new outbox

The settlement reads the exit count as two 32-bit words, requiring the
upper one to vanish. Follow the low half through the heap and check all
paths through rotation, creation and the final vault writes. An unchanged
length is possible when no outbox was made.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean OrderFill Clean.RootProof

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private def initial := settle.list.take 17
private def rest := (settle.list.take 32).drop 18

private theorem text : checks =
    Stm.all (initial ++ put cExitsCnt (w4 (Vault.acct 2) (aData + 296)) :: rest) := by decide +kernel

section
variable {S : Runtime} {g₀ g u m : GuestMem} {A L : Nat → Nat} {n D l : Nat}

private theorem exit_count (T : Tidy S) (B : Began g₀ g 7 A L D l) (W : Vault.Whole g D l)
    (h : checks.eval S Clean.statements (n + 1) 1 g = .ok u) :
    ∃ z, wd u cExitsCnt = some z ∧ wd g (A 2 + (aData + 296)) = some z := by
  have p := B.walked.acct_points (i := 2) (by decide)
  have high := must_given T checks_quiet B.flat h (r := 312)
    (t := eq (w4 (Vault.acct 2) (aData + 300)) 0) (p.sees_ld .b4 (by decide)) trivial (by decide +kernel)
  obtain ⟨x, hi, hx⟩ := eq_held high
  cases hx
  rw [w4, Vault.acct, p.ld, ofNat_off _ (by decide)] at hi
  rw [text] at h
  obtain ⟨s, front, h⟩ := Tail.cut _ _ h
  obtain ⟨t, put, end_⟩ := all_cut (a := Vault.put cExitsCnt (w4 (Vault.acct 2) (aData + 296)))
    (l := rest) (by decide +kernel) h
  have quiet : ∃ fs, (Stm.all initial).foot = some fs ∧
      (∀ a ∈ fs, heap + 288 ≤ a.1 ∧ a.1 + a.2 ≤ heap + 32768) :=
    ⟨(Stm.all initial).foot.getD [], by decide +kernel⟩
  obtain ⟨fs, first, lim⟩ := quiet
  have keep := foot_keeps T _ _ _ _ first _ _ B.flat front
  have found : Found g s := ⟨fs, lim, keep⟩
  obtain ⟨y, low, noted, k⟩ := put_word (p := cExitsCnt) (by decide) keep.flat put
  rw [w4, Vault.acct, sees_val found B.flat (p.sees_ld .b4 (by decide)), p.ld, ofNat_off _ (by decide)] at low
  obtain ⟨z, hz⟩ := W.there B (i := 2) (o := aData + 296) (by decide) (by decide)
  have lz := slot_low B.flat hz low
  have hz' := slot_high B.flat hz (pl := 0) (by rw [Nat.add_assoc]; exact hi)
  rw [show (0 : UInt64).toNat = 0 from rfl] at hz'
  have eq : y = z := UInt64.toNat_inj.mp (by omega)
  have off : ∃ ws, (Stm.all rest).foot = some ws ∧ Off ws cExitsCnt 8 :=
    ⟨(Stm.all rest).foot.getD [], by decide +kernel⟩
  obtain ⟨ws, last, far⟩ := off
  have kept := foot_keeps T _ _ _ _ last _ _ k.flat end_
  exact ⟨z, (kept.wd k.flat (by decide) far).trans (noted.trans (congrArg some eq)), hz⟩

private def ob (who : Nat → Nat) (s : Sym) (o : Nat) := Sym.look .b8 (who 3 + 1) o s.cells

private def stamped (who : Nat → Nat) (s : Sym) : Bool :=
  decide (who 3 = who 0 ∨ who 3 = who 1 ∨ who 3 = who 2) ||
  (decide (ob who s aLen = some (.old .b8 (who 3 + 1) aLen)) ||
    (decide (ob who s aData = some (.lit (word "SSQOUTBX"))) &&
     decide (ob who s (aData + obExitsCount) = some (.old .b8 0 (cExitsCnt - heap))) &&
     (List.range 4).all fun j =>
       decide (ob who s (aData + obMerkleRoot + 8*j) = some (.old .b8 (who 2 + 1) (aData + 264 + 8*j)))))

set_option maxHeartbeats 8000000 in
private theorem all_writes : (shapes accountsUsed.length).all
    (fun w => Handover.walks writes stamped (whoAt accountsUsed w)) = true := by decide +kernel

private theorem ob_word {who : Nat → Nat} {ε : Env} {σ : Sym} {o : Nat} {v : V} {x : UInt64}
    (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = u)
    (H : Holds ε (regionsOf accountsUsed who) σ m) (ho : o + 8 ≤ aData + growth)
    (seen : ob who σ o = some v) (there : wd u (A 3 + o) = some x) :
    wd m (A 3 + o) = some (v.val ε) := by
  obtain ⟨bv, hv, lv⟩ := region_eq q eb (i := 3) (by decide)
  have fits : o + size .b8 ≤ room (who 3 + 1) := by
    unfold room
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ho
  have write := H.field hv fits seen (y := x) (by rw [Env.at_, bv, e0]; exact there)
  rw [Env.at_, bv] at write
  exact write

/-- The tag, four words and count in the actual returned memory, including
the conversion of the checked zero high half of the count. No assumption
on any of these words after the invocation. -/
theorem written_outbox (T : Tidy' S) (Y : SystemDoes S)
    (B : Began g₀ g 7 A L D l) (W : Vault.Whole g D l) (run : Dispatched S g m opSettle)
    (apart : A 3 ≠ A 0) (empty : (Acc.mk g (A 3)).len = 0)
    (grew : (Acc.mk m (A 3)).len ≠ 0) :
    wd m (A 3 + aData) = some (word "SSQOUTBX") ∧
    Same32 m (A 3) (aData + obMerkleRoot) g (A 2) (aData + 264) ∧
    wd m (A 3 + (aData + obExitsCount)) = wd g (A 2 + (aData + 296)) := by
  cases run with
  | settle r =>
    obtain ⟨u, h, last⟩ := splitAtChecks r
    obtain ⟨z, count, amount⟩ := exit_count T.tidy B W h
    obtain ⟨vl, rl⟩ := lengths T.tidy B.flat B.walked h
    have ne : A 1 ≠ A 2 := by
      intro e
      rw [e] at vl
      rw [vl] at rl
      exact absurd rl (by decide)
    have av : A 3 ≠ A 1 := fun e => by rw [e, vl] at empty; contradiction
    have ar : A 3 ≠ A 2 := fun e => by rw [e] at empty; rw [empty] at rl; exact absurd rl (by decide)
    obtain ⟨bu, _, kept⟩ := RootProof.kept T.tidy B.flat B.walked h
    obtain ⟨who, σ, ε, q, eb, e0, H, result⟩ :=
      Handover.ran (s := writes) (by decide +kernel) all_writes T Y bu ne last
    have ob_base := (region_eq q eb (i := 3) (by decide)).1
    have rc_base := (region_eq q eb (i := 2) (by decide)).1
    have there (o : Nat) (ho : o + 8 ≤ aData + growth) : ∃ x, wd u (A 3 + o) = some x := by
      rw [kept 3 (by decide) _ (by simp only [aData, growth] at ho; omega)]
      exact W.there B (by decide) ho
    simp only [stamped, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at result
    rcases result with (a | a | a) | old | ⟨⟨tag, cnt⟩, root⟩
    · rw [a, (region_eq q eb (i := 0) (by decide)).1] at ob_base
      exact absurd ob_base.symm apart
    · rw [a, (region_eq q eb (i := 1) (by decide)).1] at ob_base
      exact absurd ob_base.symm av
    · rw [a, rc_base] at ob_base
      exact absurd ob_base.symm ar
    · obtain ⟨x, l⟩ := there aLen (by decide)
      have same := ob_word q eb e0 H (by decide) old l
      have len : wd m (A 3 + aLen) = wd g (A 3 + aLen) := by
        rw [same, ← kept 3 (by decide) aLen (by decide), l]
        change some ((ε.g0.load .b8 (ε.at_ (who 3 + 1) aLen)).getD 0) = _
        rw [Env.at_, ob_base, e0]
        unfold wd at l
        rw [l]; rfl
      refine False.elim (grew ?_)
      change ((wd m (A 3 + aLen)).getD 0).toNat = 0
      rw [len]; exact empty
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨_, l⟩ := there aData (by decide)
      exact ob_word q eb e0 H (by decide) tag l
    · intro j hj
      have hroot := of_decide_eq_true (List.all_eq_true.mp root j (List.mem_range.mpr hj))
      obtain ⟨_, l⟩ := there (aData + obMerkleRoot + 8*j) (by unfold obMerkleRoot growth; omega)
      obtain ⟨x, hx⟩ := W.there B (i := 2) (o := aData + 264 + 8*j) (by decide) (by unfold growth; omega)
      refine ⟨x, ?_, hx⟩
      rw [ob_word q eb e0 H (by unfold obMerkleRoot growth; omega) hroot l]
      change some ((ε.g0.load .b8 (ε.at_ (who 2 + 1) (aData + 264 + 8*j))).getD 0) = _
      rw [Env.at_, rc_base, e0]
      have rd := (kept 2 (by decide) (aData + 264 + 8*j) (by simp only [aData]; omega)).trans hx
      unfold wd at rd
      rw [rd]; rfl
    · obtain ⟨_, l⟩ := there (aData + obExitsCount) (by decide)
      rw [ob_word q eb e0 H (by decide) cnt l, amount]
      change some ((ε.g0.load .b8 (ε.at_ 0 (cExitsCnt - heap))).getD 0) = _
      have addr : ε.at_ 0 (cExitsCnt - heap) = .ofNat cExitsCnt := by rw [Env.at_, eb]; rfl
      unfold wd at count
      rw [addr, e0, count]; rfl

end
#assert_std_axioms written_outbox
end SolanaLift.SolanaSquared.Whole.Archive
