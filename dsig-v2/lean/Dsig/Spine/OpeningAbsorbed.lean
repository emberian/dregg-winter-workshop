-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningDuplexWalk
import Dsig.Spine.OpeningReadLabel

/-!
# Locating the two possible commitment positions in a duplex chain

A stage root starts a block. The statement root ends the aligned
statement and can span the last two blocks. Identify the corresponding
targets even in the prefix immediately before the absorbing call.
-/
namespace Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningFs.Query.Schedule Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtract (capacity zeroCapacity xorBytes)
open Dsig.Spine.OpeningExtractHonest
set_option autoImplicit false
set_option maxHeartbeats 600000

section
variable (db : Nat) (p pinv : S → S) (B : Strategy Output)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : hit (badTest db) p pinv B [] = false)
    (bs : Tape) (short : ∀ a ∈ bs, a.2.length ≤ blockWords)
    (sub : ∀ e ∈ tapeEdges p bs {}, e ∈ (B.run p pinv).2)
include left right clean short sub

private theorem raw_at :
    let L := (B.run p pinv).2
    let ts := tapeStates p bs {}
    ∀ m (hm : m < bs.length) n,
      let x := (ts[m]'(by rw [tapeStates_length]; exact hm)).2.1
      birth L x ≤ n →
      rawBlockOf (L.take n).reverse x =
        some (padBlock bs[m].2, if h : 0 < m then some (ts[m-1]'(by
          rw [tapeStates_length]; omega)).2 else none) := by
  intro L ts m hm n x hn
  have arg := tapeStates_getElem_arg p bs {} m hm
  have hs := short _ (List.getElem_mem hm)
  cases m with
  | zero =>
    have cap : capacity x = zeroCapacity := by
      unfold x
      rw [arg.2.2.1 rfl, argument, capacity_duplex_input {} _ hs, capacity_empty]
    have out : output x = padBlock bs[0].2 := by
      unfold x
      rw [arg.2.2.1 rfl, argument, output_duplex_input {} _ hs, output_empty]
      have len : (padBlock bs[0].2).length = 136 := by
        unfold padBlock; simp [wordsBytes_length, keccakRate]; unfold blockWords at hs; omega
      rw [← len, zipWith_zero_xor]
    simp [rawBlockOf,cap,out]
  | succ j =>
    obtain ⟨born,fw,ord⟩ := tapeStates_chronological db p pinv B left right clean bs short sub
    have hj : j < ts.length := by rw [tapeStates_length]; omega
    let z := ts[j].2.1
    have prev : ts[j].2.2 = p z := (tapeStates_getElem_arg p bs {} j (by omega)).2.1
    have cap : capacity x = capacity (p z) := by
      unfold x
      rw [arg.2.2.2 j rfl, argument, capacity_duplex_input _ _ hs, prev]
    have nz := fwd_output_cap_ne_zero db p pinv B left right clean (born j hj) (fw j hj (born j hj))
    have lt : birth L z < birth L x := ord j (by rw [tapeStates_length]; exact hm)
    have find := find?_cap_prefix db p pinv B left right clean (born j hj) (fw j hj (born j hj))
      n (Nat.lt_of_lt_of_le lt hn)
    have out : xorBytes (output x) (output (p z)) = padBlock bs[j+1].2 := by
      unfold x
      rw [arg.2.2.2 j rfl, argument, prev, xorBytes_duplex_input _ _ hs]
    rw [rawBlockOf,cap,ite_eq_right (by simpa only [beq_iff_eq] using nz),
      List.reverse_reverse,find]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [show ts[j].2 = (z,p z) from Prod.ext rfl prev]
    exact congrArg (fun b => some (b,some (z,p z))) out

/-- The index `m+1` supplies either the whole leading digest or the
trailing digest of the previous and current payloads together. -/
theorem absorbed_at (m t : Nat) (hmt : m + 1 ≤ t) (ht : t < bs.length) (d : Bytes) :
    let u := wordsBytes (bs[m]'(by omega)).2
    let v := wordsBytes (bs[m+1]'(by omega)).2
    d = v.take db ∨ d = (u ++ v).drop ((u ++ v).length - db) →
    Absorbed db (B.run p pinv).2 ((tapeStates p bs {})[t]'(by rw [tapeStates_length]; exact ht)).2.1 d := by
  intro u v target
  let L := (B.run p pinv).2
  let ts := tapeStates p bs {}
  have len : ts.length = bs.length := tapeStates_length _ _ _
  have hj : m+1 < ts.length := by omega
  have hm : m < ts.length := by omega
  let e := ts[m+1].2
  let z := ts[m].2.1
  obtain ⟨born,fw,ord⟩ := tapeStates_chronological db p pinv B left right clean bs short sub
  have bef : birth L z < birth L e.1 := ord m hj
  have past : birth L e.1 ≤ birth L (ts[t]'(by omega)).2.1 := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : m + 1 = t + 1
      · have e' := Nat.succ.inj h
        subst t
        exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) (by omega) target)
          (Nat.le_of_lt (ord t (by rw [tapeStates_length]; exact ht)))
  have mem : e ∈ L := by
    apply sub e
    rw [tapeEdges_eq_map]
    exact List.mem_map.mpr ⟨ts[m+1],List.getElem_mem hj,rfl⟩
  refine ⟨e,mem,past,?_⟩
  intro n hn
  have arg := tapeStates_getElem_arg p bs {} (m+1) (by omega)
  have hs := short _ (List.getElem_mem (show m+1 < bs.length by omega))
  have prev : ts[m].2.2 = p z := (tapeStates_getElem_arg p bs {} m (by omega)).2.1
  have cap : capacity e.1 = capacity (p z) := by
    unfold e
    rw [arg.2.2.2 m rfl, argument, capacity_duplex_input _ _ hs, prev]
  have nz := fwd_output_cap_ne_zero db p pinv B left right clean (born m hm) (fw m hm (born m hm))
  have no : (capacity e.1 == zeroCapacity) = false :=
    beq_eq_false_iff_ne.mpr (cap ▸ nz)
  have raw := raw_at db p pinv B left right clean bs short sub (m+1) (by omega) n hn
  have old := raw_at db p pinv B left right clean bs short sub m (by omega) n
    (Nat.le_of_lt (Nat.lt_of_lt_of_le bef hn))
  have hs' := short _ (List.getElem_mem (show m < bs.length by omega))
  simp only [extraTargets, no, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [raw]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
    duplexPayloadBytes_padBlock _ hs]
  rw [old]
  simp only [duplexPayloadBytes_padBlock _ hs', Option.getD_some,List.mem_cons,List.not_mem_nil,or_false]
  exact target

end
#assert_std_axioms absorbed_at
end Dsig.Spine.OpeningFs.Query.Unrecovered
