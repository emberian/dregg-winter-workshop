-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.Batch
import DsigProximityBridge.Formula
import DsigProximityBridge.Field

/-!
# The query phase over the spine's challenge field

`TreeBacked` states the remaining link between a query checker and the model of the folds.
A single tree must explain all accepted queries for a final-polynomial strategy, with its
initial word fixed before the strategy. The counting result uses the model's Johnson list.
We also give the spine's conclusion for a caller's list of members
when it covers the folds of that list pointwise. Neither the correspondence with the
deployed paths nor the honesty of those members follows from the count.
-/

namespace DsigProximityBridge

open Classical DsigProximity
open Dsig.BinField (ChallengeField)
open Dsig.Spine (BinPcsShape BinPcsMember CWYZ26_AffineBaseFoldSound coinPairs)
open Dsig.Piop.Twist (tuples)

attribute [local instance] challengeField challengeChar2 challengeFintype

private theorem tuples_nodup {α : Type} {S : List α} (hnd : S.Nodup) :
    ∀ n, (tuples S n).Nodup
  | 0 => by simp [tuples]
  | n + 1 => by
    unfold tuples
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) (tuples_nodup hnd n)
    · refine hnd.imp fun h u hu v hv e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj e).1

private theorem coinPairs_nodup {α β : Type} {S : List α} {T : List β} (hS : S.Nodup) (hT : T.Nodup) :
    (coinPairs S T).Nodup := by
  unfold coinPairs
  refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
  · exact List.Pairwise.map _ (fun _ _ h e => h (Prod.mk.inj e).2) hT
  · refine hS.imp fun h u hu v hv e => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact h (Prod.mk.inj e).1

/-- Both conversions (tuples to lists and fiber indices to naturals) can only decrease
the count. Duplicates in the sampling list would invalidate this argument. -/
private theorem filter_image_le {α β : Type} [DecidableEq β] (f : α → β)
    (B : Finset α) {xs : List β} (h : xs.Nodup) :
    (xs.filter fun x => decide (x ∈ B.image f)).length ≤ B.card := by
  rw [← List.toFinset_card_of_nodup (List.Pairwise.filter _ h)]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f) (s := B))
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2

def coinsOf {α : Type} {s : ℕ} (rs : List α) (hr : rs.length = s) : Fin s → α :=
  fun i => rs[i.val]'(by omega)

private theorem ofFn_coinsOf {α : Type} {s : ℕ} (rs : List α) (hr : rs.length = s) :
    List.ofFn (coinsOf rs hr) = rs := by
  subst s
  exact List.ofFn_getElem

/-- Retain the passing indices only on draws where the bound holds. Off the exceptional
set the query theorem ensures that this loses no accepted, off-list opening. -/
private noncomputable def capped {n : ℕ} (c : ℕ) (B : Finset (Fin n)) : Finset (Fin n) :=
  if B.card * 2 ^ 20 ≤ c * n then B else ∅

private theorem capped_le {n : ℕ} (c : ℕ) (B : Finset (Fin n)) :
    (capped c B).card * 2 ^ 20 ≤ c * n := by
  unfold capped
  split
  · assumption
  · simp

section
variable (F : ChallengeField) (p : BinPcsShape) {s n k : ℕ}
  (a : ℕ → F.E) (hn : p.numFibers * 2 ^ k = pow2Mul (s + 1) n)
  (T : HalvingTower F.E n (s + 1))
  (word : Fin (pow2Mul (s + 1) n) → F.E)
  (accepts : List (F.E × F.E) → List F.E → List ℕ → Bool)

/-- The tree can depend on the strategy but must be fixed before the fold coins and
the query indices. Only the coefficients and fibers of accepted queries must agree. -/
def TreeBacked : Prop :=
  ∀ finalOf : List (F.E × F.E) → List F.E,
    ∃ tr : AdaptiveProver F.E n (s + 1), tr.committedWord = word ∧
      ∀ (rs : List (F.E × F.E)) (hr : rs.length = s + 1) qs, (finalOf rs).length = 2 ^ p.finalVars + 1 →
        accepts rs (finalOf rs) qs = true →
        tr.finalCoeffs (coinsOf rs hr) = finalOf rs ∧
        ∀ q ∈ qs, ∃ hq : q < p.numFibers,
          fiberPasses a p.finalVars k p.numFibers hn T tr (coinsOf rs hr) ⟨q, hq⟩

/-- Fold a member of the initial Johnson list on a well-sized draw. -/
noncomputable def polyToTrueFinal (P : Polynomial F.E) (rs : List (F.E × F.E)) : List F.E :=
  if hr : rs.length = s + 1 then
    canonicalFinalCoeffs a 0 p.finalVars (T.polyFold (coinsOf rs hr) P)
  else []

noncomputable def closeFinals : List (List (F.E × F.E) → List F.E) :=
  (stage0JohnsonList T.startDom word p.wordVars p.logInvRate p.finalVars p.agreement).toList.map
    (polyToTrueFinal F p a T)

private theorem listBound_of_proximity {b l mca : ℕ} (h : p.proximityAt b = some (l, mca)) :
    p.listBound = l := by
  unfold BinPcsShape.proximityAt at h
  unfold BinPcsShape.listBound
  cases hp : p.proximity with
  | none => simp [hp] at h
  | some lm =>
    obtain ⟨l', mca0⟩ := lm
    simp only [hp, Option.map_eq_some_iff] at h
    obtain ⟨_, _, heq⟩ := h
    exact (Prod.mk.inj heq).1

/-- The finite-set bounds of the query model imply the spine's three list-based clauses.
No Merkle exception is needed when the tree correspondence itself holds unconditionally. -/
theorem cwyz26_affineBaseFoldSound_of_tower
    {l mca : ℕ} (hprox : p.proximityAt F.bits = some (l, mca))
    (ha : ∀ t < p.finalVars, a t ≠ 0)
    (hs : s + 1 = p.totalFolds) (hf : n = 2 ^ (p.finalVars + p.logInvRate))
    (hc : T.Consistent) (back : TreeBacked F p a hn T word accepts) :
    CWYZ26_AffineBaseFoldSound F p accepts (closeFinals F p a T word) False := by
  have model := (proximityAt_eq_shape p F.bits).trans hprox
  have sound := basefold_list_query_soundness_at F.bits (challengeFintype_card F)
    model a ha hs hf hn T hc
  constructor
  · obtain ⟨tr, hw, _⟩ := back (fun _ => [])
    have bound := (sound tr).1
    rw [hw] at bound
    rw [closeFinals, List.length_map, Finset.length_toList, listBound_of_proximity p hprox]
    exact bound
  intro _ finalOf
  obtain ⟨tr, hw, pass⟩ := back finalOf
  obtain ⟨_, count, dich⟩ := sound tr
  let bad := Finset.univ.filter fun coins =>
    tr.IsBadFold T (2 ^ p.finalVars)
      (levelThreshold p.wordVars p.logInvRate p.finalVars p.agreement) coins
  let passing := fun coins => Finset.univ.filter
    (fiberPasses a p.finalVars k p.numFibers hn T tr coins)
  let good := fun rs : List (F.E × F.E) =>
    if hr : rs.length = s + 1 then capped p.agreement (passing (coinsOf rs hr)) else ∅
  refine ⟨fun rs => decide (rs ∈ bad.image List.ofFn),
    fun rs q => decide (q ∈ (good rs).image Fin.val), ?_, ?_, ?_⟩
  · intro rs qs hlen hfin miss hacc
    have hr := hlen.trans hs.symm
    obtain ⟨htr, hpass⟩ := pass rs hr qs hfin hacc
    by_cases hbad : coinsOf rs hr ∈ bad
    · exact .inl (decide_eq_true (Finset.mem_image.mpr ⟨_, hbad, ofFn_coinsOf rs hr⟩))
    right
    rcases dich (coinsOf rs hr) hbad ((congrArg List.length htr).trans hfin) with ⟨P, hP, heq⟩ | hcap
    · rw [hw] at hP
      apply False.elim
      apply miss (polyToTrueFinal F p a T P)
        (List.mem_map.mpr ⟨P, Finset.mem_toList.mpr hP, rfl⟩)
      rw [polyToTrueFinal, dif_pos hr, ← htr]
      exact heq
    · change (passing (coinsOf rs hr)).card * 2 ^ 20 ≤ p.agreement * p.numFibers at hcap
      refine List.all_eq_true.mpr fun q hq => ?_
      obtain ⟨hlt, ok⟩ := hpass q hq
      apply decide_eq_true
      refine Finset.mem_image.mpr ⟨⟨q, hlt⟩, ?_, rfl⟩
      dsimp only [good]
      rw [dif_pos hr, capped, if_pos hcap]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩
  · rw [BinPcsShape.mcaNumAt, hprox, ← hs]
    have nd := tuples_nodup (coinPairs_nodup F.nodup_elems F.nodup_elems) (s + 1)
    exact le_trans (Nat.mul_le_mul_right _ (filter_image_le List.ofFn bad nd)) count
  · intro rs _
    rw [List.countP_eq_length_filter]
    refine le_trans (Nat.mul_le_mul_right _ (filter_image_le Fin.val (good rs) List.nodup_range)) ?_
    unfold good
    split
    · exact capped_le _ _
    · simp

end

/-- Pointwise coverage suffices. The representing member may vary with the draw.
Only compare well-sized tuples, which are the ones considered by the spine. -/
theorem of_member_cover (F : ChallengeField) (p : BinPcsShape)
    (accepts : List (F.E × F.E) → List F.E → List ℕ → Bool)
    (fs : List (List (F.E × F.E) → List F.E)) (ms : List (BinPcsMember F))
    (sound : CWYZ26_AffineBaseFoldSound F p accepts fs False)
    (bound : ms.length ≤ p.listBound)
    (cover : ∀ f ∈ fs, ∀ rs : List (F.E × F.E), rs.length = p.totalFolds →
      ∃ m ∈ ms, m.trueFinal rs = f rs) :
    CWYZ26_AffineBaseFoldSound F p accepts (ms.map BinPcsMember.trueFinal) False := by
  refine ⟨by simpa only [List.length_map] using bound, fun clear final => ?_⟩
  obtain ⟨bad, good, hit, count, fibers⟩ := sound.2 clear final
  refine ⟨bad, good, ?_, count, fibers⟩
  intro rs qs hr hl miss ok
  refine hit rs qs hr hl (fun f hf => ?_) ok
  obtain ⟨m, hm, eq⟩ := cover f hf rs hr
  rw [← eq]
  exact miss _ (List.mem_map.mpr ⟨m, hm, rfl⟩)

section Controls
variable (F : ChallengeField) (p : BinPcsShape) {s n k : ℕ}
  (a : ℕ → F.E) (hn : p.numFibers * 2 ^ k = pow2Mul (s + 1) n)
  (T : HalvingTower F.E n (s + 1)) (tr : AdaptiveProver F.E n (s + 1))

/-- Check the coefficients and queried fibers against one tree. This is a control
for the correspondence premise, with direct access to the tree. -/
noncomputable def checkTree (rs : List (F.E × F.E)) (fin : List F.E) (qs : List ℕ) : Bool :=
  decide (∃ hr : rs.length = s + 1,
    tr.finalCoeffs (coinsOf rs hr) = fin ∧
    ∀ q ∈ qs, ∃ hq : q < p.numFibers,
      fiberPasses a p.finalVars k p.numFibers hn T tr (coinsOf rs hr) ⟨q, hq⟩)

theorem checkTree_backed :
    TreeBacked F p a hn T tr.committedWord (checkTree F p a hn T tr) := by
  intro finalOf
  refine ⟨tr, rfl, ?_⟩
  intro rs hr qs _ ok
  unfold checkTree at ok
  obtain ⟨_, h⟩ := of_decide_eq_true ok
  exact h

theorem checkTree_rejects_out_of_range (rs : List (F.E × F.E)) (fin : List F.E) :
    checkTree F p a hn T tr rs fin [p.numFibers] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  unfold checkTree at ok
  obtain ⟨_, _, pass⟩ := of_decide_eq_true ok
  obtain ⟨hlt, _⟩ := pass _ List.mem_cons_self
  exact Nat.lt_irrefl _ hlt

end Controls

#assert_std_axioms cwyz26_affineBaseFoldSound_of_tower of_member_cover checkTree_backed
  checkTree_rejects_out_of_range

end DsigProximityBridge
