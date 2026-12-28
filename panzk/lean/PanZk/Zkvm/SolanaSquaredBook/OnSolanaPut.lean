-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsTree
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept

/-!
# One flagged put in the custody book

The record pointer addresses the same six digests that the sponge must
absorb. The old record and the sibling paths are private. A new entry
uses its own record as the dummy old record and puts over zero. The
entry returns the new root and the place for the surrounding order check.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- The span already has its own climb at 16. -/
def placeIds : PlaceIds := ⟨16#64, 19#64, 20#64, 21#64⟩

def hashRecord (p : W .u64) : SemM (DW × DW × DW) := do
  let (k, a, b, c, d, e) ← readVk p
  let zero ← constW 0#64
  let place ← hashD ⟨zero, zero, zero, zero⟩ k
  let leaf ← chainM place [a, b, c, d, e]
  pure (k, place, leaf)

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem hashRecord_bwp (hs : IsComp H Q sponge) {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (hashRecord p) (fun o n' _ =>
      n ≤ n' ∧ (o.1.Lt n' ∧ o.2.1.Lt n' ∧ o.2.2.Lt n') ∧
      o.1.v V = recAt mem (V p.id) ∧ o.2.1.v V = H Dg.zero (o.1.v V) ∧
      o.2.2.v V = chain H (vkRecordAt mem (V p.id)) ∧ ChainIn H Q Dg.zero (vkRecordAt mem (V p.id))) := by
  unfold hashRecord
  refine SemBWP.step (readVk_bwp hp) ?_
  intro ⟨k, a, b, c, d, e⟩ _ _ _ ⟨_, ⟨hk, ha, hb, hc, hd, he⟩, read⟩
  dsimp only at *
  bstep z hz
  bfrag hashD_bwp hs (by dlt) (by dlt) with place h
  bfrag chainM_bwp hs _ (by dlt) (by dall) with leaf hl
  have zero : DW.v V ⟨z, z, z, z⟩ = Dg.zero := by simp only [DW.v, hz]; rfl
  rw [zero] at h
  simp only [List.map_cons, List.map_nil, h.1] at hl
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt⟩, ?_, h.1, ?_, ?_⟩
  · exact (List.cons.inj read).1
  · rw [← read]; exact hl.1
  · rw [← read]; exact ⟨h.2, hl.2⟩

/-- One step of the loop. The caller passes the flag extracted from the
packed flag words. The test against two rules out every non-bit value. -/
def putEntry (p old sib flag : W .u64) (root : DW) : SemM (DW × DW) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let two ← constW 2#64
  requireLtW flag two
  let fresh ← bit0W flag
  let prior ← muxW fresh p old
  let (key, place, value) ← hashRecord p
  let (was, _, previous) ← hashRecord prior
  sameD was key
  let before ← muxD fresh z previous
  let absent ← eqDM before z
  requireEqW fresh absent
  let same ← eqDM before value
  let different ← ~w same
  requireW different
  let after ← placeMAt placeIds.tree sib place before value root
  pure (after, place)

/-- A fragment establishes the unconsed put, including the old leaf
condition, the flag, a real change and the link to the new root. -/
def Step (H : Comp) (Q : Asked) (root next place : Dg) (flag : Word) (rs : List Dg) : Prop :=
  flag.toNat < 2 ∧ place = H Dg.zero (rs.headD Dg.zero) ∧
    FlagPuts H Q root [⟨flag.getLsbD 0, rs⟩] next

set_option maxHeartbeats 1000000 in
theorem putEntry_bwp {book : SemBook} {K : BookContracts book}
    (hs : IsComp H Q sponge) (ids : PlaceContracts H Q placeIds K)
    {p old sib flag : W .u64} {root : DW} (hp : p.id < n) (ho : old.id < n)
    (hsib : sib.id < n) (hf : flag.id < n) (hr : root.Lt n) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es (putEntry p old sib flag root) (fun o n' _ =>
      n ≤ n' ∧ (o.1.Lt n' ∧ o.2.Lt n') ∧
        Step H Q (root.v V) (o.1.v V) (o.2.v V) (V flag.id) (vkRecordAt mem (V p.id))) := by
  unfold putEntry
  bstep zero hz
  bstep two ht
  bstep check lt
  bstep fresh hfresh
  bstep prior hprior
  refine SemBWP.step (hashRecord_bwp hs (by wlt)) ?_
  intro ⟨key, place, value⟩ _ _ _ ⟨_, ⟨hk, hp', hv⟩, keyEq, addr, digest, hashed⟩
  dsimp only at *
  refine SemBWP.step (hashRecord_bwp hs (by wlt)) ?_
  intro ⟨was, _, previous⟩ _ _ _ ⟨_, ⟨hw, _, hprev⟩, wasEq, _, prevEq, seen⟩
  dsimp only at *
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, equal⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with before hb
  bfrag eqDM_bwp (by dlt) (by dlt) with absent ha
  bstep checkFlag correct
  bfrag eqDM_bwp (by dlt) (by dlt) with same sameEq
  bstep different negated
  bstep checkChange changed
  refine SemBWP.step (placeMAt_bwp (key := key) ids.tree (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (fun _ => addr)) ?_
  intro after _ _ _ ⟨_, _, put⟩
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, hz]; rfl
  rw [ht] at lt
  rw [hfresh, ha, z] at correct
  have bit := congrArg (fun w : Word => w.getLsbD 0) correct
  simp only [maskOf_getLsbD_zero] at bit
  rw [negated, sameEq, maskOf_not_eq, maskOf_getLsbD_zero] at changed
  have diff : before.v V ≠ value.v V := by simpa using changed
  have step := put rfl
  rw [digest] at step diff
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, lt, ?_, ?_⟩
  · rw [addr, keyEq]; rfl
  · refine .cons (key.v V) (before.v V) ?_ rfl hashed ?_ ?_ diff step (.nil _)
    · rw [keyEq]; rfl
    · rw [hb, z]
      split
      · exact .inl rfl
      · right
        rw [prevEq]
        apply val_of _ (by simp [vkRecordAt]) seen
        rw [← equal rfl, wasEq]
        rfl
    · change (V flag.id).getLsbD 0 = true ↔ _
      rw [bit, decide_eq_true_eq]

#assert_std_axioms hashRecord_bwp putEntry_bwp

end PanZk.Zkvm.SolanaSquared.Book.Keep
