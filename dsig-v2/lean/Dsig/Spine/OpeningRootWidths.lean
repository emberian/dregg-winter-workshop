-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningVerifierBound

/-!
# Widths of the roots authenticated by an accepted opening

Use the verifier's successful Merkle checks. In particular the enclosing
root is separate from the decoded proof and needs its own width argument.
-/
namespace Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningFs.Query.Schedule Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtractHonest Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem root_width (o : Output) (db : Nat) (hdb : db ≤ 48) (p : S → S)
    (tree h : Nat) (leaves : List (Nat × Bytes)) (sibs : List Bytes)
    (hl : ∀ nd ∈ leaves, nd.2.length = db) (hs : ∀ sb ∈ sibs, sb.length = db)
    (rt : Bytes)
    (eq : @rootFromOpening (Permutation.of p) (.turboShake db) tree h leaves sibs = some rt) :
    rt.length = db := by
  cases leaves with
  | nil => simp [rootFromOpening] at eq
  | cons a l =>
    obtain ⟨q,d⟩ := a
    by_cases pos : 0 < h
    · obtain ⟨_,_,path⟩ := rootFromOpeningStrat_run p p tree h db hdb _ _ hl hs (fun _ => .done o)
      obtain ⟨f,_,eh,lens,_⟩ := path pos rt eq q d List.mem_cons_self
      rw [← eh]
      exact lens h (Nat.le_refl h)
    · have hz : h = 0 := by omega
      unfold rootFromOpening at eq
      split at eq; · contradiction
      split at eq
      · rw [← Option.some.inj eq]
        exact hl _ List.mem_cons_self
      · contradiction

private theorem siblings (r : Row) (o : Output) (hw : WellFormed r o) (s : Nat) :
    ∀ sb ∈ (o.pf.openings.getD s default).sibs, sb.length = r.target.digestBytes := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : s < o.pf.openings.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact hw.2 _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    intro sb hsb
    cases hsb

private theorem later_width (r : Row) (o : Output) (hw : WellFormed r o) (p : S → S)
    (hdb : r.target.digestBytes ≤ 48) :
    ∀ (ks : List Nat) (s h : Nat) (st : List (List Nat × List E)), st.length = ks.length →
      @merkleGo (Permutation.of p) (.turboShake r.target.digestBytes) o.pf ks s h st = .ok () →
      ∀ j, s ≤ j → j < s + ks.length →
        (o.pf.roots.getD (j-1) []).length = r.target.digestBytes
  | [], _, _, _, _, _, _, _, lt => by simp at lt; omega
  | _ :: _, _, _, [], len, _, _, _, _ => by simp at len
  | k :: ks, s, h, (qs,fs)::st, len, ok, j, lo, hi => by
    simp only [merkleGo] at ok
    split at ok
    · contradiction
    rename_i he
    rw [List.length_cons] at hi
    by_cases here : j = s
    · subst j
      let db := r.target.digestBytes
      let leaves := (qs.zip (chunks (2 ^ k) fs)).map fun (q,f) =>
        (q, @hashLeafExt (Permutation.of p) (.turboShake db) s q f)
      apply root_width o db hdb p s (h-k) leaves _ _ (siblings r o hw s)
      · simpa using he
      · intro nd hnd
        obtain ⟨⟨q,f⟩,_,rfl⟩ := List.mem_map.mp hnd
        show (spongeWith p _ 0x1A db).length = db
        rw [spongeWith_eq p _ 0x1A db (by unfold db; omega), List.length_take, length_output]
        unfold db
        omega
    · exact later_width r o hw p hdb ks (s+1) _ st (by simpa using len) ok j (by omega) (by omega)

/-- Stage zero and every in-range later stage have the original target
digest width. This needs neither a shape assumption on the row nor a
restriction on the strategy. -/
theorem accepts_roots_length (r : Row) (o : Output) (p : S → S)
    (hw : WellFormed r o) (acc : Accepts p r o) :
    o.root.length = r.target.digestBytes ∧
      ∀ s, 0 < s → s < r.folds.length →
        (o.pf.roots.getD (s-1) []).length = r.target.digestBytes := by
  letI := Permutation.of p
  let db := r.target.digestBytes
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  have h := (verifyBound_ok_iff (.turboShake db) r o.root o.claims o.pf (stmtTranscript r o)).mp acc
  obtain ⟨_,_,_,_,_,_,_,ok⟩ := h
  unfold queryPhase at ok
  dsimp only at ok
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  rename_i st lastQ lastFolds rebuild
  split at ok; · contradiction
  rename_i root
  split at ok; · contradiction
  rename_i later
  constructor
  · simp only [bne_iff_ne] at root
    have root := Decidable.byContradiction root
    refine root_width o db hdb p 0 _ _ _ ?_ ?_ o.root root
    · intro nd hnd
      obtain ⟨⟨q,f⟩,_,rfl⟩ := List.mem_map.mp hnd
      show (spongeWith p _ 0x1A db).length = db
      rw [spongeWith_eq p _ 0x1A db (by omega), List.length_take, length_output]
      omega
    · cases ho : o.pf.openings with
      | nil => intro sb hsb; cases hsb
      | cons op ops => exact hw.2 op (by rw [ho]; exact List.mem_cons_self)
  · obtain ⟨len,_⟩ := rebuildGo_stages_bound _ _ _ _ _ _ _ _ st lastQ lastFolds rebuild
    intro j hj lt
    exact later_width r o hw p hdb r.folds.tail 1 _ st len later j hj
      (by rw [List.length_tail]; omega)

#assert_std_axioms accepts_roots_length
end Dsig.Spine.OpeningFs.Query.Unrecovered
