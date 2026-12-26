-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.PqQuorumWalletBook
import PanZk.Zkvm.MlDsaBook.Rules

/-!
# The release bits of a committed list of guardians

Each pair of blocks has one bit in memory. A set bit comes with a release for the
guardian that the pair encodes. The digest, starting at zero, identifies the list
with the policy's list. Its order supplies the indices for `releasedAt`.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (GuardianRec Release)
open PanZk.Bushel.GuardedWallet (Policy GuardianFits releaseOk releasedAt)
open PanZk.Bushel.PqQuorumWallet (guardianBlocks pq)

set_option autoImplicit false

inductive GuardRows (mem : Heap) (lane : Word) : Word → List Dg → Prop where
  | nil {r} : GuardRows mem lane r []
  | cons {r a b bs}
      (bit : (mem r).1 = 0#64 ∨ ((mem r).1 = 1#64 ∧
        ∀ g : GuardianRec, GuardianFits g → guardianBlocks g = [a, b] →
          ∃ rel : Release, releaseOk pq.H g lane.toNat rel = true))
      (tail : GuardRows mem lane (r + 1#64) bs) : GuardRows mem lane r (a :: b :: bs)

def guardC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs _ =>
  ∃ bs, ChainIn H Q (dgAt cs 0) bs ∧ chainFrom H (dgAt cs 0) bs = dgAt cs 4 ∧
    GuardRows mem (cs.getD 8 0#64) (cs.getD 9 0#64) bs

variable {mem : Heap} {r lane : Word}

private theorem guardRows_releases {gs : List GuardianRec}
    (fit : ∀ g ∈ gs, GuardianFits g) (rows : GuardRows mem lane r (gs.flatMap guardianBlocks)) :
    ∃ rels : List (Nat × Release), ∀ i g, gs[i]? = some g →
      (mem (r + w64 i)).1 =
        if rels.any (fun t => t.1 == i && releaseOk pq.H g lane.toNat t.2) then 1#64 else 0#64 := by
  induction gs generalizing r with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    simp only [List.flatMap_cons, guardianBlocks, List.cons_append, List.nil_append] at rows
    cases rows with
    | cons bit tail =>
      obtain ⟨rels, hrels⟩ := ih (fun x hx => fit x (List.mem_cons_of_mem _ hx)) tail
      let shifted := rels.map (fun t => (t.1 + 1, t.2))
      have skip : ∀ x : GuardianRec,
          shifted.any (fun t => t.1 == 0 && releaseOk pq.H x lane.toNat t.2) = false := by
        intro x
        simp [shifted, List.any_eq_true, Bool.eq_false_iff]
      have rest : ∀ i x, gs[i]? = some x →
          (mem (r + w64 (i+1))).1 =
            if shifted.any (fun t => t.1 == i+1 && releaseOk pq.H x lane.toNat t.2) then 1#64 else 0#64 := by
        intro i x hx
        have addr : r + w64 (i + 1) = r + 1#64 + w64 i := by
          rw [Nat.add_comm i 1, MlDsaBook.w64_add, ← BitVec.add_assoc]
          rfl
        have matchAt : shifted.any (fun t => t.1 == i+1 && releaseOk pq.H x lane.toNat t.2) =
            rels.any (fun t => t.1 == i && releaseOk pq.H x lane.toNat t.2) := by
          apply Bool.eq_iff_iff.mpr
          simp [shifted, List.any_eq_true, List.mem_map]
        rw [addr, matchAt]
        exact hrels i x hx
      rcases bit with off | ⟨on, proof⟩
      · refine ⟨shifted, ?_⟩
        rintro (_ | i) x hx
        · simp [skip, w64, off]
        · exact rest i x (by simpa using hx)
      · obtain ⟨rel, ok⟩ := proof g (fit g List.mem_cons_self) rfl
        refine ⟨(0, rel) :: shifted, ?_⟩
        rintro (_ | i) x hx
        · have ex : g = x := by simpa using hx
          subst x
          simp [ok, w64, on]
        · have hne : (0 == i + 1) = false := by simp
          rw [List.any_cons]
          simp only [hne, Bool.false_and, Bool.false_or]
          exact rest i x (by simpa using hx)

/-- The bits read by the formula are exactly the result of checking one list of
releases against the policy. No call is needed for an empty guardian list. -/
theorem guard_sound {H : Comp} {Q : Asked} {P : Policy} {g : Dg} {n : Word}
    (nb : ¬ Broken H Q) (hfit : P.Fits 32)
    (hq : ChainIn H Q Dg.zero (P.guardians.flatMap guardianBlocks))
    (hg : g = chain H (P.guardians.flatMap guardianBlocks))
    (hz : n = 0#64 → g = Dg.zero)
    (hcall : n ≠ 0#64 → ∃ p ret, guardC H Q mem p n (Dg.zero.words ++ (g.words ++ [lane,r])) ret) :
    ∃ rels, ∀ i, i < P.guardians.length →
      (mem (r + w64 i)).1 = if releasedAt pq P lane.toNat rels i then 1#64 else 0#64 := by
  have rows : GuardRows mem lane r (P.guardians.flatMap guardianBlocks) := by
    by_cases h : n = 0#64
    · have hempty := chain_eq (m := []) nb hq trivial (hg.symm.trans (hz h))
      rw [hempty]
      exact .nil
    · obtain ⟨_, _, bs, qb, eb, rows⟩ := hcall h
      have eq : bs = P.guardians.flatMap guardianBlocks :=
        chain_eq nb qb hq ((show chain H bs = g from eb).trans hg)
      rw [← eq]
      exact rows
  obtain ⟨rels, hrels⟩ := guardRows_releases hfit.1.2 rows
  refine ⟨rels, fun i hi => ?_⟩
  have there := List.getElem?_eq_getElem hi
  rw [releasedAt, there]
  exact hrels i _ there

#assert_std_axioms guard_sound

end PanZk.Zkvm.WalletBook
