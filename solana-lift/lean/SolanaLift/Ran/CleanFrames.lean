-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Invoke
import SolanaLift.Vault.CleanTag

/-! # A recorded CPI leaves the clean vault's dispatch words alone

The SVM copy-back contract grants the callee's complete account writes,
including changes of owner and length. On the caller's heap only its
account-info array needs to be writable. -/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-- No promise about the token program's instruction or its effects is
needed to separate the account-info array from the dispatcher's words. -/
theorem recorded_frame {c : Course} (o : c.Older) (l : c.Clean) (h : c.Hashed)
    {n b k : UInt64} {g m : Sbpf.GuestMem} (F : Flat g) (few : n.toNat ≤ 4)
    (e : c.recorded [.ofNat ixAt, .ofNat infosAt, n, b, k] g = some (0, m)) :
    Vault.Clean.Tag.Same g m := by
  obtain ⟨_, s, ctx, s', ctx', cm, hv, rfl, went, rfl⟩ := c.recorded_some e
  obtain ⟨ci, M, keys, callee, cas, U, u, m', B⟩ := came_back o l (at_call o l h cm) went
  have regs : ∀ i : Nat, i < 5 → s.reg[i + 1]?.getD 0 =
      [UInt64.ofNat ixAt, .ofNat infosAt, n, b, k].getD i 0 := fun i hi => by
    rw [hv]; simp [argsOf, List.getD_eq_getElem?_getD, hi]
  have rg : ∀ q : Reg, s.getReg q = s.reg[q.val]?.getD 0 := fun q => by
    unfold Machine.getReg; rw [Vector.getElem?_eq_getElem q.isLt]; rfl
  have r2 : (s.getReg 2).toNat = infosAt := by
    rw [show s.getReg 2 = .ofNat infosAt from (rg 2).trans (regs 1 (by decide))]
    rfl
  have r3 : s.getReg 3 = n := (rg 3).trans (regs 2 (by decide))
  let V := after c U callee u
  let area (ca : CallerAccount) : Nat × Nat :=
    (hd c.table c.instr ca.indexInCaller,
     88 + max (claimed s.mem ca)
       (((V.accounts[idxOf c.instr ca.indexInCaller]?).map (fun v => v.data.size)).getD 0))
  let W := (infosAt, 56 * 4) :: cas.toList.map area
  have w : Wr W s.mem m' := by
    refine (B.back W ?_).1
    intro ca mem _
    obtain ⟨y, hy, _⟩ := B.given_ ca mem
    have sz : idxOf c.instr ca.indexInCaller < V.accounts.size := by
      unfold V after
      rw [as_many]
      exact (Array.getElem?_eq_some_iff.mp hy).1
    obtain ⟨v, hv⟩ : ∃ v, V.accounts[idxOf c.instr ca.indexInCaller]? = some v :=
      ⟨_, Array.getElem?_eq_getElem sz⟩
    have hm : area ca ∈ W :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem (by simpa using mem : ca ∈ cas.toList))
    have covered : Cov W (hd c.table c.instr ca.indexInCaller)
        (88 + max (claimed s.mem ca) v.data.size) := by
      refine ⟨area ca, hm, Nat.le_refl _, ?_⟩
      simp only [area, hv, Option.map_some, Option.getD_some] <;> exact Nat.le_refl _
    refine ⟨v, hv, .inl (covered.less (by omega) (by omega)),
      .inl (covered.less (by omega) (by omega)), .inl (covered.less (by omega) (by omega)),
      .inr ⟨?_, covered.less (by omega) (by omega)⟩⟩
    rw [r2, r3]
    exact ⟨_, List.mem_cons_self, Nat.le_refl _, by dsimp only; omega⟩
  rw [B.mem]
  apply Vault.Clean.Tag.kept F w.keeps
  intro p hp x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (by decide +kernel : ∀ q ∈ Vault.Clean.Tag.words,
      q + 8 ≤ infosAt ∨ infosAt + 56 * 4 ≤ q) p hp
  · obtain ⟨ca, _, rfl⟩ := List.mem_map.mp hx
    left
    exact Nat.le_trans (Vault.Clean.Tag.small p hp) (Nat.le_add_right _ _)

#assert_std_axioms recorded_frame
end SolanaLift.Ran
