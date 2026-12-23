-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-! # An accepted reclaim is the model's -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- **An accepted reclaim is the model's**: an entry no batch took goes to whom it names, and once. -/
theorem reclaim_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (after : 4697 ≤ k) (h : reclaimF.on callsOn p = .ok q) {P : Port}
    {clock : Nat} (since : Since H Q N name clock P) (hP : Holds P (p.inp (lamports V)) (vw p.inp)) (now : Nat) :
    ∃ n P', Acts H Q N name now P [(dgF p.inp (key A1), n)] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) ∧
      q.inp (lamports A1) = p.inp (lamports A1) + .ofNat n := by
  unfold reclaimF pay shape vaultIs mine sameX at h
  places at h
  take_apart [] at h
  subst h
  have froz : P.v.frozen = true := hP.ended (by unfold vw; places; exact Eq.symm ‹UInt64.ofNat 1 = p.inp 13›)
  have at_ : ∀ j, v (ent (p.inp (k + 2)).toNat + j) = 76 + 16 * ((p.inp (k + 2)).toNat % 128) + j := fun j => by unfold ent; places; omega
  have lo : (p.inp 37).toNat ≤ (p.inp (k + 2)).toNat := by assumption
  have hi : (p.inp (k + 2)).toNat < (p.inp 36).toNat := by assumption
  have a24 := hP.made; have a25 := hP.inbox; have a3 := hP.held
  unfold vw at a24 a25 a3
  places at a24 a25 a3
  have lt : (p.inp (k + 2)).toNat < P.v.deposits.length := by omega
  obtain ⟨⟨to, m⟩, is⟩ : ∃ e, P.v.deposits[(p.inp (k + 2)).toNat]? = some e := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨t, ts⟩ : ∃ t, P.sent[(p.inp (k + 2)).toNat]? = some t := ⟨_, List.getElem?_eq_getElem (by rw [(since_timed since).all]; exact lt)⟩
  have E := hP.waits _ to m t (by omega) is ts
  have e12 := E.amount; have e15 := E.due; have eb := E.back
  unfold vw at e12 e15
  rw [at_] at e12 e15
  have some_ : UInt64.ofNat 1 = p.inp (76 + 16 * ((p.inp (k + 2)).toNat % 128) + 15) := by assumption
  have fresh_ : (p.inp (k + 2)).toNat ∉ P.v.reclaimed := fun h => by
    rw [ite_eq_left h, ← some_] at e15; exact absurd e15 (by decide)
  have rich : (p.inp (76 + 16 * ((p.inp (k + 2)).toNat % 128) + 12)).toNat ≤ (p.inp 15).toNat := by assumption
  have who : dgF p.inp (key A1) = to := by
    rw [← eb]
    refine dgF_congr fun j hj => ?_
    unfold vw; rw [Nat.add_assoc, at_]; places
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.add_assoc, Nat.add_zero] at * <;> assumption
  refine ⟨m, _, .rest P [(_, m)] _ (.reclaim P.v _ _ m froz (by omega) (by rw [who]; exact is) fresh_ (by omega)) rfl rfl rfl,
    hP.reclaim (a := p.inp (76 + 16 * ((p.inp (k + 2)).toNat % 128) + 12)) (by omega) is e12 (by omega) ?_ ?_ ?_ fun j hj a b c => ?_, ?_⟩
  · places; far []
  · unfold vw; places; far []
  · unfold vw; rw [at_]; far []; rfl
  · unfold vw; unfold ent queue at c; places; far []
  · places; far []; rw [← e12, UInt64.ofNat_toNat]

#assert_std_axioms reclaim_acts

end SolanaLift.Vault.Core
