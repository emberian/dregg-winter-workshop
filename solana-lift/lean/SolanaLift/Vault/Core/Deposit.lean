-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-! # An accepted deposit is the model's -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- **An accepted deposit is the model's**: the lamports it names came into the account and were counted by nobody. -/
theorem deposit_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 28) (after : 4702 ≤ k) (h : depositF.on callsOn p = .ok q) {P : Port}
    {clock : Nat} (since : Since H Q N name clock P) (hP : Holds P (p.inp (lamports V)) (vw p.inp)) (on : clock ≤ (p.inp (dat A1)).toNat) :
    ClockAt p.inp A1 ∧ ∃ P', Acts H Q N name (p.inp (dat A1)).toNat P [] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) := by
  unfold depositF at h
  simp only [on_append] at h
  obtain ⟨r, h1, s, h2, h⟩ := h
  unfold depositChecks shape vaultIs mine sameX isClock at h1
  places at h1
  take_apart [] at h1
  subst h1
  unfold depositDigest at h2
  places at h2
  take_apart [] at h2
  obtain ⟨m, hm⟩ : ∃ m, 76 + 16 * ((p.inp 36).toNat % 128) = m := ⟨_, rfl⟩
  have hm' : 76 ≤ m ∧ m + 16 ≤ 2124 := by omega
  rw [hm] at h2
  subst h2
  unfold depositWrites at h
  places at h
  take_apart [] at h
  subst h
  have live : P.v.frozen = false := hP.live (by unfold vw; places; exact Eq.symm ‹UInt64.ofNat 0 = p.inp 13›)
  have kept := reached_kept (port_reached since)
  refine ⟨clockAt (by assumption) (by assumption) (by assumption) (by assumption), _, .send P (dgF p.inp (k + 7)) (p.inp (k + 2)).toNat live, ?_⟩
  rw [counts_now since hP.gap on]
  have e24 : vw p.inp 24 = p.inp 36 := rfl
  have em : 12 + ent (p.inp 36).toNat = m := by unfold ent queue; omega
  have at_ : ∀ i, v (ent (p.inp 36).toNat + i) = m + i := fun i => by places; omega
  refine hP.deposit (since_timed since).all kept.inbox (by rw [(kept.live live).1]; simp) (n := p.inp (k + 2)) (t := p.inp 3416) (L' := _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun i hi a b c' d => ?_
  · places; far []
  · exact ‹_ < (UInt64.ofNat queue).toNat›
  · exact ‹(p.inp (k + 2)).toNat ≤ _›
  · exact ‹(p.inp (k + 2)).toNat < (UInt64.ofNat (2 ^ 60)).toNat›
  · exact ‹(p.inp 36).toNat < (UInt64.ofNat (2 ^ 62)).toNat›
  · exact ‹(p.inp 38 + p.inp (k + 2)).toNat < _›
  all_goals (try rw [e24])
  · unfold vw; places; far []
  · unfold vw; places; far []; rfl
  · unfold vw; places; far []
  · refine dgF_congr fun j hj => ?_
    unfold vw; rw [Nat.add_assoc, at_]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> far [Nat.reduceAdd, Nat.add_assoc]
  · unfold vw; rw [at_]; far []
  · unfold vw; rw [at_]; far []
  · unfold vw; rw [at_]; places; far []
  · unfold vw; rw [at_]; far []; rfl
  · rw [e24] at d; unfold vw; unfold ent queue at d; places; far []

#assert_std_axioms deposit_acts

end SolanaLift.Vault.Core
