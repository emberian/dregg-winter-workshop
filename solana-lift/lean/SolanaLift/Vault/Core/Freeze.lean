-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-! # An accepted freeze is the model's -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- **An accepted freeze is the model's**, in the slot the Clock account says. -/
theorem freeze_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (h : freezeF.on callsOn p = .ok q) {P : Port}
    (hP : Holds P (p.inp (lamports V)) (vw p.inp)) :
    ClockAt p.inp A1 ∧ ∃ P', Acts H Q N name (p.inp (dat A1)).toNat P [] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) := by
  unfold freezeF shape vaultIs mine sameX isClock at h
  places at h
  take_apart [] at h
  subst h
  have live : P.v.frozen = false := hP.live (by unfold vw; places; exact Eq.symm ‹UInt64.ofNat 0 = p.inp 13›)
  have late : ((p.inp 35 + p.inp 33) + p.inp 34).toNat < (p.inp 3416).toNat := by assumption
  refine ⟨clockAt (by assumption) (by assumption) (by assumption) (by assumption), ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩,
    .rest P [] _ (.windOut P.v live ?_) rfl rfl rfl, hP.freeze ?_ ?_ fun i h1 hi => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := hP.bounds
    have e1 := hP.settled; have e2 := hP.lease; have e3 := hP.wind; have e4 := hP.early
    unfold vw at e1 e2 e3 e4 b2 b3
    places at e1 e2 e3 e4 b2 b3 ⊢
    rw [UInt64.toNat_add, UInt64.toNat_add] at late
    omega
  · places; far []
  · unfold vw; places; far []; rfl
  · unfold vw; places at hi ⊢; far []

#assert_std_axioms freeze_acts

end SolanaLift.Vault.Core
