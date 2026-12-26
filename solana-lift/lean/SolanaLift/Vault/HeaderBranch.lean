-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettledKept
import Dsig.Tooth

/-!
# The header premise of a settlement

The settlement with a check has eight accounts. A nonzero word of the
vault's execution identity also excludes the certificate-only case. The
only remaining branch, seven accounts and a zero identity, still needs an
opening of the certified header to exits.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {K : List UInt8 → Nat → UInt64} {g : GuestMem} {c D : Nat} {A : Nat → Nat}

/-- The nonzero word must actually be present in the four-word identity.
A failed read is not evidence of a nonzero identity. -/
theorem headerSays_of_checked
    (checked : c = 8 ∨ ∃ j, j < 4 ∧ ∃ x, dw g (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0) :
    HeaderSays K g c A D := by
  intro seven zero
  rcases checked with eight | ⟨j, hj, x, read, nonzero⟩
  · omega
  · exact absurd (Option.some.inj (read.symm.trans (zero j hj))) nonzero

/-- The books follow from the run and the check, without any promise
about who signed the header or what exits they certified. -/
theorem settle_kept_of_checked {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K)
    {H : Comp} {N : Native Unit} {vault : Dg} {Q : Asked} {Tx : Acc → Prop}
    (told : ∀ x, Tx x → ∃ es, Telling K x.g x.a es) :
    KeptWhen (fun g c A _ _ => c = 8 ∨
      ∃ j, j < 4 ∧ ∃ x, dw g (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0)
      H N vault S Tx K Q 1 settle := by
  intro g0 g g' c D l n A L B r st nz chk checked
  exact settle_kept T Y hK told B r st nz chk (headerSays_of_checked checked)

/-- A successful checked settlement actually has the eighth account.
The program checks its owner and tag. The history of that account therefore
supplies the batch of exits without a header-opening assumption. -/
theorem settle_checked_source {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K)
    {Q : Asked} {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (st : Setting S Q g g' c A D l 1)
    (history : ∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) →
      (Acc.mk g (A i)).w 0 = some checkTag → CheckLife S g (A i))
    (checked : c = 8 ∨ ∃ j, j < 4 ∧ ∃ x, dw g (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0) :
    c = 8 ∧ ∃ es, Telling K g (A 7) es := by
  obtain ⟨Ks, who, o, ε, -, -, -, says, -, lt, -, eb, ex, e0, H', log, evs, -⟩ := settle_ran T Y B r
  rcases says with ⟨rfl, rfl, says⟩ | ⟨rfl, rfl, says⟩
  · rcases checked with bad | ⟨j, hj, x, read, ne⟩
    · cases bad
    simp only [says7, Bool.and_eq_true] at says
    obtain ⟨⟨⟨says, nl⟩, -⟩, -⟩ := says
    have R := ran_of B st lt says eb ex e0 H' log evs
    have w1 : who 1 = 1 := by
      simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at says
      exact says.1.1.1.1.1.1.1.2
    have p1 := placeIn (Ks := K7) (who := who) B e0 eb (j := 1) (by decide) (by decide) w1
    obtain ⟨z0, z1, z2, z3⟩ := or_none (R.eq nl)
    have old := p1.old st.whole B (o := aData + (vExecution + 8 * j))
      (by have : vExecution = 578 := rfl; have : aData = 88 := rfl; omega)
    exfalso
    apply ne
    refine (Option.some.inj (read.symm.trans old)).trans ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact z0
    · exact z1
    · exact z2
    · exact z3
  · simp only [says8, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says
    obtain ⟨_, _, _, rt, _⟩ := says
    simp only [rootIs, Bool.and_eq_true] at rt
    obtain ⟨own, tag⟩ := named_ok st.whole B H' e0 eb (by decide) rt.1.1.1.1.1.1
    exact ⟨rfl, check_told T hK (history 7 (by decide) own tag)⟩

/-- A certificate without a ledger still has to commit to an actual batch. -/
theorem headerSays_certificate
    (zero : ∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some 0) :
    HeaderSays K g 7 A D ↔ ∃ es, HeaderOf K g (A 1) D es :=
  ⟨fun word => word rfl zero, fun batch _ _ => batch⟩

/-- Erasing the exit total refutes the certificate-only premise. -/
#tooth tooth_header_without_total :
    (∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some 0) →
    wd g (D + hTotal) = none → ¬ HeaderSays K g 7 A D := by
  intro zero missing word
  obtain ⟨_, header⟩ := (headerSays_certificate zero).mp word
  obtain ⟨_, read, _⟩ := header.total
  rw [missing] at read
  cases read

#assert_std_axioms headerSays_of_checked settle_kept_of_checked settle_checked_source
  headerSays_certificate tooth_header_without_total

end SolanaLift.Vault.Settle
