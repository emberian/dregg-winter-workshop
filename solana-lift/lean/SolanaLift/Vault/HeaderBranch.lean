-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettledKept
import SolanaLift.Vault.OpenKept
import Dsig.Tooth

/-!
# Proof-only settlement and opening invariants

Every accepted `OPEN` writes a nonzero execution identity (`vExecution ≠ 0`) and a nonzero wind
window (`vWindSlots ≠ 0`). Every accepted `SETTLE` takes eight accounts (`c = 8`), uses the eighth
account as a checked proof (`Telling`), and—for committee or staker vaults—requires a nonzero
execution identity (`vExecution ≠ 0`). The seven-account unproved committee-word settlement branch
is retired, so no header-opening assumption (`HeaderSays` / `Words.certified`) enters any theorem.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {K : List UInt8 → Nat → UInt64} {g : GuestMem} {c D : Nat} {A : Nat → Nat}

/-- Every accepted settlement has eight accounts. -/
theorem settle_requires_eight {S : Runtime} (T : Tidy' S) (Y : SystemDoes S)
    {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g') :
    c = 8 :=
  settle_count T Y B r

/-- Every accepted settlement has the eighth account and checks its owner and tag.
The history of that account supplies the batch of exits unconditionally, without any
header-opening or honest-certifier assumption. -/
theorem settle_checked_source {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K)
    {Q : Asked} {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (st : Setting S Q g g' c A D l 1)
    (history : ∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) →
      (Acc.mk g (A i)).w 0 = some checkTag → CheckLife S g (A i)) :
    c = 8 ∧ ∃ es, Telling K g (A 7) es := by
  obtain ⟨who, o, ε, -, -, -, rfl, says, -, -, -, eb, -, e0, H', -, -, -⟩ := settle_ran T Y B r
  simp only [says8, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says
  obtain ⟨_, _, _, rt, _⟩ := says
  simp only [rootIs, Bool.and_eq_true] at rt
  obtain ⟨own, tag⟩ := named_ok st.whole B H' e0 eb (by decide) rt.1.1.1.1.1.1
  exact ⟨rfl, check_told T hK (history 7 (by decide) own tag)⟩

/-- Every accepted settlement on a non-entries-alone vault has a nonzero execution identity. -/
theorem settle_requires_execution {S : Runtime} (T : Tidy' S) (Y : SystemDoes S)
    {Q : Asked} {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (st : Setting S Q g g' c A D l 1)
    {b : UInt64} (entries : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some b) (notEntries : b ≠ 1) :
    ∃ j, j < 4 ∧ ∃ x, dw g (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0 := by
  obtain ⟨who, o, ε, -, -, -, rfl, says, -, -, -, eb, -, e0, H', -, -, -⟩ := settle_ran T Y B r
  simp only [says8, hasLedger, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at says
  obtain ⟨⟨⟨-, hl⟩, -⟩, _, _, _, s8⟩ := says
  have w1 : who 1 = 1 := by
    simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at s8
    exact s8.1.1.1.1.1.1.1.2
  have p1 := placeIn (Ks := K8) (who := who) B e0 eb (j := 1) (by decide) (by decide) w1
  rcases hl with ent | nz
  · exfalso
    have f := H'.fact (of_decide_eq_true ent)
    simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] at f
    have v : (V.old .b1 2 (aData + vEntries)).val ε = b := by
      show (ε.g0.load .b1 (.ofNat (ε.base 2 + (aData + vEntries)))).getD 0 = b
      rw [p1.start, p1.base, show g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some b from entries]; rfl
    rw [v] at f
    exact notEntries f
  · have f := H'.fact (of_decide_eq_true nz)
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at f
    have old : ∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some ((was 2 (vExecution + 8 * j)).val ε) := fun j hj =>
      p1.old st.whole B (o := aData + (vExecution + 8 * j)) (by have : vExecution = 578 := rfl; have : aData = 88 := rfl; omega)
    exact Classical.byContradiction fun none_ => f <| by
      have z : ∀ j, j < 4 → (was 2 (vExecution + 8 * j)).val ε = 0 := fun j hj =>
        Classical.byContradiction fun h => none_ ⟨j, hj, _, old j hj, h⟩
      show ((was 2 (vExecution + 8 * 0)).val ε ||| (was 2 (vExecution + 8 * 1)).val ε) ||| ((was 2 (vExecution + 8 * 2)).val ε ||| (was 2 (vExecution + 8 * 3)).val ε) = 0
      rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide)]
      rfl

/-- No stranger can open a vault with a zero execution identity or a zero wind window. -/
theorem open_requires_execution {S : Runtime} (T : Tidy' S) (Y : SystemDoes S)
    {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (W : Whole g D l)
    (r : Life.open_.eval S statements (n + 1) 1 g = .ok g') :
    (∃ j, j < 4 ∧ ∃ x, dw g' (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0) ∧
    (∃ w, dw g' (A 1) vWindSlots = some w ∧ w ≠ 0) :=
  open_has_execution T Y B W r

/-- A seven-account settlement is always refused. -/
#tooth tooth_settle_rejects_seven :
    ∀ {S : Runtime}, Tidy' S → SystemDoes S → ∀ {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat},
      Began g0 g 7 A L D l → settle.eval S statements (n + 1) 1 g ≠ .ok g' := by
  intro S T Y g0 g' l n L B r
  exact absurd (settle_requires_eight T Y B r) (by decide)

/-- A non-entries vault with a zero execution identity can never settle. -/
#tooth tooth_settle_rejects_zero_execution :
    ∀ {S : Runtime}, Tidy' S → SystemDoes S → ∀ {Q : Asked} {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat},
      Began g0 g c A L D l → Setting S Q g g' c A D l 1 →
      g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 0 →
      (∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some 0) →
      settle.eval S statements (n + 1) 1 g ≠ .ok g' := by
  intro S T Y Q g0 g' l n L B st ent zero r
  obtain ⟨j, hj, x, read, ne⟩ := settle_requires_execution T Y B r st ent (by decide)
  exact ne (Option.some.inj (read.symm.trans (zero j hj)))

/-- `OPEN` never leaves a vault with an all-zero execution identity. -/
#tooth tooth_open_rejects_zero_execution :
    ∀ {S : Runtime}, Tidy' S → SystemDoes S → ∀ {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat},
      Began g0 g c A L D l → Whole g D l →
      (∀ j, j < 4 → dw g' (A 1) (vExecution + 8 * j) = some 0) →
      Life.open_.eval S statements (n + 1) 1 g ≠ .ok g' := by
  intro S T Y g0 g' l n L B W zero r
  obtain ⟨⟨j, hj, x, read, ne⟩, _⟩ := open_requires_execution T Y B W r
  exact ne (Option.some.inj (read.symm.trans (zero j hj)))

/-- `OPEN` never leaves a vault with a zero wind window. -/
#tooth tooth_open_rejects_zero_wind :
    ∀ {S : Runtime}, Tidy' S → SystemDoes S → ∀ {g0 g' : GuestMem} {l n : Nat} {L : Nat → Nat},
      Began g0 g c A L D l → Whole g D l →
      dw g' (A 1) vWindSlots = some 0 →
      Life.open_.eval S statements (n + 1) 1 g ≠ .ok g' := by
  intro S T Y g0 g' l n L B W zero r
  obtain ⟨_, ⟨w, read, ne⟩⟩ := open_requires_execution T Y B W r
  exact ne (Option.some.inj (read.symm.trans zero))

#assert_std_axioms settle_requires_eight settle_checked_source settle_requires_execution open_requires_execution
  tooth_settle_rejects_seven tooth_settle_rejects_zero_execution tooth_open_rejects_zero_execution tooth_open_rejects_zero_wind

end SolanaLift.Vault.Settle
