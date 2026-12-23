-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Escape
import SolanaLift.Vault.Core.Free

/-! # The words never leave a question open on an escape -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

attribute [local irreducible] turbo

variable {p : Pic}

theorem climb_one_free {a : Nat} {i : UInt64} {y : Dg} (h7 : p.r7 = ia a) (h9 : p.r9 = ha 0) (ha_ : a < 2 ^ 28) (h64 : p.heap 64 = some i) (hy : Dig p y) :
    climbOne.on callsOn p ≠ .stuck := fun h => by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h7 h9 h64 y0 y1 y2 y3
  subst h7
  have is1 : ∀ {u : UInt64}, evalJcc64 .eq u (.ofNat 0) = true ↔ u = .ofNat 0 := fun {u} => by simp [evalJcc64]
  have is0 : ∀ {u : UInt64}, evalJcc64 .ne u (.ofNat 0) = true ↔ ¬ u = .ofNat 0 := fun {u} => by simp [evalJcc64]
  have no1 : ∀ {u : UInt64}, evalJcc64 .eq u (.ofNat 0) = false ↔ ¬ u = .ofNat 0 := fun {u} => by simp [evalJcc64]
  have no0 : ∀ {u : UInt64}, evalJcc64 .ne u (.ofNat 0) = false ↔ u = .ofNat 0 := fun {u} => by simp [evalJcc64]
  unfold climbOne at h
  by_cases c : Imm.val .and i 1 = .ofNat 0
  · never [y0, y1, y2, y3, h64, is0, is1, no0, no1, c, not_true, not_false_iff, true_and] at h
  · never [y0, y1, y2, y3, h64, is0, is1, no0, no1, c, not_true, not_false_iff, true_and] at h

theorem climb_free : ∀ (m : Nat) {p : Pic} {a : Nat} {i : UInt64} {y : Dg}, p.r7 = ia a → p.r9 = ha 0 → a + 4 * m < 2 ^ 28 → p.heap 64 = some i → Dig p y →
    timesOn (climbOne.on callsOn) 8 m p ≠ .stuck
  | 0, _, _, _, _, _, _, _, _, _ => by simp [timesOn]
  | m + 1, p, a, i, y, h7, h9, ha_, h64, hy => fun h => by
    simp only [timesOn, bind_stuck] at h
    rcases h with h | ⟨r, h1, h | ⟨u, -, h⟩⟩
    · exact climb_one_free h7 h9 (by omega) h64 hy h
    · cases h
    · obtain ⟨-, -, -, e4, e5, ⟨j, e6, -⟩, e8⟩ := climb_one h7 h9 (by omega) h64 hy h1
      rw [set8] at h
      exact climb_free m (p := { r with r8 := u - 1 }) (a := a + 4) e4 (e5.trans h9) (by omega) e6 e8 h

/-- An `absorb` that is not itself stuck: the rest is, after it. -/
theorem absorb_free {y : Dg} {f : Nat → Ex} {as : List Act} (h9 : p.r9 = ha 0) (hy : Dig p y)
    (hf : ∀ hp : Nat → Option UInt64, (∀ j, 60 ≤ j → hp j = p.heap j) → ∀ i, i < 4 → (f i).on { p with heap := hp } ≠ .stuck)
    (h : (Act.all (absorb f :: as)).on callsOn p = .stuck) : ∃ r z, Now p r z ∧ (Act.all as).on callsOn r = .stuck := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h9 y0 y1 y2 y3
  never [y0, y1, y2, y3] at h
  rcases h with h | ⟨u0, -, h | ⟨u1, -, h | ⟨u2, -, h | ⟨u3, -, h⟩⟩⟩⟩
  · exact (hf _ (fun j hj => rfl) 0 (by decide) h).elim
  · exact (hf _ (fun j hj => put1_ne (by omega)) 1 (by decide) h).elim
  · exact (hf _ (fun j hj => by simp (disch := omega) only [put1_ne]) 2 (by decide) h).elim
  · exact (hf _ (fun j hj => by simp (disch := omega) only [put1_ne]) 3 (by decide) h).elim
  · refine ⟨_, turbo y (dgOf u0 u1 u2 u3), ?_, h⟩
    exact ⟨rfl, rfl, rfl, rfl, fun j hj => by simp (disch := omega) only [hashed_high, put1_ne], fun j hj => hashed_low hj⟩

theorem fresh_free {as : List Act} (h9 : p.r9 = ha 0) (h : (Act.all (fresh :: as)).on callsOn p = .stuck) : ∃ r, Now p r Dg.zero ∧ (Act.all as).on callsOn r = .stuck := by
  never [] at h
  refine ⟨_, ?_, h⟩
  exact ⟨rfl, rfl, rfl, rfl, fun j hj => by simp (disch := omega) only [put1_ne], zeros _⟩

theorem keep_free {y : Dg} {as : List Act} (h9 : p.r9 = ha 0) (hy : Dig p y) (h : (Act.all ((four fun k => putH (66 + k) (Core.h k)) :: as)).on callsOn p = .stuck) :
    ∃ r, r.inp = p.inp ∧ r.size = p.size ∧ r.r6 = p.r6 ∧ r.r9 = p.r9 ∧ (∀ j, j < 4 → r.heap (66 + j) = some (dgWord y j)) ∧ (Act.all as).on callsOn r = .stuck := by
  never [hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)] at h
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- Four words of the instruction's data. -/
theorem four_x {k j : Nat} (h6 : p.r6 = ia k) (hj : 8 * (j + 3) < 32768) (hk : k + (j + 3) < 2 ^ 29) (hp : Nat → Option UInt64) (i : Nat) (hi : i < 4) :
    (x (j + i)).on { p with heap := hp } ≠ .stuck := (x_free (p := { p with heap := hp }) h6 (by omega) (by omega)).1

/-- Four words put by in the heap. -/
theorem four_h {z : Dg} (h9 : p.r9 = ha 0) (hz : ∀ j, j < 4 → p.heap (66 + j) = some (dgWord z j)) (hp : Nat → Option UInt64) (he : ∀ j, 60 ≤ j → hp j = p.heap j) (i : Nat) (hi : i < 4) :
    (Core.h (66 + i)).on { p with heap := hp } ≠ .stuck := fun h => by
  have := (h_free (p := { p with heap := hp }) h9 (by omega)).1 h
  rw [show ({ p with heap := hp } : Pic).heap = hp from rfl, he _ (by omega), hz i hi] at this; cases this

theorem escape_free {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) : escapeF.on callsOn p ≠ .stuck := fun h => by
  unfold escapeF at h
  rw [append_free] at h
  rcases h with h | ⟨r, h1, h⟩
  · unfold escapeChecks shape vaultIs mine sameX sameW at h
    places at h
    never [] at h
  have hr : r = p := by
    unfold escapeChecks shape vaultIs mine sameX sameW at h1
    places at h1
    take_apart [] at h1
    exact h1.symm
  subst hr
  clear h1
  -- the record
  rw [append_free] at h
  have rec_ : (Act.all escapeRecord).on callsOn r ≠ .stuck := fun h => by
    unfold escapeRecord at h
    obtain ⟨a0, n0, h⟩ := fresh_free h9 h
    obtain ⟨a1, z1, n1, h⟩ := absorb_free (n0.r9.trans h9) n0.dig (fun hp _ => four_x (n0.r6.trans h6) (by decide) (by omega) hp) h
    have N1 := n0.trans n1
    obtain ⟨a2, z2, n2, h⟩ := absorb_free (N1.r9.trans h9) N1.dig (fun hp _ => four_x (N1.r6.trans h6) (by decide) (by omega) hp) h
    have N2 := N1.trans n2
    obtain ⟨a3, z3, n3, h⟩ := absorb_free (N2.r9.trans h9) N2.dig (fun hp _ => four_x (N2.r6.trans h6) (by decide) (by omega) hp) h
    have N3 := N2.trans n3
    obtain ⟨a4, z4, n4, h⟩ := absorb_free (N3.r9.trans h9) N3.dig (fun hp _ => four_x (N3.r6.trans h6) (by decide) (by omega) hp) h
    have N4 := N3.trans n4
    obtain ⟨a5, z5, n5, h⟩ := absorb_free (N4.r9.trans h9) N4.dig (fun hp _ => four_x (N4.r6.trans h6) (by decide) (by omega) hp) h
    have N5 := N4.trans n5
    obtain ⟨a6, z6, n6, h⟩ := absorb_free (N5.r9.trans h9) N5.dig (fun hp _ => four_x (N5.r6.trans h6) (by decide) (by omega) hp) h
    exact nil_free.1 h
  rcases h with h | ⟨s, h2, h⟩
  · exact rec_ h
  have N := record_ok h6 h9 hk h2
  have r6 := N.r6.trans h6
  have r9 := N.r9.trans h9
  have shown := h2
  clear h2
  -- the climb
  rw [append_free] at h
  have dz : ∀ (f : Option UInt64) j, j < 4 → put1 s.heap 64 f j = some (dgWord (chain turbo (recOf r.inp k)) j) := fun f j hj => (put1_ne (by omega)).trans (N.dig j hj)
  have e38 : Imm.val .add s.r6 304 = ia (k + 38) := by rw [r6]; exact ia_plus (j := 38) (by decide)
  rcases h with h | ⟨t, h2, h⟩
  · unfold escapeClimb escPlace at h
    never [] at h
    obtain ⟨-, h⟩ := h
    exact (fun a b d e f => climb_free 32 (a := k + 38) (i := Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32) (y := chain turbo (recOf r.inp k)) a b d e f h) e38 r9 (by omega)
      (by simp only [put1_eq]) (dz _)
  have climbs := h2
  unfold escapeClimb escPlace at h2
  parts [] at h2
  try simp only [and_assoc] at h2
  obtain ⟨-, t, h2, rfl⟩ := h2
  obtain ⟨-, -, c3, c4, c5⟩ := (fun a b d e f => climb_ok 32 (a := k + 38) (i := Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32) (y := chain turbo (recOf r.inp k)) a b d e f h2) e38 r9 (by omega)
    (by simp only [put1_eq]) (dz _)
  replace c3 := c3.trans r6
  replace c4 := c4.trans r9
  clear h2 N
  -- the root
  rw [append_free] at h
  have root_ : (Act.all escapeRoot).on callsOn t ≠ .stuck := fun h => by
    unfold escapeRoot at h
    obtain ⟨u, -, -, u3, u4, u5, h⟩ := keep_free c4 c5 h
    obtain ⟨b0, m0, h⟩ := fresh_free (u4.trans c4) h
    have k6 := u3.trans c3
    have k9 := u4.trans c4
    obtain ⟨b1, z1, m1, h⟩ := absorb_free (m0.r9.trans k9) m0.dig (fun hp he => four_h (m0.r9.trans k9) (fun j hj => (m0.heap _ (by omega)).trans (u5 j hj)) hp he) h
    have M1 := m0.trans m1
    obtain ⟨b2, z2, m2, h⟩ := absorb_free (M1.r9.trans k9) M1.dig (fun hp _ => four_x (M1.r6.trans k6) (by decide) (by omega) hp) h
    have M2 := M1.trans m2
    obtain ⟨b3, z3, m3, h⟩ := absorb_free (M2.r9.trans k9) M2.dig (fun hp _ i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact (x_free (p := { b2 with heap := hp }) (j := 11) (M2.r6.trans k6) (by decide) (by omega)).1
      · exact (w_free (p := { b2 with heap := hp }) (i := v 25) (by decide)).1
      · exact n_free.1
      · exact n_free.1) h
    have M3 := M2.trans m3
    have l6 := M3.r6.trans k6
    have l9 := M3.r9.trans k9
    obtain ⟨u', -, -, u3', u4', u5', h⟩ := keep_free l9 M3.dig h
    clear M1 M2 M3 m0 m1 m2 m3
    obtain ⟨b4, m0, h⟩ := fresh_free (u4'.trans l9) h
    have k6' := u3'.trans l6
    have k9' := u4'.trans l9
    obtain ⟨b5, z5, m1, h⟩ := absorb_free (m0.r9.trans k9') m0.dig (fun hp he => four_h (m0.r9.trans k9') (fun j hj => (m0.heap _ (by omega)).trans (u5' j hj)) hp he) h
    have M1 := m0.trans m1
    obtain ⟨b6, z6, m2, h⟩ := absorb_free (M1.r9.trans k9') M1.dig (fun hp _ => four_x (M1.r6.trans k6') (by decide) (by omega) hp) h
    have M2 := M1.trans m2
    obtain ⟨b7, z7, m3, h⟩ := absorb_free (M2.r9.trans k9') M2.dig (fun hp _ i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact (x_free (p := { b6 with heap := hp }) (j := 10) (M2.r6.trans k6') (by decide) (by omega)).1
      · exact (x_free (p := { b6 with heap := hp }) (j := 12) (M2.r6.trans k6') (by decide) (by omega)).1
      · exact (x_free (p := { b6 with heap := hp }) (j := 13) (M2.r6.trans k6') (by decide) (by omega)).1
      · exact n_free.1) h
    have M3 := M2.trans m3
    exact dig_free (i := v 4) M3.dig (M3.r9.trans k9') (by decide) h
  rcases h with h | ⟨u, h3, h⟩
  · exact root_ h
  obtain ⟨-, -, a, b, -⟩ := escape_first h6 h9 hk (on_append.2 ⟨_, shown, on_append.2 ⟨_, climbs, h3⟩⟩)
  replace a := a.trans h6
  replace b := b.trans h9
  clear h3 climbs shown
  unfold escapeLeaves pay escPlace at h
  places at h
  never [] at h

#assert_std_axioms climb_free escape_free

end SolanaLift.Vault.Core
