-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Elts
import Dsig.Tactics.StdAxioms

/-!
# The program's check that elements are canonical

A check that fails ends the program by a load from `rejectAt`, which the program may not read, so no run goes past it
(`require_inv`). `canonF_spec`: where `canonF` goes on, the `r3` elements from `r2` on are canonical, and it changed no byte.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- **A check that goes on held**: where `require c` goes on, `c` held and nothing changed. -/
theorem require_inv {fs : List Code} {D n : Nat} {c : Cond} {s t : St} (h : Exec fs D (require c) s n t)
    (hrej : ¬ s.mem.reads rejectAt 8) : c.holds s = true ∧ t = s := by
  cases h with
  | skip hc => exact ⟨hc, rfl⟩
  | enter hc hr =>
    exfalso
    cases hr with
    | ops o =>
      cases o with
      | cons o1 o2 =>
        cases o1 with
        | const =>
          cases o2 with
          | cons o3 _ =>
            cases o3 with
            | ld64 _ _ _ _ hrd =>
              apply hrej
              have e : off 0 = 0 := by decide
              simp only [St.set, Regs.set, e, UInt64.add_zero, ↓reduceIte] at hrd
              exact hrd

/-- One word's check of `canonF`. -/
def canonWord (i : Nat) : Code := .seq [ld32 r0 r2 (i16 (4 * i))] (require ⟨.lt, r0, .imm P⟩)

def canonBody : Code := .seq (.all ((List.range 6).map canonWord)) [addi r2 24, addi r3 (-1)]

theorem canonF_eq : canonF = .loop canonBody ⟨.ne, r3, .imm 0⟩ := rfl

theorem canonWord_inv {fs : List Code} {D n : Nat} (i : Nat) {s t : St} (h : Exec fs D (canonWord i) s n t)
    (hrej : ¬ s.mem.reads rejectAt 8) :
    get32 s.mem.byte (s.reg 2 + off (i16 (4 * i))) < 2013265921 ∧ t.mem = s.mem ∧
    ∀ q : Reg, q ≠ 0 → t.reg q = s.reg q := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
  have hu : run [ld32 r0 r2 (i16 (4 * i))] s = s.set 0 (get32 s.mem.byte (s.reg 2 + off (i16 (4 * i)))) := rfl
  rw [hu] at h2
  obtain ⟨hc, rfl⟩ := require_inv h2 hrej
  refine ⟨?_, rfl, fun q hq => Regs.set_ne _ _ hq⟩
  have := hc
  simp only [Cond.holds, Src.val, St.set_reg, Regs.set_self, evalJcc64, P_word, decide_eq_true_eq] at this
  exact this

theorem canonWords_inv {fs : List Code} {D : Nat} :
    ∀ (L : List Nat) {s t : St} {n : Nat}, Exec fs D (.all (L.map canonWord)) s n t → ¬ s.mem.reads rejectAt 8 →
      (∀ i ∈ L, get32 s.mem.byte (s.reg 2 + off (i16 (4 * i))) < 2013265921) ∧ t.mem = s.mem ∧
      ∀ q : Reg, q ≠ 0 → t.reg q = s.reg q
  | [], s, t, n, h, _ => by
    obtain ⟨-, rfl⟩ := exec_ops h (fun k e => by cases e)
    exact ⟨fun _ h => absurd h List.not_mem_nil, rfl, fun _ _ => rfl⟩
  | [i], s, t, n, h, hrej => by
    obtain ⟨a, b, c⟩ := canonWord_inv i h hrej
    exact ⟨fun j hj => by rw [List.mem_singleton.mp hj]; exact a, b, c⟩
  | i :: i' :: L, s, t, n, h, hrej => by
    obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
    obtain ⟨a, b, c⟩ := canonWord_inv i h1 hrej
    have hrej' : ¬ u.mem.reads rejectAt 8 := by rw [b]; exact hrej
    obtain ⟨a', b', c'⟩ := canonWords_inv (i' :: L) h2 hrej'
    refine ⟨fun j hj => ?_, b'.trans b, fun q hq => (c' q hq).trans (c q hq)⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact a
    · have := a' j hj; rwa [b, c 2 (by decide)] at this

theorem off_four (i : Nat) (hi : i < 6) : off (i16 (4 * i)) = cOf i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem canonBody_inv {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D canonBody s n t) (hrej : ¬ s.mem.reads rejectAt 8) :
    Canon s.mem.byte (s.reg 2) ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 + 24 ∧ t.reg 3 = s.reg 3 - 1 := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨a, b, c⟩ := canonWords_inv (List.range 6) h1 hrej
  obtain ⟨-, rfl⟩ := exec_ops h2 (fun k e => by cases e)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · have := a i (List.mem_range.mpr hi)
    rw [off_four i hi] at this
    exact UInt64.lt_iff_toNat_lt.mp this
  · rw [← b]; asm []
  · rw [← c 2 (by decide)]; asm []
  · rw [← c 3 (by decide)]
    asm []
    grind

theorem holds_ne0 (u : St) : Cond.holds ⟨.ne, r3, .imm 0⟩ u = (u.reg 3 != 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

/-- **The canonical check.** Where `canonF` goes on from a state with `k + 1` in `r3`, the `k + 1` elements from `r2` on, 24 bytes
apart, are canonical, and the memory is as it was. -/
theorem canonF_spec {fs : List Code} {D : Nat} :
    ∀ (k : Nat) {s t : St} {n : Nat}, Exec fs D canonF s n t → (s.reg 3).toNat = k + 1 → ¬ s.mem.reads rejectAt 8 →
      (∀ i, i ≤ k → Canon s.mem.byte (s.reg 2 + UInt64.ofNat (24 * i))) ∧ t.mem = s.mem := by
  intro k
  induction k with
  | zero =>
    intro s t n h hk hrej
    rw [canonF_eq] at h
    cases h with
    | done hb hc =>
      obtain ⟨c, m, -, -⟩ := canonBody_inv hb hrej
      exact ⟨fun i hi => by rw [show i = 0 by omega]; simpa using c, m⟩
    | again hb hc hl =>
      obtain ⟨-, -, -, r3⟩ := canonBody_inv hb hrej
      exfalso
      rw [holds_ne0] at hc
      have z : (s.reg 3 - 1).toNat = 0 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega), hk]
        simp only [UInt64.reduceToNat]
      rw [r3] at hc
      have : s.reg 3 - 1 = 0 := UInt64.toNat_inj.mp (by rw [z]; rfl)
      rw [this] at hc
      exact absurd hc (by decide)
  | succ k ih =>
    intro s t n h hk hrej
    rw [canonF_eq] at h
    have dec : ∀ u : St, u.reg 3 = s.reg 3 - 1 → (u.reg 3).toNat = k + 1 := fun u e => by
      rw [e, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega), hk]
      simp only [UInt64.reduceToNat]
      omega
    cases h with
    | done hb hc =>
      obtain ⟨-, -, -, r3⟩ := canonBody_inv hb hrej
      exfalso
      rw [holds_ne0] at hc
      have := dec _ r3
      have e : t.reg 3 = 0 := by simpa using hc
      rw [e] at this
      simp at this
    | again hb hc hl =>
      obtain ⟨c, m, r2, r3⟩ := canonBody_inv hb hrej
      rw [← canonF_eq] at hl
      obtain ⟨cs, m'⟩ := ih hl (dec _ r3) (by rw [m]; exact hrej)
      refine ⟨fun i hi => ?_, m'.trans m⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa using c
      · have := cs (i - 1) (by omega)
        rw [m, r2] at this
        have e : s.reg 2 + 24 + UInt64.ofNat (24 * (i - 1)) = s.reg 2 + UInt64.ofNat (24 * i) := by
          rw [UInt64.add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
          simp only [UInt64.reduceToNat]
          omega
        rwa [e] at this

#assert_std_axioms require_inv canonF_spec

end SolanaLift.LastProof
