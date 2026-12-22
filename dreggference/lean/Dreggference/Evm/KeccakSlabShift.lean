-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabShiftMath

/-!
# `fDp` and `fShiftBil` compute a shift's bilinear weight

`dp_wp`: `_dp_shift_add_6` leaves the carry automaton's two values. `shift_wp`: `_shift_bilinear` leaves `bil op r ρ` for the
op of its tag and amount, by the closed forms of `KeccakSlabShiftMath` for the tags 0, 1, 2, 3 and 5 and by the sum over
the 64 bits for the 32-bit tags 4, 6 and 7.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
set_option autoImplicit false

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

theorem Same.put {D : Nat → Prop} {μ ν : Mem} (h : Same D μ ν) {i v : Nat} (hi : D i) : Same D μ (Run.put ν i v) := fun j hj => by
  have e : j ≠ i := by rintro rfl; exact hj hi
  rw [put_ne _ _ e]; exact h j hj

section
variable {μ : Mem} {a b : X} {x y : Nat} (ha : a.ev data μ = x) (hb : b.ev data μ = y)
include ha
theorem isz_ev : (X.isz a).ev data μ = if x = 0 then 1 else 0 := by subst ha; rfl
include hb
theorem lt_ev : (X.lt a b).ev data μ = if x < y then 1 else 0 := by subst ha hb; rfl
theorem gt_ev : (X.gt a b).ev data μ = if y < x then 1 else 0 := by subst ha hb; rfl
theorem eq_ev : (X.eq a b).ev data μ = if x = y then 1 else 0 := by subst ha hb; rfl
theorem le_ev : (X.le a b).ev data μ = if x ≤ y then 1 else 0 := by
  subst ha hb
  show (if (if b.ev data μ < a.ev data μ then 1 else 0) = 0 then 1 else 0) = _
  by_cases h : b.ev data μ < a.ev data μ
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.not_lt.1 h]
theorem ge_ev : (X.ge a b).ev data μ = if y ≤ x then 1 else 0 := by
  subst ha hb
  show (if (if a.ev data μ < b.ev data μ then 1 else 0) = 0 then 1 else 0) = _
  by_cases h : a.ev data μ < b.ev data μ
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.not_lt.1 h]
end

theorem ite01 {p : Prop} [Decidable p] : (if p then 1 else 0 : Nat) ≠ 0 ↔ p := by split <;> simp_all
theorem ite00 {p : Prop} [Decidable p] : (if p then 1 else 0 : Nat) = 0 ↔ ¬ p := by split <;> simp_all

theorem shr_one (s k : Nat) : (s >>> k) &&& 1 = (s.testBit k).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h <;> simp [h]

/-! ## The automaton -/

def dpD (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (712 ≤ i ∧ i ≤ 717)

structure DpArgs (μ : Mem) (p q s : Nat) (A B : Nat → F) : Prop where
  ha : μ 709 = 32 * p
  hb : μ 710 = 32 * q
  hs : μ 711 = s
  arrA : Arr μ p 6 A
  arrB : Arr μ q 6 B
  room : 192 ≤ p ∧ p + 6 ≤ 656 ∧ 192 ≤ q ∧ q + 6 ≤ 656

def dpSpec : Spec where
  pre μ := ∃ p q s A B, DpArgs μ p q s A B
  post μ ν := ∀ p q s A B, DpArgs μ p q s A B → ν 712 = rep (dpv A B s 6).1 ∧ ν 713 = rep (dpv A B s 6).2 ∧ Same dpD μ ν

theorem dp_wp (hΓ : Γ 1 = some mulSpec) {μ : Mem} (h : dpSpec.pre μ) : dpS'.wp data Γ rank (dpSpec.post μ) μ := by
  obtain ⟨p, q, s, A, B, ha, hb, hs, arrA, arrB, p1, p2, q1, q2⟩ := h
  refine ⟨by decide, trivial, ?_⟩
  refine wp_for 6 (fun k ν => k ≤ 6 ∧ ν 714 = k ∧ (k ≠ 0 → ν 712 = rep (dpv A B s k).1 ∧ ν 713 = rep (dpv A B s k).2) ∧ Same dpD μ ν) ?_ ?_ ?_ ?_
  · exact ⟨by decide, rfl, fun h => absurd rfl h, (Same.refl _ _).put (by simp only [dpD, Fr]; omega)⟩
  · intro k ν ⟨h1, h2, _, _⟩
    refine ⟨h1, ⟨(by decide : (714 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
    show (if ν 714 < 6 % 2 ^ 256 then 1 else 0) ≠ 0 ↔ _
    rw [h2, show 6 % 2 ^ 256 = 6 by decide]; split <;> simp_all
  · intro k ν _ hk ⟨_, h2, h3, h4⟩
    -- the point's coordinates, in any memory that kept them
    have la : ∀ ξ, Same dpD μ ξ → ξ 714 = k → (X.idx (.r (Fr 53)) (.r (Fr 58))).ok data ξ ∧ (X.idx (.r (Fr 53)) (.r (Fr 58))).ev data ξ = rep (A k) := fun ξ g e => by
      have b : (X.r (Fr 53)).ev data ξ = 32 * p := (g 709 (by simp only [dpD]; omega)).trans ha
      refine ⟨idx_ok (by show (709 : Nat) < _; decide) (by show (714 : Nat) < _; decide) b e (by omega), ?_⟩
      rw [idx_ev b (show (X.r (Fr 58)).ev data ξ = k from e) (by omega), g _ (by simp only [dpD]; omega), arrA k hk]
    have lb : ∀ ξ, Same dpD μ ξ → ξ 714 = k → (X.idx (.r (Fr 54)) (.r (Fr 58))).ok data ξ ∧ (X.idx (.r (Fr 54)) (.r (Fr 58))).ev data ξ = rep (B k) := fun ξ g e => by
      have b : (X.r (Fr 54)).ev data ξ = 32 * q := (g 710 (by simp only [dpD]; omega)).trans hb
      refine ⟨idx_ok (by show (710 : Nat) < _; decide) (by show (714 : Nat) < _; decide) b e (by omega), ?_⟩
      rw [idx_ev b (show (X.r (Fr 58)).ev data ξ = k from e) (by omega), g _ (by simp only [dpD]; omega), arrB k hk]
    have d128 : dpD 128 := .inl ⟨by decide, by decide⟩
    have keep : ∀ {ξ ζ : Mem} {d : Nat}, Same dpD μ ξ → Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ i = d) ξ ζ → dpD d → Same dpD μ ζ := fun g e hd i hi => by
      rw [e i (fun c => hi (c.elim .inl fun c => c ▸ hd))]; exact g i hi
    refine wp_mul hΓ (by decide) (la ν h4 h2).1 (la ν h4 h2).2 (fun v => lb _ (h4.put d128) (by rw [put_ne _ _ (by decide)]; exact h2)) fun ν1 g1 r1 => ?_
    have s1 := keep h4 g1 (.inr (by decide))
    have k1 : ν1 714 = k := (g1 714 (by decide)).trans h2
    refine ⟨by decide, ⟨trivial, (la ν1 s1 k1).1, (lb ν1 s1 k1).1⟩, ?_⟩
    have vq : (X.xors [.k 1, X.idx (.r (Fr 53)) (.r (Fr 58)), X.idx (.r (Fr 54)) (.r (Fr 58))]).ev data ν1 = rep (add one (add (A k) (B k))) := by
      show 1 % 2 ^ 256 ^^^ ((X.idx _ _).ev data ν1 ^^^ (X.idx _ _).ev data ν1) = _
      rw [(la ν1 s1 k1).2, (lb ν1 s1 k1).2, rep_add, rep_add, rep_one]
    rw [vq]
    let ν2 := put ν1 (Fr 60) (rep (add one (add (A k) (B k))))
    have s2 : Same dpD μ ν2 := s1.put (.inr (by decide))
    have k2 : ν2 714 = k := (put_ne _ _ (by decide)).trans k1
    have e2 : ν2 716 = rep (add one (add (A k) (B k))) := put_same _ _ _
    have m2 : ν2 715 = rep (mul (A k) (B k)) := (put_ne _ _ (by decide)).trans r1
    have o2 : k ≠ 0 → ν2 712 = rep (dpv A B s k).1 ∧ ν2 713 = rep (dpv A B s k).2 := fun h => by
      rw [show ν2 712 = ν1 712 from put_ne _ _ (by decide), show ν2 713 = ν1 713 from put_ne _ _ (by decide), g1 712 (by decide), g1 713 (by decide)]; exact h3 h
    -- the two mixed products, wherever `p11` is kept
    have p10 : ∀ ξ, Same dpD μ ξ → ξ 714 = k → ξ 715 = rep (mul (A k) (B k)) → (X.xor (X.idx (.r (Fr 53)) (.r (Fr 58))) (.r (Fr 59))).ok data ξ ∧
        (X.xor (X.idx (.r (Fr 53)) (.r (Fr 58))) (.r (Fr 59))).ev data ξ = rep (add (A k) (mul (A k) (B k))) := fun ξ g e m =>
      ⟨⟨(la ξ g e).1, (by decide : (715 : Nat) < 2 ^ 64)⟩, by show (X.idx _ _).ev data ξ ^^^ ξ 715 = _; rw [(la ξ g e).2, m, rep_add]⟩
    have p01 : ∀ ξ, Same dpD μ ξ → ξ 714 = k → ξ 715 = rep (mul (A k) (B k)) → (X.xor (X.idx (.r (Fr 54)) (.r (Fr 58))) (.r (Fr 59))).ok data ξ ∧
        (X.xor (X.idx (.r (Fr 54)) (.r (Fr 58))) (.r (Fr 59))).ev data ξ = rep (add (B k) (mul (A k) (B k))) := fun ξ g e m =>
      ⟨⟨(lb ξ g e).1, (by decide : (715 : Nat) < 2 ^ 64)⟩, by show (X.idx _ _).ev data ξ ^^^ ξ 715 = _; rw [(lb ξ g e).2, m, rep_add]⟩
    -- the end of the step
    have fin : ∀ ξ, Same dpD μ ξ → ξ 714 = k → ξ 712 = rep (dpv A B s (k + 1)).1 → ξ 713 = rep (dpv A B s (k + 1)).2 →
        (S.up (Fr 58)).wp data Γ rank (fun ν => k + 1 ≤ 6 ∧ ν 714 = k + 1 ∧ (k + 1 ≠ 0 → ν 712 = rep (dpv A B s (k + 1)).1 ∧ ν 713 = rep (dpv A B s (k + 1)).2) ∧ Same dpD μ ν) ξ := fun ξ g e a b => by
      refine ⟨by decide, ⟨(by decide : (714 : Nat) < 2 ^ 64), trivial⟩, hk, ?_, fun _ => ⟨by rw [put_ne _ _ (by decide)]; exact a, by rw [put_ne _ _ (by decide)]; exact b⟩, g.put (.inr (by decide))⟩
      show put ξ 714 ((ξ 714 + 1 % 2 ^ 256) % 2 ^ 256) 714 = _
      rw [put_same, e]; omega
    have bitv : (X.isz (.and (.shr (.r (Fr 55)) (.r (Fr 58))) (.k 1))).ev data ν2 = if s.testBit k then 0 else 1 := by
      show (if (ν2 711 >>> ν2 714) &&& (1 % 2 ^ 256) = 0 then 1 else 0) = _
      rw [k2, s2 711 (by simp only [dpD]; omega), hs, show 1 % 2 ^ 256 = 1 by decide, shr_one]
      cases s.testBit k <;> rfl
    have kz : (X.isz (.r (Fr 58))).ev data ν2 = if k = 0 then 1 else 0 := by show (if ν2 714 = 0 then 1 else 0) = _; rw [k2]
    have hD := fun i (h : 712 ≤ i ∧ i ≤ 717) => (.inr h : dpD i)
    refine ⟨⟨⟨(by decide : (711 : Nat) < 2 ^ 64), (by decide : (714 : Nat) < 2 ^ 64)⟩, trivial⟩, fun hc => ?_, fun hc => ?_⟩
    · -- the amount's bit is zero
      have hb0 : s.testBit k = false := by
        rw [bitv] at hc; cases h : s.testBit k
        · rfl
        · rw [h] at hc; exact absurd rfl hc
      refine ⟨(by decide : (714 : Nat) < 2 ^ 64), fun hz => ?_, fun hz => ?_⟩
      · have k0 : k = 0 := by rw [kz] at hz; by_cases h : k = 0; exact h; rw [ite_eq_right h] at hz; exact absurd rfl hz
        refine ⟨by decide, (by decide : (716 : Nat) < 2 ^ 64), by decide, trivial, ?_⟩
        refine fin _ ((s2.put (hD _ (by decide))).put (hD _ (by decide))) (by rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact k2) ?_ ?_
        · rw [put_ne _ _ (by decide), put_same]; show ν2 716 = _
          subst k0; rw [e2]; simp only [dpv, hb0, Bool.false_eq_true, ite_false, LawfulCommRing.zero_mul, LawfulCommRing.zero_add, LawfulCommRing.one_mul]
        · rw [put_same]; subst k0; simp only [dpv, hb0, Bool.false_eq_true, ite_false, LawfulCommRing.zero_mul]; rfl
      · have k0 : k ≠ 0 := fun h => by rw [kz, ite_eq_left h] at hz; cases hz
        obtain ⟨o12, o13⟩ := o2 k0
        refine wp_mul hΓ (by decide) (by show (712 : Nat) < _; decide) o12 (fun v => ⟨(by decide : (716 : Nat) < 2 ^ 64), (put_ne _ _ (by decide)).trans e2⟩) fun ν3 g3 r3 => ?_
        have s3 := keep s2 g3 (hD _ (by decide))
        have k3 := (g3 714 (by decide)).trans k2
        have m3 := (g3 715 (by decide)).trans m2
        refine wp_mul hΓ (by decide) (by show (713 : Nat) < _; decide) ((g3 713 (by decide)).trans o13)
          (fun v => p10 _ (s3.put d128) ((put_ne _ _ (by decide)).trans k3) ((put_ne _ _ (by decide)).trans m3)) fun ν4 g4 r4 => ?_
        have s4 := keep s3 g4 (hD _ (by decide))
        have k4 := (g4 714 (by decide)).trans k3
        have m4 := (g4 715 (by decide)).trans m3
        refine ⟨by decide, ⟨(by decide : (712 : Nat) < 2 ^ 64), (by decide : (717 : Nat) < 2 ^ 64)⟩, ?_⟩
        have v5 : (X.xor (.r (Fr 56)) (.r (Fr 61))).ev data ν4 = rep (dpv A B s (k + 1)).1 := by
          show ν4 712 ^^^ ν4 717 = _
          rw [r4, (g4 717 (by decide)).trans r3, ← rep_add]; simp only [dpv, hb0, Bool.false_eq_true, ite_false]
        rw [v5]
        refine wp_mul hΓ (by decide) (by show (713 : Nat) < _; decide) ((put_ne _ _ (by decide)).trans ((g4 713 (by decide)).trans ((g3 713 (by decide)).trans o13)))
          (fun v => p01 _ ((s4.put (hD _ (by decide))).put d128) ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans k4))
            ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans m4))) fun ν5 g5 r5 => ?_
        refine fin _ (keep (s4.put (hD _ (by decide))) g5 (hD _ (by decide))) ((g5 714 (by decide)).trans ((put_ne _ _ (by decide)).trans k4)) ((g5 712 (by decide)).trans (put_same _ _ _)) ?_
        rw [r5]; simp only [dpv, hb0, Bool.false_eq_true, ite_false]
    · -- it is one
      have hb1 : s.testBit k = true := by
        rw [bitv] at hc; cases h : s.testBit k
        · rw [h] at hc; cases hc
        · rfl
      refine ⟨(by decide : (714 : Nat) < 2 ^ 64), fun hz => ?_, fun hz => ?_⟩
      · have k0 : k = 0 := by rw [kz] at hz; by_cases h : k = 0; exact h; rw [ite_eq_right h] at hz; exact absurd rfl hz
        refine ⟨by decide, (p10 ν2 s2 k2 m2).1, ?_⟩
        rw [(p10 ν2 s2 k2 m2).2]
        have q2' := p01 (put ν2 (Fr 56) (rep (add (A k) (mul (A k) (B k))))) (s2.put (hD _ (by decide))) ((put_ne _ _ (by decide)).trans k2) ((put_ne _ _ (by decide)).trans m2)
        refine ⟨by decide, q2'.1, ?_⟩
        rw [q2'.2]
        refine fin _ ((s2.put (hD _ (by decide))).put (hD _ (by decide))) (by rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact k2) ?_ ?_
        · rw [put_ne _ _ (by decide), put_same]; subst k0; simp only [dpv, hb1, ite_true, LawfulCommRing.one_mul]
        · rw [put_same]; subst k0; simp only [dpv, hb1, ite_true, LawfulCommRing.one_mul, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
      · have k0 : k ≠ 0 := fun h => by rw [kz, ite_eq_left h] at hz; cases hz
        obtain ⟨o12, o13⟩ := o2 k0
        refine wp_mul hΓ (by decide) (by show (713 : Nat) < _; decide) o13 (fun v => ⟨(by decide : (716 : Nat) < 2 ^ 64), (put_ne _ _ (by decide)).trans e2⟩) fun ν3 g3 r3 => ?_
        have s3 := keep s2 g3 (hD _ (by decide))
        have k3 := (g3 714 (by decide)).trans k2
        have m3 := (g3 715 (by decide)).trans m2
        have n3 := (g3 712 (by decide)).trans o12
        refine wp_mul hΓ (by decide) (by show (712 : Nat) < _; decide) n3
          (fun v => p01 _ (s3.put d128) ((put_ne _ _ (by decide)).trans k3) ((put_ne _ _ (by decide)).trans m3)) fun ν4 g4 r4 => ?_
        have s4 := keep s3 g4 (hD _ (by decide))
        have k4 := (g4 714 (by decide)).trans k3
        have m4 := (g4 715 (by decide)).trans m3
        refine ⟨by decide, ⟨(by decide : (713 : Nat) < 2 ^ 64), (by decide : (717 : Nat) < 2 ^ 64)⟩, ?_⟩
        have v5 : (X.xor (.r (Fr 57)) (.r (Fr 61))).ev data ν4 = rep (dpv A B s (k + 1)).2 := by
          show ν4 713 ^^^ ν4 717 = _
          rw [r4, (g4 717 (by decide)).trans r3, ← rep_add]; simp only [dpv, hb1, ite_true]
        rw [v5]
        refine wp_mul hΓ (by decide) (by show (712 : Nat) < _; decide) ((put_ne _ _ (by decide)).trans ((g4 712 (by decide)).trans n3))
          (fun v => p10 _ ((s4.put (hD _ (by decide))).put d128) ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans k4))
            ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans m4))) fun ν5 g5 r5 => ?_
        refine fin _ (keep (s4.put (hD _ (by decide))) g5 (hD _ (by decide))) ((g5 714 (by decide)).trans ((put_ne _ _ (by decide)).trans k4)) ?_ ((g5 713 (by decide)).trans (put_same _ _ _))
        rw [r5]; simp only [dpv, hb1, ite_true]
  · intro ν ⟨_, _, h3, h4⟩ p' q' s' A' B' g
    obtain ⟨g1, g2⟩ := h3 (by decide)
    obtain rfl : p' = p := by have := g.ha; omega
    obtain rfl : q' = q := by have := g.hb; omega
    obtain rfl : s' = s := g.hs.symm.trans hs
    have ext : ∀ k, k ≤ 6 → dpv A B s' k = dpv A' B' s' k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [dpv]
        rw [ih (by omega), Mul.rep_inj ((arrA k (by omega)).symm.trans (g.arrA k (by omega))), Mul.rep_inj ((arrB k (by omega)).symm.trans (g.arrB k (by omega)))]
    rw [← ext 6 (Nat.le_refl _)]
    exact ⟨g1, g2, h4⟩
/-! ## The weight of a shift -/

/-- The op of a tag and an amount. -/
def opOf (t a : Nat) : SlabShiftOp :=
  match t with
  | 0 => .id
  | 1 => .sll (UInt8.ofNat a)
  | 2 => .srl (UInt8.ofNat a)
  | 3 => .sar (UInt8.ofNat a)
  | 4 => .rotr32 (UInt8.ofNat a)
  | 5 => .rotr64 (UInt8.ofNat a)
  | 6 => .sll32 (UInt8.ofNat a)
  | _ => .srl32 (UInt8.ofNat a)

/-- A tag and an amount as `fWeights` leaves them. -/
def Canon (t a : Nat) : Prop := t ≤ 7 ∧ a < 64 ∧ (t = 4 ∨ t = 6 ∨ t = 7 → a < 32)

def shiftD (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (149 ≤ i ∧ i ≤ 152) ∨ i = 156 ∨ (674 ≤ i ∧ i ≤ 677) ∨ i = 705 ∨ (709 ≤ i ∧ i ≤ 717)

/-- The bit points `r_j` and `ρ_j` and their tables are in place. -/
structure Points (μ : Mem) (r ρ : Nat → F) : Prop where
  pr : Arr μ 600 6 r
  pρ : Arr μ 624 6 ρ
  tr : Arr μ 512 64 (eqN r 6)
  tρ : Arr μ 448 64 (eqN ρ 6)

def shiftSpec : Spec where
  pre μ := Canon (μ 669) (μ 670) ∧ ∃ r ρ, Points μ r ρ
  post μ ν := ∀ r ρ, Points μ r ρ → ν 674 = rep (bil (opOf (μ 669) (μ 670)) r ρ) ∧ Same shiftD μ ν

theorem u8 {a : Nat} (h : a < 64) : (UInt8.ofNat a).toNat = a := by simp [UInt8.toNat_ofNat']; omega

/-- A shift by zero is none. -/
theorem bil_zero {t : Nat} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5) (r ρ : Nat → F) : bil (opOf t 0) r ρ = bil .id r ρ := by
  refine sumTo_congr 64 fun x hx => ?_
  have e : (opOf t 0).src x = some x := by
    have z : (UInt8.ofNat 0).toNat = 0 := rfl
    rcases ht with rfl | rfl | rfl | rfl <;> simp only [opOf, SlabShiftOp.src, z]
    · rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    · rw [ite_eq_left (by omega), Nat.zero_add]
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · congr 1; omega
  rw [e]; rfl

/-- The table entry at a loop's index. -/
theorem table_ev {ξ : Mem} {q i : Nat} {z : Nat → F} {n k : Nat} (h : Arr ξ q n z) (hk : k < n) (e : ξ i = k) (hi : i < 2 ^ 64) (hq : q + n < 2 ^ 60) :
    (X.idx (.k (32 * q)) (.r i)).ok data ξ ∧ (X.idx (.k (32 * q)) (.r i)).ev data ξ = rep (z k) := by
  have b : (X.k (32 * q)).ev data ξ = 32 * q := by show 32 * q % 2 ^ 256 = _; omega
  refine ⟨idx_ok (p := q) (k := k) trivial hi b e (by omega), ?_⟩
  rw [idx_ev (p := q) (k := k) b (show (X.r i).ev data ξ = k from e) (by omega)]; exact h k hk

/-- `srcBitCode`: whether bit `dst` has a source, and which. -/
theorem src_wp {ξ : Mem} {Q : Mem → Prop} {t a d : Nat} (ht : t = 4 ∨ t = 6 ∨ t = 7) (h13 : ξ 669 = t) (h14 : ξ 670 = a) (ha : a < 32) (h19 : ξ 675 = d) (hd : d < 64)
    (h : ∀ ν, Same (fun i => i = 676 ∨ i = 677) ξ ν → (ν 677 ≠ 0 ↔ (opOf t a).src d ≠ none) → (∀ s, (opOf t a).src d = some s → ν 676 = s) → Q ν) :
    srcS.wp data Γ rank Q ξ := by
  have lo : ∀ d : Fin 64, d.val &&& 31 = d.val % 32 ∧ d.val &&& 32 = d.val / 32 * 32 := by decide
  obtain ⟨l1, l2⟩ := lo ⟨d, hd⟩
  simp only at l1 l2
  have m31 : ∀ x : Nat, x &&& 31 = x % 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  have o13 : (669 : Nat) < 2 ^ 64 := by decide
  have o14 : (670 : Nat) < 2 ^ 64 := by decide
  have o19 : (675 : Nat) < 2 ^ 64 := by decide
  have ea : (UInt8.ofNat a).toNat = a := u8 (by omega)
  have fin : ∀ (v w : Nat), (v ≠ 0 ↔ (opOf t a).src d ≠ none) → (∀ s, (opOf t a).src d = some s → w = s) → Q (put (put ξ 677 v) 676 w) := fun v w a b =>
    h _ (((Same.refl _ _).put (.inr rfl)).put (.inl rfl)) (by rw [put_ne _ _ (by decide), put_same]; exact a) (fun s hs => by rw [put_same]; exact b s hs)
  have t4 : ∀ c, (X.eq (.r (Fr 13)) (.k c)).ev data ξ = if t = c % 2 ^ 256 then 1 else 0 := fun c => eq_ev (show (X.r (Fr 13)).ev data ξ = t from h13) rfl
  have b31 : (X.and (.r (Fr 19)) (.k 31)).ev data ξ = d % 32 := by show ξ 675 &&& (31 % 2 ^ 256) = _; rw [h19]; exact l1
  have b31' : ∀ v, (X.and (.r (Fr 19)) (.k 31)).ev data (put ξ 677 v) = d % 32 := fun v => by show put ξ 677 v 675 &&& (31 % 2 ^ 256) = _; rw [put_ne _ _ (by decide), h19]; exact l1
  have b32' : ∀ v, (X.and (.r (Fr 19)) (.k 32)).ev data (put ξ 677 v) = d / 32 * 32 := fun v => by show put ξ 677 v 675 &&& (32 % 2 ^ 256) = _; rw [put_ne _ _ (by decide), h19]; exact l2
  have a' : ∀ v, put ξ 677 v 670 = a := fun v => (put_ne _ _ (by decide)).trans h14
  refine ⟨⟨o13, trivial⟩, fun c4 => ?_, fun c4 => ?_⟩
  · have : t = 4 := by rw [t4] at c4; by_cases e : t = 4 % 2 ^ 256; exact e; rw [ite_eq_right e] at c4; exact absurd rfl c4
    subst this
    refine ⟨by decide, trivial, by decide, ⟨⟨o19, trivial⟩, ⟨⟨⟨o19, trivial⟩, o14⟩, trivial⟩⟩, fin _ _ ?_ ?_⟩
    · simp only [opOf, SlabShiftOp.src]; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    · intro s hs
      simp only [opOf, SlabShiftOp.src, ea, Option.some.injEq] at hs
      show ((X.and _ _).ev data _ + (((X.and _ _).ev data _ + put ξ 677 _ 670) % 2 ^ 256 &&& (31 % 2 ^ 256))) % 2 ^ 256 = s
      rw [b31', b32', a', show 31 % 2 ^ 256 = 31 by decide, m31, ← hs]
      split <;> omega
  · have n4 : t ≠ 4 := fun e => by rw [t4, ite_eq_left (by rw [e])] at c4; cases c4
    refine ⟨⟨o13, trivial⟩, fun c6 => ?_, fun c6 => ?_⟩
    · have : t = 6 := by rw [t4] at c6; by_cases e : t = 6 % 2 ^ 256; exact e; rw [ite_eq_right e] at c6; exact absurd rfl c6
      subst this
      refine ⟨by decide, ⟨⟨o19, trivial⟩, o14⟩, by decide, ⟨⟨⟨o19, trivial⟩, ⟨o19, trivial⟩⟩, o14⟩, fin _ _ ?_ ?_⟩
      · rw [ge_ev b31 (show (X.r (Fr 14)).ev data ξ = a from h14), ite01]; simp only [opOf, SlabShiftOp.src, ea]
        by_cases q : a ≤ d % 32
        · simp [q, ha]
        · simp [q]
      · intro s hs
        simp only [opOf, SlabShiftOp.src, ea] at hs
        split at hs
        · next q =>
          simp only [Option.some.injEq] at hs
          show (2 ^ 256 + ((X.and _ _).ev data _ + (X.and _ _).ev data _) % 2 ^ 256 - put ξ 677 _ 670) % 2 ^ 256 = s
          rw [b31', b32', a', ← hs]; omega
        · cases hs
    · have n6 : t ≠ 6 := fun e => by rw [t4, ite_eq_left (by rw [e])] at c6; cases c6
      have : t = 7 := by omega
      subst this
      refine ⟨⟨o13, trivial⟩, fun _ => ?_, fun c7 => by rw [t4] at c7; exact absurd c7 (by decide)⟩
      refine ⟨by decide, ⟨⟨⟨o19, trivial⟩, o14⟩, trivial⟩, by decide, ⟨⟨⟨o19, trivial⟩, ⟨o19, trivial⟩⟩, o14⟩, fin _ _ ?_ ?_⟩
      · have e1 : (X.add (.and (.r (Fr 19)) (.k 31)) (.r (Fr 14))).ev data ξ = d % 32 + a := by
          show ((X.and _ _).ev data ξ + ξ 670) % 2 ^ 256 = _; rw [b31, h14]; omega
        rw [lt_ev e1 (show (X.k 32).ev data ξ = 32 from rfl), ite01]; simp only [opOf, SlabShiftOp.src, ea]
        by_cases q : d % 32 + a < 32
        · simp [q, show a + d % 32 < 32 by omega]
        · simp [q, show ¬ a + d % 32 < 32 by omega]
      · intro s hs
        simp only [opOf, SlabShiftOp.src, ea] at hs
        split at hs
        · next q =>
          simp only [Option.some.injEq] at hs
          show (((X.and _ _).ev data _ + (X.and _ _).ev data _) % 2 ^ 256 + put ξ 677 _ 670) % 2 ^ 256 = s
          rw [b31', b32', a', ← hs]; omega
        · cases hs

theorem Points.same {μ ν : Mem} {r ρ : Nat → F} (h : Points μ r ρ) (s : Same shiftD μ ν) : Points ν r ρ :=
  ⟨h.pr.same s fun i hi => by simp only [shiftD]; omega, h.pρ.same s fun i hi => by simp only [shiftD]; omega, h.tr.same s fun i hi => by simp only [shiftD]; omega,
    h.tρ.same s fun i hi => by simp only [shiftD]; omega⟩

/-- A call of the automaton on the two points, `A` at word `p` and `B` at word `q`. -/
theorem callDp_wp (hΓ : Γ fnDp = some dpSpec) {ξ : Mem} {Q : Mem → Prop} {p q a : Nat} {A B : Nat → F} {rest : List S} {s : S} (hr : 192 ≤ p ∧ p + 6 ≤ 656 ∧ 192 ≤ q ∧ q + 6 ≤ 656)
    (hA : Arr ξ p 6 A) (hB : Arr ξ q 6 B) (ha : ξ 670 = a)
    (h : ∀ ν, Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ (709 ≤ i ∧ i ≤ 717)) ξ ν → ν 712 = rep (dpv A B a 6).1 → ν 713 = rep (dpv A B a 6).2 → (S.block (s :: rest)).wp data Γ rank Q ν) :
    (S.block (callDp (32 * p) (32 * q) (.r (Fr 14)) ++ s :: rest)).wp data Γ rank Q ξ := by
  have small : ∀ x, x < 2 ^ 250 → x % 2 ^ 256 = x := fun x hx => Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  refine ⟨by decide, trivial, by decide, trivial, by decide, (by decide : (670 : Nat) < 2 ^ 64), dpSpec, hΓ, ?_, fun ν _ hν => ?_⟩
  all_goals
    have k : ∀ i, i ≠ 709 → i ≠ 710 → i ≠ 711 → put (put (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)) (Fr 54) ((X.k (32 * q)).ev data (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)))) (Fr 55)
        ((X.r (Fr 14)).ev data (put (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)) (Fr 54) ((X.k (32 * q)).ev data (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ))))) i = ξ i :=
      fun i a b c => by rw [put_ne _ _ (by simp only [Fr]; omega), put_ne _ _ (by simp only [Fr]; omega), put_ne _ _ (by simp only [Fr]; omega)]
    have args : DpArgs (put (put (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)) (Fr 54) ((X.k (32 * q)).ev data (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)))) (Fr 55)
        ((X.r (Fr 14)).ev data (put (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)) (Fr 54) ((X.k (32 * q)).ev data (put ξ (Fr 53) ((X.k (32 * p)).ev data ξ)))))) p q a A B := by
      refine ⟨?_, ?_, ?_, fun i hi => (k _ (by omega) (by omega) (by omega)).trans (hA i hi), fun i hi => (k _ (by omega) (by omega) (by omega)).trans (hB i hi), hr⟩
      · rw [put_ne _ _ (by decide), put_ne _ _ (by decide), put_same]; exact small _ (by omega)
      · rw [put_ne _ _ (by decide), put_same]; exact small _ (by omega)
      · rw [put_same]; show put (put ξ _ _) _ _ 670 = a; rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact ha
  · exact ⟨p, q, a, A, B, args⟩
  · obtain ⟨h1, h2, h3⟩ := hν p q a A B args
    refine h ν (fun i hi => ?_) h1 h2
    rw [h3 i (by simp only [dpD]; omega), k i (by omega) (by omega) (by omega)]

/-- What a branch has to leave. -/
def Weighed (μ : Mem) (t a : Nat) (r ρ : Nat → F) (ν : Mem) : Prop := ν 674 = rep (bil (opOf t a) r ρ) ∧ Same shiftD μ ν

theorem w674 : shiftD 674 := by simp only [shiftD]; omega
theorem w675 : shiftD 675 := by simp only [shiftD]; omega
theorem w705 : shiftD 705 := .inr (.inr (.inr (.inr (.inl rfl))))
theorem dpS {μ ξ ν : Mem} (g : Same shiftD μ ξ) (e : Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ (709 ≤ i ∧ i ≤ 717)) ξ ν) : Same shiftD μ ν := fun i hi => by
  have hi' := hi
  simp only [shiftD] at hi'
  rw [e i (by omega)]; exact g i hi

/-- The weight depends on the points only through their tables. -/
theorem bil_ext (op : SlabShiftOp) {r ρ r' ρ' : Nat → F} (h1 : ∀ x, x < 64 → eqN r 6 x = eqN r' 6 x) (h2 : ∀ x, x < 64 → eqN ρ 6 x = eqN ρ' 6 x) : bil op r ρ = bil op r' ρ' := by
  refine sumTo_congr 64 fun x hx => ?_
  cases e : op.src x with
  | none => rfl
  | some s => simp only; rw [h1 x hx, h2 s (op.src_lt x hx s e)]

theorem id_wp (h13 : Γ fnEqEval = some eqEvalSpec) {μ : Mem} {r ρ : Nat → F} (P : Points μ r ρ) {t a : Nat} (eid : bil (opOf t a) r ρ = eqq r ρ 6) :
    idS.wp data Γ rank (Weighed μ t a r ρ) μ := by
  unfold Weighed
  rw [eid]
  have k : ∀ i, i ≠ 150 → i ≠ 151 → i ≠ 149 → put (put (put μ (R 22) (mROut % 2 ^ 256)) (R 23) (mRho % 2 ^ 256)) (R 21) (6 % 2 ^ 256) i = μ i := fun i a b c => by
    rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega)]
  have ar := P.pr.same (ν := put (put (put μ (R 22) (mROut % 2 ^ 256)) (R 23) (mRho % 2 ^ 256)) (R 21) (6 % 2 ^ 256)) (D := fun i => i = 150 ∨ i = 151 ∨ i = 149)
    (fun i hi => k i (fun e => hi (.inl e)) (fun e => hi (.inr (.inl e))) (fun e => hi (.inr (.inr e)))) (fun i hi => by omega)
  have aρ := P.pρ.same (ν := put (put (put μ (R 22) (mROut % 2 ^ 256)) (R 23) (mRho % 2 ^ 256)) (R 21) (6 % 2 ^ 256)) (D := fun i => i = 150 ∨ i = 151 ∨ i = 149)
    (fun i hi => k i (fun e => hi (.inl e)) (fun e => hi (.inr (.inl e))) (fun e => hi (.inr (.inr e)))) (fun i hi => by omega)
  refine ⟨by decide, trivial, by decide, trivial, by decide, trivial, eqEvalSpec, h13, ⟨6, 600, 624, r, ρ, rfl, rfl, rfl, by decide, by decide, by decide, by decide, ar, aρ⟩, fun ν _ hν => ?_⟩
  obtain ⟨e1, e2⟩ := hν 6 600 624 r ρ rfl rfl rfl ar aρ
  refine ⟨by decide, (by decide : (152 : Nat) < 2 ^ 64), by rw [put_same]; exact e1, Same.put (fun i hi => ?_) w674⟩
  simp only [shiftD] at hi
  rw [e2 i (by omega)]; exact k i (by omega) (by omega) (by omega)

theorem sar_wp (h1 : Γ 1 = some mulSpec) (hdp : Γ fnDp = some dpSpec) {μ : Mem} {r ρ : Nat → F} (P : Points μ r ρ) {a : Nat} (ha : μ 670 = a) (c2 : a < 64) :
    sarS.wp data Γ rank (Weighed μ 3 a r ρ) μ := by
  unfold Weighed
  have o14 : (670 : Nat) < 2 ^ 64 := by decide
  have ua := u8 c2
  refine callDp_wp hdp (p := 624) (q := 600) (by decide) P.pρ P.pr ha fun ν g e1 _ => ?_
  have g' := dpS (Same.refl _ _) g
  have g14 : ν 670 = a := (g 670 (by omega)).trans ha
  refine ⟨by decide, trivial, by decide, ⟨trivial, o14⟩, ?_⟩
  have v19 : (X.sub (.k 64) (.r (Fr 14))).ev data (put ν (Fr 49) ((X.k 0).ev data ν)) = 64 - a := by
    show (2 ^ 256 + 64 % 2 ^ 256 - put ν 705 _ 670) % 2 ^ 256 = _; rw [put_ne _ _ (by decide), g14]; omega
  rw [v19]
  refine wp_for a (fun k ξ => k ≤ a ∧ ξ 675 = 64 - a + k ∧ ξ 705 = rep (sumTo (fun j => eqN r 6 (64 - a + j)) k) ∧ ξ 712 = rep (dpv ρ r a 6).1 ∧ Same shiftD μ ξ) ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, put_same _ _ _, ?_, ?_, (g'.put w705).put w675⟩
    · rw [put_ne _ _ (by decide), put_same]; exact rep_zero.symm
    · rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact e1
  · intro k ξ ⟨k1, k2, _⟩
    refine ⟨k1, ⟨(by decide : (675 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
    show (if ξ 675 < 64 % 2 ^ 256 then 1 else 0) ≠ 0 ↔ _
    rw [k2, show 64 % 2 ^ 256 = 64 by decide]
    by_cases q : k < a
    · simp [q, show 64 - a + k < 64 by omega]
    · simp [q, show ¬ 64 - a + k < 64 by omega]
  · intro k ξ _ hk ⟨_, k2, k3, k4, k5⟩
    obtain ⟨t1, t2⟩ := table_ev (data := data) (P.same k5).tr (show 64 - a + k < 64 by omega) k2 (by decide) (by decide)
    refine ⟨by decide, ⟨(by decide : (705 : Nat) < 2 ^ 64), t1⟩, by decide, ⟨(by decide : (675 : Nat) < 2 ^ 64), trivial⟩, by omega, ?_, ?_, ?_,
      (k5.put w705).put w675⟩
    · rw [put_same]; show (put ξ 705 _ 675 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [put_ne _ _ (by decide), k2]; omega
    · rw [put_ne _ _ (by decide), put_same]; show ξ 705 ^^^ (X.idx _ _).ev data ξ = _
      rw [k3]; erw [t2]; rw [← rep_add]; rfl
    · rw [put_ne _ _ (by decide), put_ne _ _ (by decide)]; exact k4
  · intro ξ ⟨_, _, k3, k4, k5⟩
    have top : ∀ v, (X.m (.k (mEqRhoJ + 63 * 32))).ok data (put ξ 128 v) ∧ (X.m (.k (mEqRhoJ + 63 * 32))).ev data (put ξ 128 v) = rep (eqN ρ 6 63) := fun v =>
      ⟨⟨trivial, by show (mEqRhoJ + 63 * 32) % 2 ^ 256 % 32 = 0; decide⟩, by
        show put ξ 128 v ((mEqRhoJ + 63 * 32) % 2 ^ 256 / 32) = _
        rw [show (mEqRhoJ + 63 * 32) % 2 ^ 256 / 32 = 448 + 63 by decide, put_ne _ _ (by decide)]; exact (P.same k5).tρ 63 (by decide)⟩
    refine wp_mul h1 (by decide) (by show (705 : Nat) < _; decide) k3 top fun ζ g2 r2 => ?_
    refine ⟨by decide, ⟨(by decide : (712 : Nat) < 2 ^ 64), (by decide : (705 : Nat) < 2 ^ 64)⟩, ?_, Same.put (fun i hi => ?_) w674⟩
    · rw [put_same]; show ζ 712 ^^^ ζ 705 = _
      rw [(g2 712 (by decide)).trans k4, r2, ← rep_add, opOf, bil_sar r ρ (by rw [ua]; exact c2), ua]
    · have hi' := hi; simp only [shiftD] at hi'
      rw [g2 i (by simp only [Fr]; omega)]; exact k5 i hi

theorem bits_wp (h1 : Γ 1 = some mulSpec) {μ : Mem} {r ρ : Nat → F} (P : Points μ r ρ) {t a : Nat} (ht : μ 669 = t) (ha : μ 670 = a) (ht' : t = 4 ∨ t = 6 ∨ t = 7) (a32 : a < 32) :
    bitsS.wp data Γ rank (Weighed μ t a r ρ) μ := by
  unfold Weighed
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  let f : Nat → F := fun dst => match (opOf t a).src dst with | some s => mul (eqN r 6 dst) (eqN ρ 6 s) | none => zero
  refine wp_for 64 (fun k ξ => k ≤ 64 ∧ ξ 675 = k ∧ ξ 674 = rep (sumTo f k) ∧ Same shiftD μ ξ) ?_ ?_ ?_ ?_
  · refine ⟨by decide, rfl, ?_, ((Same.refl _ _).put w674).put w675⟩
    rw [put_ne _ _ (by decide), put_same]; exact rep_zero.symm
  · intro k ξ ⟨k1, k2, _⟩
    refine ⟨k1, ⟨(by decide : (675 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
    show (if ξ 675 < 64 % 2 ^ 256 then 1 else 0) ≠ 0 ↔ _
    rw [k2, show 64 % 2 ^ 256 = 64 by decide]; split <;> simp_all
  · intro k ξ _ hk ⟨_, k2, k3, k5⟩
    refine src_wp ht' ((k5 669 (by simp only [shiftD, Fr]; omega)).trans ht) ((k5 670 (by simp only [shiftD, Fr]; omega)).trans ha) a32 k2 hk fun ν g ok sv => ?_
    have g5 : Same shiftD μ ν := fun i hi => by
      have hi' := hi; simp only [shiftD] at hi'
      rw [g i (by omega)]; exact k5 i hi
    have g19 : ν 675 = k := (g 675 (by omega)).trans k2
    have g18 : ν 674 = rep (sumTo f k) := (g 674 (by omega)).trans k3
    have fin : ∀ ζ, ζ 675 = k → ζ 674 = rep (sumTo f (k + 1)) → Same shiftD μ ζ →
        (S.up (Fr 19)).wp data Γ rank (fun ξ => k + 1 ≤ 64 ∧ ξ 675 = k + 1 ∧ ξ 674 = rep (sumTo f (k + 1)) ∧ Same shiftD μ ξ) ζ := fun ζ a b c =>
      ⟨by decide, ⟨(by decide : (675 : Nat) < 2 ^ 64), trivial⟩, hk, by rw [put_same]; show (ζ 675 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [a]; omega,
        by rw [put_ne _ _ (by decide)]; exact b, c.put w675⟩
    refine ⟨(by decide : (677 : Nat) < 2 ^ 64), fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.1 (ok.1 hs)
      have hs64 := (opOf t a).src_lt k hk s es
      have s20 := sv s es
      obtain ⟨u1, u2⟩ := table_ev (data := data) (P.same g5).tr hk g19 (by decide) (by decide)
      have pρ : ∀ v, (X.idx (.k (32 * 448)) (.r (Fr 20))).ok data (put ν 128 v) ∧ (X.idx (.k (32 * 448)) (.r (Fr 20))).ev data (put ν 128 v) = rep (eqN ρ 6 s) := fun v =>
        table_ev (data := data) (P.same (g5.put (by simp only [shiftD, Fr]; omega))).tρ hs64 ((put_ne _ _ (by decide)).trans s20) (by decide) (by decide)
      refine wp_mul h1 (by decide) u1 u2 pρ fun ζ g2 r2 => ?_
      refine ⟨by decide, ⟨(by decide : (674 : Nat) < 2 ^ 64), (by decide : (705 : Nat) < 2 ^ 64)⟩, ?_⟩
      have g6 : Same shiftD μ ζ := fun i hi => by
        have hi' := hi; simp only [shiftD] at hi'
        rw [g2 i (by simp only [Fr]; omega)]; exact g5 i hi
      refine fin _ ?_ ?_ (g6.put w674)
      · rw [put_ne _ _ (by decide), g2 675 (by decide)]; exact g19
      · rw [put_same]; show ζ 674 ^^^ ζ 705 = _
        rw [(g2 674 (by decide)).trans g18, r2, ← rep_add]
        show _ = rep (add (sumTo f k) (f k)); simp only [f, es]
    · have es : (opOf t a).src k = none := by
        cases e : (opOf t a).src k with
        | none => rfl
        | some s => exact absurd hs (ok.2 (by rw [e]; exact Option.some_ne_none s))
      refine fin _ g19 ?_ g5
      rw [g18]; show _ = rep (add (sumTo f k) (f k)); simp only [f, es, LawfulCommRing.add_zero]
  · intro ξ ⟨_, _, k3, k5⟩
    exact ⟨k3, k5⟩

/-- The branch that the tag and the amount take. -/
theorem shift_dispatch {Q : Mem → Prop} {μ : Mem} {t a : Nat} (ht : μ 669 = t) (ha : μ 670 = a) (hi : t = 0 ∨ (a = 0 ∧ (t < 4 ∨ t = 5)) → idS.wp data Γ rank Q μ)
    (h1 : t = 1 → (viaDp mROut mRho (.r (Fr 56))).wp data Γ rank Q μ) (h2 : t = 2 → (viaDp mRho mROut (.r (Fr 56))).wp data Γ rank Q μ)
    (h5 : t = 5 → (viaDp mRho mROut (.xor (.r (Fr 56)) (.r (Fr 57)))).wp data Γ rank Q μ) (h3 : t = 3 → sarS.wp data Γ rank Q μ)
    (h4 : t ≠ 0 → t ≠ 1 → t ≠ 2 → t ≠ 3 → t ≠ 5 → bitsS.wp data Γ rank Q μ) : shiftS.wp data Γ rank Q μ := by
  have o13 : (669 : Nat) < 2 ^ 64 := by decide
  have o14 : (670 : Nat) < 2 ^ 64 := by decide
  have e13 : (X.r (Fr 13)).ev data μ = t := ht
  have e14 : (X.r (Fr 14)).ev data μ = a := ha
  have tq : ∀ c, c < 8 → (X.eq (.r (Fr 13)) (.k c)).ev data μ = if t = c then 1 else 0 := fun c hc => eq_ev e13 (Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)))
  have idv : (X.or (.isz (.r (Fr 13))) (.and (.isz (.r (Fr 14))) (.or (.lt (.r (Fr 13)) (.k 4)) (.eq (.r (Fr 13)) (.k 5))))).ev data μ = if t = 0 ∨ (a = 0 ∧ (t < 4 ∨ t = 5)) then 1 else 0 := by
    show (X.isz _).ev data μ ||| ((X.isz _).ev data μ &&& ((X.lt _ _).ev data μ ||| (X.eq _ _).ev data μ)) = _
    rw [isz_ev e13, isz_ev e14, lt_ev e13 (show (X.k 4).ev data μ = 4 from rfl), tq 5 (by decide)]
    by_cases q1 : t = 0 <;> by_cases q2 : a = 0 <;> by_cases q3 : t < 4 <;> by_cases q4 : t = 5 <;> simp [q1, q2, q3, q4]
  refine ⟨⟨o13, o14, ⟨o13, trivial⟩, ⟨o13, trivial⟩⟩, fun h => hi (ite01.1 (idv ▸ h)), fun n0 => ?_⟩
  have n0 := ite00.1 (idv ▸ n0)
  refine ⟨⟨o13, trivial⟩, fun h => h1 (ite01.1 (tq 1 (by decide) ▸ h)), fun n1 => ?_⟩
  refine ⟨⟨o13, trivial⟩, fun h => h2 (ite01.1 (tq 2 (by decide) ▸ h)), fun n2 => ?_⟩
  refine ⟨⟨o13, trivial⟩, fun h => h5 (ite01.1 (tq 5 (by decide) ▸ h)), fun n5 => ?_⟩
  refine ⟨⟨o13, trivial⟩, fun h => h3 (ite01.1 (tq 3 (by decide) ▸ h)), fun n3 => ?_⟩
  exact h4 (fun e => n0 (.inl e)) (ite00.1 (tq 1 (by decide) ▸ n1)) (ite00.1 (tq 2 (by decide) ▸ n2)) (ite00.1 (tq 3 (by decide) ▸ n3)) (ite00.1 (tq 5 (by decide) ▸ n5))

theorem viaDp_wp (hdp : Γ fnDp = some dpSpec) {μ : Mem} {Q : Mem → Prop} {p q a : Nat} {A B : Nat → F} {v : X} (hr : 192 ≤ p ∧ p + 6 ≤ 656 ∧ 192 ≤ q ∧ q + 6 ≤ 656)
    (hA : Arr μ p 6 A) (hB : Arr μ q 6 B) (ha : μ 670 = a) (hv : ∀ ν, v.ok data ν)
    (h : ∀ ν, Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ (709 ≤ i ∧ i ≤ 717)) μ ν → ν 712 = rep (dpv A B a 6).1 → ν 713 = rep (dpv A B a 6).2 → Q (put ν 674 (v.ev data ν))) :
    (viaDp (32 * p) (32 * q) v).wp data Γ rank Q μ :=
  callDp_wp hdp hr hA hB ha fun ν g e1 e2 => ⟨by decide, hv ν, h ν g e1 e2⟩

theorem shift_wp (h1 : Γ 1 = some mulSpec) (h13 : Γ fnEqEval = some eqEvalSpec) (hdp : Γ fnDp = some dpSpec) {μ : Mem} (h : shiftSpec.pre μ) :
    shiftS.wp data Γ rank (shiftSpec.post μ) μ := by
  obtain ⟨⟨c1, c2, c3⟩, r, ρ, P⟩ := h
  -- it is enough to do it for these points
  suffices H : shiftS.wp data Γ rank (Weighed μ (μ 669) (μ 670) r ρ) μ by
    refine shiftS.wp_mono data Γ rank (fun ν ⟨a, b⟩ r' ρ' P' => ⟨?_, b⟩) H
    rw [a]
    exact congrArg rep (bil_ext _ (fun x hx => Mul.rep_inj ((P.tr x hx).symm.trans (P'.tr x hx))) fun x hx => Mul.rep_inj ((P.tρ x hx).symm.trans (P'.tρ x hx)))
  have ua := u8 c2
  have same : ∀ {ν : Mem} {v : Nat}, Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ (709 ≤ i ∧ i ≤ 717)) μ ν → Same shiftD μ (put ν 674 v) := fun g => (dpS (Same.refl _ _) g).put w674
  refine shift_dispatch rfl rfl (fun hc => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun n0 n1 n2 n3 n5 => ?_)
  · refine id_wp h13 P ?_
    rw [← bil_id]
    by_cases q : μ 669 = 0
    · rw [q]; rfl
    · obtain ⟨z, _⟩ := hc.resolve_left q
      rw [z]; exact bil_zero (by omega) r ρ
  · refine viaDp_wp hdp (p := 600) (q := 624) (by decide) P.pr P.pρ rfl (fun _ => (by decide : (712 : Nat) < 2 ^ 64)) fun ν g e1 _ => ⟨?_, same g⟩
    rw [put_same, e]; show ν 712 = _
    rw [e1, opOf, bil_sll r ρ (by rw [ua]; exact c2), ua]
  · refine viaDp_wp hdp (p := 624) (q := 600) (by decide) P.pρ P.pr rfl (fun _ => (by decide : (712 : Nat) < 2 ^ 64)) fun ν g e1 _ => ⟨?_, same g⟩
    rw [put_same, e]; show ν 712 = _
    rw [e1, opOf, bil_srl r ρ (by rw [ua]; exact c2), ua]
  · refine viaDp_wp hdp (p := 624) (q := 600) (by decide) P.pρ P.pr rfl (fun _ => ⟨(by decide : (712 : Nat) < 2 ^ 64), (by decide : (713 : Nat) < 2 ^ 64)⟩) fun ν g e1 e2 => ⟨?_, same g⟩
    rw [put_same, e]; show ν 712 ^^^ ν 713 = _
    rw [e1, e2, ← rep_add, opOf, bil_rotr r ρ (by rw [ua]; exact c2), ua]
  · rw [e]; exact sar_wp h1 hdp P rfl c2
  · exact bits_wp h1 P rfl rfl (by omega) (c3 (by omega))
end

#assert_std_axioms dp_wp shift_wp

end Dreggference.Evm.KeccakSlab.Run
