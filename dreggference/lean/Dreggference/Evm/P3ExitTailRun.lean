-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitTailParts

/-!
# What ExitP's constant tail computes

`P3ExitRegular.constantTail` runs after the two round blocks. Read through `Ln.run`, from values
`ρ` holding the gate point's coordinates at `0x400`, the lane weights `L` at `0x1000`, the
per-round weights `W` at `0x3400`, the auxiliary block's round weights `Un` at `0x2c00`, the
dummy ports' round weights `D` at `0x3840`, the active-port weight `a` at `0x3820` and `γ²` at
`0x920` (`constantTail_run`):

* at `0xa80` the round gates' constant: `Σ_j L_j · Σ_k W_k + γ² L_0 Σ_k W'_k · bits(rc_k)`, where
  `W'_k = W_k + a u₁₂ Un_{k mod 12}` moves the auxiliary ports 2 and 3's first twelve rounds onto
  the last twelve round constants, and `bits(c)` is a constant's bits on the bit point (`bitsVal`);
* at registers 117 and 118 of the kernel's bank `Σ_k D_k` and `Σ_k D_k · bits(rc_k)`.

The block is split in three, as `P3RegularS03.constantPart_off` splits S03's: the lanes against the
per-round weights, the bit weights, and the rest; each part's polynomial identity is decided by
`P3PolyNorm` in `P3ExitTailParts`.
-/

namespace Dreggference.Evm.P3ExitTailRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3PolyNorm
open Dreggference.Evm.P3GateField (F)
open PanZk.Keccak.Keccak256Slab (rcF)
set_option autoImplicit false

/-! ## Stores elsewhere keep a word -/

mutual
theorem run_other (ρ : Nat → F) (b : Nat) : ∀ L : Ln, b ∉ L.writes → Ln.run L ρ b = ρ b
  | .put a x, h => by
    show (if b = a then _ else _) = _
    rw [if_neg fun (e : b = a) => h (by rw [e]; exact List.mem_singleton_self a)]
  | .seq l, h => runs_other ρ b l h

theorem runs_other (ρ : Nat → F) (b : Nat) : ∀ l : List Ln, b ∉ Ln.writess l → Ln.runs l ρ b = ρ b
  | [], _ => rfl
  | x :: l, h => by
    show Ln.runs l (Ln.run x ρ) b = ρ b
    rw [runs_other (Ln.run x ρ) b l fun m => h (List.mem_append_right _ m),
      run_other ρ b x fun m => h (List.mem_append_left _ m)]
end

/-! ## The values -/

theorem bits_eval (ρ : Nat → F) (u : List F) (hu : u.length = 20)
    (hB : ∀ i, i < 7 → ρ (bA i) = tab (u.take 6) (2 ^ i - 1)) (k : Nat) (hk : k < 24) :
    (bitsPx k).eval ρ = bitsVal (u.take 6) (rcF k) := by
  rw [bitsPx, P3PolyNorm.eval_sum, List.map_map, P3RegularS03.bitsVal_rc two_F _ (by simp [hu]) k hk]
  apply total_map_congr
  intro i hi
  rw [Function.comp_apply, P3RegularS03.eval_ite]
  split
  · exact hB i (List.mem_range.1 hi)
  · rfl

/-- **The constant tail.** -/
theorem constantTail_run (ρ : Nat → F) (u : List F) (hu : u.length = 20) (L W Un D : Nat → F) (a g2 : F)
    (hx : ∀ i, i < 20 → ρ (0x400 + 32 * i) = u.getD i zero) (hL : ∀ j, j < 25 → ρ (lA j) = L j)
    (hW : ∀ k, k < 24 → ρ (wA k) = W k) (hR : ∀ k, k < 24 → ρ (rA k) = Un k)
    (hD : ∀ k, k < 24 → ρ (dA k) = D k) (ha : ρ 0x3820 = a) (hg : ρ 0x920 = g2) :
    Ln.run P3ExitRegular.constantTail ρ 0xa80 =
        add (mul (total ((List.range 25).map L)) (total ((List.range 24).map W)))
          (mul (mul g2 (L 0)) (total ((List.range 24).map fun k =>
            mul (add (W k) (mul (mul a (u.getD 12 zero)) (Un (k % 12)))) (bitsVal (u.take 6) (rcF k))))) ∧
      Ln.run P3ExitRegular.constantTail ρ (0x4000 + 32 * 117) = total ((List.range 24).map D) ∧
      Ln.run P3ExitRegular.constantTail ρ (0x4000 + 32 * 118) =
        total ((List.range 24).map fun k => mul (D k) (bitsVal (u.take 6) (rcF k))) := by
  let ρA := Ln.run (.seq (ctl.take 1)) ρ
  let ρB := Ln.run (.seq ((ctl.drop 1).take 4)) ρA
  have hrun : Ln.run P3ExitRegular.constantTail ρ = Ln.run (.seq (ctl.drop 5)) ρB := by
    rw [constantTail_eq, P3RegularS03.run_seq, P3RegularS03.run_seq]
    conv => lhs; rw [ctl_split]
    rw [P3RoundLanes.runs_append, P3RoundLanes.runs_append]
    rfl
  -- words kept by the first two parts
  have kA : ∀ b, b ≠ 0xa80 → ρA b = ρ b := fun b hb => run_other ρ b _ fun m => hb (writesA b m)
  have kB : ∀ b, ¬ ((0x1800 ≤ b ∧ b < 0x18e0) ∨ b = 0xc00) → ρB b = ρA b := fun b hb =>
    run_other ρA b _ fun m => hb (writesB b m)
  have kAB : ∀ b, b ≠ 0xa80 → ¬ ((0x1800 ≤ b ∧ b < 0x18e0) ∨ b = 0xc00) → ρB b = ρ b := fun b h1 h2 =>
    (kB b h2).trans (kA b h1)
  have vx : ∀ i, i < 20 → ρA (0x400 + 32 * i) = u.getD i zero := fun i hi => (kA _ (by omega)).trans (hx i hi)
  have vU : (Us.map ρA) = u.take 6 := by
    rw [Us, List.map_map]
    apply List.ext_getElem
    · simp [hu]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, Function.comp_apply]
      have hi : i < 6 := by simpa using h1
      rw [vx i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
  have vB : ∀ i, i < 7 → ρB (bA i) = tab (u.take 6) (2 ^ i - 1) := fun i hi => by
    refine (ln_px ρA _ _ _ (partB_nf ⟨i, hi⟩)).trans ?_
    rw [eval_tab, vU]
  have vOff : ρB 0xa80 = mul (total ((List.range 25).map L)) (total ((List.range 24).map W)) := by
    rw [kB _ (by omega)]
    refine (ln_px ρ _ _ _ partA_nf).trans ?_
    show mul (Px.eval ρ (Px.sum _)) (Px.eval ρ (Px.sum _)) = _
    rw [P3PolyNorm.eval_sum, P3PolyNorm.eval_sum, List.map_map, List.map_map]
    congr 1
    · exact total_map_congr fun j hj => hL j (List.mem_range.1 hj)
    · exact total_map_congr fun k hk => hW k (List.mem_range.1 hk)
  have vW : ∀ k, k < 24 → ρB (wA k) = W k := fun k hk => by
    rw [kAB _ (by unfold wA; omega) (by unfold wA; omega)]; exact hW k hk
  have vR : ∀ k, k < 24 → ρB (rA k) = Un k := fun k hk => by
    rw [kAB _ (by unfold rA; omega) (by unfold rA; omega)]; exact hR k hk
  have vD : ∀ k, k < 24 → ρB (dA k) = D k := fun k hk => by
    rw [kAB _ (by unfold dA; omega) (by unfold dA; omega)]; exact hD k hk
  have vA : ρB 0x3820 = a := by rw [kAB _ (by decide) (by decide)]; exact ha
  have vG : ρB 0x920 = g2 := by rw [kAB _ (by decide) (by decide)]; exact hg
  have vL0 : ρB (lA 0) = L 0 := by rw [kAB _ (by decide) (by decide)]; exact hL 0 (by decide)
  have v12 : ρB (0x400 + 32 * 12) = u.getD 12 zero := by
    rw [kAB _ (by decide) (by decide)]; exact hx 12 (by decide)
  have bits := bits_eval ρB u hu vB
  rw [hrun]
  refine ⟨?_, (ln_px ρB _ _ _ partC_117).trans ?_,
    (ln_px ρB _ _ _ partC_118).trans ?_⟩
  · obtain ⟨ρC, hρC⟩ : ∃ ρC, ρC = Ln.run (.seq ((ctl.drop 5).take 1)) ρB := ⟨_, rfl⟩
    have hsplit : Ln.run (.seq (ctl.drop 5)) ρB = Ln.run (.seq (ctl.drop 6)) ρC := by
      rw [hρC, P3RegularS03.run_seq, P3RegularS03.run_seq, P3RegularS03.run_seq]
      conv => lhs; rw [← List.take_append_drop 1 (ctl.drop 5), List.drop_drop, show 5 + 1 = 6 from rfl]
      rw [P3RoundLanes.runs_append]
    rw [hsplit]
    refine (ln_px ρC _ _ _ partC_off).trans ?_
    have kC : ∀ b, ¬ ((0x3400 ≤ b ∧ b < 0x3700) ∨ (0xc00 ≤ b ∧ b < 0xce0) ∨ b = 0x4ea0 ∨ b = 0x4ec0) →
        ρC b = ρB b := fun b hb => by rw [hρC]; exact run_other ρB b _ fun m => hb (writesW b m)
    have bitsC := bits_eval ρC u hu fun i hi => (kC (bA i) (by unfold bA; omega)).trans (vB i hi)
    show add (ρC 0xa80) (mul (mul (ρC 0x920) (ρC (lA 0))) (Px.eval ρC (Px.sum _))) = _
    rw [kC 0xa80 (by decide), kC 0x920 (by decide), kC (lA 0) (by unfold lA; decide), vOff, vG, vL0,
      P3PolyNorm.eval_sum, List.map_map]
    have e : total ((List.range 24).map (Px.eval ρC ∘ fun k => Px.m (.v (wA k)) (bitsPx k))) =
        total ((List.range 24).map fun k =>
          mul (add (W k) (mul (mul a (u.getD 12 zero)) (Un (k % 12)))) (bitsVal (u.take 6) (rcF k))) :=
      total_map_congr fun k hk => by
        have hk := List.mem_range.1 hk
        show mul (ρC (wA k)) ((bitsPx k).eval ρC) = _
        rw [show ρC (wA k) = (wPx k).eval ρB by rw [hρC]; exact ln_px ρB _ _ _ (partW ⟨k, hk⟩), bitsC k hk]
        show mul (add (ρB (wA k)) (mul (mul (ρB 0x3820) (ρB (0x400 + 32 * 12))) (ρB (rA (k % 12))))) _ = _
        rw [vW k hk, vA, v12, vR _ (by omega)]
    rw [e]
  · rw [P3PolyNorm.eval_sum, List.map_map]
    exact total_map_congr fun k hk => vD k (List.mem_range.1 hk)
  · rw [P3PolyNorm.eval_sum, List.map_map]
    exact total_map_congr fun k hk => by
      have hk := List.mem_range.1 hk
      show mul (ρB (dA k)) ((bitsPx k).eval ρB) = _
      rw [vD k hk, bits k hk]

#assert_std_axioms run_other bits_eval constantTail_run

end Dreggference.Evm.P3ExitTailRun
