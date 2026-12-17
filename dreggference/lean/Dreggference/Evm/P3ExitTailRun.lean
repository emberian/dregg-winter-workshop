-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RegularS03
import Dreggference.Evm.P3ExitRegular

/-!
# What ExitP's constant tail computes

`P3ExitRegular.constantTail` runs after the two round blocks. Read through `Ln.run`, from values
`ρ` holding the gate point's coordinates at `0x400`, the lane weights `L` at `0x1000`, the
per-round weights `W` at `0x3400`, the auxiliary block's round weights `Un` at `0x2c00`, the
active-port weight `a` at `0x3820` and `γ²` at `0x920` (`constantTail_run`):

* at `0xa80` the round gates' constant: `Σ_j L_j · Σ_k W_k + γ² L_0 Σ_k W'_k · bits(rc_k)`, where
  `W'_k = W_k + a u₁₂ Un_{k mod 12}` moves the auxiliary ports 2 and 3's first twelve rounds onto
  the last twelve round constants, and `bits(c)` is a constant's bits on the bit point (`bitsVal`);
* at registers 119 and 120 of the kernel's bank `Σ_k Un_k` and `Σ_k Un_k · bits(rc_k)`.

The block is split in three, as `P3RegularS03.constantPart_off` splits S03's: the lanes against the
per-round weights, the bit weights, and the rest; each part's polynomial identity is decided by
`P3PolyNorm`.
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

/-! ## The block's parts -/

def ctl : List Ln := match P3ExitRegular.constantTail with | .seq l => l | _ => []

theorem constantTail_eq : P3ExitRegular.constantTail = .seq ctl := rfl

theorem ctl_split : ctl = ctl.take 1 ++ ((ctl.drop 1).take 4 ++ ctl.drop 5) := by
  conv => lhs; rw [← List.take_append_drop 1 ctl, ← List.take_append_drop 4 (ctl.drop 1)]
  rw [List.drop_drop]

def Us : List Nat := (List.range 6).map fun i => 0x400 + 32 * i
def wA (k : Nat) : Nat := 0x3400 + 32 * k
def rA (k : Nat) : Nat := 0x2c00 + 32 * k
def bA (k : Nat) : Nat := 0x1800 + 32 * k
def lA (j : Nat) : Nat := 0x1000 + 32 * j

/-- Round `k`'s constant bits, over the bit weights. -/
def bitsPx (k : Nat) : Px := Px.sum ((List.range 7).map fun i => if (rcF k).getLsbD (2 ^ i - 1) then .v (bA i) else .z)
/-- Round `k`'s weight after the auxiliary ports' move. -/
def wPx (k : Nat) : Px := .a (.v (wA k)) (.m (.m (.v 0x3820) (.v (0x400 + 32 * 12))) (.v (rA (k % 12))))
def offPx : Px :=
  .a (.v 0xa80) (.m (.m (.v 0x920) (.v (lA 0))) (Px.sum ((List.range 24).map fun k => .m (wPx k) (bitsPx k))))

theorem partA_nf : (toPx (lsub (.seq (ctl.take 1)) .ld 0xa80)).nf =
    (Px.m (Px.sum ((List.range 25).map fun j => .v (lA j))) (Px.sum ((List.range 24).map fun k => .v (wA k)))).nf := by
  decide +kernel

theorem partB_nf : ∀ k : Fin 7, (toPx (lsub (.seq ((ctl.drop 1).take 4)) .ld (bA k))).nf = (Px.tab Us (2 ^ k.val - 1)).nf := by
  decide +kernel

theorem partC_off : (toPx (lsub (.seq (ctl.drop 5)) .ld 0xa80)).nf = offPx.nf := by decide +kernel
theorem partC_119 : (toPx (lsub (.seq (ctl.drop 5)) .ld (0x4000 + 32 * 119))).nf =
    (Px.sum ((List.range 24).map fun k => .v (rA k))).nf := by decide +kernel
theorem partC_120 : (toPx (lsub (.seq (ctl.drop 5)) .ld (0x4000 + 32 * 120))).nf =
    (Px.sum ((List.range 24).map fun k => .m (.v (rA k)) (bitsPx k))).nf := by decide +kernel

theorem writesA : ∀ b ∈ (Ln.seq (ctl.take 1)).writes, b = 0xa80 := by decide
theorem writesB : ∀ b ∈ (Ln.seq ((ctl.drop 1).take 4)).writes, (0x1800 ≤ b ∧ b < 0x18e0) ∨ b = 0xc00 := by decide

#assert_std_axioms run_other partA_nf partB_nf partC_off partC_119 partC_120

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
theorem constantTail_run (ρ : Nat → F) (u : List F) (hu : u.length = 20) (L W Un : Nat → F) (a g2 : F)
    (hx : ∀ i, i < 20 → ρ (0x400 + 32 * i) = u.getD i zero) (hL : ∀ j, j < 25 → ρ (lA j) = L j)
    (hW : ∀ k, k < 24 → ρ (wA k) = W k) (hR : ∀ k, k < 24 → ρ (rA k) = Un k) (ha : ρ 0x3820 = a)
    (hg : ρ 0x920 = g2) :
    Ln.run P3ExitRegular.constantTail ρ 0xa80 =
        add (mul (total ((List.range 25).map L)) (total ((List.range 24).map W)))
          (mul (mul g2 (L 0)) (total ((List.range 24).map fun k =>
            mul (add (W k) (mul (mul a (u.getD 12 zero)) (Un (k % 12)))) (bitsVal (u.take 6) (rcF k))))) ∧
      Ln.run P3ExitRegular.constantTail ρ (0x4000 + 32 * 119) = total ((List.range 24).map Un) ∧
      Ln.run P3ExitRegular.constantTail ρ (0x4000 + 32 * 120) =
        total ((List.range 24).map fun k => mul (Un k) (bitsVal (u.take 6) (rcF k))) := by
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
  have vA : ρB 0x3820 = a := by rw [kAB _ (by decide) (by decide)]; exact ha
  have vG : ρB 0x920 = g2 := by rw [kAB _ (by decide) (by decide)]; exact hg
  have vL0 : ρB (lA 0) = L 0 := by rw [kAB _ (by decide) (by decide)]; exact hL 0 (by decide)
  have v12 : ρB (0x400 + 32 * 12) = u.getD 12 zero := by
    rw [kAB _ (by decide) (by decide)]; exact hx 12 (by decide)
  have bits := bits_eval ρB u hu vB
  rw [hrun]
  refine ⟨(ln_px ρB _ _ _ partC_off).trans ?_, (ln_px ρB _ _ _ partC_119).trans ?_,
    (ln_px ρB _ _ _ partC_120).trans ?_⟩
  · show add (ρB 0xa80) (mul (mul (ρB 0x920) (ρB (lA 0))) (Px.eval ρB (Px.sum _))) = _
    rw [vOff, vG, vL0, P3PolyNorm.eval_sum, List.map_map]
    have e : total ((List.range 24).map (Px.eval ρB ∘ fun k => Px.m (wPx k) (bitsPx k))) =
        total ((List.range 24).map fun k =>
          mul (add (W k) (mul (mul a (u.getD 12 zero)) (Un (k % 12)))) (bitsVal (u.take 6) (rcF k))) :=
      total_map_congr fun k hk => by
        have hk := List.mem_range.1 hk
        show mul (add (ρB (wA k)) (mul (mul (ρB 0x3820) (ρB (0x400 + 32 * 12))) (ρB (rA (k % 12)))))
          ((bitsPx k).eval ρB) = _
        rw [vW k hk, vA, v12, vR _ (by omega), bits k hk]
    rw [e]
  · rw [P3PolyNorm.eval_sum, List.map_map]
    exact total_map_congr fun k hk => vR k (List.mem_range.1 hk)
  · rw [P3PolyNorm.eval_sum, List.map_map]
    exact total_map_congr fun k hk => by
      have hk := List.mem_range.1 hk
      show mul (ρB (rA k)) ((bitsPx k).eval ρB) = _
      rw [vR k hk, bits k hk]

#assert_std_axioms bits_eval constantTail_run

end Dreggference.Evm.P3ExitTailRun
