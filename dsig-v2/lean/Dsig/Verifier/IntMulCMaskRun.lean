import Dsig.Verifier.IntMulCBitPhase

/-! # The compiled receiver's mask check

`IntMulC.receive`'s token `t28` is `omegaMask` after the mask value (`bT27`); `t29` checks the
mask gather's last claim against `Ω_M~(ρ_m)` times the sent mask value.

* `omegaMask_eq`: from any token whose list holds `θ`, the powers of `η`, `γ`, the first batch's
  leaf points (`IntMulCOmegaRun.Reads`) and `ρ_m`, `omegaMask` appends the basis folds, the five
  mask word weights of every column (`maskW`, in column order) and last the extension at `ρ_m` of
  `Plan.maskRuns`' `Ω`, the value `Plan.bitPhase`'s `maskFinal` checks.
-/

namespace Dsig.Verifier.IntMulCMaskRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun Dsig.Verifier.IntMulCOmegaRun Dsig.Verifier.IntMulCBitPhase
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-! ## Lists of blocks -/

section Lists

omit [DecidableEq F] in
theorem flatMapL_blocks (len : Nat → Nat) (B : Nat → List F) : ∀ K,
    (List.range K).flatMap (fun k => (List.range (len k)).flatMap (fun i => B (blockOff len k + i)))
      = (List.range (blockOff len K)).flatMap B
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMapL_blocks len B K, List.flatMap_singleton,
      show blockOff len (K + 1) = blockOff len K + len K from rfl, List.range_add, List.flatMap_append,
      List.flatMap_map]

omit [DecidableEq F] in
theorem flatMapW_length (w : Nat) (h : Nat → Nat → F) : ∀ N,
    ((List.range N).flatMap fun c => (List.range w).map (h c)).length = w * N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ (n := N), List.flatMap_append, List.flatMap_singleton, List.length_append,
      flatMapW_length w h N]
    simp [Nat.mul_succ]

omit [DecidableEq F] in
theorem flatMapW_getD (w : Nat) (h : Nat → Nat → F) : ∀ N c u, c < N → u < w →
    ((List.range N).flatMap fun c => (List.range w).map (h c)).getD (u + w * c) zero = h c u
  | 0, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | N + 1, c, u, hc, hu => by
    rw [List.range_succ (n := N), List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
    · have hle : w * (c + 1) ≤ w * N := Nat.mul_le_mul_left _ hc
      rw [Nat.mul_succ] at hle
      rw [getD_left _ _ _ (by rw [flatMapW_length]; omega), flatMapW_getD w h N c u hc hu]
    · subst hc
      rw [show u + w * c = ((List.range c).flatMap fun c => (List.range w).map (h c)).length + u by
        rw [flatMapW_length]; omega, getD_mid, IntMulCSound.getD_range_map _ _ _ hu]

theorem blockOff_mul (w : Nat) (len : Nat → Nat) : ∀ K, blockOff (fun i => w * len i) K = w * blockOff len K
  | 0 => rfl
  | K + 1 => by
    show blockOff (fun i => w * len i) K + w * len K = w * (blockOff len K + len K)
    rw [blockOff_mul w len K, Nat.mul_add]

end Lists

/-! ## The mask word weights -/

section Weights

variable (env) in
/-- Word `u` of column `c` of the mask: the weights at `θ` of its two runs `2 c` and `2 c + 1`
(`Plan.maskRuns`). -/
noncomputable def maskW (y : LeafC F) (η : F) (θ : List F) (c u : Nat) : F :=
  add (mle (((decode env.w).maskRuns env.basis).wTab y η (2 * c) u) θ)
    (mle (((decode env.w).maskRuns env.basis).wTab y η (2 * c + 1) u) θ)

/-- Column `i` of product `k` of group `g`: its word `u`'s weight as `maskCols` sums it. -/
theorem maskW_cols (y : LeafC F) (η : F) (θ : List F) (hθ : θ.length = 6) (g k i u : Nat)
    (hg : g < (decode env.w).G) (hk : k < ((decode env.w).grp g).K) (hi : i < ((decode env.w).grp g).lb k)
    (hu : u < (decode env.w).d) :
    maskW env y η θ ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i)) u
      = add (sumTo (fun j => mul (eqTab θ j) (mul (npow η (2 * (decode env.w).K + (decode env.w).G + g))
            (mul (eqTab (rhoOf (decode env.w).n (lcX3 y) g) (blockOff ((decode env.w).grp g).lb k + i))
              (env.basis (j + 64 * u))))) 64)
          (sumTo (fun j => mul (eqTab θ j) (mul (npow η (2 * (decode env.w).K + 2 * (decode env.w).G))
            (mul (eqTab (lcGam y) ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i)))
              (sqIter (env.basis (j + 64 * u)) (((decode env.w).grp g).lb k - 1 - i))))) 64) := by
  unfold maskW
  rw [← sum64_mle θ hθ, ← sum64_mle θ hθ]
  have hc := colOf_blocks (decode env.w) g k i hg hk hi
  have hj := jcol_blocks (decode env.w) g k i hg hk hi
  generalize (decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i) = c at hc hj ⊢
  have e1 : 2 * c % 2 = 0 := by omega
  have e2 : (2 * c + 1) % 2 = 1 := by omega
  have e3 : 2 * c / 2 = c := by omega
  have e4 : (2 * c + 1) / 2 = c := by omega
  congr 1 <;> apply sumTo_congr <;> intro j hj' <;>
    simp only [Runs.wTab, Plan.maskRuns, e1, e2, e3, e4, hc, hj,
      show j + 64 * u < 64 * (decode env.w).d by omega, ite_true,
      Nat.one_ne_zero, ite_false]

end Weights

/-! ## `omegaMask` -/

section Mask

variable (hW : WordsOk env.w) {y : LeafC F} {η : F} {θ ρw ρm : List F} {thN epN rwN r2N wcN gN rmN : Nat}
  {lp0 lp1 : Nat → Nat} (t : Tok env) (hR : Reads env y η θ ρw thN epN rwN r2N wcN lp0 lp1 t.s)
  (hγ : gN + (decode env.w).kb ≤ t.s.length ∧ vec t.s gN (decode env.w).kb = lcGam y)
  (hrm : rmN + (decode env.w).mm ≤ t.s.length ∧ vec t.s rmN (decode env.w).mm = ρm)
  (hL : t.s.length < 2 ^ 40) (sb0 : UInt64)
  (hs0 : ∀ t, t < 2 * (decode env.w).G → IntMulC.leafPt sb0 (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env))
    (IntMulC.dMax (Model env) false) (UInt64.ofNat t) = UInt64.ofNat (lp0 t))
include hW hR hγ hrm hL hs0

/-- **`Ω_M~(ρ_m)`**: `omegaMask` appends the basis folds and every column's mask word weights,
then the extension at `ρ_m` of `Plan.maskRuns`' `Ω` at the claims `y`, `η` and `θ`. -/
theorem omegaMask_eq (mbit : Nat → Bool) : ∃ L : List F,
    IntMulC.omegaMask (H := Model env) t sb0 (UInt64.ofNat thN) (UInt64.ofNat epN) (UInt64.ofNat gN) (UInt64.ofNat rmN)
      = St.mk (t.s ++ L ++ [mle (((decode env.w).maskRuns env.basis).omega ((decode env.w).maskWords mbit) y η θ) ρm])
        t.d t.ok ∧ L.length ≤ 2 ^ 38 := by
  have hG := G_lt hW; have hLB := LB_le hW; have hK := K_le hW; have hkb := kb_le' hW; have hmm := mm_le hW
  have hn := n_le hW
  have hθ : θ.length = 6 := by rw [← hR.th.2, vec_length]
  have hρ : ρm.length = (decode env.w).mm := by rw [← hrm.2, vec_length]
  have hJ : maxDepth (jG env) (decode env.w).G ≤ 320 := maxDepth_le _ _ _ fun g hg => jG_le hW g hg
  have hjM : IntMulC.maxW (IntMulC.gOf (Model env)) (fun g => IntMulC.lbMax (Model env) (IntMulC.grp (Model env) g))
      = UInt64.ofNat (maxDepth (jG env) (decode env.w).G) := by
    rw [gOf_eq]
    exact maxW_eq _ _ _ (by omega) (fun i hi => lbMax_eq hW i hi) (fun i hi => by have := jG_le hW i hi; omega)
  have hth := hR.th
  have hep := hR.ep
  generalize hBF : ((List.range (maxDepth (jG env) (decode env.w).G)).flatMap fun j =>
    (List.range (decode env.w).d).map (basisFold env θ j)) = BF
  have hBFl : BF.length = (decode env.w).d * maxDepth (jG env) (decode env.w).G := by
    rw [← hBF]; exact flatMapW_length _ _ _
  have hMWl := flatMapW_length (decode env.w).d (maskW env y η θ) (decode env.w).LB
  generalize hMW : ((List.range (decode env.w).LB).flatMap fun c => (List.range (decode env.w).d).map (maskW env y η θ c)) = MW at hMWl
  have hD : (decode env.w).d ≤ 5 := hW.d_le
  have hD' : wd env.w 3 ≤ 5 := hW.d_le
  have hDJ : (decode env.w).d * maxDepth (jG env) (decode env.w).G ≤ 5 * maxDepth (jG env) (decode env.w).G :=
    Nat.mul_le_mul_right _ hD
  have hDLB : (decode env.w).d * (decode env.w).LB ≤ 5 * (decode env.w).LB := Nat.mul_le_mul_right _ hD
  refine ⟨BF ++ MW, ?_, by simp only [List.length_append, hBFl, hMWl]; omega⟩
  unfold IntMulC.omegaMask
  dsimp only
  rw [hjM, dOf_at, len_def, basisTab_eq t _ _ _ (by rw [u_ofNat (by omega)]; exact hD')
    (by rw [u_ofNat (by omega)]; exact hth.1)]
  rw [u_ofNat (show thN < 2 ^ 64 by omega), hth.2, u_ofNat (show maxDepth (jG env) (decode env.w).G < 2 ^ 64 by omega),
    u_ofNat (show wd env.w 3 < 2 ^ 64 by omega), ← Dsig.Verifier.IntMulCDyn.decode_d, hBF]
  have hMWb : ((List.range (decode env.w).G).flatMap fun g => (List.range ((decode env.w).LBg g)).flatMap
      fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + i))) = MW := by
    rw [← hMW]; exact flatMapL_blocks (decode env.w).LBg (fun c => (List.range (decode env.w).d).map (maskW env y η θ c)) _
  rw [gOf_eq (env := env)]
  rw [loop_blocks (env := env) _ _ _ (fun g => (List.range ((decode env.w).LBg g)).flatMap
      fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + i))) ?hf]
  case hf =>
    intro g hg
    rw [u_ofNat (by omega)] at hg
    simp only []
    rw [kOf_eq hW g hg]
    have hKg := K_lt hW g hg
    rw [← gOf_eq (env := env), show (2 : UInt64) * UInt64.ofNat g = UInt64.ofNat (2 * g) by rw [UInt64.ofNat_mul]; rfl,
      hs0 (2 * g) (by omega), gOf_eq (env := env), nOf_eq (env := env), kbG_eq hW g hg, kb_eq hW, kTot_eq hW, lit2]
    simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
    have hB : ((List.range ((decode env.w).grp g).K).flatMap fun k => (List.range (((decode env.w).grp g).lb k)).flatMap
        fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i))))
        = (List.range ((decode env.w).LBg g)).flatMap fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + i)) :=
      flatMapL_blocks ((decode env.w).grp g).lb (fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + i))) _
    rw [loop_blocks (env := env) _ _ _ (fun k => (List.range (((decode env.w).grp g).lb k)).flatMap
      fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i)))) ?hk]
    case hk =>
      intro k hk
      rw [u_ofNat (by omega)] at hk
      simp only []
      have hlb := lb_bd hW g hg k hk
      have hkl : blockOff ((decode env.w).grp g).lb k + ((decode env.w).grp g).lb k ≤ (decode env.w).LBg g :=
        off_lt _ hk (Nat.le_refl _)
      have hcl : (decode env.w).cOff g + (decode env.w).LBg g ≤ (decode env.w).LB := off_lt (decode env.w).LBg hg (Nat.le_refl _)
      have hlbJ : ((decode env.w).grp g).lb k ≤ maxDepth (jG env) (decode env.w).G :=
        Nat.le_trans (le_maxDepth _ _ _ hk) (le_maxDepth (jG env) _ g hg)
      rw [sumW_eq k _ (((decode env.w).grp g).lb) (by omega) (fun i hi => by
          rw [lbOf_eq hW g hg i (by omega), u_ofNat (by have := (lb_bd hW g hg i (by omega)).2; omega)]),
        lbOf_eq hW g hg k hk, colOf_eq hW g hg k (Nat.le_of_lt hk)]
      -- the list so far
      have hXg : ((List.range g).flatMap fun g => (List.range ((decode env.w).LBg g)).flatMap
          fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + i))).length = (decode env.w).d * (decode env.w).cOff g := by
        rw [flatMap_len, show (decode env.w).d * (decode env.w).cOff g = (decode env.w).d * blockOff (decode env.w).LBg g from rfl,
          ← blockOff_mul]
        exact blockOff_congr _ _ _ fun i _ => flatMapW_length (decode env.w).d (fun i' => maskW env y η θ ((decode env.w).cOff i + i')) _
      have hXk : ((List.range k).flatMap fun k => (List.range (((decode env.w).grp g).lb k)).flatMap
          fun i => (List.range (decode env.w).d).map (maskW env y η θ ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb k + i)))).length
          = (decode env.w).d * blockOff ((decode env.w).grp g).lb k := by
        rw [flatMap_len, ← blockOff_mul]
        exact blockOff_congr _ _ _ fun i _ =>
          flatMapW_length (decode env.w).d (fun i' => maskW env y η θ ((decode env.w).cOff g + (blockOff ((decode env.w).grp g).lb i + i'))) _
      generalize hX : t.s ++ BF ++ _ ++ _ = X
      have hXl : X.length = t.s.length + (decode env.w).d * maxDepth (jG env) (decode env.w).G
          + (decode env.w).d * (decode env.w).cOff g + (decode env.w).d * blockOff ((decode env.w).grp g).lb k := by
        rw [← hX]; simp only [List.length_append, hBFl, hXg, hXk]
      have hpX : t.s ++ BF <+: X := by rw [← hX, List.append_assoc]; exact List.prefix_append _ _
      have hpt : t.s <+: X := (List.prefix_append _ _).trans hpX
      simp only [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, hX]
      have hJ64 : maxDepth (jG env) (decode env.w).G < 2 ^ 64 := by omega
      have hlp := (hR.l0 (2 * g) (by omega)).1
      have hd0 : (decode env.w).d0 (2 * g) = ((decode env.w).grp g).kb := by
        unfold Plan.d0; simp only [show 2 * g % 2 = 0 by omega, ite_true, show 2 * g / 2 = g by omega]
      rw [hd0] at hlp
      have hDc : (decode env.w).d * (decode env.w).cOff g ≤ 5 * (decode env.w).cOff g := Nat.mul_le_mul_right _ hD
      have hDb : (decode env.w).d * blockOff ((decode env.w).grp g).lb k ≤ 5 * blockOff ((decode env.w).grp g).lb k :=
        Nat.mul_le_mul_right _ hD
      rw [maskCols_basisTab t (St.mk X t.d t.ok) (UInt64.ofNat thN) (UInt64.ofNat (decode env.w).d)
        (UInt64.ofNat (maxDepth (jG env) (decode env.w).G))
        _ _ _ _ _ _ _ _ _ (by rw [u_ofNat (by omega)]; exact hD) (by simp (disch := omega) only [u_ofNat]; omega)
        (by rw [basisTab_eq t _ _ _ (by rw [u_ofNat (by omega)]; exact hD) (by simp (disch := omega) only [u_ofNat]; omega)]
            simp (disch := omega) only [u_ofNat]; rw [hth.2, hBF]; exact hpX)
        (by simp (disch := omega) only [u_ofNat]; omega) (by simp (disch := omega) only [u_ofNat]; omega)
        (by simp (disch := omega) only [u_ofNat]; omega) (by simp (disch := omega) only [u_ofNat]; omega)
        (by simp (disch := omega) only [u_ofNat]; omega) (by simp only []; omega)
        (by simp (disch := omega) only [u_ofNat]; omega) (by simp (disch := omega) only [u_ofNat]; omega)]
      have hrho : vec X (lp0 (2 * g) + (decode env.w).n) ((decode env.w).grp g).kb = rhoOf (decode env.w).n (lcX3 y) g := by
        have e := (hR.l0 (2 * g) (by omega)).2
        rw [hd0, vec_add] at e
        rw [vec_pre hpt (by omega)]
        show _ = (((lcBt0 y).2.2 (2 * g)).1.drop (decode env.w).n)
        rw [← e, List.drop_left' (vec_length _ _ _)]
      have hγX : vec X gN (decode env.w).kb = lcGam y := by rw [vec_pre hpt hγ.1, hγ.2]
      have hA : X.getD (epN + 2 * (decode env.w).K + (decode env.w).G + g) zero
          = npow η (2 * (decode env.w).K + (decode env.w).G + g) := by
        rw [show epN + 2 * (decode env.w).K + (decode env.w).G + g = epN + (2 * (decode env.w).K + (decode env.w).G + g) by omega,
          getD_pre hpt (by omega), hep.2 _ (by omega)]
      have hC : X.getD (epN + 2 * (decode env.w).K + 2 * (decode env.w).G) zero
          = npow η (2 * (decode env.w).K + 2 * (decode env.w).G) := by
        rw [show epN + 2 * (decode env.w).K + 2 * (decode env.w).G = epN + (2 * (decode env.w).K + 2 * (decode env.w).G) by omega,
          getD_pre hpt (by omega), hep.2 _ (by omega)]
      simp (disch := omega) only [u_ofNat]
      simp only [hth.2, hrho, hγX, hA, hC, St.mk.injEq, List.append_cancel_left_eq, and_true]
      simp only [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      apply List.map_congr_left
      intro u hu
      rw [List.mem_range] at hu
      rw [maskW_cols y η θ hθ g k i u hg hk hi hu]
      simp only [Nat.add_assoc]
    rw [u_ofNat (by omega), hB]
    simp only [List.range_succ (n := g), List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have hmmE := mm_eq hW
  rw [dOf_at, lbTot_eq hW, ← UInt64.ofNat_mul, ← Dsig.Verifier.IntMulCDyn.decode_d] at hmmE
  rw [u_ofNat (show (decode env.w).G < 2 ^ 64 by omega), hMWb, lbTot_eq hW, ← UInt64.ofNat_mul, hmmE, len_def]
  have hl1 : (t.s ++ BF).length = t.s.length + (decode env.w).d * maxDepth (jG env) (decode env.w).G := by
    rw [List.length_append, hBFl]
  have hwm : (UInt64.ofNat (t.s ++ BF).length).toNat + (UInt64.ofNat ((decode env.w).d * (decode env.w).LB)).toNat < 2 ^ 64 := by
    rw [u_ofNat (by omega), u_ofNat (by omega)]; omega
  rw [maskGather_eq _ _ _ _ _ hwm]
  simp only [u_ofNat (show (t.s ++ BF).length < 2 ^ 64 by omega), u_ofNat (show rmN < 2 ^ 64 by omega),
    u_ofNat (show (decode env.w).mm < 2 ^ 64 by omega), u_ofNat (show (decode env.w).d * (decode env.w).LB < 2 ^ 64 by omega)]
  rw [vec_left _ _ _ _ (by omega), vec_left _ _ _ _ hrm.1, hrm.2,
    maskOmega_mle _ _ _ _ _ _ _ hρ, sumTo_split]
  simp only [List.append_assoc, St.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true]
  apply sumTo_congr
  intro c hc
  apply sumTo_congr
  intro u hu
  rw [← List.append_assoc, getD_mid, ← hMW, flatMapW_getD _ _ _ _ _ hc hu, Nat.add_comm u]
  rfl

end Mask

/-! ## The mask check at the receiver's positions -/

local infixl:65 " ⊟ " => IntMulC.Ops.sub
local infixl:70 " ⊠ " => IntMulC.Ops.mul

section MaskDefs

variable (env)

/-- `Ω_M~(ρ_m)`, as `receive` computes it after the mask value. -/
noncomputable def bT28 (t3 : Tok env) : Tok env :=
  IntMulC.omegaMask (H := Model env) (bT27 env t3) (sb0 env t3) (IntMulC.Ops.len (H := Model env) (bT17 env t3))
    (IntMulC.Ops.len (H := Model env) (bT15 env t3)) (IntMulC.Ops.len (H := Model env) (cT5 env t3))
    (IntMulC.Ops.len (H := Model env) (bT25 env t3))

/-- The mask check: the mask gather's last claim against `Ω_M~(ρ_m)` times the mask value. -/
noncomputable def bT29 (t3 : Tok env) : Tok env :=
  IntMulC.Ops.assertZero (bT28 env t3)
    ((IntMulC.Ops.get (bT28 env t3) (IntMulC.Ops.len (H := Model env) (bT25 env t3) - 1) : Model env) ⊟
      IntMulC.top (H := Model env) (bT28 env t3) ⊠
        IntMulC.Ops.get (bT28 env t3) (IntMulC.Ops.len (H := Model env) (bT26 env t3)))

end MaskDefs

section MaskTokens

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
  (hLb : (b2Fn env t3).s.length < 2 ^ 39)
  (hNm : (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length)
include hW h hL hN hcap hbt hbt1 hLb hNm

/-- `t27`'s list extends `t22`'s by the segment check's entries, the mask rounds, `ρ_m` and the
mask value. -/
theorem shape27 : ∃ L : List F, (bT27 env t3).s = (bT22 env t3).s ++ L ∧ L.length ≤ 2 ^ 38 + 2 ^ 8 ∧
    (bT27 env t3).s.length = (bT25 env t3).s.length + (decode env.w).mm + 1 ∧
    vec (bT27 env t3).s (bT25 env t3).s.length (decode env.w).mm = rmv env t3 := by
  have hmm := mm_le hW
  have hr := rmv_length hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  obtain ⟨L, hs, hl, _⟩ := bT24_shape hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have e25 := bT25_s hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l25 := bT25_len hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have e27 : (bT27 env t3).s = (bT25 env t3).s ++ rmv env t3 ++ [mvv env t3] := by
    rw [bT27_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
  refine ⟨L ++ (fmv env t3 :: rBlock (maskQ env t3) 2 [] (fmv env t3) (rmv env t3)) ++ rmv env t3 ++ [mvv env t3], ?_, ?_, ?_, ?_⟩
  · rw [e27, e25, hs]; simp only [List.append_assoc, List.cons_append]
  · have := rBlock_length (maskQ env t3) 2 (rmv env t3) [] (fmv env t3)
    rw [hr] at this
    simp only [List.length_append, List.length_cons, List.length_nil, this]
    omega
  · rw [e27]; simp [hr]; omega
  · rw [e27, vec_left _ _ _ _ (by simp [hr]), ← Nat.add_zero (bT25 env t3).s.length, vec_mid, ← hr, vec_self]

theorem len27 : (bT27 env t3).s.length < 2 ^ 40 := by
  obtain ⟨L, hs, hl, _⟩ := shape27 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l22 := len22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb (by omega)
  rw [hs, List.length_append]; omega

/-- **`Ω_M~(ρ_m)` after the mask value**: `omegaMask` appends entries ending in the extension at
`ρ_m` of `Plan.maskRuns`' `Ω` at the claims the second batch leaves, `η` and `θ`. -/
theorem bT28_eq (mbit : Nat → Bool) : ∃ L : List F, bT28 env t3 = St.mk ((bT27 env t3).s ++ L ++
    [mle (((decode env.w).maskRuns env.basis).omega ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) (etv env t3)
      (thv env t3)) (rmv env t3)]) (bT27 env t3).d (bT27 env t3).ok ∧ L.length ≤ 2 ^ 38 := by
  have hkb := kb_le' hW
  have hNb : (b2Fn env t3).d + 7 + (decode env.w).m ≤ env.ch.length := by omega
  have hN8 := hN8 hW t3 h hL hN
  have hR := reads22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb
  obtain ⟨L, hs, hl, hl27, hv⟩ := shape27 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have hp : (bT22 env t3).s <+: (bT27 env t3).s := by rw [hs]; exact List.prefix_append _ _
  -- `γ` sits below `t11`
  have hL40 : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have pB : (colFn env t3).s <+: (b2Fn env t3).s := batch_grows _ _ _ _ _
  have p2 : (b2Fn env t3).s <+: (bT27 env t3).s := by
    refine List.IsPrefix.trans ?_ hp
    rw [bT22_eq hW t3 hL40 hNb, bT21_eq hW t3 hL40 hNb, bT20_s hW t3 hL40 hNb, bT19_eq hW t3 hL40 (by omega),
      bT18_eq hW t3 hL40 (by omega), bT17_s hW t3 hL40 (by omega), bT16_eq hW t3 (by omega)]
    simp only [List.append_assoc]; exact List.prefix_append _ _
  have p11 : (cT11 env t3).s <+: (bT27 env t3).s := by
    refine List.IsPrefix.trans ?_ (pB.trans p2)
    rw [colFn_eq hW t3 h hL hN8, cT12_eq hW t3 h hL hN8, List.append_assoc]; exact List.prefix_append _ _
  have hg : (cT5 env t3).s.length + (decode env.w).kb ≤ (bT27 env t3).s.length := by
    have := ((pre11 hW t3 h hL hN8).2.1.trans p11).length_le; rw [cT6_len hW] at this; exact this
  have hγ := (reads11 hW t3 h hL hN8 _ p11).1
  have l27 := len27 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  unfold bT28
  rw [len_def, len_def, len_def, len_def]
  exact omegaMask_eq hW (bT27 env t3) (hR.mono hp) ⟨hg, hγ⟩ ⟨by omega, hv⟩ l27 (sb0 env t3)
    (fun t _ => leafPt_eq hW t3 h hL t) mbit

/-- **The mask check**: `t29` keeps `t28`'s list and challenges and conjoins `maskFinal`'s
equation: the mask gather's last claim is `Ω_M~(ρ_m)` times the sent mask value. -/
theorem bT29_eq (mbit : Nat → Bool) : ∃ L : List F, bT29 env t3 = St.mk ((bT27 env t3).s ++ L ++
    [mle (((decode env.w).maskRuns env.basis).omega ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) (etv env t3)
      (thv env t3)) (rmv env t3)]) ((b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm)
    ((bT24 env t3).ok && decide (scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3)
      = mul (mle (((decode env.w).maskRuns env.basis).omega ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt)
        (etv env t3) (thv env t3)) (rmv env t3)) (mvv env t3))) ∧ L.length ≤ 2 ^ 38 := by
  have hmm := mm_le hW
  obtain ⟨L, hL', hl⟩ := bT28_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm mbit
  have l27 := len27 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l25 := bT25_len hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have hr := rmv_length hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have e27 := bT27_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have e26 := bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l26 : (bT26 env t3).s.length = (bT25 env t3).s.length + (decode env.w).mm := by rw [e26]; simp [hr]
  have l27' : (bT27 env t3).s.length = (bT26 env t3).s.length + 1 := by rw [e27]; simp
  have g1 : (bT28 env t3).s.getD ((bT25 env t3).s.length - 1) zero = scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3) := by
    rw [hL', List.append_assoc, getD_left _ _ _ (by omega), e27, getD_left _ _ _ (by omega), e26,
      getD_left _ _ _ (by omega), show (bT25 env t3).s.length - 1 = (bT24 env t3).s.length + 4 * (decode env.w).mm by omega,
      bT25_claim hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
  have g2 : (bT28 env t3).s.getD (bT26 env t3).s.length zero = mvv env t3 := by
    rw [hL', List.append_assoc, getD_left _ _ _ (by omega), e27, getD_concat _ _ _ rfl]
  have g3 : (IntMulC.top (H := Model env) (bT28 env t3) : F) = mle (((decode env.w).maskRuns env.basis).omega
      ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rmv env t3) := by
    rw [hL']; exact top_eq (St.mk ((bT27 env t3).s ++ L) _ _) _ (by simp; omega)
  refine ⟨L, ?_, hl⟩
  have hp1 : (UInt64.ofNat (bT25 env t3).s.length - 1).toNat = (bT25 env t3).s.length - 1 := by
    rw [u_sub (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega)]; rfl
  have hp2 : (UInt64.ofNat (bT26 env t3).s.length).toNat = (bT26 env t3).s.length := u_ofNat (by omega)
  unfold bT29
  rw [assertZero_def]
  simp only [sub_def, mul_def, get_def, len_def, hp1, hp2, g1, g2, g3]
  rw [hL']
  simp only [e27, LawfulIntegralDomain.sub_eq_zero_iff]

end MaskTokens

end Dsig.Verifier.IntMulCMaskRun

#assert_std_axioms Dsig.Verifier.IntMulCMaskRun.omegaMask_eq Dsig.Verifier.IntMulCMaskRun.maskW_cols
  Dsig.Verifier.IntMulCMaskRun.bT28_eq Dsig.Verifier.IntMulCMaskRun.bT29_eq
