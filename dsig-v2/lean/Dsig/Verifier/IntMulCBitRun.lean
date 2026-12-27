import Dsig.Verifier.IntMulCColPhase

/-! # The compiled receiver's bit phase

The receiver's last phase (`IntMulC.receive` from the second batch's end `b2Fn t3`): `η` and its
powers, the batched target, the bit sum-check (message `16`), `θ`, the split (message `19`), the
segment's gather (messages `17`, `18`) and the mask's (messages `20`, `21`). `bT15` … `bT29` are its
tokens as functions of the token `t3` the first batch leaves, each position written as
`receive` computes it (`len` of the earlier tokens).

* `bT16_eq`: `η` and its `2 K + 2 G + 1` powers.
* `tgt_eq`: the compiled target is `Plan.batch`'s `Batch.target` on the claims
  `(bt1, colOutAt t3 bt)` the second batch leaves.
-/

namespace Dsig.Verifier.IntMulCBitRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

local infixl:65 " ⊞ " => IntMulC.Ops.add
local infixl:65 " ⊟ " => IntMulC.Ops.sub
local infixl:70 " ⊠ " => IntMulC.Ops.mul

/-! ## The phase's tokens, as `receive` writes them -/

section Defs

variable (env)

/-- Where the second batch's state starts. -/
noncomputable def sb1 (t3 : Tok env) : UInt64 :=
  IntMulC.Ops.len (H := Model env) (b2Fn env t3) -
    IntMulC.stateSize (IntMulC.nOf (Model env)) (IntMulC.kTot (Model env)) (IntMulC.dMax (Model env) true)
      (IntMulC.dMax (Model env) true)

/-- The number of batched claims, `2 K + 2 G + 1`. -/
noncomputable def ngC : UInt64 := 2 * IntMulC.kTot (Model env) + 2 * IntMulC.gOf (Model env) + 1

noncomputable def bT15 (t3 : Tok env) : Tok env := IntMulC.Ops.draw (H := Model env) (b2Fn env t3)

noncomputable def bT16 (t3 : Tok env) : Tok env :=
  IntMulC.pushAll (H := Model env) (bT15 env t3) (ngC env) fun t' q =>
    if q == 0 then IntMulC.one
    else IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (b2Fn env t3)) ⊠
      IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (bT15 env t3) + q - 1)

/-- The compiled batched target. -/
noncomputable def tgtC (t3 : Tok env) : Model env :=
  let kN := IntMulC.kTot (Model env)
  let gN := IntMulC.gOf (Model env)
  let n := IntMulC.nOf (Model env)
  let t16 := bT16 env t3
  let epB := IntMulC.Ops.len (H := Model env) (bT15 env t3)
  IntMulC.sum (ngC env) fun q =>
    IntMulC.Ops.get t16 (epB + q) ⊠
      (if q < kN then IntMulC.Ops.get t16 (IntMulC.leafY (sb1 env t3) n (IntMulC.dMax (Model env) true) q) ⊞ IntMulC.one
       else if q < kN + gN then
         IntMulC.Ops.get t16 (IntMulC.leafY (sb0 env t3) n (IntMulC.dMax (Model env) false) (2 * (q - kN) + 1)) ⊞ IntMulC.one
       else if q < 2 * kN + gN then
         IntMulC.Ops.get t16 (IntMulC.Ops.len (H := Model env) (cT10 env t3) + kN + (q - kN - gN))
       else if q < 2 * kN + 2 * gN then
         IntMulC.Ops.get t16 (IntMulC.Ops.len (H := Model env) (cT4 env t3) + 2 * (q - 2 * kN - gN) + 1)
       else IntMulC.Ops.get t16 (IntMulC.Ops.len (H := Model env) (cT6 env t3)))

end Defs

/-! ## `η` and its powers -/

section Pow

variable (hW : WordsOk env.w) (t3 : Tok env)
include hW

theorem ngC_eq : ngC env = UInt64.ofNat (2 * (decode env.w).K + 2 * (decode env.w).G + 1) := by
  unfold ngC
  rw [kTot_eq hW, gOf_eq (env := env), show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl,
    ← UInt64.ofNat_mul, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]

/-- **`η` and its powers**: the draw, then `η^q` for `q < 2 K + 2 G + 1`. -/
theorem bT16_eq (hL : (b2Fn env t3).s.length < 2 ^ 41) :
    bT16 env t3 = St.mk ((b2Fn env t3).s ++ [env.ch.getD (b2Fn env t3).d zero] ++
        (List.range (2 * (decode env.w).K + 2 * (decode env.w).G + 1)).map (npow (env.ch.getD (b2Fn env t3).d zero)))
      ((b2Fn env t3).d + 1) (b2Fn env t3).ok := by
  have hK := K_lt20 hW; have hG := G_lt hW
  generalize hβ : env.ch.getD (b2Fn env t3).d zero = β
  unfold bT16
  rw [ngC_eq hW]
  have h15 : bT15 env t3 = St.mk ((b2Fn env t3).s ++ [β]) ((b2Fn env t3).d + 1) (b2Fn env t3).ok := by
    unfold bT15; rw [draw_def, hβ]
  refine (pushAll_eq _ _ _ (npow β) ?_).trans (by rw [u_ofNat (by omega), h15])
  intro k hk
  rw [u_ofNat (by omega)] at hk
  rw [u_beq0 k (by omega)]
  rcases k with _ | k
  · rfl
  · simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, get_def, mul_def, len_def, h15]
    simp only [List.length_append, List.length_singleton]
    have e1 : (UInt64.ofNat ((b2Fn env t3).s.length + 1) + UInt64.ofNat (k + 1) - 1).toNat = (b2Fn env t3).s.length + 1 + k := by
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, ← UInt64.ofNat_sub (by omega),
        u_ofNat (by omega)]; omega
    rw [e1, u_ofNat (by omega)]
    have g1 : ((b2Fn env t3).s ++ [β] ++ (List.range (k + 1)).map (npow β)).getD (b2Fn env t3).s.length zero = β := by
      rw [List.append_assoc, show (b2Fn env t3).s.length = (b2Fn env t3).s.length + 0 from rfl, getD_mid]
      rfl
    have g2 : ((b2Fn env t3).s ++ [β] ++ (List.range (k + 1)).map (npow β)).getD ((b2Fn env t3).s.length + 1 + k) zero
        = npow β k := by
      rw [show (b2Fn env t3).s.length + 1 + k = ((b2Fn env t3).s ++ [β]).length + k by simp, getD_mid,
        IntMulCSound.getD_range_map _ _ _ (by omega)]
    rw [g1, g2]
    rfl

end Pow

/-! ## The batched target -/

theorem ofNat_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a < UInt64.ofNat b) = (a < b) := by
  rw [u_lt _ _ ha, u_ofNat hb]


section Target

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
include hW h hL hN hcap hbt hbt1

/-- **The batched target**: the compiled `T = Σ_q η^q vals_q` is `Plan.batch`'s target on the
claims the second batch leaves, `η` the challenge after it. -/
theorem tgt_eq : (tgtC env t3 : F)
    = Batch.target (decode env.w).batch (bt1, colOutAt env t3 bt) (env.ch.getD (b2Fn env t3).d zero) := by
  have hK := K_lt20 hW; have hG := G_lt hW; have hn := n_le hW; have hD1 := D1_le hW; have hD0 := D0_le hW
  have hLB := LB_le hW; have hkb := kb_le' hW
  have hN8 := hN8 hW t3 h hL hN
  obtain ⟨hS1, hc1, _, _, hl1⟩ := hbt1
  obtain ⟨hS0, _, _, _, hl0⟩ := hbt
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hc1
  have hB : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have pB : (colFn env t3).s <+: (b2Fn env t3).s := batch_grows _ _ _ _ _
  have e := colFn_eq hW t3 h hL hN8
  have p11 : (cT11 env t3).s <+: (b2Fn env t3).s := by
    refine List.IsPrefix.trans ?_ pB
    rw [e, cT12_eq hW t3 h hL hN8, List.append_assoc]; exact List.prefix_append _ _
  have q := pre11 hW t3 h hL hN8
  have p3 : t3.s <+: (b2Fn env t3).s := q.1.trans p11
  have p6 : (cT6 env t3).s <+: (b2Fn env t3).s := q.2.1.trans p11
  have p10 : (cT10 env t3).s <+: (b2Fn env t3).s := q.2.2.trans p11
  have p5 : (cT5 env t3).s <+: (b2Fn env t3).s := (pre47 hW t3 h hL).2.2.1.trans p6
  have l6 : (cT6 env t3).s.length = (cT5 env t3).s.length + (decode env.w).kb := cT6_len hW t3
  have l5 := cT5_len hW t3 h hL
  have l11 := cT11_len hW t3 h hL hN8
  have l10 : (cT10 env t3).s.length = (cT9 env t3).s.length + (decode env.w).n := by
    rw [cT10_eq hW t3 h hL hN8]; simp [r2v_length (env := env) t3 hN8]
  have lB11 := p11.length_le
  have h16 := bT16_eq hW t3 (by omega)
  generalize hβ : env.ch.getD (b2Fn env t3).d zero = β at h16
  have hr : ∀ p, p < (b2Fn env t3).s.length → (IntMulC.Ops.get (H := Model env) (bT16 env t3) (UInt64.ofNat p) : F)
      = (b2Fn env t3).s.getD p zero := fun p hp => by
    rw [get_def, u_ofNat (by omega), h16, List.append_assoc, getD_left _ _ _ hp]
  unfold tgtC
  dsimp only
  rw [sum_eq, ngC_eq hW, u_ofNat (by omega)]
  unfold Batch.target
  apply sumTo_congr
  intro q hq
  have hpow : (IntMulC.Ops.get (H := Model env) (bT16 env t3)
      (IntMulC.Ops.len (H := Model env) (bT15 env t3) + UInt64.ofNat q) : F) = npow β q := by
    rw [get_def, len_def, show (bT15 env t3).s.length = (b2Fn env t3).s.length + 1 by unfold bT15; simp,
      ← UInt64.ofNat_add, u_ofNat (by omega), h16,
      show (b2Fn env t3).s.length + 1 + q = ((b2Fn env t3).s ++ [β]).length + q by simp, getD_mid,
      IntMulCSound.getD_range_map _ _ _ hq]
  rw [mul_def, hpow]
  congr 1
  simp only [Plan.batch]
  rw [kTot_eq hW, gOf_eq (env := env), lit2]
  simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
  by_cases c1 : q < (decode env.w).K
  · rw [ite_eq_left (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c1), ite_eq_left c1]
    have hsb1 : sb1 env t3 = UInt64.ofNat ((b2Fn env t3).s.length - (((decode env.w).n + (decode env.w).D1)
        + (decode env.w).K + (decode env.w).K * ((decode env.w).n + (decode env.w).D1))) := by
      unfold sb1 IntMulC.stateSize
      rw [len_def, nOf_eq (env := env), kTot_eq hW, dMax_true hW]
      simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
      exact (UInt64.ofNat_sub hS1).symm
    unfold IntMulC.leafY
    rw [hsb1, nOf_eq (env := env), dMax_true hW]
    simp only [← UInt64.ofNat_add]
    rw [add_def, one_def, hr _ (by omega), (hl1 q c1 (le_maxDepth _ _ _ c1)).1]
    congr 2
    omega
  · rw [ite_eq_right (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c1), ite_eq_right c1]
    simp only [lcBt0, lcSent, lcQ, colOutAt, x3At]
    have hs0 : SS env ≤ t3.s.length := h
    unfold SS at hs0
    by_cases c2 : q < (decode env.w).K + (decode env.w).G
    · rw [ite_eq_left (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c2), ite_eq_left c2,
        ← UInt64.ofNat_sub (show (decode env.w).K ≤ q by omega), show (1 : UInt64) = UInt64.ofNat 1 from rfl,
        ← UInt64.ofNat_mul, ← UInt64.ofNat_add, leafY_eq hW t3 h, add_def, one_def]
      have hly : lyN env t3 (2 * (q - (decode env.w).K) + 1) < t3.s.length := by unfold lyN SS; omega
      rw [hr _ (by have := p3.length_le; omega), getD_pre p3 hly,
        (hl0 (2 * (q - (decode env.w).K) + 1) (by omega) (le_maxDepth _ _ _ (by omega))).1]
      congr 2
      unfold lyN SS; omega
    rw [ite_eq_right (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c2), ite_eq_right c2]
    by_cases c3 : q < 2 * (decode env.w).K + (decode env.w).G
    · rw [ite_eq_left (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c3), ite_eq_left c3,
        ← UInt64.ofNat_sub (show (decode env.w).K ≤ q by omega),
        ← UInt64.ofNat_sub (show (decode env.w).G ≤ q - (decode env.w).K by omega), len_def,
        ← UInt64.ofNat_add, ← UInt64.ofNat_add, hr _ (by omega), getD_pre p11 (by omega), cT11_eq hW t3 h hL hN8,
        Nat.add_assoc]
      show ((cT10 env t3).s ++ _).getD _ zero = _
      rw [getD_mid, IntMulCSound.getD_range_map _ _ _ (by omega)]
    rw [ite_eq_right (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c3), ite_eq_right c3]
    by_cases c4 : q < 2 * (decode env.w).K + 2 * (decode env.w).G
    · rw [ite_eq_left (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c4), ite_eq_left c4,
        ← UInt64.ofNat_sub (show 2 * (decode env.w).K ≤ q by omega),
        ← UInt64.ofNat_sub (show (decode env.w).G ≤ q - 2 * (decode env.w).K by omega), len_def,
        show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
      have l4 := cT4_len hW t3
      generalize hg : q - 2 * (decode env.w).K - (decode env.w).G = g
      have hgG : g < (decode env.w).G := by omega
      rw [hr _ (by have := p5.length_le; omega), getD_pre p5 (by omega), cT5_eq hW t3 h hL]
      show ((cT4 env t3).s ++ _).getD _ zero = _
      rw [show (cT4 env t3).s.length + 2 * g + 1 = (cT4 env t3).s.length + (g * 2 + 1) by omega, getD_mid,
        flatMap_getD (aBlock env t3) 2 (fun _ => rfl) _ _ _ hgG (by omega)]
      show add (add (t3.s.getD (lyN env t3 (2 * g)) zero) one) (foldG env t3 (lpN env t3 (2 * g) + (decode env.w).n) g) = _
      unfold Plan.valA vClaim rhoOf sHatAt lcX3
      have h2g := hl0 (2 * g) (by omega) (le_maxDepth _ _ _ (by omega))
      have hd0 : (decode env.w).d0 (2 * g) = ((decode env.w).grp g).kb := by
        unfold Plan.d0; rw [ite_eq_left (by omega), show 2 * g / 2 = g by omega]
      dsimp only
      rw [h2g.1]
      simp only [vClaim]
      rw [h2g.2, hd0, vec_add, List.drop_left' (vec_length _ _ _)]
      unfold foldG
      have hP : t3.s.length - ((decode env.w).n + (decode env.w).D0 + 2 * (decode env.w).G
          + 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0)) + (decode env.w).n + (decode env.w).D0
          + 2 * (decode env.w).G + 2 * g * ((decode env.w).n + (decode env.w).D0) = lpN env t3 (2 * g) := by
        unfold lpN SS; omega
      have hY : t3.s.length - ((decode env.w).n + (decode env.w).D0 + 2 * (decode env.w).G
          + 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0)) + (decode env.w).n + (decode env.w).D0
          + 2 * g = lyN env t3 (2 * g) := by
        unfold lyN SS; omega
      rw [hP, hY]
    · rw [ite_eq_right (by rw [ofNat_lt _ _ (by omega) (by omega)]; exact c4), ite_eq_right c4, len_def]
      have p7 : (cT7 env t3).s <+: (b2Fn env t3).s := by
        obtain ⟨_, _, L, hs8, _⟩ := cT8_eq hW t3 h hL
        refine List.IsPrefix.trans ?_ p10
        rw [cT10_eq hW t3 h hL hN8, cT9_s hW t3 h hL hN8, hs8, List.append_assoc, List.append_assoc]
        exact List.prefix_append _ _
      have l7 := cT7_len t3
      rw [hr _ (by have := p7.length_le; omega), getD_pre p7 (by omega), cT7_eq]
      exact getD_concat _ _ _ rfl

end Target

/-! ## The bit sum-check, `θ` and the split -/

section Bits

variable (env)

noncomputable def bT17 (t3 : Tok env) : Tok env := IntMulC.quadRounds (H := Model env) (bT16 env t3) (tgtC env t3) 6 16

noncomputable def bT18 (t3 : Tok env) : Tok env :=
  IntMulC.pointOf (H := Model env) (bT17 env t3) (IntMulC.Ops.len (H := Model env) (bT16 env t3)) 4 6

noncomputable def bT19 (t3 : Tok env) : Tok env := IntMulC.Ops.recv (H := Model env) (bT18 env t3) 19 1

/-- `θ`: the bit sum-check's six challenges. -/
noncomputable def thv (t3 : Tok env) : List F := (env.ch.drop ((b2Fn env t3).d + 1)).take 6

/-- The bit sum-check's rounds as `roundsSt` pushes them. -/
noncomputable def bitQ (t3 : Tok env) : List F → List F := fun p => stratAt env ((b2Fn env t3).d + 1) p 16

end Bits

section BitTokens

variable (hW : WordsOk env.w) (t3 : Tok env) (hL : (b2Fn env t3).s.length < 2 ^ 40)
  (hN : (b2Fn env t3).d + 7 ≤ env.ch.length)
include hW hL hN

omit hN in
theorem bT16_d : (bT16 env t3).d = (b2Fn env t3).d + 1 := by rw [bT16_eq hW t3 (by omega)]

omit hN in
theorem bT16_len : (bT16 env t3).s.length = (b2Fn env t3).s.length + 1 + (2 * (decode env.w).K + 2 * (decode env.w).G + 1) := by
  rw [bT16_eq hW t3 (by omega)]; simp; omega

omit hW hL in
theorem thv_length : (thv env t3).length = 6 := by unfold thv; simp; omega

/-- **The bit sum-check**: six compiled quadratic rounds of message `16` from the target. -/
theorem bT17_s : (bT17 env t3).s = (bT16 env t3).s ++ (tgtC env t3 : F) :: rBlock (bitQ env t3) 2 [] (tgtC env t3) (thv env t3) := by
  have hK := K_lt20 hW; have hG := G_lt hW
  unfold bT17
  rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, quadRounds_eq _ _ _ _ (by rw [bT16_d hW t3 hL]; omega)
    (by rw [bT16_len hW t3 hL]; omega)]
  simp only [roundsSt, List.take_take, Nat.min_self, bT16_d hW t3 hL]
  rfl

theorem bT17_d : (bT17 env t3).d = (b2Fn env t3).d + 7 := by
  have hK := K_lt20 hW; have hG := G_lt hW
  unfold bT17
  rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, quadRounds_eq _ _ _ _ (by rw [bT16_d hW t3 hL]; omega)
    (by rw [bT16_len hW t3 hL]; omega)]
  simp only [roundsSt, bT16_d hW t3 hL]

omit hN in
theorem bT17_ok : (bT17 env t3).ok = (b2Fn env t3).ok := by
  unfold bT17; rw [quadRounds_ok, bT16_eq hW t3 (by omega)]

theorem bT17_len : (bT17 env t3).s.length = (bT16 env t3).s.length + 1 + 4 * 6 := by
  rw [bT17_s hW t3 hL hN]; simp [rBlock_length, thv_length (env := env) t3 hN]

/-- The bit sum-check's last claim `f`. -/
theorem bT17_claim : (bT17 env t3).s.getD ((bT16 env t3).s.length + 4 * 6) zero
    = scRunC (bitQ env t3) 2 [] (tgtC env t3) (thv env t3) := by
  rw [bT17_s hW t3 hL hN, getD_mid, ← rBlock_claim, thv_length (env := env) t3 hN]

/-- **`θ`**: `pointOf` reads the bit rounds' challenges. -/
theorem bT18_eq : bT18 env t3 = St.mk ((bT17 env t3).s ++ thv env t3) (bT17 env t3).d (bT17 env t3).ok := by
  have hK := K_lt20 hW; have hG := G_lt hW
  have hr := thv_length (env := env) t3 hN
  unfold bT18
  rw [len_def, show (4 : UInt64) = UInt64.ofNat (2 + 2) from rfl, show (6 : UInt64) = UInt64.ofNat (thv env t3).length by
    rw [hr]; rfl]
  exact pointOf_rounds _ (bT16 env t3).s [] (bitQ env t3) 2 [] _ _ (by rw [bT17_s hW t3 hL hN, List.append_nil])
    (by rw [bT17_len hW t3 hL hN, hr, bT16_len hW t3 hL]; omega)

/-- **The split**: the one value of message `19`, the mask part `f_mask`. -/
theorem bT19_eq : bT19 env t3 = St.mk ((bT18 env t3).s ++
    [(env.P (env.ch.take ((b2Fn env t3).d + 7)) 19).getD 0 zero]) ((b2Fn env t3).d + 7) (b2Fn env t3).ok := by
  unfold bT19
  rw [recv_def, bT18_eq hW t3 hL hN, bT17_d hW t3 hL hN, bT17_ok hW t3 hL]
  rfl

end BitTokens

/-! ## The segment's gather: its rounds, `ρ_w` and the segment value -/

section Seg

variable (env)

noncomputable def bT20 (t3 : Tok env) : Tok env :=
  IntMulC.quadRounds (H := Model env) (bT19 env t3)
    ((IntMulC.Ops.get (bT19 env t3) (IntMulC.Ops.len (H := Model env) (bT17 env t3) - 1) : Model env) ⊟
      IntMulC.Ops.get (bT19 env t3) (IntMulC.Ops.len (H := Model env) (bT18 env t3)))
    (IntMulC.mOf (Model env)) 17

noncomputable def bT21 (t3 : Tok env) : Tok env :=
  IntMulC.pointOf (H := Model env) (bT20 env t3) (IntMulC.Ops.len (H := Model env) (bT19 env t3)) 4 (IntMulC.mOf (Model env))

noncomputable def bT22 (t3 : Tok env) : Tok env := IntMulC.Ops.recv (H := Model env) (bT21 env t3) 18 1

/-- The mask part `f_mask`, message `19`. -/
noncomputable def fmv (t3 : Tok env) : F := (env.P (env.ch.take ((b2Fn env t3).d + 7)) 19).getD 0 zero

/-- The segment gather's claim `f - f_mask`. -/
noncomputable def fsv (t3 : Tok env) : F := sub (scRunC (bitQ env t3) 2 [] (tgtC env t3) (thv env t3)) (fmv env t3)

/-- `ρ_w`: the segment gather's challenges. -/
noncomputable def rwv (t3 : Tok env) : List F := (env.ch.drop ((b2Fn env t3).d + 7)).take (decode env.w).m

/-- The segment gather's rounds as `roundsSt` pushes them. -/
noncomputable def segQ (t3 : Tok env) : List F → List F := fun p => stratAt env ((b2Fn env t3).d + 7) p 17

end Seg

section SegTokens

variable (hW : WordsOk env.w) (t3 : Tok env) (hL : (b2Fn env t3).s.length < 2 ^ 40)
  (hN : (b2Fn env t3).d + 7 + (decode env.w).m ≤ env.ch.length)
include hW hL hN

theorem bT19_len : (bT19 env t3).s.length = (bT17 env t3).s.length + 7 := by
  rw [bT19_eq hW t3 hL (by omega), bT18_eq hW t3 hL (by omega)]; simp [thv_length (env := env) t3 (by omega)]

theorem bT20_claim_eq : (IntMulC.Ops.sub (H := Model env) (T := Tok env)
      (IntMulC.Ops.get (H := Model env) (bT19 env t3) (IntMulC.Ops.len (H := Model env) (bT17 env t3) - 1))
      (IntMulC.Ops.get (H := Model env) (bT19 env t3) (IntMulC.Ops.len (H := Model env) (bT18 env t3))) : F) = fsv env t3 := by
  have hK := K_lt20 hW; have hG := G_lt hW
  have l17 := bT17_len hW t3 hL (by omega)
  have l16 := bT16_len hW t3 hL
  have e19 := bT19_eq hW t3 hL (by omega)
  have e18 := bT18_eq hW t3 hL (by omega)
  have hth := thv_length (env := env) t3 (by omega)
  rw [sub_def, get_def, get_def, len_def, len_def, u_sub (by rw [u_ofNat (by omega)]; simp; omega),
    u_ofNat (by omega), u_ofNat (by rw [e18]; simp; omega), show (1 : UInt64).toNat = 1 from rfl, e19, e18,
    List.append_assoc, getD_left _ _ _ (by omega), show (bT17 env t3).s.length - 1 = (bT16 env t3).s.length + 4 * 6 by omega,
    bT17_claim hW t3 hL (by omega), show ((bT17 env t3).s ++ thv env t3).length = (bT17 env t3).s.length + 6 by simp [hth],
    show (bT17 env t3).s.length + 6 = ((bT17 env t3).s ++ thv env t3).length + 0 by simp [hth], ← List.append_assoc, getD_mid]
  rfl

/-- **The segment's gather**: `m` compiled quadratic rounds of message `17` from `f - f_mask`. -/
theorem bT20_s : (bT20 env t3).s = (bT19 env t3).s ++ fsv env t3 :: rBlock (segQ env t3) 2 [] (fsv env t3) (rwv env t3) := by
  have hm := m_le hW; have hK := K_lt20 hW; have hG := G_lt hW
  have l19 := bT19_len hW t3 hL hN
  have l17 := bT17_len hW t3 hL (by omega)
  have l16 := bT16_len hW t3 hL
  unfold bT20
  rw [mOf_eq, quadRounds_eq _ _ _ _ (by rw [bT19_eq hW t3 hL (by omega)]; exact hN) (by omega)]
  simp only [roundsSt, List.take_take, Nat.min_self]
  rw [bT20_claim_eq hW t3 hL hN, bT19_eq hW t3 hL (by omega)]
  rfl

omit hW hL in
theorem rwv_length : (rwv env t3).length = (decode env.w).m := by unfold rwv; simp; omega

theorem bT20_len : (bT20 env t3).s.length = (bT19 env t3).s.length + 1 + 4 * (decode env.w).m := by
  rw [bT20_s hW t3 hL hN]; simp [rBlock_length, rwv_length (env := env) t3 hN]; omega

/-- The segment gather's last claim. -/
theorem bT20_claim : (bT20 env t3).s.getD ((bT19 env t3).s.length + 4 * (decode env.w).m) zero
    = scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3) := by
  rw [bT20_s hW t3 hL hN, getD_mid, ← rBlock_claim, rwv_length (env := env) t3 hN]

theorem bT20_d : (bT20 env t3).d = (b2Fn env t3).d + 7 + (decode env.w).m := by
  have hm := m_le hW; have hK := K_lt20 hW; have hG := G_lt hW
  have l19 := bT19_len hW t3 hL hN
  have l17 := bT17_len hW t3 hL (by omega)
  have l16 := bT16_len hW t3 hL
  unfold bT20
  rw [mOf_eq, quadRounds_eq _ _ _ _ (by rw [bT19_eq hW t3 hL (by omega)]; exact hN) (by omega)]
  simp only [roundsSt, bT19_eq hW t3 hL (by omega)]

theorem bT20_ok : (bT20 env t3).ok = (b2Fn env t3).ok := by
  unfold bT20; rw [quadRounds_ok, bT19_eq hW t3 hL (by omega)]

/-- **`ρ_w`**: `pointOf` reads the segment gather's challenges. -/
theorem bT21_eq : bT21 env t3 = St.mk ((bT20 env t3).s ++ rwv env t3) (bT20 env t3).d (bT20 env t3).ok := by
  have hm := m_le hW; have hK := K_lt20 hW; have hG := G_lt hW
  have hr := rwv_length (env := env) t3 hN
  have l19 := bT19_len hW t3 hL hN
  have l17 := bT17_len hW t3 hL (by omega)
  have l16 := bT16_len hW t3 hL
  unfold bT21
  rw [len_def, mOf_eq, show (4 : UInt64) = UInt64.ofNat (2 + 2) from rfl, ← hr]
  exact pointOf_rounds _ (bT19 env t3).s [] (segQ env t3) 2 [] _ _ (by rw [bT20_s hW t3 hL hN, List.append_nil])
    (by rw [bT20_len hW t3 hL hN, hr]; omega)

/-- **The segment value**: the one value of message `18`. -/
theorem bT22_eq : bT22 env t3 = St.mk ((bT21 env t3).s ++
    [(env.P (env.ch.take ((b2Fn env t3).d + 7 + (decode env.w).m)) 18).getD 0 zero])
    ((b2Fn env t3).d + 7 + (decode env.w).m) (b2Fn env t3).ok := by
  unfold bT22
  rw [recv_def, bT21_eq hW t3 hL hN, bT20_d hW t3 hL hN, bT20_ok hW t3 hL hN]
  rfl

end SegTokens

end Dsig.Verifier.IntMulCBitRun
