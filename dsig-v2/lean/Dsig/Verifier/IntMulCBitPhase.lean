import Dsig.Verifier.IntMulCOmegaRun

/-! # The compiled receiver's segment check

`IntMulC.receive`'s token `t23` is `omegaAt` after the segment value (`bT22`); `t24` checks the
segment gather's last claim against `Ω~(ρ_w)` times the sent value.

* `reads22`: the scratch list after the segment value holds, at the positions the receiver
  computes, what every run reads (`IntMulCOmegaRun.Reads`): `θ`, the powers of `η`, `ρ_w`, `r2`,
  both batches' leaf points, the column weights `W_c(r2)`, each equal to the plan's value at the
  claims `(bt1, colOutAt t3 bt)` the second batch leaves.
* `bT23_eq`: `omegaAt` appends entries ending in `mle (segRuns.omega) ρ_w`, the extension
  `Plan.bitPhase`'s `segFinal` checks.
-/

namespace Dsig.Verifier.IntMulCBitPhase

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun Dsig.Verifier.IntMulCOmegaRun
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

local infixl:65 " ⊟ " => IntMulC.Ops.sub
local infixl:70 " ⊠ " => IntMulC.Ops.mul

section Defs

variable (env)

/-- `Ω~(ρ_w)`, as `receive` computes it after the segment value. -/
noncomputable def bT23 (t3 : Tok env) : Tok env :=
  IntMulC.omegaAt (H := Model env) (bT22 env t3) (sb0 env t3) (sb1 env t3)
    (IntMulC.Ops.len (H := Model env) (cT9 env t3))
    (IntMulC.twistPos (H := Model env) (IntMulC.Ops.len (H := Model env) (cT11 env t3)) (IntMulC.nOf (Model env))
      (IntMulC.gOf (Model env)))
    (IntMulC.Ops.len (H := Model env) (bT17 env t3)) (IntMulC.Ops.len (H := Model env) (bT15 env t3))
    (IntMulC.Ops.len (H := Model env) (bT20 env t3))

/-- The segment check: the segment gather's last claim against `Ω~(ρ_w)` times the segment value. -/
noncomputable def bT24 (t3 : Tok env) : Tok env :=
  IntMulC.Ops.assertZero (bT23 env t3)
    ((IntMulC.Ops.get (bT23 env t3) (IntMulC.Ops.len (H := Model env) (bT20 env t3) - 1) : Model env) ⊟
      IntMulC.top (H := Model env) (bT23 env t3) ⊠
        IntMulC.Ops.get (bT23 env t3) (IntMulC.Ops.len (H := Model env) (bT21 env t3)))

/-- The segment value, message `18`. -/
noncomputable def svv (t3 : Tok env) : F :=
  (env.P (env.ch.take ((b2Fn env t3).d + 7 + (decode env.w).m)) 18).getD 0 zero

/-- Where tree `k`'s leaf point sits in the second batch's final state. -/
noncomputable def lp1 (t3 : Tok env) (k : Nat) : Nat :=
  (b2Fn env t3).s.length - (((decode env.w).n + (decode env.w).D1) + (decode env.w).K
    + (decode env.w).K * ((decode env.w).n + (decode env.w).D1))
    + ((decode env.w).n + (decode env.w).D1) + (decode env.w).K + k * ((decode env.w).n + (decode env.w).D1)

/-- `η`, the challenge after the second batch. -/
noncomputable def etv (t3 : Tok env) : F := env.ch.getD (b2Fn env t3).d zero

end Defs

section Reads

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
  (hLb : (b2Fn env t3).s.length < 2 ^ 39) (hNb : (b2Fn env t3).d + 7 + (decode env.w).m ≤ env.ch.length)
include hW h hL hN hcap hbt hbt1 hLb hNb

/-- **What the runs read, after the segment value.** -/
theorem reads22 : Reads env (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3) (rwv env t3)
    (bT17 env t3).s.length (bT15 env t3).s.length (bT20 env t3).s.length (cT9 env t3).s.length
    ((cT11 env t3).s.length + twLen env (decode env.w).G) (lpN env t3) (lp1 env t3) (bT22 env t3).s := by
  have hK := K_lt20 hW; have hG := G_lt hW; have hn := n_le hW; have hm := m_le hW
  have hD1 := D1_le hW; have hD0 := D0_le hW; have hLB := LB_le hW
  have hL40 : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have hN7 : (b2Fn env t3).d + 7 ≤ env.ch.length := by omega
  have hN8 := hN8 hW t3 h hL hN
  -- the chain of prefixes and lengths
  have e16 := bT16_eq hW t3 (by omega)
  have l16 := bT16_len hW t3 hL40 hN7
  have l17 := bT17_len hW t3 hL40 hN7
  have e18 := bT18_eq hW t3 hL40 hN7
  have l19 := bT19_len hW t3 hL40 hNb
  have l20 := bT20_len hW t3 hL40 hNb
  have e19 := bT19_eq hW t3 hL40 hN7
  have e21 := bT21_eq hW t3 hL40 hNb
  have e22 := bT22_eq hW t3 hL40 hNb
  have hth := thv_length hW t3 hL40 hN7
  have hrw := rwv_length hW t3 hL40 hNb
  have l15 : (bT15 env t3).s.length = (b2Fn env t3).s.length + 1 := by unfold bT15; simp
  have p2122 : (bT21 env t3).s <+: (bT22 env t3).s := by rw [e22]; exact List.prefix_append _ _
  have p2021 : (bT20 env t3).s <+: (bT21 env t3).s := by rw [e21]; exact List.prefix_append _ _
  have p1920 : (bT19 env t3).s <+: (bT20 env t3).s := by rw [bT20_s hW t3 hL40 hNb]; exact List.prefix_append _ _
  have p1819 : (bT18 env t3).s <+: (bT19 env t3).s := by rw [e19]; exact List.prefix_append _ _
  have p1718 : (bT17 env t3).s <+: (bT18 env t3).s := by rw [e18]; exact List.prefix_append _ _
  have p1617 : (bT16 env t3).s <+: (bT17 env t3).s := by rw [bT17_s hW t3 hL40 hN7]; exact List.prefix_append _ _
  have p216 : (b2Fn env t3).s <+: (bT16 env t3).s := by rw [e16, List.append_assoc]; exact List.prefix_append _ _
  have p18 : (bT18 env t3).s <+: (bT22 env t3).s := p1819.trans (p1920.trans (p2021.trans p2122))
  have p16 : (bT16 env t3).s <+: (bT22 env t3).s := p1617.trans (p1718.trans p18)
  have p2 : (b2Fn env t3).s <+: (bT22 env t3).s := p216.trans p16
  have pB : (colFn env t3).s <+: (b2Fn env t3).s := batch_grows _ _ _ _ _
  have e := colFn_eq hW t3 h hL hN8
  have p12 : (cT12 env t3).s <+: (bT22 env t3).s := by
    refine List.IsPrefix.trans ?_ (pB.trans p2); rw [e]; exact List.prefix_refl _
  have p11 : (cT11 env t3).s <+: (bT22 env t3).s := by
    refine List.IsPrefix.trans ?_ p12; rw [cT12_eq hW t3 h hL hN8, List.append_assoc]; exact List.prefix_append _ _
  have p3 : t3.s <+: (bT22 env t3).s := (pre11 hW t3 h hL hN8).1.trans p11
  have l22 : (bT22 env t3).s.length = (bT20 env t3).s.length + (decode env.w).m + 1 := by
    rw [e22, e21]; simp [hrw]; omega
  obtain ⟨hS1, _, _, _, hl1⟩ := hbt1
  obtain ⟨hS0, _, _, _, hl0⟩ := hbt
  have r11 := reads11 hW t3 h hL hN8 _ p11
  have l12 := p12.length_le
  have hr2b : (cT9 env t3).s.length + (decode env.w).n ≤ (bT22 env t3).s.length := by
    have := p11.length_le; rw [cT11_len hW t3 h hL hN8] at this; omega
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, fun q hq => ?_⟩, ⟨by omega, ?_⟩, ⟨hr2b, r11.2.2⟩,
    fun k hk => ?_, fun t ht => ?_, ⟨?_, fun c hc => ?_⟩⟩
  · rw [vec_pre p18 (by rw [e18]; simp [hth]), e18, ← Nat.add_zero (bT17 env t3).s.length, vec_mid, ← hth, vec_self]
  · rw [getD_pre p16 (by omega), e16, l15, show (b2Fn env t3).s.length + 1 + q
      = ((b2Fn env t3).s ++ [env.ch.getD (b2Fn env t3).d zero]).length + q by simp, getD_mid,
      IntMulCSound.getD_range_map _ _ _ hq]
    rfl
  · rw [vec_pre p2122 (by rw [e21]; simp [hrw]), e21, ← Nat.add_zero (bT20 env t3).s.length, vec_mid, ← hrw, vec_self]
  · have hd : (decode env.w).d1 k ≤ (decode env.w).D1 := le_maxDepth (decode env.w).d1 (decode env.w).K k hk
    have hv := (hl1 k hk hd).2
    have hb : lp1 env t3 k + ((decode env.w).n + (decode env.w).d1 k) ≤ (b2Fn env t3).s.length := by
      have := Nat.mul_le_mul_right ((decode env.w).n + (decode env.w).D1) (show k + 1 ≤ (decode env.w).K from hk)
      rw [Nat.add_mul, Nat.one_mul] at this
      unfold lp1; omega
    refine ⟨by have := p2.length_le; omega, ?_⟩
    rw [vec_pre p2 hb, hv]
    congr 1
    unfold lp1; omega
  · have hd : (decode env.w).d0 t ≤ (decode env.w).D0 := le_maxDepth (decode env.w).d0 (2 * (decode env.w).G) t ht
    have hv := (hl0 t ht hd).2
    have hb : lpN env t3 t + ((decode env.w).n + (decode env.w).d0 t) ≤ t3.s.length := by
      have := Nat.mul_le_mul_right ((decode env.w).n + (decode env.w).D0) (show t + 1 ≤ 2 * (decode env.w).G from ht)
      rw [Nat.add_mul, Nat.one_mul] at this
      have h' : SS env ≤ t3.s.length := h
      unfold SS at h'; unfold lpN SS; omega
    refine ⟨by have := p3.length_le; omega, ?_⟩
    rw [vec_pre p3 hb]
    show _ = (bt.2.2 t).1
    rw [hv]
    congr 1
    unfold lpN SS; omega
  · rw [cT12_eq hW t3 h hL hN8] at l12
    simp only [List.length_append, flatMap_len, List.length_map, List.length_range] at l12
    have hb : blockOff (fun i => (twG env t3 i).length) (decode env.w).G = twLen env (decode env.w).G :=
      blockOff_congr _ _ _ fun i _ => twG_length t3 i
    rw [hb] at l12; omega
  · have hl : ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3)).length
        = (cT11 env t3).s.length + twLen env (decode env.w).G := by
      rw [List.length_append, flatMap_len]
      exact congrArg _ (blockOff_congr _ _ _ fun i _ => twG_length t3 i)
    rw [getD_pre p12 (by rw [cT12_eq hW t3 h hL hN8]; simp only [List.length_append, List.length_map,
      List.length_range] at hl ⊢; omega), cT12_eq hW t3 h hL hN8, ← hl, getD_mid, IntMulCSound.getD_range_map _ _ _ hc]
    have hg : ((decode env.w).colOf c).1 < (decode env.w).G := (blockOf_lt (decode env.w).LBg (decode env.w).G c hc).1
    have h2g := hl0 (2 * ((decode env.w).colOf c).1) (by omega) (le_maxDepth _ _ _ (by omega))
    unfold wcol Plan.wB Plan.colRow r1Of vClaim
    show mul (eqTab (gam env t3) c) (eqPoints ((r1G env t3 _).map _) (r2v env t3)) =
      mul (eqTab (gam env t3) c) (eqPoints (((bt.2.2 (2 * ((decode env.w).colOf c).1)).1.take (decode env.w).n).map _) (r2v env t3))
    rw [h2g.2, vec_add, List.take_left' (vec_length _ _ _)]
    unfold r1G
    congr 4
    unfold lpN SS; omega

theorem len22 : (bT22 env t3).s.length ≤ (b2Fn env t3).s.length + 2 ^ 22 := by
  have hK := K_lt20 hW; have hG := G_lt hW; have hm := m_le hW
  have hL40 : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have l16 := bT16_len hW t3 hL40 (by omega)
  have l17 := bT17_len hW t3 hL40 (by omega)
  have l19 := bT19_len hW t3 hL40 hNb
  have l20 := bT20_len hW t3 hL40 hNb
  have hrw := rwv_length hW t3 hL40 hNb
  rw [bT22_eq hW t3 hL40 hNb, bT21_eq hW t3 hL40 hNb]
  simp [hrw]; omega

omit hN hcap hbt hNb in
theorem leafPt1_eq (hS1 : ((decode env.w).n + (decode env.w).D1) + (decode env.w).K
      + (decode env.w).K * ((decode env.w).n + (decode env.w).D1) ≤ (b2Fn env t3).s.length) (k : Nat) :
    IntMulC.leafPt (sb1 env t3) (IntMulC.nOf (Model env)) (IntMulC.kTot (Model env)) (IntMulC.dMax (Model env) true)
      (UInt64.ofNat k) = UInt64.ofNat (lp1 env t3 k) := by
  have hsb1 : sb1 env t3 = UInt64.ofNat ((b2Fn env t3).s.length - (((decode env.w).n + (decode env.w).D1)
      + (decode env.w).K + (decode env.w).K * ((decode env.w).n + (decode env.w).D1))) := by
    unfold sb1 IntMulC.stateSize
    rw [len_def, nOf_eq (env := env), kTot_eq hW, dMax_true hW]
    simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]
    exact (UInt64.ofNat_sub hS1).symm
  unfold IntMulC.leafPt lp1
  rw [hsb1, nOf_eq (env := env), kTot_eq hW, dMax_true hW]
  simp only [← UInt64.ofNat_add, ← UInt64.ofNat_mul]

/-- **`Ω~(ρ_w)` after the segment value**: `omegaAt` appends entries ending in the extension at
`ρ_w` of `Plan.segRuns`' `Ω` at the claims the second batch leaves, `η` and `θ`. -/
theorem bT23_eq (seg : Nat → BitVec 64) : ∃ L : List F, bT23 env t3 = St.mk ((bT22 env t3).s ++ L ++
    [mle (((decode env.w).segRuns env.g).omega ((decode env.w).words seg) (bt1, colOutAt env t3 bt) (etv env t3)
      (thv env t3)) (rwv env t3)]) (bT22 env t3).d (bT22 env t3).ok ∧ L.length ≤ 2 ^ 38 := by
  have hN8 := hN8 hW t3 h hL hN
  have hR := reads22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb
  have l22 := len22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb
  unfold bT23
  rw [len_def, len_def, len_def, len_def, len_def, gOf_eq (env := env), twistPos_eq hW t3 h hL hN8 _ (Nat.le_refl _)]
  obtain ⟨L, hL', hl⟩ := omegaAt_eq hW (bT22 env t3) hR (by omega) (sb0 env t3) (sb1 env t3)
    (fun t _ => leafPt_eq hW t3 h hL t) (fun k _ => leafPt1_eq hW t3 h hL cap bt1 hbt1 hLb hbt1.1 k) (by omega)
  rw [hL', segOmega_mle _ _ (decode_OK _ hW) seg _ _ _ _ (rwv_length hW t3 (by omega) hNb)]
  exact ⟨L, rfl, hl⟩

/-- **The segment check**: `t24` keeps `t23`'s list and challenges and conjoins `segFinal`'s
equation: the segment gather's last claim is `Ω~(ρ_w)` times the sent segment value. -/
theorem bT24_eq (seg : Nat → BitVec 64) : ∃ L : List F, bT24 env t3 = St.mk ((bT22 env t3).s ++ L ++
    [mle (((decode env.w).segRuns env.g).omega ((decode env.w).words seg) (bt1, colOutAt env t3 bt) (etv env t3)
      (thv env t3)) (rwv env t3)]) ((b2Fn env t3).d + 7 + (decode env.w).m)
    ((b2Fn env t3).ok && decide (scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3)
      = mul (mle (((decode env.w).segRuns env.g).omega ((decode env.w).words seg) (bt1, colOutAt env t3 bt)
        (etv env t3) (thv env t3)) (rwv env t3)) (svv env t3))) := by
  have hK := K_lt20 hW; have hG := G_lt hW; have hm := m_le hW
  have hL40 : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have l22 := len22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb
  have l20 := bT20_len hW t3 hL40 hNb
  have l19 := bT19_len hW t3 hL40 hNb
  have l17 := bT17_len hW t3 hL40 (by omega)
  have l16 := bT16_len hW t3 hL40 (by omega)
  have e22 := bT22_eq hW t3 hL40 hNb
  have e21 := bT21_eq hW t3 hL40 hNb
  have hrw := rwv_length hW t3 hL40 hNb
  have l21 : (bT21 env t3).s.length = (bT20 env t3).s.length + (decode env.w).m := by rw [e21]; simp [hrw]
  obtain ⟨L, hL', hl⟩ := bT23_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb seg
  have hd22 := bT22_eq hW t3 hL40 hNb
  have l22' : (bT22 env t3).s.length = (bT21 env t3).s.length + 1 := by rw [e22]; simp
  have g1 : (bT23 env t3).s.getD ((bT20 env t3).s.length - 1) zero = scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3) := by
    rw [hL', List.append_assoc, getD_left _ _ _ (by omega), e22, getD_left _ _ _ (by omega), e21,
      getD_left _ _ _ (by omega), show (bT20 env t3).s.length - 1 = (bT19 env t3).s.length + 4 * (decode env.w).m by omega,
      bT20_claim hW t3 hL40 hNb]
  have g2 : (bT23 env t3).s.getD (bT21 env t3).s.length zero = svv env t3 := by
    rw [hL', List.append_assoc, getD_left _ _ _ (by omega), e22, getD_concat _ _ _ rfl]; rfl
  have g3 : (IntMulC.top (H := Model env) (bT23 env t3) : F) = mle (((decode env.w).segRuns env.g).omega
      ((decode env.w).words seg) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rwv env t3) := by
    rw [hL']; exact top_eq (St.mk ((bT22 env t3).s ++ L) _ _) _ (by simp; omega)
  refine ⟨L, ?_⟩
  have hp1 : (UInt64.ofNat (bT20 env t3).s.length - 1).toNat = (bT20 env t3).s.length - 1 := by
    rw [u_sub (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega)]; rfl
  have hp2 : (UInt64.ofNat (bT21 env t3).s.length).toNat = (bT21 env t3).s.length := u_ofNat (by omega)
  unfold bT24
  rw [assertZero_def]
  simp only [sub_def, mul_def, get_def, len_def, hp1, hp2, g1, g2, g3, decide_sub_eq]
  rw [hL']
  simp only [hd22, LawfulIntegralDomain.sub_eq_zero_iff]

end Reads

end Dsig.Verifier.IntMulCBitPhase
