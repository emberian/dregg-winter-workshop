-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Parts

namespace PanZk.Zkvm.MlDsa44Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook
open Dsig.Emit.MlDsa (q dBits Poly tab tab_getD ntt invNtt sumRange rejNttPoly shakePad)

set_option autoImplicit false

/-! ## Region 13 (`useHint44W` and `hint44Src`) -/

theorem useHint44_lt_44 (h : Bool) (w : Nat) : useHint44 h w < 44 := by
  unfold useHint44
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decompose44
    dsimp only
    have hmod : w % q < q := Nat.mod_lt w (by unfold q; decide)
    by_cases hgt : ((w % q : Nat) : Int) % (2 * gamma2_44 : Nat) > (gamma2_44 : Nat)
    · simp only [hgt, ↓reduceIte]
      by_cases heq : ((w % q : Nat) : Int) - (((w % q : Nat) : Int) % (2 * gamma2_44 : Nat) - (2 * gamma2_44 : Nat)) = (q - 1 : Nat)
      · simp only [heq, ↓reduceIte]; decide
      · simp only [heq, ↓reduceIte]; unfold q gamma2_44 at *; omega
    · simp only [hgt, ↓reduceIte]
      by_cases heq : ((w % q : Nat) : Int) - ((w % q : Nat) : Int) % (2 * gamma2_44 : Nat) = (q - 1 : Nat)
      · simp only [heq, ↓reduceIte]; decide
      · simp only [heq, ↓reduceIte]; unfold q gamma2_44 at *; omega
  · simp only [↓reduceIte]
    by_cases hd : (decompose44 w).2 > 0 <;> simp [hd, Nat.mod_lt _ (by decide : 0 < 44)]

/-- Pure linear-arithmetic proof that the division-free circuit computes `useHint44` identically
for every `w < q` and `h : Bool`. -/
private theorem useHint44_math (w : Nat) (hw : w < q) (h : Bool) :
    let t := w + 95231
    let u := t / 2048
    let q0 := (u * 2818) / 262144
    let rem0 := t - q0 * 190464
    let over := decide (190464 ≤ rem0)
    let qDiv := q0 + if over then 1 else 0
    let rem := rem0 - if over then 190464 else 0
    let above := decide (95232 ≤ rem)
    let qMod := if qDiv = 44 then 0 else qDiv
    let up := if qMod = 43 then 0 else qMod + 1
    let down := if qMod = 0 then 43 else qMod - 1
    let val := if h then (if above then up else down) else qMod
    q0 * 190464 ≤ t ∧ rem0 < 2 * 190464 ∧ qDiv ≤ 44 ∧ val = useHint44 h w := by
  unfold q at hw
  intro t u q0 rem0 over qDiv rem above qMod up down val
  have hu : 2048 * u ≤ t ∧ t < 2048 * (u + 1) := ⟨Nat.mul_div_le t 2048, by dsimp only [u]; omega⟩
  have hq0 : 262144 * q0 ≤ u * 2818 ∧ u * 2818 < 262144 * (q0 + 1) :=
    ⟨Nat.mul_div_le (u * 2818) 262144, by dsimp only [q0]; omega⟩
  have hle : q0 * 190464 ≤ t := by omega
  have hlt : rem0 < 2 * 190464 := by dsimp only [rem0]; omega
  have hdiv : t = 190464 * qDiv + rem ∧ rem < 190464 := by
    by_cases ho : 190464 ≤ rem0
    · have hqD : qDiv = q0 + 1 := by simp [qDiv, over, ho]
      have hrm : rem = rem0 - 190464 := by simp [rem, over, ho]
      dsimp only [rem0] at hrm ⊢; omega
    · have hqD : qDiv = q0 := by simp [qDiv, over, ho]
      have hrm : rem = rem0 := by simp [rem, over, ho]
      dsimp only [rem0] at hrm ⊢; omega
  have hqDivBound : qDiv ≤ 44 := by omega
  refine ⟨hle, hlt, hqDivBound, ?_⟩
  dsimp only [val, up, down, qMod, above]
  unfold useHint44 decompose44
  dsimp only
  have hwMod : w % q = w := Nat.mod_eq_of_lt (by unfold q; omega)
  rw [hwMod]
  simp only [q, gamma2_44]
  by_cases hgt : ((w : Int) % (2 * 95232 : Nat)) > (95232 : Nat)
  · simp only [hgt, ↓reduceIte]
    by_cases hwrap : (w : Int) - ((w : Int) % (2 * 95232 : Nat) - (2 * 95232 : Nat)) = (8380417 - 1 : Nat)
    · simp only [hwrap, ↓reduceIte]
      have hq44 : qDiv = 44 := by omega
      have hremSmall : ¬ (95232 ≤ rem) := by omega
      cases h <;> simp [hq44, hremSmall] <;> omega
    · simp only [hwrap, ↓reduceIte]
      have hqLt : qDiv < 44 := by omega
      have hqNe : qDiv ≠ 44 := by omega
      have hdec1 : (((w : Int) - ((w : Int) % (2 * 95232 : Nat) - (2 * 95232 : Nat))) / (2 * 95232 : Nat)).toNat = qDiv := by omega
      have hremSmall : ¬ (95232 ≤ rem) := by omega
      have hr0Neg : ¬ ((w : Int) % (2 * 95232 : Nat) - (2 * 95232 : Nat) > 0) := by omega
      cases h <;> simp only [hqNe, hremSmall, hr0Neg, hdec1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : qDiv = 0 <;> simp [h0] <;> omega
  · simp only [hgt, ↓reduceIte]
    by_cases hwrap : (w : Int) - (w : Int) % (2 * 95232 : Nat) = (8380417 - 1 : Nat)
    · simp only [hwrap, ↓reduceIte]
      -- `w = 8380416`, `w % 190464 = 0`, `t = 8475647 = 44 * 190464 + 95231`
      have hwVal : w = 8380416 := by omega
      have hq44 : qDiv = 44 := by omega
      have hremSmall : ¬ (95232 ≤ rem) := by omega
      cases h <;> simp [hq44, hremSmall] <;> omega
    · simp only [hwrap, ↓reduceIte]
      have hqLt : qDiv < 44 := by omega
      have hqNe : qDiv ≠ 44 := by omega
      have hdec1 : (((w : Int) - (w : Int) % (2 * 95232 : Nat)) / (2 * 95232 : Nat)).toNat = qDiv := by omega
      by_cases hpos : (w : Int) % (2 * 95232 : Nat) > 0
      · have hremGe : 95232 ≤ rem := by omega
        cases h <;> simp only [hqNe, hremGe, hpos, hdec1, decide_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h43 : qDiv = 43 <;> simp [h43] <;> omega
      · have hremLt : ¬ (95232 ≤ rem) := by omega
        cases h <;> simp only [hqNe, hremLt, hpos, hdec1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : qDiv = 0 <;> simp [h0] <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem bwp_useHint44W {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {zero one w h : W .u64} {n : Nat} {es : ESt}
    (hz : zero.id < n) (ho : one.id < n) (hw : w.id < n) (hh : h.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (useHint44W zero one w h) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧
      (V w.id).toNat < q ∧
      (V h.id).toNat < 2 ∧
      V o.id = w64 (useHint44 ((V h.id).getLsbD 0) (V w.id).toNat) <<< 58) := by
  unfold useHint44W
  mstep bound hbound
  mstep uLt hlt
  mstep hh' hhh'
  mstep uEq heq
  mstep t ht
  mstep u hu
  mstep u11 hu11
  mstep u9 hu9
  mstep u8 hu8
  mstep u1 hu1
  mstep p1 hp1
  mstep p2 hp2
  mstep p hp
  mstep q0 hq0
  mstep q17 hq17
  mstep q15 hq15
  mstep q14 hq14
  mstep q13 hq13
  mstep q11 hq11
  mstep m1 hm1
  mstep m2 hm2
  mstep m3 hm3
  mstep prod hprod
  mstep rem0 hrem0
  mstep alpha halpha
  mstep over hover
  mstep b hb
  mstep qDiv hqDiv
  mstep less hless
  mstep rem hrem
  mstep g2 hg2
  mstep above habove
  mstep c44 hc44
  mstep is44 his44
  mstep qMod hqMod
  mstep c43 hc43
  mstep is43 his43
  mstep qPlus hqPlus
  mstep up hup
  mstep is0 his0
  mstep qMinus hqMinus
  mstep down hdown
  mstep shifted hshifted
  mstep hm hhm
  mstep val hval
  refine (SemBWP.of_semWP (wp_shlW (by widx))).weaken ?_
  intro out n' _ _ ⟨_, bout, _, hout⟩
  have hwLt : (V w.id).toNat < q := by rw [hbound] at hlt; exact hlt
  have hwLtN : (V w.id).toNat < 8380417 := hwLt
  have hhLt : (V h.id).toNat < 2 := by
    rw [hhh', e0] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ushiftRight, show (1 : UInt8).toNat = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one] at this
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  have htN : (V t.id).toNat = (V w.id).toNat + 95231 := by
    rw [ht, BitVec.toNat_add]; have : (95231#64 : Word).toNat = 95231 := rfl; rw [this]; omega
  have huN : (V u.id).toNat = (V t.id).toNat / 2048 := by
    rw [hu, BitVec.toNat_ushiftRight, show (11 : UInt8).toNat = 11 from rfl, Nat.shiftRight_eq_div_pow]
  have hpN : (V p.id).toNat = (V u.id).toNat * 2818 := by
    have huB : (V u.id).toNat < 4139 := by omega
    have h11 : (V u11.id).toNat = (V u.id).toNat * 2048 := by
      rw [hu11, BitVec.toNat_shiftLeft, show (11 : UInt8).toNat = 11 from rfl, Nat.shiftLeft_eq]; omega
    have h9 : (V u9.id).toNat = (V u.id).toNat * 512 := by
      rw [hu9, BitVec.toNat_shiftLeft, show (9 : UInt8).toNat = 9 from rfl, Nat.shiftLeft_eq]; omega
    have h8 : (V u8.id).toNat = (V u.id).toNat * 256 := by
      rw [hu8, BitVec.toNat_shiftLeft, show (8 : UInt8).toNat = 8 from rfl, Nat.shiftLeft_eq]; omega
    have h1' : (V u1.id).toNat = (V u.id).toNat * 2 := by
      rw [hu1, BitVec.toNat_shiftLeft, show (1 : UInt8).toNat = 1 from rfl, Nat.shiftLeft_eq]; omega
    rw [hp, BitVec.toNat_add, hp1, BitVec.toNat_add, hp2, BitVec.toNat_add, h11, h9, h8, h1']; omega
  have hq0N : (V q0.id).toNat = ((V u.id).toNat * 2818) / 262144 := by
    rw [hq0, BitVec.toNat_ushiftRight, hpN, show (18 : UInt8).toNat = 18 from rfl, Nat.shiftRight_eq_div_pow]
  have hq0B : (V q0.id).toNat ≤ 44 := by omega
  have hprodN : (V prod.id).toNat = (V q0.id).toNat * 190464 := by
    have h17 : (V q17.id).toNat = (V q0.id).toNat * 131072 := by
      rw [hq17, BitVec.toNat_shiftLeft, show (17 : UInt8).toNat = 17 from rfl, Nat.shiftLeft_eq]; omega
    have h15 : (V q15.id).toNat = (V q0.id).toNat * 32768 := by
      rw [hq15, BitVec.toNat_shiftLeft, show (15 : UInt8).toNat = 15 from rfl, Nat.shiftLeft_eq]; omega
    have h14 : (V q14.id).toNat = (V q0.id).toNat * 16384 := by
      rw [hq14, BitVec.toNat_shiftLeft, show (14 : UInt8).toNat = 14 from rfl, Nat.shiftLeft_eq]; omega
    have h13 : (V q13.id).toNat = (V q0.id).toNat * 8192 := by
      rw [hq13, BitVec.toNat_shiftLeft, show (13 : UInt8).toNat = 13 from rfl, Nat.shiftLeft_eq]; omega
    have h11 : (V q11.id).toNat = (V q0.id).toNat * 2048 := by
      rw [hq11, BitVec.toNat_shiftLeft, show (11 : UInt8).toNat = 11 from rfl, Nat.shiftLeft_eq]; omega
    rw [hprod, BitVec.toNat_add, hm3, BitVec.toNat_add, hm1, BitVec.toNat_add, hm2, BitVec.toNat_add,
      h17, h15, h14, h13, h11]; omega
  obtain ⟨hle, hltR0, hqDivLe, hmath⟩ := useHint44_math (V w.id).toNat hwLt ((V h.id).getLsbD 0)
  have hrem0N : (V rem0.id).toNat = (V t.id).toNat - (V q0.id).toNat * 190464 := by
    rw [hrem0, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hprodN]; rw [htN, hq0N, huN, htN]; exact hle), hprodN]
  have hoverB : (V over.id).getLsbD 0 = decide (190464 ≤ (V rem0.id).toNat) := by
    rw [hover, halpha, maskOf_getLsbD_zero]; rfl
  have hqDivN : (V qDiv.id).toNat = (V q0.id).toNat + if decide (190464 ≤ (V rem0.id).toNat) then 1 else 0 := by
    rw [hqDiv, hb, hoverB, e1, e0, BitVec.toNat_add]
    by_cases h190 : 190464 ≤ (V rem0.id).toNat
    · simp only [h190, decide_true, ↓reduceIte]; have : (1#64 : Word).toNat = 1 := rfl; rw [this]; omega
    · simp only [h190, decide_false, Bool.false_eq_true, ↓reduceIte]; have : (0#64 : Word).toNat = 0 := rfl; rw [this]; omega
  have hremN : (V rem.id).toNat = (V rem0.id).toNat - if decide (190464 ≤ (V rem0.id).toNat) then 190464 else 0 := by
    rw [hrem, hless, hoverB, halpha, e0]
    by_cases h190 : 190464 ≤ (V rem0.id).toNat
    · simp only [h190, decide_true, ↓reduceIte]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h190)]; rfl
    · simp [h190]
  have haboveB : (V above.id).getLsbD 0 = decide (95232 ≤ (V rem.id).toNat) := by
    rw [habove, hg2, maskOf_getLsbD_zero]; rfl
  have his44B : (V is44.id).getLsbD 0 = decide ((V qDiv.id).toNat = 44) := by
    rw [his44, hc44, maskOf_getLsbD_zero]
    by_cases h44 : (V qDiv.id).toNat = 44
    · simp only [h44, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h44]; rfl)
    · simp only [h44, decide_false, decide_eq_false_iff_not]
      intro heq; exact h44 (by rw [heq]; rfl)
  have hqModN : (V qMod.id).toNat = if (V qDiv.id).toNat = 44 then 0 else (V qDiv.id).toNat := by
    rw [hqMod, his44B, e0]
    by_cases h44 : (V qDiv.id).toNat = 44 <;> simp [h44]
  have hqDivB : (V qDiv.id).toNat ≤ 44 := by rw [hqDivN, hrem0N, hq0N, huN, htN]; exact hqDivLe
  have hqModB : (V qMod.id).toNat < 44 := by rw [hqModN]; split <;> omega
  have his43B : (V is43.id).getLsbD 0 = decide ((V qMod.id).toNat = 43) := by
    rw [his43, hc43, maskOf_getLsbD_zero]
    by_cases h43 : (V qMod.id).toNat = 43
    · simp only [h43, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h43]; rfl)
    · simp only [h43, decide_false, decide_eq_false_iff_not]
      intro heq; exact h43 (by rw [heq]; rfl)
  have hupN : (V up.id).toNat = if (V qMod.id).toNat = 43 then 0 else (V qMod.id).toNat + 1 := by
    rw [hup, his43B, e0, hqPlus, e1]
    by_cases h43 : (V qMod.id).toNat = 43
    · simp [h43]
    · simp only [h43, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl; rw [this]; omega
  have his0B : (V is0.id).getLsbD 0 = decide ((V qMod.id).toNat = 0) := by
    rw [his0, e0, maskOf_getLsbD_zero]
    by_cases h0' : (V qMod.id).toNat = 0
    · simp only [h0', decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h0']; rfl)
    · simp only [h0', decide_false, decide_eq_false_iff_not]
      intro heq; exact h0' (by rw [heq]; rfl)
  have hdownN : (V down.id).toNat = if (V qMod.id).toNat = 0 then 43 else (V qMod.id).toNat - 1 := by
    rw [hdown, his0B, hc43, hqMinus, e1]
    by_cases h0' : (V qMod.id).toNat = 0
    · simp [h0']
    · simp only [h0', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; have : (1#64 : Word).toNat = 1 := rfl; omega)]
      rfl
  have hvalN : (V val.id).toNat = useHint44 ((V h.id).getLsbD 0) (V w.id).toNat := by
    rw [hval, hhm, maskOf_getLsbD_zero, hshifted, haboveB]
    have hval1 : (if (V h.id).getLsbD 0 = true then
          if decide (95232 ≤ (V rem.id).toNat) = true then V up.id else V down.id
        else V qMod.id).toNat =
        if (V h.id).getLsbD 0 = true then
          if decide (95232 ≤ (V rem.id).toNat) = true then (V up.id).toNat else (V down.id).toNat
        else (V qMod.id).toNat := by
      cases (V h.id).getLsbD 0 <;> by_cases ha : 95232 ≤ (V rem.id).toNat <;> simp [ha]
    rw [hval1, hupN, hdownN, hqModN, hremN, hqDivN, hrem0N, hq0N, huN, htN]
    exact hmath
  refine ⟨by omega, bout, hwLt, hhLt, ?_⟩
  rw [hout, show (58 : UInt8).toNat = 58 from rfl]
  congr 1
  exact BitVec.eq_of_toNat_eq (by
    rw [hvalN, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (useHint44_lt_44 _ _) (by decide))])

/-! ### 192-bit 6-bit shift-register packer for `w1Encode44` -/

abbrev Tri := Word × Word × Word

def triZero : Tri := (0#64, 0#64, 0#64)

def triNat (t : Tri) : Nat :=
  t.1.toNat + 2 ^ 64 * t.2.1.toNat + 2 ^ 128 * t.2.2.toNat

def triWord (t : Tri) : Nat → Word
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

def packStep6 (t : Tri) (u : Nat) : Tri :=
  ((t.1 >>> 6) ^^^ (t.2.1 <<< 58),
   (t.2.1 >>> 6) ^^^ (t.2.2 <<< 58),
   (t.2.2 >>> 6) ^^^ (w64 u <<< 58))

def packRun6 (t : Tri) : List Nat → Tri
  | [] => t
  | u :: us => packRun6 (packStep6 t u) us

private theorem xor_shr6_shl58 (a b : Word) :
    ((a >>> 6) ^^^ (b <<< 58)).toNat = a.toNat / 64 + (b.toNat % 64) * 2 ^ 58 := by
  have hdis : (a >>> 6) &&& (b <<< 58) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h58 : i < 58
    · simp [h58]
    · rw [BitVec.getLsbD_of_ge a (6 + i) (by omega)]; simp
  rw [xor_disjoint _ _ hdis, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have ha := a.isLt
  have hb := b.isLt
  have hmod : (b.toNat * 2 ^ 58) % 2 ^ 64 = (b.toNat % 64) * 2 ^ 58 := by
    have : 2 ^ 64 = 64 * 2 ^ 58 := by decide
    rw [this, Nat.mul_mod_mul_right]
  rw [hmod]
  omega

theorem triNat_packStep6 (t : Tri) (u : Nat) (hu : u < 64) :
    triNat (packStep6 t u) = triNat t / 64 + u * 2 ^ 186 := by
  unfold triNat packStep6
  rw [xor_shr6_shl58 t.1 t.2.1, xor_shr6_shl58 t.2.1 t.2.2, xor_shr6_shl58 t.2.2 (w64 u)]
  have huw : (w64 u).toNat % 64 = u := by
    rw [w64, BitVec.toNat_ofNat, show u % 2 ^ 64 = u from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu]
  rw [huw]
  have h1 := t.1.isLt; have h2 := t.2.1.isLt; have h3 := t.2.2.isLt
  omega

theorem triNat_lt (t : Tri) : triNat t < 2 ^ 192 := by
  unfold triNat; have h1 := t.1.isLt; have h2 := t.2.1.isLt; have h3 := t.2.2.isLt; omega

theorem triNat_inj {t1 t2 : Tri} (h : triNat t1 = triNat t2) : t1 = t2 := by
  unfold triNat at h
  have a1 := t1.1.isLt; have b1 := t1.2.1.isLt; have c1 := t1.2.2.isLt
  have a2 := t2.1.isLt; have b2 := t2.2.1.isLt; have c2 := t2.2.2.isLt
  have e1 : t1.1 = t2.1 := BitVec.eq_of_toNat_eq (by omega)
  have e2 : t1.2.1 = t2.2.1 := BitVec.eq_of_toNat_eq (by omega)
  have e3 : t1.2.2 = t2.2.2 := BitVec.eq_of_toNat_eq (by omega)
  rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
  simp only [Prod.mk.injEq] at *; exact ⟨e1, e2, e3⟩

private theorem triNat_packRun6_aux (us : List Nat) (hm : us.length ≤ 32) (hu : ∀ v ∈ us, v < 64) :
    ∀ t : Tri, triNat (packRun6 t us) =
      triNat t / 2 ^ (6 * us.length) +
      sumRange us.length (fun j => us.getD j 0 * 2 ^ (6 * (32 - us.length + j))) := by
  induction us with
  | nil => intro t; simp [packRun6, sumRange]
  | cons v vs ih =>
    intro t
    have hv : v < 64 := hu v List.mem_cons_self
    have hvs : ∀ z ∈ vs, z < 64 := fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hlen : vs.length ≤ 31 := by simp at hm; omega
    rw [packRun6, ih (by omega) hvs (packStep6 t v), triNat_packStep6 t v hv]
    have hdiv : (triNat t / 64 + v * 2 ^ 186) / 2 ^ (6 * vs.length) =
        triNat t / 2 ^ (6 * (vs.length + 1)) + v * 2 ^ (6 * (31 - vs.length)) := by
      have hp : 2 ^ 186 = 2 ^ (6 * vs.length) * 2 ^ (6 * (31 - vs.length)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [show v * 2 ^ 186 = 2 ^ (6 * vs.length) * (v * 2 ^ (6 * (31 - vs.length))) by
            rw [hp]; simp only [Nat.mul_left_comm, Nat.mul_comm],
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_div_eq_div_mul,
        show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + 6 * vs.length = 6 * (vs.length + 1) by omega]
    rw [List.length_cons, hdiv, Nat.add_assoc]
    congr 1
    have hsum : sumRange (vs.length + 1) (fun j => (v :: vs).getD j 0 * 2 ^ (6 * (32 - (vs.length + 1) + j))) =
        v * 2 ^ (6 * (31 - vs.length)) +
        sumRange vs.length (fun j => vs.getD j 0 * 2 ^ (6 * (32 - vs.length + j))) := by
      have hshift : ∀ (n : Nat) (f : Nat → Nat), sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
        intro n f
        induction n with
        | zero => simp [sumRange]
        | succ n ihn =>
          rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (n + 1), ihn,
            Dsig.Emit.MlDsa.ByteBridge.sumRange_succ n, Nat.add_assoc]
      rw [hshift]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, show 32 - (vs.length + 1) = 31 - vs.length by omega]
      congr 1
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
      intro j _
      rw [show 31 - vs.length + (j + 1) = 32 - vs.length + j by omega]
    exact hsum.symm

theorem triNat_packRun6_32 (t : Tri) (f : Nat → Nat) (hf : ∀ i, i < 32 → f i < 64) :
    triNat (packRun6 t ((List.range 32).map f)) = sumRange 32 (fun j => f j * 2 ^ (6 * j)) := by
  have h := triNat_packRun6_aux ((List.range 32).map f) (by simp) (by
    intro v hv; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv; exact hf i (List.mem_range.1 hi)) t
  simp only [List.length_map, List.length_range, Nat.sub_self, Nat.zero_add] at h
  rw [h, Nat.div_eq_of_lt (triNat_lt t), Nat.zero_add]
  apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem packRun6_32_indep (a b : Tri) (f : Nat → Nat) (hf : ∀ i, i < 32 → f i < 64) :
    packRun6 a ((List.range 32).map f) = packRun6 b ((List.range 32).map f) :=
  triNat_inj ((triNat_packRun6_32 a f hf).trans (triNat_packRun6_32 b f hf).symm)

private theorem uint8_ofNat_mod256 (n : Nat) : UInt8.ofNat n = UInt8.ofNat (n % 256) := by
  apply uint8_eq_of_testBit
  intro k _
  simp [UInt8.toNat_ofNat']

theorem wordByte_triWord (t : Tri) (b : Nat) (hb : b < 24) :
    wordByte (triWord t (b / 8)) (b % 8) = UInt8.ofNat ((triNat t / 2 ^ (8 * b)) % 256) := by
  unfold wordByte triNat
  have h1 := t.1.isLt; have h2 := t.2.1.isLt; have h3 := t.2.2.isLt
  have hcases : b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 := by omega
  rcases hcases with h0 | h1' | h2'
  · rw [h0]; dsimp only [triWord]
    have hb8 : b < 8 := by omega
    rw [show b % 8 = b by omega, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ 64 * t.2.1.toNat + 2 ^ 128 * t.2.2.toNat =
        2 ^ (8 * b) * (256 * (2 ^ (56 - 8 * b) * (t.2.1.toNat + 2 ^ 64 * t.2.2.toNat))) := by
      have hp : 2 ^ 64 = 2 ^ (8 * b) * (256 * 2 ^ (56 - 8 * b)) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hp2 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      rw [hp2, Nat.mul_assoc (2 ^ 64), ← Nat.mul_add, hp]; simp only [Nat.mul_assoc]
    rw [Nat.add_assoc, hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
    exact uint8_ofNat_mod256 _
  · rw [h1']; dsimp only [triWord]
    have hpow : 2 ^ (8 * b) = 2 ^ 64 * 2 ^ (8 * (b % 8)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv1 : (t.1.toNat + 2 ^ 64 * t.2.1.toNat + 2 ^ 128 * t.2.2.toNat) / 2 ^ (8 * b) =
        (t.2.1.toNat + 2 ^ 64 * t.2.2.toNat) / 2 ^ (8 * (b % 8)) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        show t.1.toNat + 2 ^ 64 * t.2.1.toNat + 2 ^ 128 * t.2.2.toNat =
          t.1.toNat + 2 ^ 64 * (t.2.1.toNat + 2 ^ 64 * t.2.2.toNat) by omega,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1, Nat.zero_add]
    rw [hdiv1, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ 64 * t.2.2.toNat =
        2 ^ (8 * (b % 8)) * (256 * (2 ^ (56 - 8 * (b % 8)) * t.2.2.toNat)) := by
      have hp : 2 ^ 64 = 2 ^ (8 * (b % 8)) * (256 * 2 ^ (56 - 8 * (b % 8))) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [hp]; simp only [Nat.mul_assoc]
    rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
    exact uint8_ofNat_mod256 _
  · rw [h2']; dsimp only [triWord]
    have hpow : 2 ^ (8 * b) = 2 ^ 128 * 2 ^ (8 * (b % 8)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv2 : (t.1.toNat + 2 ^ 64 * t.2.1.toNat + 2 ^ 128 * t.2.2.toNat) / 2 ^ (8 * b) =
        t.2.2.toNat / 2 ^ (8 * (b % 8)) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (by omega : t.1.toNat + 2 ^ 64 * t.2.1.toNat < 2 ^ 128), Nat.zero_add]
    rw [hdiv2, Nat.shiftRight_eq_div_pow]
    exact uint8_ofNat_mod256 _

private theorem sumRange_split_4 (n : Nat) (f : Nat → Nat) :
    sumRange (4 * n) f =
      sumRange n (fun g => f (4 * g) + f (4 * g + 1) + f (4 * g + 2) + f (4 * g + 3)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by omega,
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (4 * n + 3),
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (4 * n + 2),
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (4 * n + 1),
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (4 * n),
      ih, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ n]
    omega

private theorem sumRange_24bit_extract (n : Nat) (h : Nat → Nat) (hh : ∀ g, g < n → h g < 2 ^ 24)
    (g0 : Nat) (hg0 : g0 < n) :
    (sumRange n (fun g => h g * 2 ^ (24 * g)) / 2 ^ (24 * g0)) % 2 ^ 24 = h g0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ n]
    by_cases hlt : g0 < n
    · have hp : 2 ^ (24 * n) = 2 ^ (24 * g0) * (2 ^ 24 * 2 ^ (24 * (n - g0 - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [show h n * 2 ^ (24 * n) = 2 ^ (24 * g0) * (2 ^ 24 * (h n * 2 ^ (24 * (n - g0 - 1)))) by
            rw [hp]; simp only [Nat.mul_left_comm, Nat.mul_comm],
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact ih (fun g hg => hh g (by omega)) hlt
    · have heq : g0 = n := by omega
      subst heq
      have hbound : ∀ m, (∀ g, g < m → h g < 2 ^ 24) →
          sumRange m (fun g => h g * 2 ^ (24 * g)) < 2 ^ (24 * m) := by
        intro m
        induction m with
        | zero => intro _; simp [sumRange]
        | succ m ihm =>
          intro hm
          rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ m]
          have h1 := ihm (fun g hg => hm g (by omega))
          have h2 := hm m (by omega)
          have hp : 2 ^ (24 * (m + 1)) = 2 ^ 24 * 2 ^ (24 * m) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hp]
          have : (h m + 1) * 2 ^ (24 * m) ≤ 2 ^ 24 * 2 ^ (24 * m) := Nat.mul_le_mul_right _ h2
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
      rw [Nat.mul_comm (h g0), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (hbound g0 (fun g hg => hh g (by omega))), Nat.zero_add,
        Nat.mod_eq_of_lt (hh g0 hg0)]

theorem wordByte_of_packRun6 (f : Nat → Nat) (hf : ∀ i, i < 32 → f i < 64)
    (acc : Tri) (b : Nat) (hb : b < 24) :
    let g := b / 3
    let rem := b % 3
    let a0 := f (4 * g)
    let a1 := f (4 * g + 1)
    let a2 := f (4 * g + 2)
    let a3 := f (4 * g + 3)
    wordByte (triWord (packRun6 acc ((List.range 32).map f)) (b / 8)) (b % 8) =
      if rem == 0 then UInt8.ofNat (a0 % 64 + 64 * (a1 % 4))
      else if rem == 1 then UInt8.ofNat ((a1 % 64) / 4 + 16 * (a2 % 16))
      else UInt8.ofNat ((a2 % 64) / 16 + 4 * (a3 % 64)) := by
  intro g rem a0 a1 a2 a3
  rw [wordByte_triWord _ b hb, triNat_packRun6_32 acc f hf]
  have hg8 : g < 8 := by dsimp only [g]; omega
  have hgroup : sumRange 32 (fun j => f j * 2 ^ (6 * j)) =
      sumRange 8 (fun k => (f (4 * k) + 64 * f (4 * k + 1) + 4096 * f (4 * k + 2) + 262144 * f (4 * k + 3)) * 2 ^ (24 * k)) := by
    rw [show (32 : Nat) = 4 * 8 by decide, sumRange_split_4]
    apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
    intro k _
    have h0 : 2 ^ (6 * (4 * k)) = 2 ^ (24 * k) := by congr 1; omega
    have h1 : 2 ^ (6 * (4 * k + 1)) = 64 * 2 ^ (24 * k) := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (6 * (4 * k + 2)) = 4096 * 2 ^ (24 * k) := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (6 * (4 * k + 3)) = 262144 * 2 ^ (24 * k) := by
      rw [show (262144 : Nat) = 2 ^ 18 by decide, ← Nat.pow_add]; congr 1; omega
    rw [h0, h1, h2, h3]
    simp only [Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hgroup]
  have hblk := sumRange_24bit_extract 8
    (fun k => f (4 * k) + 64 * f (4 * k + 1) + 4096 * f (4 * k + 2) + 262144 * f (4 * k + 3))
    (fun k hk => by
      have ha0 := hf (4 * k) (by omega); have ha1 := hf (4 * k + 1) (by omega)
      have ha2 := hf (4 * k + 2) (by omega); have ha3 := hf (4 * k + 3) (by omega)
      omega)
    g hg8
  have ha0 : a0 < 64 := hf (4 * g) (by omega)
  have ha1 : a1 < 64 := hf (4 * g + 1) (by omega)
  have ha2 : a2 < 64 := hf (4 * g + 2) (by omega)
  have ha3 : a3 < 64 := hf (4 * g + 3) (by omega)
  have hsplit : ∀ (X : Nat), (X / 2 ^ (8 * b)) % 256 = ((X / 2 ^ (24 * g) % 2 ^ 24) / 2 ^ (8 * rem)) % 256 := by
    intro X
    have hp : 2 ^ (8 * b) = 2 ^ (24 * g) * 2 ^ (8 * rem) := by
      rw [← Nat.pow_add]; congr 1; dsimp only [g, rem]; omega
    rw [hp, ← Nat.div_div_eq_div_mul]
    have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 := by dsimp only [rem]; omega
    rcases hr with hr' | hr' | hr' <;> rw [hr'] <;> omega
  rw [hsplit, hblk]
  have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 := by dsimp only [rem]; omega
  rcases hr with h0 | h1 | h2
  · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]; congr 1; dsimp only [a0, a1]; omega
  · rw [h1]; simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; congr 1; dsimp only [a1, a2]; omega
  · rw [h2]; simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]; congr 1; dsimp only [a2, a3]; omega

/-- Region 13 contract (`hint44C`). -/
def hint44C : RegionContract := fun mem p n cs ret =>
  n ≠ 0#64 → n.toNat ≤ 128 → (cs.getD 9 0#64).toNat < 32 →
    let hp := cs.getD 0 0#64
    let g := cs.getD 1 0#64
    let lo : Tri := (cs.getD 2 0#64, cs.getD 3 0#64, cs.getD 4 0#64)
    let hi : Tri := (cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64)
    let c := cs.getD 8 0#64
    let idx := (cs.getD 9 0#64).toNat
    (∀ k, k < n.toNat →
      (mem (p + w64 k)).1.toNat < q ∧ (mem (p + w64 k)).2.toNat < q ∧
      (mem (hp + w64 k)).1.toNat < 2 ∧ (mem (hp + w64 k)).2.toNat < 2) ∧
    ret = c + w64 (sumRange n.toNat fun k => (mem (hp + w64 k)).1.toNat + (mem (hp + w64 k)).2.toNat) ∧
    (∀ t, 32 * (t + 1) ≤ idx + n.toNat →
      let gotLo : Tri := ((mem (g + w64 (3 * t))).1, (mem (g + w64 (3 * t + 1))).1, (mem (g + w64 (3 * t + 2))).1)
      let gotHi : Tri := ((mem (g + w64 (3 * t))).2, (mem (g + w64 (3 * t + 1))).2, (mem (g + w64 (3 * t + 2))).2)
      if t = 0 then
        gotLo = packRun6 lo ((List.range (32 - idx)).map fun k =>
          useHint44 ((mem (hp + w64 k)).1.getLsbD 0) (mem (p + w64 k)).1.toNat) ∧
        gotHi = packRun6 hi ((List.range (32 - idx)).map fun k =>
          useHint44 ((mem (hp + w64 k)).2.getLsbD 0) (mem (p + w64 k)).2.toNat)
      else
        gotLo = packRun6 triZero ((List.range 32).map fun k =>
          useHint44 ((mem (hp + w64 (32 * t - idx + k))).1.getLsbD 0) (mem (p + w64 (32 * t - idx + k))).1.toNat) ∧
        gotHi = packRun6 triZero ((List.range 32).map fun k =>
          useHint44 ((mem (hp + w64 (32 * t - idx + k))).2.getLsbD 0) (mem (p + w64 (32 * t - idx + k))).2.toNat))

theorem sumRange_shift_one (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (n + 1), ih,
      Dsig.Emit.MlDsa.ByteBridge.sumRange_succ n, Nat.add_assoc]

set_option maxHeartbeats 1200000 in
theorem hint44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₃ : K 13 = hint44C) :
    RegionSatisfiesContract book sponge K hint44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₃]
  unfold hint44Prog
  mstep p hp
  mstep n hn
  mstep hptr hhptr
  mstep g hg
  mstep lo0 hlo0
  mstep lo1 hlo1
  mstep lo2 hlo2
  mstep hi0 hhi0
  mstep hi1 hhi1
  mstep hi2 hhi2
  mstep c hc
  mstep i hi_
  mstep zero h0
  mstep one h1
  mstep w hw
  mstep h hh
  refine (bwp_useHint44W (by widx) (by widx) (by widx) (by widx) h0 h1).step ?_
  intro x _ _ _ ⟨_, bx, hw1Lt, hh1Lt, hx⟩
  refine (bwp_useHint44W (by widx) (by widx) (by widx) (by widx) h0 h1).step ?_
  intro y _ _ _ ⟨_, by_, hw2Lt, hh2Lt, hy⟩
  mstep lo0s hlo0s; mstep lo1u hlo1u; mstep lo0' hlo0'
  mstep lo1s hlo1s; mstep lo2u hlo2u; mstep lo1' hlo1'
  mstep lo2s hlo2s; mstep lo2' hlo2'
  mstep hi0s hhi0s; mstep hi1u hhi1u; mstep hi0' hhi0'
  mstep hi1s hhi1s; mstep hi2u hhi2u; mstep hi1' hhi1'
  mstep hi2s hhi2s; mstep hi2' hhi2'
  mstep c₁ hc₁; mstep c' hc'
  mstep end_ hend; mstep wrap hwrap
  refine bwp_withGuard_bind (by widx) fun gw _ _ _ hgw => ?_
  refine (bwp_consReadW (by widx)).step ?_
  intro o0 _ _ _ ⟨_, _, _, ho0, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr01⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr02⟩
  mstep g1 hg1
  refine (bwp_consReadW (by widx)).step ?_
  intro o1 _ _ _ ⟨_, _, _, ho1, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr11⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr12⟩
  mstep g2 hg2
  refine (bwp_consReadW (by widx)).step ?_
  intro o2 _ _ _ ⟨_, _, _, ho2, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hr21⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hr22⟩
  mstep three hthree
  mstep up hup
  mstep g' hg'
  mstep i₁ hi₁
  mstep i' hnextI
  mstep p' hnextP
  mstep hp' hhp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hnLe hidxLt
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ehp : V hptr.id = cs.getD 0 0#64 := hhptr.trans (hvc 0 (by decide))
  have eg : V g.id = cs.getD 1 0#64 := hg.trans (hvc 1 (by decide))
  have elo0 : V lo0.id = cs.getD 2 0#64 := hlo0.trans (hvc 2 (by decide))
  have elo1 : V lo1.id = cs.getD 3 0#64 := hlo1.trans (hvc 3 (by decide))
  have elo2 : V lo2.id = cs.getD 4 0#64 := hlo2.trans (hvc 4 (by decide))
  have ehi0 : V hi0.id = cs.getD 5 0#64 := hhi0.trans (hvc 5 (by decide))
  have ehi1 : V hi1.id = cs.getD 6 0#64 := hhi1.trans (hvc 6 (by decide))
  have ehi2 : V hi2.id = cs.getD 7 0#64 := hhi2.trans (hvc 7 (by decide))
  have ec : V c.id = cs.getD 8 0#64 := hc.trans (hvc 8 (by decide))
  have ei : V i.id = cs.getD 9 0#64 := hi_.trans (hvc 9 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  dsimp only [W.toConsPtr] at hw hh
  rw [ep] at hw; rw [ehp] at hh
  rw [hw.1] at hw1Lt hx; rw [hw.2] at hw2Lt hy
  rw [hh.1] at hh1Lt hx; rw [hh.2] at hh2Lt hy
  have hloTri : (V lo0'.id, V lo1'.id, V lo2'.id) =
      packStep6 (cs.getD 2 0#64, cs.getD 3 0#64, cs.getD 4 0#64)
        (useHint44 ((mem (cs.getD 0 0#64)).1.getLsbD 0) (mem a0).1.toNat) := by
    simp only [packStep6, Prod.mk.injEq]
    refine ⟨by rw [hlo0', hlo0s, hlo1u, elo0, elo1]; rfl,
            by rw [hlo1', hlo1s, hlo2u, elo1, elo2]; rfl,
            by rw [hlo2', hlo2s, elo2, hx]; rfl⟩
  have hhiTri : (V hi0'.id, V hi1'.id, V hi2'.id) =
      packStep6 (cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64)
        (useHint44 ((mem (cs.getD 0 0#64)).2.getLsbD 0) (mem a0).2.toNat) := by
    simp only [packStep6, Prod.mk.injEq]
    refine ⟨by rw [hhi0', hhi0s, hhi1u, ehi0, ehi1]; rfl,
            by rw [hhi1', hhi1s, hhi2u, ehi1, ehi2]; rfl,
            by rw [hhi2', hhi2s, ehi2, hy]; rfl⟩
  have hc'Eq : V c'.id = cs.getD 8 0#64 + w64 ((mem (cs.getD 0 0#64)).1.toNat + (mem (cs.getD 0 0#64)).2.toNat) := by
    rw [hc', hc₁, ec, hh.1, hh.2, w64_add, ← BitVec.add_assoc]
    have hw1 : w64 (mem (cs.getD 0 0#64)).1.toNat = (mem (cs.getD 0 0#64)).1 :=
      BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem _).1.isLt])
    have hw2 : w64 (mem (cs.getD 0 0#64)).2.toNat = (mem (cs.getD 0 0#64)).2 :=
      BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem _).2.isLt])
    rw [hw1, hw2]
  have hwrapB : (V wrap.id).getLsbD 0 = decide ((cs.getD 9 0#64).toNat = 31) := by
    rw [hwrap, ei, hend, maskOf_getLsbD_zero]
    by_cases h31 : (cs.getD 9 0#64).toNat = 31
    · simp only [h31, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [h31]; rfl)
    · simp only [h31, decide_false, decide_eq_false_iff_not]
      intro heq; exact h31 (by rw [heq]; rfl)
  have hwrite0 : (cs.getD 9 0#64).toNat = 31 →
      ((mem (cs.getD 1 0#64)).1, (mem (cs.getD 1 0#64 + 1#64)).1, (mem (cs.getD 1 0#64 + 2#64)).1) =
        (V lo0'.id, V lo1'.id, V lo2'.id) ∧
      ((mem (cs.getD 1 0#64)).2, (mem (cs.getD 1 0#64 + 1#64)).2, (mem (cs.getD 1 0#64 + 2#64)).2) =
        (V hi0'.id, V hi1'.id, V hi2'.id) := by
    intro h31
    have hwT : (V wrap.id).getLsbD 0 = true := by rw [hwrapB, decide_eq_true h31]
    have hgT : (true && (V wrap.id).getLsbD 0) = true := by simp [hwT]
    have e01 := (ho0 hgT).1.symm.trans (hr01 hgT)
    have e02 := (ho0 hgT).2.symm.trans (hr02 hgT)
    have e11 := (ho1 hgT).1.symm.trans (hr11 hgT)
    have e12 := (ho1 hgT).2.symm.trans (hr12 hgT)
    have e21 := (ho2 hgT).1.symm.trans (hr21 hgT)
    have e22 := (ho2 hgT).2.symm.trans (hr22 hgT)
    dsimp only [W.toConsPtr] at e01 e02 e11 e12 e21 e22
    rw [eg] at e01 e02; rw [hg1, eg] at e11 e12; rw [hg2, eg] at e21 e22
    exact ⟨by rw [e01, e11, e21], by rw [e02, e12, e22]⟩
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    have hn1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨fun k hk => ?_, ?_, fun t ht => ?_⟩
    · have hk0 : k = 0 := by omega
      rw [hk0]
      simpa [w64] using ⟨hw1Lt, hw2Lt, hh1Lt, hh2Lt⟩
    · rw [hretDone hmF, hc'Eq, hn1]; simp [sumRange, w64]
    · have h31 : (cs.getD 9 0#64).toNat = 31 := by omega
      have ht0 : t = 0 := by omega
      rw [ht0]
      simp only [ite_true, h31, show 32 - 31 = 1 by decide, Nat.mul_zero, Nat.zero_add,
        show w64 0 = 0#64 from rfl, BitVec.add_zero, show w64 1 = 1#64 from rfl, show w64 2 = 2#64 from rfl]
      obtain ⟨wL, wH⟩ := hwrite0 h31
      rw [wL, wH, hloTri, hhiTri]
      simp [List.range_one, packRun6, w64]
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr13 : (cHint).toNat = 13 := rfl
    rw [hr13, h₁₃] at hrec
    dsimp only at hrec
    have hi1N : (V i₁.id).toNat = (cs.getD 9 0#64).toNat + 1 := by
      rw [hi₁, ei, h1, BitVec.toNat_add]; have : (1#64 : Word).toNat = 1 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have hi'N : (V i'.id).toNat = if (cs.getD 9 0#64).toNat = 31 then 0 else (cs.getD 9 0#64).toNat + 1 := by
      rw [hnextI, hwrapB, h0]; simp only [decide_eq_true_eq]; split <;> first | rfl | exact hi1N
    have hg'Eq : V g'.id = if (cs.getD 9 0#64).toNat = 31 then cs.getD 1 0#64 + 3#64 else cs.getD 1 0#64 := by
      rw [hg', hup, hwrapB, eg, hthree, h0]; simp only [decide_eq_true_eq]; split <;> simp only [BitVec.add_zero]
    have hres := hrec h0' (by omega) (by simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ, hi'N]; split <;> omega)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hnextP, ep, hhp', ehp, hg'Eq, hc'Eq, hi'N] at hres
    obtain ⟨hBounds, hRet, hPacks⟩ := hres
    refine ⟨fun k hk => ?_, ?_, fun t ht => ?_⟩
    · match k with
      | 0 => simpa [w64] using ⟨hw1Lt, hw2Lt, hh1Lt, hh2Lt⟩
      | k + 1 =>
        have hb := hBounds k (by omega)
        simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k] at hb
        exact hb
    · rw [hRet, hl, sumRange_shift_one, w64_add, BitVec.add_assoc]
      simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero, show (1#64 : Word) = w64 1 from rfl,
        BitVec.add_assoc, ← w64_add, Nat.add_comm 1]
    · by_cases h31 : (cs.getD 9 0#64).toNat = 31
      · simp only [h31, ite_true] at hPacks
        match t with
        | 0 =>
          simp only [ite_true, h31, show 32 - 31 = 1 by decide, Nat.mul_zero, Nat.zero_add,
            show w64 0 = 0#64 from rfl, BitVec.add_zero, show w64 1 = 1#64 from rfl, show w64 2 = 2#64 from rfl]
          obtain ⟨wL, wH⟩ := hwrite0 h31
          rw [wL, wH, hloTri, hhiTri]
          simp [List.range_one, packRun6, w64]
        | t + 1 =>
          simp only [Nat.add_one_ne_zero, ite_false]
          have hp := hPacks t (by omega)
          have hgShift (d : Nat) : cs.getD 1 0#64 + 3#64 + w64 (3 * t + d) = cs.getD 1 0#64 + w64 (3 * (t + 1) + d) := by
            rw [BitVec.add_assoc, show (3#64 : Word) = w64 3 from rfl, ← w64_add, show 3 + (3 * t + d) = 3 * (t + 1) + d by omega]
          cases t with
          | zero =>
            simp only [ite_true, Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at hp
            have h0s : cs.getD 1 0#64 + w64 (3 * 1) = cs.getD 1 0#64 + 3#64 + w64 0 := by
              rw [show w64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
            have h1s : cs.getD 1 0#64 + w64 (3 * 1 + 1) = cs.getD 1 0#64 + 3#64 + w64 1 := (hgShift 1).symm
            have h2s : cs.getD 1 0#64 + w64 (3 * 1 + 2) = cs.getD 1 0#64 + 3#64 + w64 2 := (hgShift 2).symm
            rw [show (0 : Nat) + 1 = 1 by rfl, h0s, h1s, h2s, hp.1, hp.2]
            have hlt64 : ∀ b w, useHint44 b w < 64 := fun b w => Nat.lt_trans (useHint44_lt_44 b w) (by decide)
            constructor
            · refine (packRun6_32_indep _ triZero _ (fun _ _ => hlt64 _ _)).trans ?_
              congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 32 * 1 - (cs.getD 9 0#64).toNat + k = 1 + k by omega]
            · refine (packRun6_32_indep _ triZero _ (fun _ _ => hlt64 _ _)).trans ?_
              congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 32 * 1 - (cs.getD 9 0#64).toNat + k = 1 + k by omega]
          | succ t' =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_zero] at hp
            have h0s : cs.getD 1 0#64 + w64 (3 * (t' + 1 + 1)) = cs.getD 1 0#64 + 3#64 + w64 (3 * (t' + 1)) := by
              simpa [Nat.add_zero] using (hgShift 0).symm
            rw [h0s, ← hgShift 1, ← hgShift 2]
            rw [hp.1, hp.2]
            constructor
            · congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 1 + (32 * (t' + 1) + k) = 32 * (t' + 2) - (cs.getD 9 0#64).toNat + k by omega]
            · congr 1; apply List.map_congr_left; intro k _
              simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
                show 1 + (32 * (t' + 1) + k) = 32 * (t' + 2) - (cs.getD 9 0#64).toNat + k by omega]
      · simp only [h31, ↓reduceIte] at hPacks
        have hp := hPacks t (by omega)
        match t with
        | 0 =>
          simp only [↓reduceIte] at hp ⊢
          have hrange : ∀ (f : Nat → Nat),
              ((List.range (32 - (cs.getD 9 0#64).toNat)).map f) =
                f 0 :: (List.range (32 - ((cs.getD 9 0#64).toNat + 1))).map (fun k => f (k + 1)) := fun f => by
            apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_cons]; omega)
            intro k _ _; cases k <;> simp
          rw [hrange, hrange, packRun6, packRun6, hp.1, hp.2, hloTri, hhiTri]
          constructor
          · simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero]
            congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
          · simp only [show w64 0 = 0#64 from rfl, BitVec.add_zero]
            congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
        | t + 1 =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hp ⊢
          rw [hp.1, hp.2]
          constructor
          · congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
              show 1 + (32 * (t + 1) - ((cs.getD 9 0#64).toNat + 1) + k) =
                32 * (t + 1) - (cs.getD 9 0#64).toNat + k by omega]
          · congr 1; apply List.map_congr_left; intro k _
            simp only [show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add,
              show 1 + (32 * (t + 1) - ((cs.getD 9 0#64).toNat + 1) + k) =
                32 * (t + 1) - (cs.getD 9 0#64).toNat + k by omega]

#assert_std_axioms useHint44_lt_44 bwp_useHint44W wordByte_of_packRun6 hint44_region

end PanZk.Zkvm.MlDsa44Book
