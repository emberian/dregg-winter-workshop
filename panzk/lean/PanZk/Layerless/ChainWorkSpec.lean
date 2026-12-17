import PanZk.Layerless.ChainSpec

/-!
# `PanZk.Layerless.ChainWorkSpec` — what the block's work, burn, count and era words compute

The statements of the remaining phases of `ChainProg.blockProg`, as `ChainSpec` states the
exponent's and the target's: `workProg_spec` (hints `W`, `I`, `PB`, the work, the cumulative
work), `emaProg_spec` (hint `EM`), `countProg_spec` (the recent times below the block's),
`eraProg_spec` (the next era).
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Layerless.ChainWords
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-! ## The work -/

/-- The trailing burn of the state. -/
def emaOf (E : List W) : Nat := valL E [c Cell.burnEma, c (Cell.burnEma + 1)]

/-- The idle work from hint `I`. -/
def idleOf (E : List W) : Nat := max (opv E Op.hintI) 1

/-- The reference burn. -/
def refOf (E : List W) : Nat := max (emaOf E) (nv E (c Cell.minBurnRef) * 65536)

/-- The ranges the work's words are exact in. -/
structure WorkRange (E : List W) : Prop where
  gN : nv E (c Cell.gammaNum) < nv E (c Cell.gammaDen)
  gD : nv E (c Cell.gammaDen) < 2 ^ 32
  ema : emaOf E < 2 ^ 80
  mr : nv E (c Cell.minBurnRef) < 2 ^ 48
  bps : nv E (c Cell.safetyBps) ≤ 5000

theorem valL_three (E : List W) (a b d : BExp) :
    valL E [a, b, d] = nv E a + 2 ^ 64 * nv E b + 2 ^ 128 * nv E d := by
  simp [valL]; omega

theorem valL_four (E : List W) (a b d e : BExp) :
    valL E [a, b, d, e] = nv E a + 2 ^ 64 * nv E b + 2 ^ 128 * nv E d + 2 ^ 192 * nv E e := by
  simp [valL]; omega

theorem list_four {α : Type} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- **The work's words.** The checks of hints `W`, `I` and `PB`; the block's work from them once
the idle work is at most `W`; and the cumulative work after, modulo `2^128`. -/
theorem workProg_spec (E : List W) (r : WorkRange E) :
    Holds E workProg fun w =>
      w.okW.eval E = boolWord (decide (opv E Op.hintW * nv E (c Cell.required) ≤ 2 ^ 96 ∧
        2 ^ 96 < opv E Op.hintW * nv E (c Cell.required) + nv E (c Cell.required))) ∧
      w.okI.eval E = boolWord (decide
        (opv E Op.hintI * nv E (c Cell.gammaDen) ≤ opv E Op.hintW * nv E (c Cell.gammaNum) ∧
        opv E Op.hintW * nv E (c Cell.gammaNum) <
          opv E Op.hintI * nv E (c Cell.gammaDen) + nv E (c Cell.gammaDen))) ∧
      w.okPB.eval E = boolWord (decide
        (opv E Op.hintPB * (refOf E * 10000) ≤ idleOf E * nv E (c Cell.safetyBps) * 65536 ∧
        idleOf E * nv E (c Cell.safetyBps) * 65536 <
          opv E Op.hintPB * (refOf E * 10000) + refOf E * 10000)) ∧
      w.work.length = 2 ∧
      (idleOf E ≤ opv E Op.hintW → valL E w.work = idleOf E +
        (if nv E (o Op.useful) ≠ 0 then min (nv E (o Op.fee) * opv E Op.hintPB)
          (opv E Op.hintW - idleOf E) else 0)) ∧
      valL E w.cumWork =
        (valL E [c Cell.cumWork, c (Cell.cumWork + 1)] + opv E Op.work) % 2 ^ 128 ∧
      w.cumWork.length = 2 := by
  have z : nv E (.lit 0) = 0 := nv_lit E 0 (by decide)
  have hW : valL E [o Op.hintW, o (Op.hintW + 1)] = opv E Op.hintW := valL_two E _ _
  have hI : valL E [o Op.hintI, o (Op.hintI + 1)] = opv E Op.hintI := valL_two E _ _
  have hPB : valL E [o Op.hintPB, o (Op.hintPB + 1)] = opv E Op.hintPB := valL_two E _ _
  refine Holds.bind_ (rowW_spec E [o Op.hintW, o (Op.hintW + 1)] (c Cell.required))
    fun pw ⟨epw, lpw⟩ => ?_
  refine Holds.bind_ (divBit_spec E pw [c Cell.required] [.lit 0, .lit (2 ^ 32)] (by simp [lpw])
    (by simp [lpw])) fun okW eokW => ?_
  refine Holds.bind_ (rowN_spec E 32 [o Op.hintW, o (Op.hintW + 1)] (c Cell.gammaNum)
    (by have := r.gN; have := r.gD; omega) (Nat.le_refl _)) fun ni ⟨eni, lni⟩ => ?_
  refine Holds.bind_ (rowN_spec E 32 [o Op.hintI, o (Op.hintI + 1)] (c Cell.gammaDen) r.gD
    (Nat.le_refl _)) fun pi ⟨epi, lpi⟩ => ?_
  refine Holds.bind_ (divBit_spec E pi [c Cell.gammaDen] ni (by simp [lpi]) (by simp [lpi, lni]))
    fun okI eokI => ?_
  refine Holds.emit_bind fun id0 hid0 => Holds.emit_bind fun mr hmr =>
    Holds.emit_bind fun big hbig => Holds.emit_bind fun r0 hr0 => Holds.emit_bind fun r1 hr1 => ?_
  have eidle : valL E [id0, o (Op.hintI + 1)] = idleOf E := by
    rw [valL_two, nv_eq E hid0, nv_sel E _ _ _ _
      (eqL_eval E [o Op.hintI, o (Op.hintI + 1)] [.lit 0, .lit 0] rfl), nv_lit E 1 (by decide)]
    unfold idleOf opv
    simp only [valL, z, decide_eq_true_eq]
    have := nv_lt E (o Op.hintI)
    split <;> omega
  have emr : nv E mr = nv E (c Cell.minBurnRef) * 65536 := by
    rw [nv_eq E hmr, nv_shl]; have := r.mr; exact Nat.mod_eq_of_lt (by omega)
  have eref : valL E [r0, r1] = refOf E := by
    have eb := ltL_eval E [mr, .lit 0] [c Cell.burnEma, c (Cell.burnEma + 1)] rfl
    rw [← hbig] at eb
    rw [valL_two, nv_eq E hr0, nv_eq E hr1, nv_sel E _ _ _ _ eb, nv_sel E _ _ _ _ eb, z]
    unfold refOf emaOf
    simp only [valL, z, emr, decide_eq_true_eq] at *
    split <;> omega
  have href : refOf E < 2 ^ 80 := by
    unfold refOf; have := r.ema; have := r.mr; omega
  refine Holds.bind_ (rowN_spec E 14 [r0, r1] (.lit 10000) (by rw [nv_lit E _ (by decide)]; decide)
    (by decide)) fun den ⟨eden, lden⟩ => ?_
  rw [eref, nv_lit E _ (by decide)] at eden
  obtain ⟨d0, d1, d2, rfl⟩ := list_three den (by simpa using lden)
  rw [valL_three] at eden
  have hd1 : nv E d1 < 2 ^ 30 := by omega
  have ed01 : nv E d0 + 2 ^ 64 * nv E d1 = refOf E * 10000 := by omega
  refine Holds.bind_ (rowN_spec E 29 [id0, o (Op.hintI + 1)] (.shl (c Cell.safetyBps) 16)
    (by rw [nv_shl]; have := r.bps; omega) (by decide)) fun num ⟨enum, lnum⟩ => ?_
  rw [eidle, nv_shl, Nat.mod_eq_of_lt (by have := r.bps; omega)] at enum
  refine Holds.bind_ (mulL2_spec E _ _ (opv E Op.hintPB) (nv E d0) (nv E d1) 2
    (by unfold opv; have := nv_lt E (o Op.hintPB); have := nv_lt E (o (Op.hintPB + 1)); omega)
    (nv_lt E d0) (nv_lt E d1)
    ((rowW_spec E [o Op.hintPB, o (Op.hintPB + 1)] d0).mono fun x h => by rw [hPB] at h; exact h)
    ((rowN_spec E 30 [o Op.hintPB, o (Op.hintPB + 1)] d1 hd1 (by decide)).mono
      fun x h => by rw [hPB] at h; exact h)) fun pp ⟨epp, lpp⟩ => ?_
  refine Holds.bind_ (divBit_spec E pp [wd [d0, d1, d2] 0, wd [d0, d1, d2] 1] num
    (by simp [lpp]) (by simp [lpp, lnum])) fun okPB eokPB => ?_
  refine Holds.bind_ (rowW_spec E [o Op.hintPB, o (Op.hintPB + 1)] (o Op.fee)) fun fp ⟨efp, lfp⟩ =>
    ?_
  refine Holds.bind_ (addL_spec E [o Op.hintW, o (Op.hintW + 1)]
    [.sub (.const Kit.maxW) id0, .sub (.const Kit.maxW) (o (Op.hintI + 1))] (.lit 1) rfl
    (by rw [nv_lit E 1 (by decide)]; exact Nat.le_refl 1)) fun cap ⟨ecap, bcap, lcap⟩ => ?_
  refine Holds.emit_bind fun over hover => Holds.emit_bind fun b0 hb0 =>
    Holds.emit_bind fun b1 hb1 => Holds.emit_bind fun bz0 hbz0 => Holds.emit_bind fun bz1 hbz1 => ?_
  refine Holds.bind_ (addL_spec E [id0, o (Op.hintI + 1)] [bz0, bz1] (.lit 0) rfl (by rw [z]; omega))
    fun wk ⟨ewk, _, lwk⟩ => ?_
  refine Holds.bind_ (addL_spec E [c Cell.cumWork, c (Cell.cumWork + 1)] [o Op.work, o (Op.work + 1)]
    (.lit 0) rfl (by rw [z]; omega)) fun cw ⟨ecw, bcw, lcw⟩ => Holds.pure_ ?_
  refine ⟨?_, ?_, ?_, lwk, ?_, ?_, lcw⟩
  · rw [eokW, epw, valL_one, hW, valL_two, z, nv_lit E _ (by decide)]
  · rw [eokI, epi, eni, valL_one, hW, hI]
  · rw [eokPB, epp, enum]
    simp only [wd, List.getD_cons_zero, List.getD_cons_succ, valL_two, ed01]
    rw [Nat.mul_assoc (idleOf E)]
  · intro hle
    have hcomp : ∀ x : BExp, nv E (.sub (.const Kit.maxW) x) = 2 ^ 64 - 1 - nv E x := by
      intro x; rw [nv_sub]; have := nv_lt E x
      show (2 ^ 64 - nv E x + (Kit.maxW).toNat) % 2 ^ 64 = _
      rw [show (Kit.maxW).toNat = 2 ^ 64 - 1 from rfl]; omega
    have hidle := eidle
    rw [valL_two] at hidle
    rw [hW, valL_two E (.sub (.const Kit.maxW) id0), hcomp, hcomp, nv_lit E 1 (by decide)] at ecap
    have hWlt : opv E Op.hintW < 2 ^ 128 := by
      rw [← hW]; exact valL_lt E [o Op.hintW, o (Op.hintW + 1)]
    have hcl := valL_lt E cap.1
    rw [lcap] at hcl
    have hcapv : valL E cap.1 = opv E Op.hintW - idleOf E := by
      have := nv_lt E id0; have := nv_lt E (o (Op.hintI + 1))
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at hcl ecap
      omega
    obtain ⟨k0, k1, hk⟩ := list_two cap.1 (by simpa using lcap)
    obtain ⟨f0, f1, f2, rfl⟩ := list_three fp (by simpa using lfp)
    rw [hk] at hcapv
    rw [hk] at hover
    have eov := ltL_eval E ([k0, k1] ++ [.lit 0]) [f0, f1, f2] rfl
    rw [← hover] at eov
    have v3 : valL E ([k0, k1] ++ [.lit 0]) = valL E [k0, k1] := by simp [valL, z]
    rw [v3, hcapv, efp, hPB] at eov
    rw [hPB, valL_three] at efp
    have ebon : nv E b0 + 2 ^ 64 * nv E b1 =
        min (nv E (o Op.fee) * opv E Op.hintPB) (opv E Op.hintW - idleOf E) := by
      rw [nv_eq E hb0, nv_eq E hb1, nv_sel E _ _ _ _ eov, nv_sel E _ _ _ _ eov]
      simp only [hk, wd, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
      rw [valL_two] at hcapv
      rw [Nat.mul_comm (nv E (o Op.fee))]
      have := nv_lt E f0; have := nv_lt E f1
      have hc128 : opv E Op.hintW - idleOf E < 2 ^ 128 := by omega
      generalize opv E Op.hintPB * nv E (o Op.fee) = F at efp ⊢
      generalize opv E Op.hintW - idleOf E = K at hcapv hc128 ⊢
      split
      · rename_i h; rw [Nat.min_eq_right (by omega)]; omega
      · rename_i h; rw [Nat.min_eq_left (by omega)]; omega
    have eu : usefulB.eval E = boolWord (decide (nv E (o Op.useful) ≠ 0)) := by
      rw [usefulB, ev_notEqual, z]
    have ebz : nv E bz0 + 2 ^ 64 * nv E bz1 = if nv E (o Op.useful) ≠ 0 then
        min (nv E (o Op.fee) * opv E Op.hintPB) (opv E Op.hintW - idleOf E) else 0 := by
      rw [nv_eq E hbz0, nv_eq E hbz1, nv_sel E _ _ _ _ eu, nv_sel E _ _ _ _ eu, z]
      simp only [decide_eq_true_eq]
      split <;> omega
    rw [valL_two, valL_two, ebz, z, hidle] at ewk
    have hwl := valL_lt E wk.1
    rw [lwk] at hwl
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at hwl ewk
    show valL E wk.1 = _
    have := Nat.min_le_right (nv E (o Op.fee) * opv E Op.hintPB) (opv E Op.hintW - idleOf E)
    split at ewk <;> split <;> omega
  · have hl := valL_lt E cw.1
    rw [lcw] at hl
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at hl ecw
    rw [z, valL_two E (o Op.work)] at ecw
    show valL E cw.1 = _
    unfold opv
    omega

/-! ## The trailing burn, the recent times and the era -/

/-- The fee a useful ticket's block burns into the trailing burn: the fee, or `0` for an idle one. -/
def feeUOf (E : List W) : Nat := if nv E (o Op.useful) ≠ 0 then nv E (o Op.fee) else 0

/-- **The trailing burn's words**: hint `EM`'s check against
`burnEma · (window - 1) + fee' · 2^16`, for a window in `[1, 2^32)` and a trailing burn below
`2^80`. -/
theorem emaProg_spec (E : List W) (hw0 : 1 ≤ nv E (c Cell.emaWindow))
    (hw : nv E (c Cell.emaWindow) < 2 ^ 32) (he : emaOf E < 2 ^ 80) :
    Holds E emaProg fun r =>
      r.2.eval E = boolWord (decide
        (opv E Op.hintEM * nv E (c Cell.emaWindow) ≤
          emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536 ∧
        emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536 <
          opv E Op.hintEM * nv E (c Cell.emaWindow) + nv E (c Cell.emaWindow))) := by
  have z : nv E (.lit 0) = 0 := nv_lit E 0 (by decide)
  refine Holds.emit_bind fun feeU hfeeU => ?_
  have eu : usefulB.eval E = boolWord (decide (nv E (o Op.useful) ≠ 0)) := by
    rw [usefulB, ev_notEqual, z]
  have efee : nv E feeU = feeUOf E := by
    rw [nv_eq E hfeeU, nv_sel E _ _ _ _ eu, z, feeUOf]; simp only [decide_eq_true_eq]
  have hw1 : nv E (.sub (c Cell.emaWindow) (.lit 1)) = nv E (c Cell.emaWindow) - 1 := by
    rw [nv_sub, nv_lit E 1 (by decide)]; omega
  refine Holds.bind_ (rowN_spec E 32 [c Cell.burnEma, c (Cell.burnEma + 1)]
    (.sub (c Cell.emaWindow) (.lit 1)) (by rw [hw1]; omega) (Nat.le_refl _)) fun ne0 ⟨ene0, lne0⟩ =>
    ?_
  rw [hw1] at ene0
  have hf := nv_lt E feeU
  refine Holds.bind_ (addL_spec E ne0 [.shl feeU 16, .shr feeU 48, .lit 0] (.lit 0)
    (by simp [lne0]) (by rw [z]; omega)) fun ne ⟨ene, _, lne⟩ => ?_
  refine Holds.bind_ (rowN_spec E 32 [o Op.hintEM, o (Op.hintEM + 1)] (c Cell.emaWindow) hw
    (Nat.le_refl _)) fun pe ⟨epe, lpe⟩ => ?_
  refine Holds.bind_ (divBit_spec E pe [c Cell.emaWindow] ne.1 (by simp [lpe])
    (by simp [lpe, lne, lne0])) fun ok eok => Holds.pure_ ?_
  have hsum : valL E ne.1 = emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536 := by
    rw [valL_three, nv_shl, nv_shr, z, efee, ene0] at ene
    have hl := valL_lt E ne.1
    rw [lne, lne0] at hl
    rw [lne0] at ene
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at hl ene
    have hfe : feeUOf E < 2 ^ 64 := by rw [← efee]; exact hf
    have hm : emaOf E * (nv E (c Cell.emaWindow) - 1) < 2 ^ 112 := by
      have := Nat.mul_lt_mul'' he (show nv E (c Cell.emaWindow) - 1 < 2 ^ 32 by omega); omega
    unfold emaOf at hm ⊢
    omega
  show ok.eval E = _
  rw [eok, epe, valL_two, valL_one, hsum]
  rfl

/-- The number of the recent times below the block's time, of the first `count`. -/
def cntOf (E : List W) : Nat :=
  (List.range 11).countP fun i =>
    decide (i < nv E (c Cell.count) ∧ nv E (c (Cell.recent + i)) < nv E (o Op.time))

private theorem cnt_fold (E : List W) : ∀ (l : List Nat) (acc : BExp), nv E acc + l.length < 2 ^ 64 →
    (∀ i ∈ l, i < 2 ^ 64) →
    nv E (l.foldl (fun acc i => BExp.add acc (.and (.cmp .Lower (.lit i) (c Cell.count))
      (.cmp .Lower (c (Cell.recent + i)) (o Op.time)))) acc) =
    nv E acc + l.countP (fun i =>
      decide (i < nv E (c Cell.count) ∧ nv E (c (Cell.recent + i)) < nv E (o Op.time)))
  | [], _, _, _ => by simp
  | i :: l, acc, h, hl => by
    simp only [List.foldl]
    have hi : i < 2 ^ 64 := hl i (List.mem_cons_self ..)
    have eb := ev_bitAnd E (ev_lower E (.lit i) (c Cell.count))
      (ev_lower E (c (Cell.recent + i)) (o Op.time))
    rw [nv_lit E i hi] at eb
    have hb := nv_bit E _ _ eb
    have hb1 : nv E (BExp.and (.cmp .Lower (.lit i) (c Cell.count))
        (.cmp .Lower (c (Cell.recent + i)) (o Op.time))) ≤ 1 := by rw [hb]; split <;> omega
    simp only [List.length_cons] at h
    rw [cnt_fold E l _ (by rw [nv_add]; omega)
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)), nv_add, hb, List.countP_cons]
    by_cases h1 : i < nv E (c Cell.count) <;>
      by_cases h2 : nv E (c (Cell.recent + i)) < nv E (o Op.time) <;> simp [h1, h2] <;> omega

/-- **The recent times' words**: how many of the first `count` recent times are below the
block's, and `min count 11`. -/
theorem countProg_spec (E : List W) :
    Holds E countProg fun r => nv E r.1 = cntOf E ∧ nv E r.2 = min (nv E (c Cell.count)) 11 := by
  refine Holds.emit_bind fun cnt hcnt => Holds.emit_bind fun len hlen => Holds.pure_ ⟨?_, ?_⟩
  · rw [nv_eq E hcnt, cnt_fold E _ _ (by rw [nv_lit E 0 (by decide)]; simp)
      (fun j hj => by simp at hj; omega), nv_lit E 0 (by decide), Nat.zero_add]
    rfl
  · rw [nv_eq E hlen, nv_sel E _ _ _ _ (ev_lower E _ _), nv_lit E 11 (by decide)]
    simp only [nv_lit E 11 (by decide), decide_eq_true_eq]
    split <;> omega

/-- **The era's words**: the next height's place in its era and its era, for a place below
`2^64 - 1` and an era below `2^64 - 1`. -/
theorem eraProg_spec (E : List W) (hp : nv E (c Cell.eraPos) + 1 < 2 ^ 64)
    (he : nv E (c Cell.era) + 1 < 2 ^ 64) :
    Holds E eraProg fun r =>
      nv E r.1 = (if nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength) then 0
        else nv E (c Cell.eraPos) + 1) ∧
      nv E r.2 = nv E (c Cell.era) +
        (if nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength) then 1 else 0) := by
  refine Holds.emit_bind fun p1 hp1 => Holds.emit_bind fun wrap hwrap =>
    Holds.emit_bind fun ep hep => Holds.emit_bind fun er her => Holds.pure_ ⟨?_, ?_⟩
  · have e1 : nv E p1 = nv E (c Cell.eraPos) + 1 := by
      rw [nv_eq E hp1, nv_add, nv_lit E 1 (by decide)]; omega
    have ew : wrap.eval E = boolWord (decide (nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength))) := by
      rw [hwrap, ev_equal, e1]
    rw [nv_eq E hep, nv_sel E _ _ _ _ ew, nv_lit E 0 (by decide), e1]
    simp only [decide_eq_true_eq]
  · have e1 : nv E p1 = nv E (c Cell.eraPos) + 1 := by
      rw [nv_eq E hp1, nv_add, nv_lit E 1 (by decide)]; omega
    have ew : wrap.eval E = boolWord (decide (nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength))) := by
      rw [hwrap, ev_equal, e1]
    rw [nv_eq E her, nv_add, nv_bit E _ _ ew]
    simp only [decide_eq_true_eq]
    split <;> omega

#assert_std_axioms workProg_spec emaProg_spec countProg_spec eraProg_spec

end PanZk.Layerless.ChainProg
