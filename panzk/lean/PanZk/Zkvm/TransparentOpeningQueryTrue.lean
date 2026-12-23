-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningFinalTrue

/-!
# A query's folds in the steps are the verifier's chain of folds

`TransparentOpeningQueries.QueryOk` says, of a query of `TransparentOpeningPlan.queryAt`, that each stage's folds from its first point
leave a value that is the next fiber's symbol at the place the given bits choose, and that the last value is `finalAt` at the points
after the last stage. Where the given bits are the bits of the drawn word `w` and the first fiber's values are `GF(2^64)` words,
`query_folds`: `BinPcsQueryGeneric.queryFoldsOk` holds of the query at the drawn place `w % 2^placeBits`, on the coins, the fibers
and the last polynomial the steps read (`coinsOf`, `fibersOf`). Stage by stage (`later_folds`): the first point is the twiddle of
the fiber's first pair (`TransparentOpeningFinalTrue.start0`, `startSucc`), the folds are `foldFiberG`
(`TransparentOpeningFoldTrue.stageVal_foldFiber`), the choice by bits is the symbol at the place (`TransparentOpeningMeaning.mux_bits`),
and the last value is `finalAtG` (`finalAt_finalAtG`).
-/

namespace PanZk.Zkvm.TransparentOpeningQueryTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningWeight (comb sumE)
open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningFoldSteps PanZk.Zkvm.TransparentOpeningMeaning
open PanZk.Zkvm.TransparentOpeningQueries
open PanZk.Zkvm.TransparentOpeningPlan
open PanZk.Zkvm.TransparentOpeningFoldTrue (levelVal levelValsOf_levelAt stageVal_foldFiber TwReg.mono)
open PanZk.Zkvm.TransparentOpeningFinalTrue (start0 startSucc finalAt_finalAtG)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces twBases twiddle point)
open Dsig.Spine.BinPcsQueryGeneric (foldFiberG finalAtG laterFolds queryFoldsOk)
open Dsig.Spine (bitsNat BinPcsShape)

set_option autoImplicit false

variable {F : ChallengeField}

/-- The fold coins the steps read: of step `t`, the first two values of its drawn block. -/
def coinsOf (S : Streams) (L : Layout F) (n : Nat) : List (F.E × F.E) :=
  (List.range n).map fun t => (extAt S 1 (L.coin t), extAt S 1 (L.coin t + F.words))

/-- The fiber of stage `s` of query `q`, as the steps read it. -/
def fiberAt (S : Streams) (sh : Shape) (L : Layout F) (q s : Nat) : List F.E :=
  (List.range (2 ^ sh.folds.getD s 0)).map fun u => extAt S (L.sym q s u).1 (L.sym q s u).2

/-- The later stages' fibers of query `q`. -/
def fibersOf (S : Streams) (sh : Shape) (L : Layout F) (q : Nat) : List (List F.E) :=
  (List.range (sh.folds.length - 1)).map fun s => fiberAt S sh L q (s + 1)

/-! ## Numbers -/

theorem bitsNat_range0 : ∀ (k m : Nat), bitsNat ((List.range k).map m.testBit) = m % 2 ^ k
  | 0, m => by simp [bitsNat, Nat.mod_one]
  | k + 1, m => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : (m.testBit ∘ Nat.succ) = (m / 2).testBit := funext fun i => Nat.testBit_add_one m i
    rw [e]
    show (if m.testBit 0 then 1 else 0) + 2 * bitsNat ((List.range k).map (m / 2).testBit) = _
    rw [bitsNat_range0 k (m / 2), Nat.testBit_zero]
    have h1 := Nat.div_add_mod m 2
    have h2 := Nat.div_add_mod (m / 2) (2 ^ k)
    have h3 : (m / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h4 : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have e2 : m = (2 * ((m / 2) % 2 ^ k) + m % 2) + 2 ^ (k + 1) * (m / 2 / 2 ^ k) := by
      rw [hp, Nat.mul_assoc]
      generalize 2 ^ k * (m / 2 / 2 ^ k) = A at h2 ⊢
      omega
    conv => rhs; rw [e2]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a := 2 * ((m / 2) % 2 ^ k) + m % 2) (by rw [hp]; omega)]
    by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega

theorem bitsNat_range (k j n : Nat) : bitsNat ((List.range k).map fun i => n.testBit (j + i)) = n / 2 ^ j % 2 ^ k := by
  have e : (fun i => n.testBit (j + i)) = (n / 2 ^ j).testBit := funext fun i => by
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  rw [e, bitsNat_range0]

theorem length_bits (k : Nat) (f : Nat → Bool) : ((List.range k).map f).length = k := by simp

theorem sum_take_succ : ∀ (l : List Nat) (s : Nat), (l.take (s + 1)).sum = (l.take s).sum + l.getD s 0
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, s + 1 => by
    rw [List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons, sum_take_succ l s]
    simp only [List.getD_cons_succ]
    omega

theorem sum_take_le : ∀ (l : List Nat) (s : Nat), (l.take s).sum ≤ l.sum
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, s + 1 => by
    rw [List.take_succ_cons, List.sum_cons, List.sum_cons]
    have := sum_take_le l s
    omega

theorem sumE_single (x : F.E) : sumE [x] = x := by
  show x + 0 = x
  grind

/-! ## The stages of a query of the plan -/

section Stages

variable (sh : Shape) (L : Layout F) (S : Streams) (q : Nat)

/-- Stage `s` of query `q`. -/
abbrev stA (s : Nat) : StageAt F := stageAt sh L ((constsOf sh L).stages.getD s ⟨[], 0, []⟩) q s

theorem stages_getD (s : Nat) (hs : s < sh.folds.length) :
    (constsOf sh L).stages.getD s ⟨[], 0, []⟩ = stageConst sh sh.tws L s := by
  unfold constsOf
  simp [List.getD_eq_getElem?_getD, hs]

theorem stA_levels (s : Nat) (hs : s < sh.folds.length) :
    (stA sh L q s).levels.map (levelValsOf S) =
      (List.range (sh.folds.getD s 0)).map fun loc =>
        levelVal sh.tws (coinsOf S L sh.folds.sum) (sh.firstStep s + loc) (sh.folds.getD s 0 - 1 - loc) := by
  show ((constsOf sh L).stages.getD s ⟨[], 0, []⟩).levels.map (levelValsOf S) = _
  rw [stages_getD sh L s hs]
  unfold stageConst
  simp only [List.map_map]
  refine List.map_congr_left fun loc hloc => ?_
  rw [List.mem_range] at hloc
  refine levelValsOf_levelAt S sh.tws L _ _ _ ?_
  have h1 : sh.firstStep s + loc < sh.folds.sum := by
    have := sum_take_succ sh.folds s
    have := sum_take_le sh.folds (s + 1)
    unfold Shape.firstStep
    omega
  unfold coinsOf
  simp [List.getD_eq_getElem?_getD, h1]

end Stages

/-! ## The folds of the later stages -/

/-- The bits of the place in the fiber of stage `s`: positions `shift (s - 1)` to `shift s - 1`. -/
theorem below_vals (sh : Shape) (L : Layout F) (S : Streams) (q W : Nat)
    (hbits : ∀ i, i < sh.placeBits → (extAt S (L.bit (q + 1) i).1 (L.bit (q + 1) i).2 : F.E) = bitc (W.testBit i))
    (j k : Nat) (hjk : j + k ≤ sh.placeBits) :
    valsAt F S ((List.range k).map fun i => L.bit (q + 1) (j + i)) = ((List.range k).map fun i => W.testBit (j + i)).map bitc := by
  unfold valsAt
  simp only [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact hbits (j + i) (by omega)

theorem shift_succ (sh : Shape) (s : Nat) : sh.shift (s + 1) = sh.shift s + sh.folds.getD (s + 1) 0 := by
  unfold Shape.shift
  rw [sum_take_succ]
  cases sh.folds <;> simp

theorem shift_le (sh : Shape) (s : Nat) : sh.shift s ≤ sh.placeBits := by
  unfold Shape.shift Shape.placeBits Shape.d0
  cases sh.folds with
  | nil => simp
  | cons a l => have := sum_take_le l s; simp; omega

/-- **The later stages**: from stage `s0` on, with the value `v` the stage before folded to and its point `point (firstStep s0) P`,
`P` the place's index `W / 2^shift(s0 - 1)`, the steps' `StagesOk` makes the generic chain of folds go through, to the place and value
the steps end at. -/
theorem later_folds [BaseEmb F] (sh : Shape) (hd : sh.d0 < 64) (hreg : TwReg sh.tws (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (L : Layout F) (S : Streams) (q W : Nat)
    (hbits : ∀ i, i < sh.placeBits → (extAt S (L.bit (q + 1) i).1 (L.bit (q + 1) i).2 : F.E) = bitc (W.testBit i)) :
    ∀ (n s0 : Nat), 1 ≤ s0 → s0 + n = sh.folds.length → ∀ (v : F.E),
      StagesOk S (queryIdx S (queryAt sh L (constsOf sh L) q)) ((List.range n).map fun i => stA sh L q (s0 + i))
        (v, ofLimb0 (point sh.tws (sh.firstStep s0) (W / 2 ^ sh.shift (s0 - 1)))) →
      laterFolds sh.tws (coinsOf S L sh.folds.sum) (sh.folds.drop s0) (sh.firstStep s0) (W / 2 ^ sh.shift (s0 - 1)) v
          ((List.range n).map fun i => fiberAt S sh L q (s0 + i)) =
        some (W / 2 ^ sh.shift (sh.folds.length - 1),
          (stagesOut S ((List.range n).map fun i => stA sh L q (s0 + i))
            (v, ofLimb0 (point sh.tws (sh.firstStep s0) (W / 2 ^ sh.shift (s0 - 1))))).1) ∧
      (stagesOut S ((List.range n).map fun i => stA sh L q (s0 + i))
          (v, ofLimb0 (point sh.tws (sh.firstStep s0) (W / 2 ^ sh.shift (s0 - 1))))).2 =
        ofLimb0 (point sh.tws sh.folds.sum (W / 2 ^ sh.shift (sh.folds.length - 1)))
  | 0, s0, h1, hn, v, _ => by
    have hdrop : sh.folds.drop s0 = [] := List.drop_eq_nil_of_le (by omega)
    have hfs : sh.firstStep s0 = sh.folds.sum := by
      unfold Shape.firstStep; rw [List.take_of_length_le (by omega)]
    rw [hdrop, List.range_zero, List.map_nil, List.map_nil, laterFolds, hfs, show s0 - 1 = sh.folds.length - 1 by omega]
    exact ⟨rfl, rfl⟩
  | n + 1, s0, h1, hn, v, hok => by
    have hs0 : s0 < sh.folds.length := by omega
    have htws : sh.tws = twBases sh.d0 (sh.folds.sum + sh.final + 1) := rfl
    -- the stage's numbers
    have hkmem : sh.folds.getD s0 0 ∈ sh.folds := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs0, Option.getD_some]; exact List.getElem_mem hs0
    have hk : 1 ≤ sh.folds.getD s0 0 := hfolds _ hkmem
    have hdrop : sh.folds.drop s0 = sh.folds.getD s0 0 :: sh.folds.drop (s0 + 1) := by
      rw [List.drop_eq_getElem_cons hs0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs0, Option.getD_some]
    have hsh : sh.shift s0 = sh.shift (s0 - 1) + sh.folds.getD s0 0 := by
      have := shift_succ sh (s0 - 1)
      rw [show s0 - 1 + 1 = s0 by omega] at this
      exact this
    have hfs : sh.firstStep (s0 + 1) = sh.firstStep s0 + sh.folds.getD s0 0 := sum_take_succ sh.folds s0
    have hfle : sh.firstStep (s0 + 1) ≤ sh.folds.sum := sum_take_le sh.folds (s0 + 1)
    have hpl := shift_le sh s0
    generalize hK : sh.folds.getD s0 0 = k at hk hdrop hsh hfs
    generalize hT : sh.firstStep s0 = t at hfs hok
    generalize hP : W / 2 ^ sh.shift (s0 - 1) = P at hok
    have hP' : W / 2 ^ sh.shift s0 = P / 2 ^ k := by rw [← hP, hsh, Nat.pow_add, Nat.div_div_eq_div_mul]
    -- the bits of the place in the fiber
    let bs := (List.range k).map fun i => W.testBit (sh.shift (s0 - 1) + i)
    have hbs : bitsNat bs = P % 2 ^ k := by rw [bitsNat_range, hP]
    have hbl : bs.length = k := length_bits k _
    have hbv : valsAt F S ((List.range k).map fun i => L.bit (q + 1) (sh.shift (s0 - 1) + i)) = bs.map bitc :=
      below_vals sh L S q W hbits _ k (by omega)
    -- the stage
    have hst : stA sh L q s0 = stageAt sh L (stageConst sh sh.tws L s0) q s0 := by
      show stageAt sh L ((constsOf sh L).stages.getD s0 ⟨[], 0, []⟩) q s0 = _
      rw [stages_getD sh L s0 hs0]
    have hne : s0 ≠ 0 := by omega
    have hmux : valsAt F S (stA sh L q s0).mux = bs.map bitc := by
      rw [hst]; unfold stageAt; simp only [hne, ite_false]; rw [hK]; exact hbv
    have hsb : valsAt F S (stA sh L q s0).startBits = bs.map bitc := by
      rw [hst]; unfold stageAt; simp only [hne, ite_false]; rw [hK]; exact hbv
    have hsyms : valsAt F S (stA sh L q s0).syms = fiberAt S sh L q s0 := by
      rw [hst]; unfold stageAt valsAt fiberAt; simp only [List.map_map]; rfl
    have hfl : (fiberAt S sh L q s0).length = 2 ^ k := by unfold fiberAt; rw [hK]; simp
    have hc : (stA sh L q s0).startC = 0 := by rw [hst]; unfold stageAt stageConst; simp only [hne, ite_false]
    have hcoef : (stA sh L q s0).startCoef =
        1 :: 1 :: (List.range (k - 1)).map fun i => emb ((entry sh.tws t).2.getD i CommRingOps.zero) := by
      rw [hst]; unfold stageAt stageConst; simp only [hne, ite_false]; rw [hK, hT]
    have hlev := stA_levels sh L S q s0 hs0
    rw [hK, hT] at hlev
    -- what the stage's steps leave
    have hy : (ofLimb0 (point sh.tws t P) : F.E) = ofLimb0 (point sh.tws t (2 ^ k * (P / 2 ^ k) + bitsNat bs)) := by
      rw [hbs, Nat.div_add_mod]
    have hreg' : TwReg sh.tws (t + k) := TwReg.mono hreg (by omega)
    have hso : stageOut S (stA sh L q s0) [ofLimb0 (point sh.tws t P)] =
        (ofLimb0 (point sh.tws (t + k) (P / 2 ^ k)), [foldFiberG sh.tws (coinsOf S L sh.folds.sum) (P / 2 ^ k) k t (fiberAt S sh L q s0)]) := by
      unfold stageOut
      rw [hlev, hc, hcoef, hsb, hsyms, hy, startSucc sh.tws t k (P / 2 ^ k) hk bs hbl, htws]
      rw [htws] at hreg'
      exact stageVal_foldFiber _ _ t k (P / 2 ^ k) hk (by omega) hreg' _ _ hfl
    -- the list's first stage, and the rest
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero] at hok ⊢
    have e1 : ((fun i => stA sh L q (s0 + i)) ∘ Nat.succ) = fun i => stA sh L q (s0 + 1 + i) :=
      funext fun i => by show stA sh L q (s0 + (i + 1)) = _; rw [show s0 + (i + 1) = s0 + 1 + i by omega]
    have e2 : ((fun i => fiberAt S sh L q (s0 + i)) ∘ Nat.succ) = fun i => fiberAt S sh L q (s0 + 1 + i) :=
      funext fun i => by show fiberAt S sh L q (s0 + (i + 1)) = _; rw [show s0 + (i + 1) = s0 + 1 + i by omega]
    rw [e1] at hok
    rw [e1, e2]
    obtain ⟨⟨hm, -⟩, hrest⟩ := hok
    rw [hmux, hsyms, mux_bits bs _ (by rw [hfl, hbl]), sumE_single, hbs] at hm
    rw [hso, sumE_single] at hrest
    have ih := later_folds sh hd hreg hfolds L S q W hbits n (s0 + 1) (by omega) (by omega)
      (foldFiberG sh.tws (coinsOf S L sh.folds.sum) (P / 2 ^ k) k t (fiberAt S sh L q s0))
    rw [hfs, Nat.add_sub_cancel, hP', ← hT] at ih
    rw [hT] at ih
    have ih' := ih hrest
    rw [hdrop, laterFolds]
    simp only [hm, ite_true]
    rw [ih'.1]
    rw [stagesOut.eq_2, hso, sumE_single]
    exact ⟨rfl, ih'.2⟩

/-! ## A query -/

/-- **The folds of a query are the verifier's.** Where the steps' `QueryOk` holds of query `q` of the plan, the given bits of its place
are the bits of the drawn word `w`, and the first fiber's values are the `GF(2^64)` words `base`, the generic chain of folds
`queryFoldsOk` accepts the query at the drawn place `w % 2^placeBits`, on the coins the steps read, the later fibers the steps read and
the last polynomial `cv ++ [hv]`. -/
theorem query_folds [BaseEmb F] (sh : Shape) (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final)
    (hpw : p.wordVars = sh.folds.sum + sh.final) (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ [])
    (hd : sh.d0 < 64) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (L : Layout F) (S : Streams) (q w : Nat)
    (hbits : ∀ i, i < sh.placeBits → (extAt S (L.bit (q + 1) i).1 (L.bit (q + 1) i).2 : F.E) = bitc (w.testBit i))
    (base : List GF2_64) (hbl : base.length = 2 ^ sh.folds.headD 0)
    (hbase : ∀ u, u < 2 ^ sh.folds.headD 0 →
      (extAt S (L.sym q 0 u).1 (L.sym q 0 u).2 : F.E) = ofLimb0 (base.getD u CommRingOps.zero))
    (cv : List F.E) (hcv : cv.length = 2 ^ sh.final) (hv : F.E)
    (hq : QueryOk S (queryAt sh L (constsOf sh L) q) cv hv) :
    queryFoldsOk p sh.tws (coinsOf S L sh.folds.sum) (cv ++ [hv]) (w % 2 ^ sh.placeBits) base (fibersOf S sh L q) = true := by
  have htws : sh.tws = twBases sh.d0 (sh.folds.sum + sh.final + 1) := rfl
  generalize hW : w % 2 ^ sh.placeBits = W
  have hbW : ∀ i, i < sh.placeBits → (extAt S (L.bit (q + 1) i).1 (L.bit (q + 1) i).2 : F.E) = bitc (W.testBit i) := fun i hi => by
    rw [hbits i hi, ← hW, Nat.testBit_mod_two_pow]; simp [hi]
  have hlen : 0 < sh.folds.length := List.length_pos_iff.mpr hne
  -- stage 0's numbers
  obtain ⟨k0, rest, hfl⟩ : ∃ k0 rest, sh.folds = k0 :: rest := by
    cases h : sh.folds with
    | nil => exact absurd h hne
    | cons a l => exact ⟨a, l, rfl⟩
  have hk0 : 1 ≤ k0 := hfolds k0 (by rw [hfl]; exact List.mem_cons_self)
  have hhead : sh.folds.headD 0 = k0 := by rw [hfl]; rfl
  have hget0 : sh.folds.getD 0 0 = k0 := by rw [hfl]; rfl
  have hfs0 : sh.firstStep 0 = 0 := rfl
  have hfs1 : sh.firstStep 1 = k0 := by unfold Shape.firstStep; rw [hfl]; simp
  have hsum : k0 ≤ sh.folds.sum := by rw [hfl, List.sum_cons]; omega
  have hpb : sh.placeBits = sh.d0 - k0 := by unfold Shape.placeBits; rw [hhead]
  have hd0 : k0 ≤ sh.d0 := by unfold Shape.d0; omega
  have hWlt : W < 2 ^ sh.placeBits := hW ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  -- the place's bits and index
  let bsAll := (List.range sh.placeBits).map W.testBit
  have hbsAll : bitsNat bsAll = W := by rw [bitsNat_range0, Nat.mod_eq_of_lt hWlt]
  have hvb : valsAt F S (queryAt sh L (constsOf sh L) q).bits = bsAll.map bitc := by
    show valsAt F S ((List.range sh.placeBits).map (L.bit (q + 1))) = ((List.range sh.placeBits).map W.testBit).map bitc
    unfold valsAt
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hbW i hi
  -- the first stage
  have hst0 : stA sh L q 0 = stageAt sh L (stageConst sh sh.tws L 0) q 0 := by
    show stageAt sh L ((constsOf sh L).stages.getD 0 ⟨[], 0, []⟩) q 0 = _
    rw [stages_getD sh L 0 hlen]
  have hlev := stA_levels sh L S q 0 hlen
  rw [hget0, hfs0] at hlev
  have hsyms : valsAt F S (stA sh L q 0).syms = base.map ofLimb0 := by
    rw [hst0]
    unfold stageAt valsAt
    simp only [List.map_map]
    rw [hget0]
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, hbl, hhead]
    · intro u h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rw [List.length_map, List.length_range] at h1
      rw [hbase u (by rw [hhead]; exact h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hbl, hhead]; exact h1),
        Option.getD_some]
  have hsb : valsAt F S (stA sh L q 0).startBits = [] := by rw [hst0]; rfl
  have hc0 : (stA sh L q 0).startC = emb (entry sh.tws 0).1 := by rw [hst0]; rfl
  have hcoef0 : (stA sh L q 0).startCoef = [emb ((entry sh.tws 0).2.getD (k0 - 1) CommRingOps.zero)] := by
    rw [hst0]; unfold stageAt stageConst; simp only [ite_true]; rw [hget0, hfs0]
  have hreg0 : TwReg (twBases sh.d0 (sh.folds.sum + sh.final + 1)) (0 + k0) := TwReg.mono hreg (by omega)
  have hso0 : stageOut S (stA sh L q 0) [(queryIdx S (queryAt sh L (constsOf sh L) q)).getD 0 0] =
      (ofLimb0 (point sh.tws k0 W), [foldFiberG sh.tws (coinsOf S L sh.folds.sum) W k0 0 (base.map ofLimb0)]) := by
    unfold stageOut queryIdx
    rw [hlev, hc0, hcoef0, hsb, hsyms, List.append_nil, hvb]
    show stageVal _ (comb _ [(chainVals (F.base 2) (bsAll.map bitc)).getD 0 0] _) _ = _
    rw [htws, start0 sh.d0 _ k0 hd hk0 (by omega) bsAll (by rw [length_bits]; omega), hbsAll]
    have := stageVal_foldFiber (F := F) sh.d0 (sh.folds.sum + sh.final + 1) 0 k0 W hk0 (by omega) hreg0
      (coinsOf S L sh.folds.sum) (base.map ofLimb0) (by rw [List.length_map, hbl, hhead])
    simp only [Nat.zero_add] at this ⊢
    exact this
  have hqf : queryFirst S (queryAt sh L (constsOf sh L) q) =
      (foldFiberG sh.tws (coinsOf S L sh.folds.sum) W k0 0 (base.map ofLimb0), ofLimb0 (point sh.tws (sh.firstStep 1) (W / 2 ^ sh.shift (1 - 1)))) := by
    unfold queryFirst
    rw [show (queryAt sh L (constsOf sh L) q).first = stA sh L q 0 from rfl, hso0, sumE_single, hfs1]
    simp [Shape.shift]
  -- the later stages
  have hrestq : (queryAt sh L (constsOf sh L) q).rest = (List.range (sh.folds.length - 1)).map fun i => stA sh L q (1 + i) := by
    show (List.range (sh.folds.length - 1)).map (fun s => stA sh L q (s + 1)) = _
    exact List.map_congr_left fun i _ => by rw [Nat.add_comm]
  have hfib : fibersOf S sh L q = (List.range (sh.folds.length - 1)).map fun i => fiberAt S sh L q (1 + i) :=
    List.map_congr_left fun i _ => by rw [Nat.add_comm]
  obtain ⟨-, hstages, hfin⟩ := hq
  rw [hqf, hrestq] at hstages
  have hl := later_folds sh hd hreg hfolds L S q W hbW (sh.folds.length - 1) 1 (Nat.le_refl 1) (by omega) _ hstages
  -- the generic check
  unfold queryFoldsOk
  rw [hpf, hhead, ← List.drop_one, hfib]
  rw [hfs1, show sh.shift (1 - 1) = 0 from rfl, Nat.pow_zero, Nat.div_one] at hl
  rw [hl.1]
  simp only [decide_eq_true_eq]
  unfold queryOut at hfin
  rw [hqf, hrestq, hfs1, show sh.shift (1 - 1) = 0 from rfl, Nat.pow_zero, Nat.div_one, hl.2] at hfin
  rw [show p.totalFolds = sh.folds.sum by unfold BinPcsShape.totalFolds; omega, hpv, ← hfin, htws]
  exact (finalAt_finalAtG sh.d0 (sh.folds.sum + sh.final + 1) sh.folds.sum sh.final _ (by omega) hreg cv hcv hv).symm

#assert_std_axioms bitsNat_range0 bitsNat_range stA_levels later_folds query_folds

end PanZk.Zkvm.TransparentOpeningQueryTrue
