import Dsig.Verifier.WordRowsCSound

/-! # The compiled index automata are `UniformRowBlockSound`'s

A block's `.index` codes reach the constant offset through the carry automaton over the 64 bits
of `idxBase + k` (`UniformRowBlockSound.evalIndexBitSumWeighted`): for a full instance cube the
two-carry run `indexFull`, otherwise the carry-and-comparison run `indexGeneral`. The compiled
code (`WordRowsC.indexFullRun`, `indexGenRun`) keeps each run's state in scalar handles, one
handle per cell, and walks all 64 bits in one recursion, the instance bits and the bits past them
told apart by `k < iv`. At the model instance:

* `fullCell_low`, `fullCell_high`: one compiled row of the two-carry run is
  `indexFullLowStep` below `iv` and `indexHighStep` past it;
* `genCell_low`, `genCell_high`: one compiled row of the general run is `indexLowStep` below
  `iv`, and its `lt` class is `indexHighStep` past it;
* `indexAuto_eq`: the compiled automaton is `evalIndexBitSumWeighted` of the instance
  coordinates, with the bit weights read from the scratch list. -/

namespace Dsig.Verifier.WordRowsCIndex

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WiringCSound (Env vec u_add u_sub u_ofNat vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Compiler.UniformRowBlockSound
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
-- The cell lemmas split into cases that each use part of one simp set.
set_option linter.unusedSimpArgs false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-- `1` for a set bit, `0` otherwise: the code's `if bit … then 1 else 0`. -/
def bU (b : Bool) : UInt64 := if b then 1 else 0

/-! ## One row of the two-carry run -/

theorem fullCell_low (nc bb : Bool) (ncU bkU : UInt64) (hnc : ncU = bU nc) (hbk : bkU = bU bb) (zk bw : F)
    (s : IndexHighState F) :
    (fullCell (H := Model env) ncU bkU (add one zk) zk (s.weight false) (s.weight true)
        (s.acc false) (s.acc true) bw true : F) = (indexFullLowStep zk bw bb s).weight nc ∧
    (fullCell (H := Model env) ncU bkU (add one zk) zk (s.weight false) (s.weight true)
        (s.acc false) (s.acc true) bw false : F) = (indexFullLowStep zk bw bb s).acc nc := by
  subst hnc hbk
  cases nc <;> cases bb <;>
    simp (config := { decide := true }) [fullCell, emit, bU, indexFullLowStep, boolSum, carryNext,
      emitNext, boolNat, rowBitWeight, zero_add, add_zero, mul_zero, zero_mul, one_mul] <;>
    (constructor <;> field_alg)

theorem fullCell_high (nc bb : Bool) (ncU bkU : UInt64) (hnc : ncU = bU nc) (hbk : bkU = bU bb) (bw : F)
    (s : IndexHighState F) :
    (fullCell (H := Model env) ncU bkU one zero (s.weight false) (s.weight true)
        (s.acc false) (s.acc true) bw true : F) = (indexHighStep bw bb s).weight nc ∧
    (fullCell (H := Model env) ncU bkU one zero (s.weight false) (s.weight true)
        (s.acc false) (s.acc true) bw false : F) = (indexHighStep bw bb s).acc nc := by
  subst hnc hbk
  cases nc <;> cases bb <;>
    simp (config := { decide := true }) [fullCell, emit, bU, indexHighStep, boolSum, carryNext,
      emitNext, boolNat, zero_add, add_zero, mul_zero, zero_mul, one_mul] <;>
    (constructor <;> field_alg)

/-! ## One row of the general run -/

theorem genCell_low (nc ncmp bb cb : Bool) (ncU bkU cbU : UInt64) (hnc : ncU = bU nc) (hbk : bkU = bU bb)
    (hcb : cbU = bU cb) (zk bw : F) (s : IndexState F) :
    (genCell (H := Model env) ncU ncmp bkU cbU (add one zk) zk (s.weight false false)
        (s.weight true false) (s.weight false true) (s.weight true true) (s.acc false false)
        (s.acc true false) (s.acc false true) (s.acc true true) bw true false : F) =
        (indexLowStep zk bw bb cb s).weight nc ncmp ∧
    (genCell (H := Model env) ncU ncmp bkU cbU (add one zk) zk (s.weight false false)
        (s.weight true false) (s.weight false true) (s.weight true true) (s.acc false false)
        (s.acc true false) (s.acc false true) (s.acc true true) bw false false : F) =
        (indexLowStep zk bw bb cb s).acc nc ncmp := by
  subst hnc hbk hcb
  cases nc <;> cases ncmp <;> cases bb <;> cases cb <;>
    simp (config := { decide := true }) [genCell, cmpNext, emit, bU, indexLowStep, boolSum, carryNext,
      emitNext, cmpStep, boolNat, rowBitWeight, zero_add, add_zero, mul_zero, zero_mul, one_mul] <;>
    (constructor <;> field_alg)

theorem genCell_high (nc bb : Bool) (ncU bkU cbU : UInt64) (hnc : ncU = bU nc) (hbk : bkU = bU bb)
    (bw wg0 wg1 ag0 ag1 : F) (s : IndexHighState F) :
    (genCell (H := Model env) ncU false bkU cbU one zero (s.weight false) (s.weight true) wg0 wg1
        (s.acc false) (s.acc true) ag0 ag1 bw true true : F) = (indexHighStep bw bb s).weight nc ∧
    (genCell (H := Model env) ncU false bkU cbU one zero (s.weight false) (s.weight true) wg0 wg1
        (s.acc false) (s.acc true) ag0 ag1 bw false true : F) = (indexHighStep bw bb s).acc nc := by
  subst hnc hbk
  cases nc <;> cases bb <;>
    simp (config := { decide := true }) [genCell, emit, bU, indexHighStep, boolSum, carryNext,
      emitNext, boolNat, zero_add, add_zero, mul_zero, zero_mul, one_mul] <;>
    (constructor <;> field_alg)

/-! ## The runs -/

/-- The two-carry run's state after `k` bits: the low run while `k ≤ iv`, the high run after. -/
def fullState (z : List F) (base : Nat) (w : Nat → F) (iv k : Nat) : IndexHighState F :=
  if k ≤ iv then indexFullLowRun z base w k
  else indexHighRunFrom base w iv (indexFullLowRun z base w iv) (k - iv)

theorem fullState_low (z : List F) (base : Nat) (w : Nat → F) (iv k : Nat) (hk : k < iv) :
    fullState z base w iv (k + 1) = indexFullLowStep (z.getD k zero) (w k) (base.testBit k) (fullState z base w iv k) := by
  unfold fullState; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl

theorem fullState_high (z : List F) (base : Nat) (w : Nat → F) (iv k : Nat) (hk : iv ≤ k) :
    fullState z base w iv (k + 1) = indexHighStep (w k) (base.testBit k) (fullState z base w iv k) := by
  unfold fullState
  rw [ite_eq_right (by omega)]
  by_cases h : k ≤ iv
  · have e : k = iv := by omega
    subst e
    rw [ite_eq_left (Nat.le_refl _), show k + 1 - k = 0 + 1 by omega]
    simp only [indexHighRunFrom, Nat.add_zero]
  · rw [ite_eq_right h, show k + 1 - iv = (k - iv) + 1 by omega]
    simp only [indexHighRunFrom]
    rw [show iv + (k - iv) = k by omega]

theorem ofNat_succ (k : Nat) (hk : k < 64) : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
  apply UInt64.toNat_inj.mp
  rw [u_add (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega), u_ofNat (by omega)]; rfl

theorem coord_vec (zb iv : UInt64) (k : Nat) (hk : k < iv.toNat) :
    (Ops.coord (zb + UInt64.ofNat k) : Model env) = (vec env.x zb iv).getD k zero := by
  rw [coord_def]
  symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [vec_length]; exact hk),
    Option.getD_some, WiringCSound.vec_getElem]

/-- **The compiled two-carry run from bit `k`, in the state `fullState k`, ends at the high run's
sum.** -/
theorem indexFullRun_eq (t : List F) (zb iv base pb : UInt64) (w : Nat → F)
    (hw : ∀ k < 64, t.getD (pb.toNat + k) zero = w k) (hpb : pb.toNat + 64 < 2 ^ 64) :
    ∀ k, k ≤ 64 → ∀ w0 w1 a0 a1 : F,
      w0 = (fullState (vec env.x zb iv) base.toNat w iv.toNat k).weight false →
      w1 = (fullState (vec env.x zb iv) base.toNat w iv.toNat k).weight true →
      a0 = (fullState (vec env.x zb iv) base.toNat w iv.toNat k).acc false →
      a1 = (fullState (vec env.x zb iv) base.toNat w iv.toNat k).acc true →
      (indexFullRun (H := Model env) t zb iv base pb (UInt64.ofNat k) w0 w1 a0 a1 : F) =
        boolSum (fullState (vec env.x zb iv) base.toNat w iv.toNat 64).acc := by
  intro k hk
  induction h : 64 - k generalizing k with
  | zero =>
    intro w0 w1 a0 a1 h0 h1 h2 h3
    have e : k = 64 := by omega
    subst e
    rw [indexFullRun, dite_eq_right (by decide)]
    rw [h2, h3]; rfl
  | succ m ih =>
    intro w0 w1 a0 a1 h0 h1 h2 h3
    have hk64 : k < 64 := by omega
    have hlt : UInt64.ofNat k < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega)]; exact hk64)
    rw [indexFullRun, dite_eq_left hlt]
    dsimp only
    rw [ofNat_succ k hk64]
    have hbk : (if bit base (UInt64.ofNat k) then (1 : UInt64) else 0) = bU (base.toNat.testBit k) := by
      rw [bit_eq base k hk64]; rfl
    have hbw : (Ops.get t (pb + UInt64.ofNat k) : Model env) = w k := by
      rw [get_def, u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), hw k hk64]
    rw [hbw]
    subst h0 h1 h2 h3
    by_cases hki : k < iv.toNat
    · have hc : UInt64.ofNat k < iv := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega)]; exact hki)
      simp only [hc, decide_true, ↓reduceIte]
      rw [coord_vec zb iv k hki]
      have e := fullState_low (vec env.x zb iv) base.toNat w iv.toNat k hki
      refine ih (k + 1) (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [e]
      · exact (fullCell_low false _ 0 _ rfl hbk _ _ _).1
      · exact (fullCell_low true _ 1 _ rfl hbk _ _ _).1
      · exact (fullCell_low false _ 0 _ rfl hbk _ _ _).2
      · exact (fullCell_low true _ 1 _ rfl hbk _ _ _).2
    · have hc : ¬ UInt64.ofNat k < iv := fun h' => hki (by have := UInt64.lt_iff_toNat_lt.1 h'; rwa [u_ofNat (by omega)] at this)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have e := fullState_high (vec env.x zb iv) base.toNat w iv.toNat k (by omega)
      refine ih (k + 1) (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [e]
      · exact (fullCell_high false _ 0 _ rfl hbk _ _).1
      · exact (fullCell_high true _ 1 _ rfl hbk _ _).1
      · exact (fullCell_high false _ 0 _ rfl hbk _ _).2
      · exact (fullCell_high true _ 1 _ rfl hbk _ _).2

/-- The general run's `lt` class after `k ≥ iv` bits. -/
def genHigh (z : List F) (base count : Nat) (w : Nat → F) (iv k : Nat) : IndexHighState F :=
  indexHighRunFrom base w iv (indexHighOfLow (indexLowRun z base count w iv)) (k - iv)

theorem genHigh_succ (z : List F) (base count : Nat) (w : Nat → F) (iv k : Nat) (hk : iv ≤ k) :
    genHigh z base count w iv (k + 1) = indexHighStep (w k) (base.testBit k) (genHigh z base count w iv k) := by
  unfold genHigh
  rw [show k + 1 - iv = (k - iv) + 1 by omega]
  simp only [indexHighRunFrom]
  rw [show iv + (k - iv) = k by omega]

/-- **Past the instance bits, the compiled general run's `lt` class is the high run.** -/
theorem indexGenRun_high (t : List F) (zb iv base count pb : UInt64) (w : Nat → F)
    (hw : ∀ k < 64, t.getD (pb.toNat + k) zero = w k) (hpb : pb.toNat + 64 < 2 ^ 64) :
    ∀ k, iv.toNat ≤ k → k ≤ 64 → ∀ wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : F,
      wl0 = (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat k).weight false →
      wl1 = (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat k).weight true →
      al0 = (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat k).acc false →
      al1 = (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat k).acc true →
      (indexGenRun (H := Model env) t zb iv base count pb (UInt64.ofNat k) wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : F) =
        boolSum (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat 64).acc := by
  intro k hik hk
  induction h : 64 - k generalizing k with
  | zero =>
    intro wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 h0 h1 h2 h3
    have e : k = 64 := by omega
    subst e
    rw [indexGenRun, dite_eq_right (by decide)]
    rw [h2, h3]; rfl
  | succ m ih =>
    intro wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 h0 h1 h2 h3
    have hk64 : k < 64 := by omega
    have hlt : UInt64.ofNat k < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega)]; exact hk64)
    rw [indexGenRun, dite_eq_left hlt]
    dsimp only
    rw [ofNat_succ k hk64]
    have hbk : (if bit base (UInt64.ofNat k) then (1 : UInt64) else 0) = bU (base.toNat.testBit k) := by
      rw [bit_eq base k hk64]; rfl
    have hbw : (Ops.get t (pb + UInt64.ofNat k) : Model env) = w k := by
      rw [get_def, u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), hw k hk64]
    rw [hbw]
    subst h0 h1 h2 h3
    have hc : ¬ UInt64.ofNat k < iv := fun h' => by
      have := UInt64.lt_iff_toNat_lt.1 h'; rw [u_ofNat (by omega)] at this; omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have e := genHigh_succ (vec env.x zb iv) base.toNat count.toNat w iv.toNat k hik
    refine ih (k + 1) (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [e]
    · exact (genCell_high false _ 0 _ _ rfl hbk _ _ _ _ _ _).1
    · exact (genCell_high true _ 1 _ _ rfl hbk _ _ _ _ _ _).1
    · exact (genCell_high false _ 0 _ _ rfl hbk _ _ _ _ _ _).2
    · exact (genCell_high true _ 1 _ _ rfl hbk _ _ _ _ _ _).2

/-- **Over the instance bits, the compiled general run is the low run**, and it ends at the
general automaton's sum. -/
theorem indexGenRun_low (t : List F) (zb iv base count pb : UInt64) (hiv : iv.toNat ≤ 64) (w : Nat → F)
    (hw : ∀ k < 64, t.getD (pb.toNat + k) zero = w k) (hpb : pb.toNat + 64 < 2 ^ 64) :
    ∀ k, k ≤ iv.toNat → ∀ wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : F,
      wl0 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).weight false false →
      wl1 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).weight true false →
      wg0 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).weight false true →
      wg1 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).weight true true →
      al0 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).acc false false →
      al1 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).acc true false →
      ag0 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).acc false true →
      ag1 = (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k).acc true true →
      (indexGenRun (H := Model env) t zb iv base count pb (UInt64.ofNat k) wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : F) =
        boolSum (genHigh (vec env.x zb iv) base.toNat count.toNat w iv.toNat 64).acc := by
  intro k hk
  induction h : iv.toNat - k generalizing k with
  | zero =>
    intro wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 h0 h1 h2 h3 h4 h5 h6 h7
    have e : k = iv.toNat := by omega
    subst e
    refine indexGenRun_high t zb iv base count pb w hw hpb _ (Nat.le_refl _) hiv _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      simp only [genHigh, Nat.sub_self, indexHighRunFrom, indexHighOfLow] <;> assumption
  | succ m ih =>
    intro wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 h0 h1 h2 h3 h4 h5 h6 h7
    have hk64 : k < 64 := by omega
    have hki : k < iv.toNat := by omega
    have hlt : UInt64.ofNat k < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega)]; exact hk64)
    rw [indexGenRun, dite_eq_left hlt]
    dsimp only
    rw [ofNat_succ k hk64]
    have hbk : (if bit base (UInt64.ofNat k) then (1 : UInt64) else 0) = bU (base.toNat.testBit k) := by
      rw [bit_eq base k hk64]; rfl
    have hcb : (if bit count (UInt64.ofNat k) then (1 : UInt64) else 0) = bU (count.toNat.testBit k) := by
      rw [bit_eq count k hk64]; rfl
    have hbw : (Ops.get t (pb + UInt64.ofNat k) : Model env) = w k := by
      rw [get_def, u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), hw k hk64]
    rw [hbw]
    subst h0 h1 h2 h3 h4 h5 h6 h7
    have hc : UInt64.ofNat k < iv := UInt64.lt_iff_toNat_lt.2 (by rw [u_ofNat (by omega)]; exact hki)
    simp only [hc, decide_true, ↓reduceIte, Bool.not_true]
    rw [coord_vec zb iv k hki]
    have e : indexLowRun (vec env.x zb iv) base.toNat count.toNat w (k + 1) =
        indexLowStep ((vec env.x zb iv).getD k zero) (w k) (base.toNat.testBit k) (count.toNat.testBit k)
          (indexLowRun (vec env.x zb iv) base.toNat count.toNat w k) := rfl
    refine ih (k + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [e]
    · exact (genCell_low false false _ _ 0 _ _ rfl hbk hcb _ _ _).1
    · exact (genCell_low true false _ _ 1 _ _ rfl hbk hcb _ _ _).1
    · exact (genCell_low false true _ _ 0 _ _ rfl hbk hcb _ _ _).1
    · exact (genCell_low true true _ _ 1 _ _ rfl hbk hcb _ _ _).1
    · exact (genCell_low false false _ _ 0 _ _ rfl hbk hcb _ _ _).2
    · exact (genCell_low true false _ _ 1 _ _ rfl hbk hcb _ _ _).2
    · exact (genCell_low false true _ _ 0 _ _ rfl hbk hcb _ _ _).2
    · exact (genCell_low true true _ _ 1 _ _ rfl hbk hcb _ _ _).2

/-- **The compiled index automaton is `evalIndexBitSumWeighted`** of the `iv` instance coordinates
from `zb`, with the bit weights read from the scratch list at `pb ..`. Who discharges the
hypotheses: `hiv`, `hc` the placement (`count ≤ 2 ^ iv`, `iv = ceil_log2 count` below 64); `hw`,
`hpb` the caller's pushed weights. -/
theorem indexAuto_eq (t : List F) (zb iv base count pb : UInt64) (hiv : iv.toNat < 64)
    (hc : count.toNat ≤ 2 ^ iv.toNat) (w : Nat → F) (hw : ∀ k < 64, t.getD (pb.toNat + k) zero = w k)
    (hpb : pb.toNat + 64 < 2 ^ 64) :
    (indexAuto (H := Model env) t zb iv base count pb : F) =
      evalIndexBitSumWeighted (vec env.x zb iv) base.toNat count.toNat w := by
  unfold indexAuto evalIndexBitSumWeighted
  rw [vec_length]
  by_cases h0 : count = 0
  · subst h0; rfl
  have h0' : count.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 e)
  rw [ite_eq_right (by simpa using h0), ite_eq_right h0']
  by_cases hf : count.toNat = 2 ^ iv.toNat
  · have : count = pow2 iv := UInt64.toNat_inj.1 (by rw [pow2_toNat iv hiv]; exact hf)
    rw [ite_eq_left (by simp [this]), ite_eq_left hf]
    have := indexFullRun_eq (env := env) t zb iv base pb w hw hpb 0 (by omega) (WordRowsC.one (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env))
      (by simp [fullState, indexFullLowRun, indexFullOfLow, indexInit, boolSum, zero_add, add_zero])
      (by simp [fullState, indexFullLowRun, indexFullOfLow, indexInit, boolSum, zero_add, add_zero])
      (by simp [fullState, indexFullLowRun, indexFullOfLow, indexInit, boolSum, zero_add, add_zero])
      (by simp [fullState, indexFullLowRun, indexFullOfLow, indexInit, boolSum, zero_add, add_zero])
    rw [show UInt64.ofNat 0 = 0 from rfl] at this
    rw [this]
    unfold indexFull fullState
    rw [vec_length]
    by_cases h64 : 64 ≤ iv.toNat
    · omega
    · rw [ite_eq_right (by omega)]
  · have : ¬ count = pow2 iv := fun e => hf (by rw [e, pow2_toNat iv hiv])
    rw [ite_eq_right (by simpa using this), ite_eq_right hf]
    have := indexGenRun_low (env := env) t zb iv base count pb (by omega) w hw hpb 0 (by omega)
      (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.one (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env)) (WordRowsC.zero (H := Model env))
      (by simp [indexLowRun, indexInit]) (by simp [indexLowRun, indexInit]) (by simp [indexLowRun, indexInit])
      (by simp [indexLowRun, indexInit]) (by simp [indexLowRun, indexInit]) (by simp [indexLowRun, indexInit])
      (by simp [indexLowRun, indexInit]) (by simp [indexLowRun, indexInit])
    rw [show UInt64.ofNat 0 = 0 from rfl] at this
    rw [this]
    unfold indexGeneral genHigh
    rw [vec_length]

end Dsig.Verifier.WordRowsCIndex
