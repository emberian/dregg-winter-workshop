-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileStepChallenges

/-!
# What the Step branch reads before calling the verifier

The tape lengths are exact. Digests occupy two heap pairs, including the
scalar amounts whose other three words must be zero. The seed is a right
fold, with two zero entries for the guard port.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The four flow amounts and the sweep bounds checked before subtraction. -/
structure StepBounds (s flows swept : Dg) : Prop where
  inbox0 : swept.a.toNat ≤ s.b.toNat
  inbox1 : swept.b.toNat ≤ s.c.toNat
  input0 : swept.a.toNat ≤ flows.a.toNat
  input1 : swept.b.toNat ≤ flows.b.toNat
  smallA : flows.a.toNat < lim
  smallB : flows.b.toNat < lim
  smallC : flows.c.toNat < lim
  smallD : flows.d.toNat < lim

/-- The signed leg delta and the natural inbox balance, without modular wrap. -/
theorem step_amounts {inbox incoming outgoing sweep : Word} (hb : sweep.toNat ≤ inbox.toNat)
    (hi : sweep.toNat ≤ incoming.toNat) (hu : incoming.toNat < lim) (ho : outgoing.toNat < lim) :
    (inbox - sweep).toNat + sweep.toNat = inbox.toNat ∧
    (incoming - sweep - outgoing).toInt = (incoming.toNat : Int) - sweep.toNat - outgoing.toNat := by
  have := inbox.isLt
  unfold lim at hu ho
  constructor
  · rw [BitVec.toNat_sub]; omega
  · rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_sub]
    split <;> omega

structure StepTapes (mem : Heap) (tb : Word) (curRoot newRoot ctx flows : Dg) : Prop where
  hdLen : (mem (tb + 1#64)).2 = 3#64
  old : recAt mem (mem (tb + 1#64)).1 = curRoot
  new : recAt mem ((mem (tb + 1#64)).1 + 2#64) = newRoot
  context : recAt mem ((mem (tb + 1#64)).1 + 4#64) = ctx
  inLen : (mem (tb + 2#64)).2 = 2#64
  in0 : recAt mem (mem (tb + 2#64)).1 = stepWord flows.a
  in1 : recAt mem ((mem (tb + 2#64)).1 + 2#64) = stepWord flows.b
  outLen : (mem (tb + 3#64)).2 = 2#64
  out0 : recAt mem (mem (tb + 3#64)).1 = stepWord flows.c
  out1 : recAt mem ((mem (tb + 3#64)).1 + 2#64) = stepWord flows.d

def stepTapesM (zero two three tb : W .u64) (curRoot newRoot ctx flows : DW) : SemM Unit := do
  let (hdBase, hdLen) ← consReadW (← addKW tb 1#64).toConsPtr
  requireEqW hdLen three
  sameD (← readD hdBase) curRoot
  sameD (← readD (← addKW hdBase 2#64)) newRoot
  sameD (← readD (← addKW hdBase 4#64)) ctx
  let (inBase, inLen) ← consReadW (← addKW tb 2#64).toConsPtr
  requireEqW inLen two
  sameD (← readD inBase) ⟨flows.a, zero, zero, zero⟩
  sameD (← readD (← addKW inBase 2#64)) ⟨flows.b, zero, zero, zero⟩
  let (outBase, outLen) ← consReadW (← addKW tb 3#64).toConsPtr
  requireEqW outLen two
  sameD (← readD outBase) ⟨flows.c, zero, zero, zero⟩
  sameD (← readD (← addKW outBase 2#64)) ⟨flows.d, zero, zero, zero⟩

def seedWords (ctx curRoot newRoot flows : Dg) : List Dg :=
  [ctx, curRoot, newRoot, stepWord flows.a, stepWord flows.c, stepWord flows.b, stepWord flows.d,
    Dg.zero, Dg.zero]

def SeedIn (H : Comp) (Q : Asked) : List Dg → Prop
  | [] => True
  | x :: xs => Q x (xs.foldr H Dg.zero) ∧ SeedIn H Q xs

def stepSeedM (zero : W .u64) (ctx curRoot newRoot flows : DW) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let f2 ← hashD z (← hashD z z)
  let f1 ← hashD ⟨flows.b, zero, zero, zero⟩ (← hashD ⟨flows.d, zero, zero, zero⟩ f2)
  let f0 ← hashD ⟨flows.a, zero, zero, zero⟩ (← hashD ⟨flows.c, zero, zero, zero⟩ f1)
  hashD ctx (← hashD curRoot (← hashD newRoot f0))

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

set_option maxHeartbeats 1600000 in
theorem stepTapesM_bwp {zero two three tb : W .u64} {curRoot newRoot ctx flows : DW}
    (z0 : V zero.id = 0#64) (z2 : V two.id = 2#64) (z3 : V three.id = 3#64)
    (h0 : zero.id < n) (h2 : two.id < n) (h3 : three.id < n) (ht : tb.id < n)
    (hc : curRoot.Lt n) (hn : newRoot.Lt n) (hx : ctx.Lt n) (hf : flows.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (stepTapesM zero two three tb curRoot newRoot ctx flows)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true →
        StepTapes mem (V tb.id) (curRoot.v V) (newRoot.v V) (ctx.v V) (flows.v V))) := by
  obtain ⟨_, _, _, _⟩ := hf
  unfold stepTapesM
  bstep ph eph
  bstep hd ehd
  bstep lenh lh
  bfrag readD_bwp (by wlt) with old eold
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, sold⟩
  bstep pn epn
  bfrag readD_bwp (by wlt) with new enew
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, snew⟩
  bstep pc epc
  bfrag readD_bwp (by wlt) with context ectx
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, sctx⟩
  bstep pi epi
  bstep inn ein
  bstep leni li
  bfrag readD_bwp (by wlt) with a ea
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, sa⟩
  bstep pb epb
  bfrag readD_bwp (by wlt) with b eb
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, sb⟩
  bstep po epo
  bstep out eout
  bstep leno lo
  bfrag readD_bwp (by wlt) with c ec
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, sc⟩
  bstep pd epd
  bfrag readD_bwp (by wlt) with d ed
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, sd⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := ehd t
  have i := ein t
  have o := eout t
  simp only [W.toConsPtr, eph, epi, epo] at h i o
  refine ⟨h.2.symm.trans ((lh t).trans z3), ?_, ?_, ?_, i.2.symm.trans ((li t).trans z2),
    ?_, ?_, o.2.symm.trans ((lo t).trans z2), ?_, ?_⟩
  · rw [← h.1, ← eold t]; exact sold t
  · rw [← h.1, ← epn, ← enew t]; exact snew t
  · rw [← h.1, ← epc, ← ectx t]; exact sctx t
  · rw [← i.1, ← ea t, sa t, dwv, z0]; rfl
  · rw [← i.1, ← epb, ← eb t, sb t, dwv, z0]; rfl
  · rw [← o.1, ← ec t, sc t, dwv, z0]; rfl
  · rw [← o.1, ← epd, ← ed t, sd t, dwv, z0]; rfl

theorem stepSeedM_bwp (hs : IsComp H Q sponge) {zero : W .u64} {ctx curRoot newRoot flows : DW}
    (z0 : V zero.id = 0#64) (h0 : zero.id < n) (hx : ctx.Lt n)
    (hc : curRoot.Lt n) (hn : newRoot.Lt n) (hf : flows.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (stepSeedM zero ctx curRoot newRoot flows)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        o.v V = (seedWords (ctx.v V) (curRoot.v V) (newRoot.v V) (flows.v V)).foldr H Dg.zero ∧
        SeedIn H Q (seedWords (ctx.v V) (curRoot.v V) (newRoot.v V) (flows.v V)))) := by
  obtain ⟨_, _, _, _⟩ := hf
  unfold stepSeedM
  dsimp only
  bfrag hashD_bwp hs (by dlt) (by dlt) with d1 h1
  bfrag hashD_bwp hs (by dlt) (by dlt) with d2 h2
  bfrag hashD_bwp hs (by dlt) (by dlt) with d3 h3
  bfrag hashD_bwp hs (by dlt) (by dlt) with d4 h4
  bfrag hashD_bwp hs (by dlt) (by dlt) with d5 h5
  bfrag hashD_bwp hs (by dlt) (by dlt) with d6 h6
  bfrag hashD_bwp hs (by dlt) (by dlt) with d7 h7
  bfrag hashD_bwp hs (by dlt) (by dlt) with d8 h8
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, ho, h9⟩
  refine ⟨by omega, ho, fun t => ?_⟩
  obtain ⟨e1, q1⟩ := h1 t
  obtain ⟨e2, q2⟩ := h2 t
  obtain ⟨e3, q3⟩ := h3 t
  obtain ⟨e4, q4⟩ := h4 t
  obtain ⟨e5, q5⟩ := h5 t
  obtain ⟨e6, q6⟩ := h6 t
  obtain ⟨e7, q7⟩ := h7 t
  obtain ⟨e8, q8⟩ := h8 t
  obtain ⟨e9, q9⟩ := h9 t
  simp only [dwv, z0, e1, e2, e3, e4, e5, e6, e7, e8] at e9 q9 q8 q7 q6 q5 q4 q3 q2 q1
  exact ⟨e9, q9, q8, q7, q6, q5, q4, q3, q2, q1, trivial⟩

#assert_std_axioms step_amounts stepTapesM_bwp stepSeedM_bwp

end PanZk.Zkvm.SolanaSquared.Agile
