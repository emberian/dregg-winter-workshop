-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryStep
import PanZk.Zkvm.SolanaSquaredAgileSignature
import PanZk.Zkvm.SolanaSquaredAgileStepTapes

/-!
# Region 19, guarded Step

The wire rule consumes the old commitment and implementation opened by entry.
It gives the exact two deltas and inboxes, the commitment used in the context,
the tapes, the two possible challenge schedules, the call of the current code,
and the signature on this context when required. The status of that call is
checked even though the program discards the returned register pointer.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked withG_bwp bit_mask)
open PanZk.Zkvm.SolanaSquared.Fold (blocksAt)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

def stepPost (H : Sponge64) (impl newRoot newSteward : Dg) (bounty box0 box1 : Word) : Dg :=
  chain (comp H) (heldBlocks impl newRoot newSteward bounty box0 box1)

def contextBlocks (inst tx me at_ : Dg) (gain0 gain1 : Word) (before after : Dg) : List Dg :=
  [inst, tx, me, ⟨at_.a, at_.b, gain0, gain1⟩, before, after]

def StepEval (mem : Heap) (sponge : SpongeRel) (codePtr : Word) (ptrsB : Dg) : Prop :=
  ∃ r, BookSem agileBook mem sponge r ∧ r.status = 0#64 ∧ r.region = 15#64 ∧
    r.arg0 = codePtr ∧ recAt mem r.arg1 = ⟨ptrsB.c, 0#64, ptrsB.d, 0#64⟩ ∧ r.carry = []

def StewardSig (H : Comp) (Q : Asked) (mem : Heap) (ctx steward record : Dg) : Prop :=
  SigOk H Q steward record.a.toNat ctx
    ⟨record.b, blocksAt mem record.c sigChains⟩ (blocksAt mem record.d keyDepth)

structure StepChecked (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sponge : SpongeRel)
    (curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : Dg)
    (impl : Dg) (codePtr rounds : Word) (before : Dg) (gain0 gain1 box0 box1 : Word) : Prop where
  bounds : StepBounds s flows swept
  g0 : gain0 = flows.a - swept.a - flows.c
  g1 : gain1 = flows.b - swept.b - flows.d
  in0 : box0 = s.b - swept.a
  in1 : box1 = s.c - swept.b
  held : OpensHeld H Q (stepPost H impl newRoot newSteward s.a box0 box1) impl newRoot newSteward s.a box0 box1
  context : ChainIn (comp H) (asked Q) Dg.zero (contextBlocks inst tx me at_ gain0 gain1 before
    (stepPost H impl newRoot newSteward s.a box0 box1))
  tapes : let ctx := chain (comp H) (contextBlocks inst tx me at_ gain0 gain1 before
            (stepPost H impl newRoot newSteward s.a box0 box1))
          StepTapes mem ptrsB.c curRoot newRoot ctx flows
  challenges : let ctx := chain (comp H) (contextBlocks inst tx me at_ gain0 gain1 before
                 (stepPost H impl newRoot newSteward s.a box0 box1))
               let words := seedWords ctx curRoot newRoot flows
               SeedIn (comp H) (asked Q) words ∧
               Challenges (comp H) (asked Q) mem sponge (words.foldr (comp H) Dg.zero) rounds ptrsB.c
  eval : StepEval mem sponge codePtr ptrsB
  authorization : cfg.b = 1#64 ∨ newSteward ≠ steward →
    StewardSig (comp H) (asked Q) mem
      (chain (comp H) (contextBlocks inst tx me at_ gain0 gain1 before
        (stepPost H impl newRoot newSteward s.a box0 box1))) steward (recAt mem idAst.d)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem StepChecked.amounts {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward impl : Dg}
    {codePtr rounds : Word} {before : Dg} {gain0 gain1 box0 box1 : Word}
    (h : StepChecked H Q mem sponge curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst
      newSteward impl codePtr rounds before gain0 gain1 box0 box1) :
    box0.toNat + swept.a.toNat = s.b.toNat ∧ box1.toNat + swept.b.toNat = s.c.toNat ∧
    gain0.toInt = (flows.a.toNat : Int) - swept.a.toNat - flows.c.toNat ∧
    gain1.toInt = (flows.b.toNat : Int) - swept.b.toNat - flows.d.toNat := by
  have b := h.bounds
  have a0 := step_amounts b.inbox0 b.input0 b.smallA b.smallC
  have a1 := step_amounts b.inbox1 b.input1 b.smallB b.smallD
  rw [h.in0, h.in1, h.g0, h.g1]
  exact ⟨a0.1, a1.1, a0.2, a1.2⟩

private def stepCallM (zero one kCode codePtr : W .u64) (ctx cfg steward newSteward ptrsB idAst : DW) : SemM Unit := do
  let sp ← hashAllocW ptrsB.c zero ptrsB.d zero
  let _ ← callW kCode codePtr sp.fromHashPtr
  -- Steward must sign `ctx` whenever `Committed` (`cfg.b == 1`) OR whenever `steward` changes
  let isComm ← eqW cfg.b one
  let stewChanged ← ~w (← eqD newSteward steward)
  let needStewSig ← isComm ||w stewChanged
  withGuard needStewSig (do
    let (sNonce, sSalt, sSig, sKsib) ← hashReadW idAst.d.toHashPtr
    signedAgileM ctx steward sNonce sSalt sSig sKsib zero)

private theorem stepCallM_bwp (hs : IsComp (comp H) (asked Q) sponge)
    {zero one kCode codePtr : W .u64} {ctx cfg steward newSteward ptrsB idAst : DW}
    (z0 : V zero.id = 0#64) (z1 : V one.id = 1#64) (zk : V kCode.id = 15#64)
    (h0 : zero.id < n) (h1 : one.id < n) (hk : kCode.id < n) (hp : codePtr.id < n)
    (hx : ctx.Lt n) (hc : cfg.Lt n) (hsw : steward.Lt n) (hn : newSteward.Lt n) (hb : ptrsB.Lt n) (hi : idAst.Lt n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es
      (stepCallM zero one kCode codePtr ctx cfg steward newSteward ptrsB idAst)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true →
        StepEval mem sponge (V codePtr.id) (ptrsB.v V) ∧
        (V cfg.b.id = 1#64 ∨ newSteward.v V ≠ steward.v V →
          StewardSig (comp H) (asked Q) mem (ctx.v V) (steward.v V) (recAt mem (V idAst.d.id))))) := by
  unfold stepCallM
  have := hb.c
  have := hb.d
  have := hc.b
  have := hi.d
  refine SemBWP.step (bwp_hashAllocW (by wlt) (by wlt) (by wlt) (by wlt)) ?_
  intro sp _ _ _ ⟨_, _, allocated, _⟩
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
  intro _ _ _ _ ⟨_, _, called, _⟩
  bstep comm ec
  bfrag eqD_bwp (by dlt) (by dlt) with same eq
  bstep changed en
  bstep need e
  refine (withG_bwp (fun _ _ => True)
    (fun _ => StewardSig (comp H) (asked Q) mem (ctx.v V) (steward.v V) (recAt mem (V idAst.d.id)))
    (by wlt) ?_).weaken ?_
  · intro _ _ _ _ _ _
    refine SemBWP.step (bwp_hashReadW (by wlt)) ?_
    intro recd _ _ _ ⟨_, _, _, _, _, read, _⟩
    refine (signedAgileM_at_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) z0).weaken ?_
    intro _ _ _ _ ⟨_, signed⟩
    refine ⟨by omega, trivial, fun t => ?_⟩
    obtain ⟨a, b, c, d⟩ := read t
    have sig := signed t
    rw [a, b, c, d] at sig
    exact sig
  intro _ _ _ _ ⟨_, _, signature⟩
  refine ⟨by omega, fun t => ⟨⟨_, called t, rfl, zk, rfl, ?_, rfl⟩, fun h => signature t ?_⟩⟩
  · obtain ⟨a, b⟩ := allocated t
    change recAt mem (V sp.id) = _
    rw [recAt, a, b, z0]; rfl
  · rw [e, BitVec.getLsbD_or, ec, z1, bit_mask, en, BitVec.getLsbD_not, eq]
    simpa using h

private def stepParts (zero one two three kCode : W .u64)
    (curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW)
    (curIm : ImplH) (beforeCom : DW) : SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireLeW swept.a s.b
  requireLeW swept.b s.c
  requireLeW swept.a flows.a
  requireLeW swept.b flows.b
  amountM flows.a
  amountM flows.b
  amountM flows.c
  amountM flows.d
  let netIn0 ← flows.a -w swept.a
  let netIn1 ← flows.b -w swept.b
  let g0 ← netIn0 -w flows.c
  let g1 ← netIn1 -w flows.d
  let in0' ← s.b -w swept.a
  let in1' ← s.c -w swept.b
  -- Check post-commitment and compute step context `ctx`
  let postStep ← heldComM zero curIm.digest newRoot newSteward s.a in0' in1'
  let ctx ← chainM z [inst, tx, me, ⟨at_.a, at_.b, g0, g1⟩, beforeCom, postStep]
  stepTapesM zero two three ptrsB.c curRoot newRoot ctx flows
  let dig ← stepSeedM zero ctx curRoot newRoot flows
  fsCheckM zero dig curIm.rounds ptrsB.c
  stepCallM zero one kCode curIm.codePtr ctx cfg steward newSteward ptrsB idAst
  pure (g0, g1, in0', in1')

private theorem stepParts_eq (zero one two three kCode : W .u64)
    (curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW)
    (curIm : ImplH) (beforeCom : DW) :
    stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB
      idAst newSteward curIm beforeCom =
    stepParts zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB
      idAst newSteward curIm beforeCom := by
  simp only [stepM, stepParts, stepTapesM, stepSeedM, stepCallM, sem_bind_assoc]

set_option maxHeartbeats 3000000 in
theorem stepM_bwp (hs : IsComp (comp H) (asked Q) sponge)
    {zero one two three kCode : W .u64}
    {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW}
    {curIm : ImplH} {beforeCom : DW}
    (z0 : V zero.id = 0#64) (z1 : V one.id = 1#64) (z2 : V two.id = 2#64) (z3 : V three.id = 3#64)
    (zk : V kCode.id = 15#64) (h0 : zero.id < n) (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n)
    (hk : kCode.id < n) (hc : curRoot.Lt n) (hst : s.Lt n) (hsw : steward.Lt n) (hcfg : cfg.Lt n)
    (htx : tx.Lt n) (ha : at_.Lt n) (hm : me.Lt n) (hi : inst.Lt n) (hn : newRoot.Lt n)
    (hf : flows.Lt n) (hu : swept.Lt n) (hp : ptrsB.Lt n) (hid : idAst.Lt n) (hns : newSteward.Lt n)
    (hd : curIm.digest.Lt n) (hcode : curIm.codePtr.id < n) (hr : curIm.rounds.id < n) (hb : beforeCom.Lt n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es
      (stepM zero one two three kCode curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB
        idAst newSteward curIm beforeCom)
      (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n') ∧
        (gVal = true → StepChecked H Q mem sponge (curRoot.v V) (s.v V) (steward.v V) (cfg.v V)
          (tx.v V) (at_.v V) (me.v V) (inst.v V) (newRoot.v V) (flows.v V) (swept.v V) (ptrsB.v V)
          (idAst.v V) (newSteward.v V) (curIm.digest.v V) (V curIm.codePtr.id) (V curIm.rounds.id)
          (beforeCom.v V) (V o.1.id) (V o.2.1.id) (V o.2.2.1.id) (V o.2.2.2.id))) := by
  rw [stepParts_eq]
  unfold stepParts
  dsimp only
  have := hp.c
  have := ha.a
  have := ha.b
  have := hst.a
  have := hst.b
  have := hst.c
  have := hu.a
  have := hu.b
  have := hf.a
  have := hf.b
  have := hf.c
  have := hf.d
  refine SemBWP.step (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, inbox0⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, inbox1⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, input0⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, input1⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, fa⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, fb⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, fc⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, fd⟩
  bstep net0 e0
  bstep net1 e1
  bstep gain0 eg0
  bstep gain1 eg1
  bstep box0 eb0
  bstep box1 eb1
  bfrag heldComM_bwp hs z0 (by wlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) with post held
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ctx ec
  refine SemBWP.step (stepTapesM_bwp z0 z2 z3 (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, tapes⟩
  bfrag stepSeedM_bwp hs z0 (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with dig seed
  refine SemBWP.step (fsCheckM_bwp hs z0 (by wlt) (by dlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, fs⟩
  refine SemBWP.step (stepCallM_bwp hs z0 z1 zk (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, call⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  obtain ⟨eqPost, qPost⟩ := held t
  have c := ec t
  simp only [List.map_cons, List.map_nil, dw0 z0, dwv, eqPost] at c
  obtain ⟨eqCtx, qCtx⟩ := c
  obtain ⟨eqDig, qDig⟩ := seed t
  have check := fs t
  have tape := tapes t
  obtain ⟨run, sign⟩ := call t
  rw [eqDig] at check
  rw [eqCtx] at tape qDig check sign
  rw [e0] at eg0
  rw [e1] at eg1
  exact ⟨⟨inbox0 t, inbox1 t, input0 t, input1 t, fa t, fb t, fc t, fd t⟩, eg0, eg1, eb0, eb1,
    ⟨rfl, qPost⟩, qCtx, tape, ⟨qDig, check⟩, run, sign⟩

#assert_std_axioms StepChecked.amounts stepM_bwp

end PanZk.Zkvm.SolanaSquared.Agile
