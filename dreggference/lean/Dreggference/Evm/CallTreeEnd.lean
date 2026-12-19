-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeGas

/-!
# No self-destruct along a linked call tree

Settlement reads a finished transaction's set of accounts scheduled for self-destruction. A linked
call tree schedules none: its frames run metered trees, which have no `SELFDESTRUCT` and, linked, no
creation (`Tree.Linked`). This module states it in Jaune's own semantics, frame by frame:

* `stepCore_selfDestructs`: a plain instruction keeps the substate's self-destruct set (a read's or a
  store's touch changes the accessed sets, the records, the refund and the storage only).
* `callSub_selfDestructs`: a call instruction's warming keeps it; `resumeCaller_noSD`: a caller
  resumes with its checkpoint's set, joined with a successful child's (`Substate.absorb`).
* `enter_run_noSD`, `enter_done_noSD`, `settle_finished_noSD`: a child starts with an empty set or its
  checkpoint's (`Frame.startState`), a precompile hands back its checkpoint's, a finished child its own.
* `Tree.noSD_runWith`, `KeyTree.res_noSD`: a finished run of a linked call tree from a substate that
  schedules nothing schedules nothing; `keyTree_noSD` at the transaction's top-level frame, whose
  entry schedules nothing.
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog
set_option autoImplicit false

/-- No account is scheduled for self-destruction. -/
def NoSD (u : Substate) : Prop := ∀ a, a ∉ u.selfDestructs

theorem noSD_of_eq {u v : Substate} (h : u.selfDestructs = v.selfDestructs) (hv : NoSD v) : NoSD u :=
  fun a ha => hv a (h ▸ ha)

theorem noSD_absorb (rules : ForkRules) {saved child : Substate} (hs : NoSD saved) (hc : NoSD child) :
    NoSD (saved.absorb rules child) := by
  intro a ha
  have ha' : a ∈ saved.selfDestructs ∪ child.selfDestructs := ha
  rcases Std.HashSet.mem_union_iff.mp ha' with h | h
  · exact hs a h
  · exact hc a h

theorem noSD_empty {c : Nat} {u : Substate} (h : u.selfDestructs = Std.HashSet.emptyWithCapacity c) : NoSD u :=
  fun _ ha => Std.HashSet.not_mem_emptyWithCapacity (h ▸ ha)

theorem toList_nil_of_noSD {u : Substate} (h : NoSD u) : u.selfDestructs.toList = [] := by
  cases hl : u.selfDestructs.toList with
  | nil => rfl
  | cons a l =>
    exfalso
    have : a ∈ u.selfDestructs.toList := by rw [hl]; exact List.mem_cons_self ..
    exact h a (Std.HashSet.mem_toList.mp this)

/-! ## One instruction -/

theorem applyStoreTouch_selfDestructs (rules : ForkRules) (r : Address) (t : StoreTouch) (s : Frame.State) :
    (s.applyStoreTouch rules r t).substate.selfDestructs = s.substate.selfDestructs := by
  obtain ⟨rs, wk, nr, ra, wr⟩ := t
  rcases rs with _ | _ <;> rcases wk with _ | _ <;> rcases nr with _ | _ <;> cases ra <;>
    rcases wr with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- A plain instruction keeps the self-destruct set. -/
theorem stepCore_selfDestructs {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok s') : s'.substate.selfDestructs = s.substate.selfDestructs := by
  unfold PlainOp.stepCore at h
  revert h
  generalize PlainOp.family op = f
  intro h
  cases f with
  | word row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | shuffle row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | memory row => simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | log row => simp only [Family.step, Frame.State.liftLog] at h; split at h <;> cases h; rfl
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h <;> cases h
    rename_i m t _
    exact (Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)).2.2.2.2.1
  | store kind =>
    cases kind <;> simp only [Family.step, Frame.State.liftStore] at h <;> split at h <;> cases h <;>
      rename_i m t _ <;> exact applyStoreTouch_selfDestructs ctx.block.rules ctx.recipient t (s.withMachine m)

theorem effStep_noSD {ctx : CallContext} {op : PlainOp} {vs : List U256} {e e' : Frame.State}
    (h : effStep ctx op vs e = .ok e') (he : NoSD e.substate) : NoSD e'.substate := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    have h1 := stepCore_selfDestructs hs
    intro a ha
    have ha' : a ∈ s.substate.selfDestructs := ha
    rw [h1] at ha'
    exact he a ha'
  · cases h

theorem effRun_noSD {ctx : CallContext} {op : PlainOp} {vs : List U256} {e e' : Frame.State} {outs : List U256}
    (h : effRun ctx op vs e = .ok (e', outs)) (he : NoSD e.substate) : NoSD e'.substate := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    have h1 := stepCore_selfDestructs hs
    intro a ha
    have ha' : a ∈ s.substate.selfDestructs := ha
    rw [h1] at ha'
    exact he a ha'
  · cases h

theorem callSub_selfDestructs (rules : ForkRules) (st : State) (to : Address) (u : Substate) :
    (callSub rules st to u).selfDestructs = u.selfDestructs := by
  unfold callSub; split <;> rfl

/-! ## The frame boundary -/

/-- **A caller resumes scheduling nothing** when its checkpoint and a successful child schedule
nothing. Without state gas. -/
theorem resumeCaller_noSD {rules : ForkRules} (hsg : rules.stateGas = none) {child : Frame} {p : Pending}
    {r : Frame.Result} {s : Frame.State} (h : resumeCaller rules child p (.ok r) = .ok s)
    (hcp : NoSD child.checkpoint.substate) (hu : ∀ u, resSub r = some u → NoSD u) : NoSD s.substate := by
  unfold resumeCaller at h
  dsimp only at h
  cases hres : resume rules p child.checkpoint r with
  | error f => rw [hres] at h; cases h
  | ok o =>
    rw [hres] at h
    cases o with
    | error e => cases h
    | ok st =>
      cases h
      unfold resume at hres
      simp only [hsg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
      cases r <;> simp only [bind, Except.bind, pure, Except.pure] at hres <;> split at hres <;>
        (try cases hres) <;> simp only [resSub] at hu <;>
        first | exact noSD_absorb _ hcp (hu _ rfl) | exact hcp

/-- A child's start state schedules nothing when its checkpoint schedules nothing. -/
theorem startState_noSD {child : Frame} (hcp : NoSD child.checkpoint.substate) : NoSD child.startState.substate := by
  unfold Frame.startState
  dsimp only
  split
  · exact noSD_empty rfl
  · exact hcp

/-- A child that runs code starts scheduling nothing when its checkpoint schedules nothing. -/
theorem enter_run_noSD {child : Frame} {cr : Frame.Running} (h : enter child = .run cr)
    (hcp : NoSD child.checkpoint.substate) : NoSD cr.state.substate := by
  unfold enter enterWith at h
  dsimp only at h
  cases ht : child.message.transfer child.enteredWorld with
  | error _ => rw [ht] at h; cases h
  | ok w =>
    rw [ht] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
        show NoSD (Frame.startState _).substate
        unfold Frame.startState
        dsimp only
        split
        · exact noSD_empty rfl
        · exact hcp
    · cases h
      show NoSD (Frame.startState _).substate
      unfold Frame.startState
      dsimp only
      split
      · exact noSD_empty rfl
      · exact hcp

/-- A precompile child's success hands back its checkpoint's self-destruct set. -/
theorem enter_done_noSD {child : Frame} {r : Frame.Result} (hk : child.message.kind = .call)
    (h : enter child = .done (.ok r)) (hcp : NoSD child.checkpoint.substate) :
    ∀ u, resSub r = some u → NoSD u := by
  unfold enter enterWith at h
  have he : child.enteredWorld = child.checkpoint.world := by simp [Frame.enteredWorld, hk]
  rw [he] at h
  dsimp only at h
  cases ht : child.message.transfer child.checkpoint.world with
  | error _ => rw [ht] at h; cases h
  | ok w =>
    rw [ht] at h
    dsimp only at h
    split at h
    · split at h
      · simp only [Frame.Entry.done.injEq] at h
        unfold runPrecompile Frame.Exit.ofPrecompileResult at h
        split at h
        · simp only [bind, Except.bind, Jaune.settle, hk] at h
          cases h
          intro u hu
          simp only [resSub] at hu
          cases hu
          intro a ha
          apply startState_noSD hcp a
          unfold Frame.State.recordTouch at ha
          split at ha <;> exact ha
        · split at h <;> simp only [bind, Except.bind, Jaune.settle] at h <;> cases h <;>
            intro u hu <;> simp [resSub] at hu
      · cases h
    · cases h

/-- A finished call child hands back the self-destruct set it finished with. -/
theorem settle_finished_noSD {child : Frame} (hk : child.message.kind = .call) (out : Bytes) (s : Frame.State)
    {r : Frame.Result} (h : settle child (.finished out s) = .ok r) (hs : NoSD s.substate) :
    ∀ u, resSub r = some u → NoSD u := by
  simp only [Jaune.settle, hk, Except.ok.injEq] at h
  subst h
  intro u hu
  simp only [Frame.Result.ofSuccess, resSub] at hu
  cases hu
  refine noSD_of_eq ?_ hs
  unfold Frame.State.recordTouch
  split <;> rfl

#assert_std_axioms noSD_absorb toList_nil_of_noSD stepCore_selfDestructs resumeCaller_noSD enter_run_noSD
  enter_done_noSD settle_finished_noSD

/-! ## Along a linked run -/

/-- **One call node of `Tree.noSD_runWith`**, for a call of any input, its outcome `o` on the caller's
bare state, and the condition `cond` its resumed state is checked against. -/
theorem noSD_call {subOk : Frame → Prop} {sub : Frame → Option (Except Fault Frame.Result)} {wd : Words}
    {env : Env} (hp : Priced env.ctx.block.rules)
    (hsub : ∀ (child : Frame) (r : Frame.Result), child.message.kind = .call →
      child.message.context.block = env.ctx.block → subOk child → sub child = some (.ok r) →
      NoSD child.checkpoint.substate → ∀ u, resSub r = some u → NoSD u)
    {k : Tree} {i : Nat} {to : Address} {e b : Frame.State} {o : MessageOp.Outcome} {cond : Frame.State → Prop}
    [DecidablePred cond]
    (ih : ∀ e, k.Linked subOk sub wd env e → NoSD e.substate →
      ∀ out s, k.runWith sub env e = .finished out s → NoSD s.substate)
    (hl : match (generalizing := false) o with
      | .done (.error _) => True
      | .done (.ok s) => cond s ∧ k.Linked subOk sub wd env (strip s)
      | .spawn child p => subOk child ∧ XferOk child.message (wd.caller i) (wd.callee i) ∧
          ∀ x, sub child = some x → (∃ r, x = .ok r) ∧
            ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → cond s ∧ k.Linked subOk sub wd env (strip s))
    (he : NoSD e.substate) (hcs : CallSubPost (callSub env.ctx.block.rules e.world.state to e.substate) o)
    (hpost : CallPost b o) (hctx : ∀ child p, o = .spawn child p → child.message.context.block = env.ctx.block) :
    ∀ out s, (match (generalizing := false) o with
      | .done (.error (_, s)) => Res.halted (HaltView.of s)
      | .done (.ok s) => if cond s then k.runWith sub env (strip s) else .off
      | .spawn child p =>
        match sub child with
        | none => .off
        | some x =>
          match resumeCaller env.ctx.block.rules child p x with
          | .error out => Res.of out
          | .ok s => if cond s then k.runWith sub env (strip s) else .off) = .finished out s →
      NoSD s.substate := by
  have hsg := hp.stateGas
  have hu : NoSD (callSub env.ctx.block.rules e.world.state to e.substate) :=
    noSD_of_eq (callSub_selfDestructs _ _ _ _) he
  intro out s h
  rcases o with (⟨_, s0⟩ | s0) | ⟨child, p⟩ <;> dsimp only [CallSubPost, CallPost] at hl hcs hpost h
  · cases h
  · obtain ⟨hloc, hk⟩ := hl
    rw [if_pos hloc] at h
    exact ih _ hk (by show NoSD s0.substate; rw [hcs]; exact hu) out s h
  · obtain ⟨hsubOk, _, hres⟩ := hl
    obtain ⟨_, hkind⟩ := hpost
    cases hx : sub child with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      obtain ⟨⟨r, rfl⟩, hafter⟩ := hres _ hx
      dsimp only at h
      cases hrc : resumeCaller env.ctx.block.rules child p (.ok r) with
      | error o =>
        obtain ⟨reason, st, rfl⟩ := resumeCaller_halted hsg hrc
        rw [hrc] at h
        simp [Res.of] at h
      | ok s' =>
        rw [hrc] at h
        dsimp only at h
        obtain ⟨hloc, hk⟩ := hafter s' hrc
        rw [if_pos hloc] at h
        have hcp : NoSD child.checkpoint.substate := by rw [hcs]; exact hu
        have hns : NoSD s'.substate :=
          resumeCaller_noSD hsg hrc hcp (hsub child r hkind (hctx child p rfl) hsubOk hx hcp)
        exact ih _ hk hns out s h

/-- **A linked run schedules no self-destruct.** Under rules with EIP-2929 access and one gas
dimension: along the linked run of `t` from `e` (no creation, no `SELFDESTRUCT`), if `e` schedules
nothing and every linked call child whose checkpoint schedules nothing is settled by `sub` to a
success that schedules nothing (`hsub`), a finished run schedules nothing. Who discharges `hsub`:
the children's own statements (`KeyTree.res_noSD`). -/
theorem Tree.noSD_runWith {subOk : Frame → Prop} {sub : Frame → Option (Except Fault Frame.Result)} {wd : Words}
    {env : Env} (hp : Priced env.ctx.block.rules)
    (hsub : ∀ (child : Frame) (r : Frame.Result), child.message.kind = .call →
      child.message.context.block = env.ctx.block → subOk child → sub child = some (.ok r) →
      NoSD child.checkpoint.substate → ∀ u, resSub r = some u → NoSD u) :
    ∀ (t : Tree) (e : Frame.State), t.metered = true → t.Linked subOk sub wd env e → NoSD e.substate →
      ∀ out s, t.runWith sub env e = .finished out s → NoSD s.substate := by
  have hsg := hp.stateGas
  intro t
  induction t with
  | charge n k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · rename_i hn; exact ih _ hmt (hl hn) he out s h
    · cases h
  | grow n sz rs k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · rename_i hn; exact ih _ hmt (hl hn) he out s h
    · cases h
  | growR n w b len sz rs k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · rename_i hn; exact ih _ hmt (hl hn) he out s h
    · cases h
  | sload key k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · rename_i e' hs; exact ih _ hmt (hl e' hs) (effStep_noSD hs he) out s h
    · cases h
  | sstore key val k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · rename_i e' hs; exact ih _ hmt (hl e' hs) (effStep_noSD hs he) out s h
    · cases h
  | log ts d k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · cases h
    · rename_i hst; exact ih _ hmt (hl (by simpa using hst)) he out s h
  | logR ts hm x l k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith] at h
    split at h
    · cases h
    · rename_i hst; exact ih _ hmt (hl (by simpa using hst)) he out s h
  | branch c nz z ihnz ihz =>
    intro e hmt hl he out s h
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    simp only [Tree.Linked] at hl
    simp only [Tree.runWith] at h
    split at h
    · rename_i h0; rw [if_pos h0] at hl; exact ihz _ hmt.2 hl he out s h
    · rename_i h0; rw [if_neg h0] at hl; exact ihnz _ hmt.1 hl he out s h
  | guard c d k ih =>
    intro e hmt hl he out s h
    simp only [Tree.runWith, if_pos hl.1] at h
    exact ih _ hmt hl.2 he out s h
  | eff op args o k ih =>
    intro e hmt hl he out s h
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    simp only [Tree.runWith] at h
    split at h
    · cases h
    · rename_i e' outs hr
      split at h
      · exact ih _ hmt.2 ((hl.2 e' outs hr).2) (effRun_noSD hr he) out s h
      · cases h
  | extcopy args msize j k ih =>
    intro e hmt hl he out s h
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    simp only [Tree.runWith] at h
    split at h
    · cases h
    · rename_i s0 hs0
      split at h
      · have h1 := stepCore_selfDestructs hs0
        refine ih _ hmt.2 (hl s0 hs0).2 (fun a ha => he a ?_) out s h
        have ha' : a ∈ s0.substate.selfDestructs := ha
        rw [h1] at ha'
        exact ha'
      · cases h
  | call op args msize input i n k ih =>
    intro e hmt hl he out s h
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hmt⟩ := hmt
    obtain ⟨⟨m, hm⟩, hl⟩ := hl
    simp only [Tree.runWith] at h
    exact noSD_call hp hsub (fun e => ih e hmt) hl he
      (step_callSub hp (n := args.length) hlen _ (by simp [bareCall, Frame.State.withMachine]))
      (step_callPost hsg hm _) (fun _ _ h => (MessageOp.step_spawn_context h).1) out s h
  | callR op args msize hm' i k ih =>
    intro e hmt hl he out s h
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hmt⟩ := hmt
    obtain ⟨⟨m, hm⟩, hl⟩ := hl
    simp only [Tree.runWith] at h
    exact noSD_call hp hsub (fun e => ih e hmt) hl he
      (step_callSub hp (n := args.length) hlen _ (by simp [bareCall, Frame.State.withMachine]))
      (step_callPost hsg hm _) (fun _ _ h => (MessageOp.step_spawn_context h).1) out s h
  | ret _ _ => intro e _ _ he out s h; simp only [Tree.runWith] at h; cases h; exact he
  | stop => intro e _ _ he out s h; simp only [Tree.runWith] at h; cases h; exact he
  | retR _ _ _ => intro e _ _ he out s h; simp only [Tree.runWith] at h; cases h; exact he
  | revert _ _ => intro e _ _ _ out s h; simp only [Tree.runWith] at h; cases h
  | revertR _ _ _ => intro e _ _ _ out s h; simp only [Tree.runWith] at h; cases h
  | invalid => intro e _ _ _ out s h; simp only [Tree.runWith] at h; cases h
  | selfdestruct _ _ => intro e _ hl; exact hl.elim

#assert_std_axioms noSD_call Tree.noSD_runWith

/-! ## A call tree -/

theorem settled_noSD {child : Frame} (hk : child.message.kind = .call)
    (hsg : child.message.context.block.rules.stateGas = none) {rr : Res} {r : Frame.Result}
    (h : Res.settled child rr = some (.ok r)) (hfin : ∀ out s, rr = .finished out s → NoSD s.substate) :
    ∀ u, resSub r = some u → NoSD u := by
  cases rr with
  | finished o s1 =>
    simp only [Res.settled, Option.some.injEq] at h
    exact settle_finished_noSD hk o s1 h (hfin o s1 rfl)
  | reverted o s1 =>
    simp only [Res.settled, Jaune.settle, hsg, Option.some.injEq] at h
    intro u hu
    cases h
    simp [resSub] at hu
  | halted v =>
    simp only [Res.settled, Option.some.injEq, Except.ok.injEq] at h
    intro u hu
    subst h
    simp [resSub, haltSettled] at hu
  | fault => simp [Res.settled] at h
  | off => simp [Res.settled] at h

mutual
/-- **A linked call tree schedules no self-destruct.** Under rules with EIP-2929 access and one gas
dimension: for a running frame a key tree applies to, if its frames are linked (each a metered tree,
`FrameGas.Meters`) and the frame's substate schedules nothing, a finished result schedules nothing. -/
theorem KeyTree.res_noSD : ∀ (T : KeyTree) (cr : Frame.Running) (r : Res), Priced cr.context.block.rules →
    T.Linked cr → T.toCall.res cr = some r → NoSD cr.state.substate →
    ∀ out s, r = .finished out s → NoSD s.substate
  | .node k kids, cr, r, hp, hl, hr, he => by
    rw [KeyTree.toCall_res] at hr
    simp only [KeyTree.stmt] at hr
    obtain ⟨⟨t, env⟩, hst, hrr⟩ := Option.map_eq_some_iff.mp hr
    dsimp only at hrr
    subst hrr
    have henv := keyFrame_env hst
    have hp' : Priced env.ctx.block.rules := by rw [henv]; exact hp
    obtain ⟨hlk, hM, _⟩ := hl t env hst
    intro out s hfin
    refine Tree.noSD_runWith hp' ?_ t (strip cr.state) hM.1 hlk he out s hfin
    intro child r0 hk hblk hok hx hcp u hu
    simp only [CallTree.sub] at hx
    cases hen : enter child with
    | done x' =>
      rw [hen] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      exact enter_done_noSD hk hen hcp u hu
    | run cr' =>
      rw [hen] at hx hok
      dsimp only at hx hok
      obtain ⟨rr, hrr, hset⟩ := Option.bind_eq_some_iff.mp hx
      have hpc : Priced cr'.context.block.rules := by rw [(enter_run hen).2.1, hblk]; exact hp'
      have hsgc : child.message.context.block.rules.stateGas = none := by rw [hblk]; exact hp'.stateGas
      exact settled_noSD hk hsgc hset (KeyTree.first_noSD kids cr' rr hpc hok hrr (enter_run_noSD hen hcp)) u hu
theorem KeyTree.first_noSD : ∀ (ks : List KeyTree) (cr : Frame.Running) (r : Res), Priced cr.context.block.rules →
    KeyTree.FirstLinked ks cr → CallTree.first (KeyTree.toCalls ks) cr = some r → NoSD cr.state.substate →
    ∀ out s, r = .finished out s → NoSD s.substate
  | [], _, _, _, h, _, _ => h.elim
  | k :: ks, cr, r, hp, hl, hr, he => by
    simp only [KeyTree.toCalls, CallTree.first] at hr
    cases hres : k.toCall.res cr with
    | some r' =>
      rw [hres] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      have hk : k.Linked cr := by
        rcases hl with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exfalso; rw [KeyTree.toCall_res, h] at hres; cases hres
      exact KeyTree.res_noSD k cr _ hp hk hres he
    | none =>
      rw [hres] at hr
      have hl' : KeyTree.FirstLinked ks cr := by
        rcases hl with ⟨h, _⟩ | ⟨_, h⟩
        · exfalso; apply h
          rw [KeyTree.toCall_res] at hres
          cases hst : k.stmt cr with
          | none => rfl
          | some _ => rw [hst] at hres; cases hres
        · exact h
      exact KeyTree.first_noSD ks cr r hp hl' hr he
end

#assert_std_axioms settled_noSD KeyTree.res_noSD KeyTree.first_noSD

end Dreggference.Evm.Sym
