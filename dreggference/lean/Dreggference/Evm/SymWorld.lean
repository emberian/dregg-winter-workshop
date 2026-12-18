-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Sym
import Dsig.Tactics.StdAxioms
import Dreggference.Evm.TxEnvelope

/-!
# A lifted tree that finishes wrote only its recipient's storage

`Tree.run_finished_writesOnlyStorage`: whenever a lifted tree (`Sym.Tree`) run from a frame state
`e` finishes in `e'`, `e'` has every account but the recipient's as `e` had it, the recipient's
balance, nonce and code as `e` had them, and the same self-destructs and touched accounts
(`TxEnvelope.WritesOnlyStorage`). A tree's instructions are gas charges, `SLOAD`, `SSTORE` and
`LOG` of the recipient, branches and endings; of these only `SSTORE` writes the world, and it
writes one slot of the recipient. `Res.of_finished`: a frame whose `Res.of` finished, finished.

Together with a lifted contract's relation theorem (`Res.of (Frame.run ⟨0, ctx, s⟩) = t.run …`)
this is the `WritesOnlyStorage` hypothesis of `TxEnvelope.run_writesOnlyStorage`.
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.TxEnvelope
set_option autoImplicit false

theorem writesOnlyStorage_refl (t : Address) (s : Frame.State) : WritesOnlyStorage t s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writesOnlyStorage_trans {t : Address} {s e f : Frame.State} (h1 : WritesOnlyStorage t s e)
    (h2 : WritesOnlyStorage t e f) : WritesOnlyStorage t s f :=
  ⟨fun b hb => (h2.others b hb).trans (h1.others b hb), h2.balance.trans h1.balance,
    h2.nonce.trans h1.nonce, h2.code.trans h1.code, h2.selfDestructs.trans h1.selfDestructs,
    h2.touched.trans h1.touched⟩

/-- A state with the same world and substate writes nothing. -/
theorem writesOnlyStorage_of_eq {t : Address} {s e : Frame.State} (hw : e.world.state = s.world.state)
    (hd : e.substate.selfDestructs = s.substate.selfDestructs)
    (ht : e.substate.touchedAccounts = s.substate.touchedAccounts) : WritesOnlyStorage t s e :=
  ⟨fun _ _ => by rw [hw], by rw [hw], by rw [hw], by rw [hw], hd, ht⟩

/-- One slot written at `t`. -/
theorem writesOnlyStorage_setStorageValue {t : Address} {s e : Frame.State} {k v : U256}
    (hw : e.world.state = s.world.state.setStorageValue t k v)
    (hd : e.substate.selfDestructs = s.substate.selfDestructs)
    (ht : e.substate.touchedAccounts = s.substate.touchedAccounts) : WritesOnlyStorage t s e :=
  ⟨fun b hb => by rw [hw, State.setStorageValue_get_ne _ (Ne.symm hb)],
    by rw [hw, State.setStorageValue_get_self], by rw [hw, State.setStorageValue_get_self],
    by rw [hw, State.setStorageValue_get_self], hd, ht⟩

theorem writesOnlyStorage_strip {t : Address} {s e : Frame.State} :
    WritesOnlyStorage t s (strip e) ↔ WritesOnlyStorage t s e :=
  ⟨fun h => ⟨h.others, h.balance, h.nonce, h.code, h.selfDestructs, h.touched⟩,
   fun h => ⟨h.others, h.balance, h.nonce, h.code, h.selfDestructs, h.touched⟩⟩

theorem writesOnlyStorage_strip_left {t : Address} {s e : Frame.State} :
    WritesOnlyStorage t (strip s) e ↔ WritesOnlyStorage t s e :=
  ⟨fun h => ⟨h.others, h.balance, h.nonce, h.code, h.selfDestructs, h.touched⟩,
   fun h => ⟨h.others, h.balance, h.nonce, h.code, h.selfDestructs, h.touched⟩⟩

theorem applyStoreTouch_writes (rules : ForkRules) (a : Address) (t : StoreTouch) (s : Frame.State) :
    WritesOnlyStorage a s (s.applyStoreTouch rules a t) := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  cases w with
  | none =>
    apply writesOnlyStorage_of_eq <;>
    cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl
  | some w =>
    cases w with
    | storage k v =>
      apply writesOnlyStorage_setStorageValue (k := k) (v := v) <;>
      cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl
    | transient k v =>
      apply writesOnlyStorage_of_eq <;>
      cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

/-- **Every plain instruction writes at most its recipient's storage.** Jaune's families: a word,
shuffle or memory instruction changes the machine only, a log appends a log, a read warms and
records, `SSTORE` writes one slot of the recipient, `TSTORE` its transient storage. -/
theorem stepCore_writes {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok s') : WritesOnlyStorage ctx.recipient s s' := by
  unfold PlainOp.stepCore at h
  generalize PlainOp.family op = f at h
  cases f with
  | word row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h
    exact writesOnlyStorage_of_eq rfl rfl rfl
  | shuffle row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h
    exact writesOnlyStorage_of_eq rfl rfl rfl
  | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h
    exact writesOnlyStorage_of_eq rfl rfl rfl
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h <;> cases h
    exact writesOnlyStorage_of_eq rfl rfl rfl
  | read row =>
    simp only [Family.step] at h
    have hk := Frame.State.liftRead_keeps ctx.block.rules (row.step ctx.block.rules ctx s.readView) s
    simp only [h] at hk
    obtain ⟨hw, -, -, hd, ht, -⟩ := hk
    exact writesOnlyStorage_of_eq (congrArg World.state hw) hd ht
  | store kind =>
    cases kind <;>
    · simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t _
        cases h
        refine writesOnlyStorage_trans ?_ (applyStoreTouch_writes _ _ t _)
        exact writesOnlyStorage_of_eq rfl rfl rfl

theorem effStep_writes {ctx : CallContext} {op : PlainOp} {args : List U256} {e e' : Frame.State}
    (h : effStep ctx op args e = .ok e') : WritesOnlyStorage ctx.recipient e e' := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    refine writesOnlyStorage_strip.mpr (writesOnlyStorage_trans ?_ (stepCore_writes hs))
    exact writesOnlyStorage_of_eq rfl rfl rfl
  · cases h

theorem effRun_writes {ctx : CallContext} {op : PlainOp} {args : List U256} {e e' : Frame.State}
    {outs : List U256} (h : effRun ctx op args e = .ok (e', outs)) : WritesOnlyStorage ctx.recipient e e' := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    refine writesOnlyStorage_strip.mpr (writesOnlyStorage_trans ?_ (stepCore_writes hs))
    exact writesOnlyStorage_of_eq rfl rfl rfl
  · cases h

/-- A tree without message calls: no node but its own instructions writes the world. -/
def Tree.callFree : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .eff _ _ _ k
  | .extcopy _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k => k.callFree
  | .branch _ nz z => nz.callFree && z.callFree
  | .call _ _ _ _ _ _ _ | .callR _ _ _ _ _ _ => false
  | .selfdestruct _ _ => false
  | .ret _ _ | .revert _ _ | .stop | .invalid | .retR _ _ _ | .revertR _ _ _ => true

/-- A closed tree makes no message call: a call observes its status word. -/
theorem Tree.callFree_of_closed : ∀ {t : Tree}, t.closed = true → t.callFree = true
  | .charge _ k, h | .grow _ _ _ k, h | .sload _ k, h | .sstore _ _ k, h | .log _ _ k, h
  | .growR _ _ _ _ _ _ k, h | .logR _ _ _ _ k, h =>
    Tree.callFree_of_closed (t := k) h
  | .branch _ nz z, h => by
    simp only [Tree.closed, Bool.and_eq_true] at h
    simp only [Tree.callFree, Bool.and_eq_true]
    exact ⟨Tree.callFree_of_closed h.1, Tree.callFree_of_closed h.2⟩
  | .guard _ _ _, h | .eff _ _ _ _, h | .extcopy _ _ _ _, h | .call _ _ _ _ _ _ _, h => by cases h
  | .callR _ _ _ _ _ _, h => by cases h
  | .selfdestruct _ _, h => by cases h
  | .ret _ _, _ | .revert _ _, _ | .stop, _ | .invalid, _ | .retR _ _ _, _ | .revertR _ _ _, _ => rfl

/-- **A lifted tree without message calls that finishes wrote only its recipient's storage.**
Who discharges `callFree`: `Tree.callFree_of_closed` for a closed tree, or `rfl`/`decide` on a
concrete one; a tree with a `call` node may write any account through the callee. -/
theorem Tree.run_finished_writesOnlyStorage (env : Env) :
    ∀ (t : Tree) (e e' : Frame.State) (out : Bytes), t.run env e = .finished out e' →
      t.callFree = true → WritesOnlyStorage env.ctx.recipient e e'
  | .charge n k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      exact writesOnlyStorage_of_eq rfl rfl rfl
    · cases h
  | .grow n sz rs k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      exact writesOnlyStorage_of_eq rfl rfl rfl
    · cases h
  | .sload key k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      exact writesOnlyStorage_trans (effStep_writes he1) (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
    · cases h
  | .sstore key val k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      exact writesOnlyStorage_trans (effStep_writes he1) (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
    · cases h
  | .log topics data k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · cases h
    · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      exact writesOnlyStorage_of_eq rfl rfl rfl
  | .branch c nz z, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · exact Tree.run_finished_writesOnlyStorage env z _ _ _ h (by simp only [Tree.callFree, Bool.and_eq_true] at hc; exact hc.2)
    · exact Tree.run_finished_writesOnlyStorage env nz _ _ _ h (by simp only [Tree.callFree, Bool.and_eq_true] at hc; exact hc.1)
  | .guard c d k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · exact Tree.run_finished_writesOnlyStorage env k _ _ _ h hc
    · cases h
  | .eff op args outs k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · cases h
    · rename_i e1 os he1
      split at h
      · exact writesOnlyStorage_trans (effRun_writes he1) (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      · cases h
  | .extcopy args msize j k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · cases h
    · rename_i s hs
      split at h
      · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
        refine writesOnlyStorage_strip.mpr (writesOnlyStorage_trans ?_ (stepCore_writes hs))
        exact writesOnlyStorage_of_eq rfl rfl rfl
      · cases h
  | .call _ _ _ _ _ _ _, _, _, _, _ => by intro hc; cases hc
  | .selfdestruct _ _, _, _, _, _ => by intro hc; cases hc
  | .ret data len, e, e', out, h => by
    intro _
    simp only [Tree.run, Res.finished.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact writesOnlyStorage_refl _ _
  | .revert data len, e, e', out, h => by intro _; simp [Tree.run] at h
  | .stop, e, e', out, h => by
    intro _
    simp only [Tree.run, Res.finished.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact writesOnlyStorage_refl _ _
  | .invalid, e, e', out, h => by intro _; simp [Tree.run] at h
  | .growR n w b len sz rs k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      exact writesOnlyStorage_of_eq rfl rfl rfl
    · cases h
  | .logR topics hm x l k, e, e', out, h => by
    intro hc
    simp only [Tree.run] at h
    split at h
    · cases h
    · refine writesOnlyStorage_trans ?_ (Tree.run_finished_writesOnlyStorage env k _ _ _ h hc)
      exact writesOnlyStorage_of_eq rfl rfl rfl
  | .callR _ _ _ _ _ _, _, _, _, _ => by intro hc; cases hc
  | .retR hm x l, e, e', out, h => by
    intro _
    simp only [Tree.run, Res.finished.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact writesOnlyStorage_refl _ _
  | .revertR hm x l, e, e', out, h => by intro _; simp [Tree.run] at h

/-- A frame whose `Res.of` finished, finished, in a state that `strip` takes to the one `Res.of`
gives. -/
theorem Res.of_finished {x : Except Fault Frame.Exit} {out : Bytes} {e' : Frame.State}
    (h : Res.of x = .finished out e') : ∃ e, x = .ok (.finished out e) ∧ strip e = e' := by
  match x, h with
  | .ok (.finished o e), h =>
    simp only [Res.of, Res.finished.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e, rfl, rfl⟩
  | .ok (.reverted _ _), h => cases h
  | .ok (.halted _ _), h => cases h
  | .error _, h => cases h

#assert_std_axioms stepCore_writes Tree.run_finished_writesOnlyStorage Res.of_finished

end Dreggference.Evm.Sym
