-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Kept

/-!
# An invocation leaves its caller at the depth it was

`Stays k x`: a successful run of `x` from a context whose instruction stack is `k` ends in one whose stack
is `k`. It holds of `Tracked.invokeSignedCore` for a callee that keeps the stack (`KeepsStack`), as every
discharged callee does (`Discharged.keeps`), so the depth `sol_get_stack_height` answers is one number for a whole run
(`joins_stack`).
-/

namespace SolanaLift.Cpi
open Svm Svm.Sys

set_option autoImplicit false

/-- Where the executor says a callee succeeded, the instruction stack is as it was. -/
def KeepsStack (o : Invoker) : Prop := ∀ t i cu, (o t i cu).result = .ok () → (o t i cu).txn.stack = t.stack

/-- From a context with the stack `k`, a successful run of `x` ends in one. -/
def Stays (k : List InstrFrame) {α : Type} (x : SysM α) : Prop :=
  ∀ s a s', s.ctx.txn.stack = k → exec x s = (.ok a, s') → s'.ctx.txn.stack = k

namespace Stays
variable {k : List InstrFrame} {K : Footprint} {α β γ : Type}

theorem pure (a : α) : Stays k (Pure.pure a : SysM α) := fun s _ _ h e => by cases e; exact h
theorem throw (e : Halt SyscallErr) : Stays k (MonadExcept.throw e : SysM α) := fun s _ _ _ e => by cases e
theorem fail (e : SyscallErr) : Stays k (Sys.fail e : SysM α) := throw _
theorem outside : Stays k (Cpi.outside : SysM α) := throw _

theorem bind {x : SysM α} {f : α → SysM β} (h : Stays k x) (hf : ∀ a, Stays k (f a)) : Stays k (x >>= f) := by
  intro s b s' hs e
  obtain ⟨a, s₁, e1, e2⟩ := Kept.ok_bind e
  exact hf a s₁ b s' (h s a s₁ hs e1) e2

theorem bind_get {f : SysState → SysM β} (h : ∀ s, s.ctx.txn.stack = k → Stays k (f s)) :
    Stays k ((get : SysM SysState) >>= f) := fun s b s' hs e => h s hs s b s' hs e

theorem bind_getCtx {f : InvokeCtx → SysM β} (h : ∀ c, c.txn.stack = k → Stays k (f c)) :
    Stays k (Sys.getCtx >>= f) := fun s b s' hs e => h s.ctx hs s b s' hs e

theorem set {s : SysState} (h : s.ctx.txn.stack = k) : Stays k (MonadStateOf.set s : SysM PUnit) := by
  intro _ _ _ _ e; cases e; exact h

theorem throw_bind (e : Halt SyscallErr) (f : α → SysM β) : Stays k ((MonadExcept.throw e : SysM α) >>= f) := by
  intro _ _ _ _ e; cases e
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Stays k ((Sys.fail e : SysM α) >>= f) := throw_bind _ _

theorem set_throw (s : SysState) (e : Halt SyscallErr) (f : α → SysM β) :
    Stays k ((MonadStateOf.set s : SysM PUnit) >>= fun _ => (MonadExcept.throw e : SysM α) >>= f) := by
  intro _ _ _ _ e; cases e

theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : Stays k x) (h' : Stays k y) :
    Stays k (if c then x else y) := by split <;> assumption

theorem forIn_list (xs : List γ) (init : β) (f : γ → β → SysM (ForInStep β)) (h : ∀ x b, Stays k (f x b)) :
    Stays k (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine bind (h x init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (h : ∀ x b, Stays k (f x b)) : Stays k (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn_list _ _ _ h

theorem forIn_array (xs : Array γ) (init : β) (f : γ → β → SysM (ForInStep β))
    (h : ∀ x b, Stays k (f x b)) : Stays k (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forIn_list _ _ _ h

theorem forIn'_list (xs : List γ) (init : β) (f : (x : γ) → x ∈ xs → β → SysM (ForInStep β))
    (h : ∀ x m b, Stays k (f x m b)) : Stays k (forIn' xs init f) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons x rest ih =>
    rw [List.forIn'_cons]
    refine bind (h x _ init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b _ fun _ _ _ => h _ _ _

theorem forIn'_range (r : Std.Legacy.Range) (init : β) (f : (x : Nat) → x ∈ r → β → SysM (ForInStep β))
    (h : ∀ x m b, Stays k (f x m b)) : Stays k (forIn' r init f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']; exact forIn'_list _ _ _ fun _ _ _ => h _ _ _

/-! ### The operations -/

theorem getCtx : Stays k Sys.getCtx := fun s _ _ h e => by cases e; exact h
theorem getMem : Stays k Sys.getMem := fun s _ _ h e => by cases e; exact h
theorem setMem (m : Memory) : Stays k (Sys.setMem m) := fun s _ _ h e => by cases e; exact h
theorem setR0 (n : Nat) : Stays k (Sys.setR0 n) := fun s _ _ h e => by cases e; exact h
theorem checkAlign : Stays k Sys.checkAlign := fun s _ _ h e => by cases e; exact h
theorem loadU64 (l : Loc) : Stays k (Sys.loadU64 l) := bind getMem fun _ => pure _
theorem storeU64 (l : Loc) (v : Nat) : Stays k (Sys.storeU64 l v) := bind getMem fun _ => setMem _
theorem readBytes (l : Loc) (n : Nat) : Stays k (Sys.readBytes l n) := bind getMem fun _ => pure _
theorem writeBytes (l : Loc) (b : ByteArray) : Stays k (Sys.writeBytes l b) := bind getMem fun _ => setMem _

theorem charge (n : Nat) : Stays k (Sys.charge n) := by
  unfold Sys.charge
  exact bind_get fun s h => ite (bind (set h) fun _ => fail _) (set h)

theorem finishTranslate (l : Option Loc) (va sz al : Nat) (w : Bool) : Stays k (Sys.finishTranslate l va sz al w) := by
  unfold Sys.finishTranslate
  cases l with
  | none => exact fail _
  | some l =>
    exact ite (bind (fail _) fun _ => bind checkAlign fun _ => bind getMem fun _ => ite (bind (fail _) fun _ => pure _) (pure _))
      (bind checkAlign fun _ => bind getMem fun _ => ite (bind (fail _) fun _ => pure _) (pure _))

theorem ld (va al sz : Nat) : Stays k (Sys.ld va al sz) := by
  unfold Sys.ld
  exact ite (bind (fail _) fun _ => bind_get fun _ _ => finishTranslate _ _ _ _ _) (bind_get fun _ _ => finishTranslate _ _ _ _ _)

theorem st (va al sz : Nat) : Stays k (Sys.st va al sz) := by
  unfold Sys.st
  exact ite (bind (fail _) fun _ => bind_get fun _ _ => bind (setMem _) fun _ => finishTranslate _ _ _ _ _)
    (bind_get fun _ _ => bind (setMem _) fun _ => finishTranslate _ _ _ _ _)

theorem T.readBytes (l : Loc) (n : Nat) : Stays k (Tracked.readBytes K l n) :=
  bind getMem fun _ => ite (Stays.readBytes l n) outside
theorem T.writeBytes (l : Loc) (b : ByteArray) : Stays k (Tracked.writeBytes K l b) :=
  bind getMem fun _ => ite (Stays.writeBytes l b) outside
theorem T.loadU64 (l : Loc) : Stays k (Tracked.loadU64 K l) := bind getMem fun _ => ite (Stays.loadU64 l) outside
theorem T.storeU64 (l : Loc) (v : Nat) : Stays k (Tracked.storeU64 K l v) := bind getMem fun _ => ite (Stays.storeU64 l v) outside
theorem T.st (va al sz : Nat) : Stays k (Tracked.st K va al sz) := by
  unfold Tracked.st
  intro s a s' h e
  revert e
  show exec (if (!K.grow && s.memCfg.vasAdjust) = true then Cpi.outside else Sys.st va al sz) s = _ → _
  exact ite (c := (!K.grow && s.memCfg.vasAdjust) = true) outside (Stays.st va al sz) s a s' h

theorem liftTxn {f : TxnCtx → Except InstrError TxnCtx} (hf : ∀ t t', f t = .ok t' → t'.stack = t.stack) :
    Stays k (Sys.liftTxn f) := by
  unfold Sys.liftTxn
  refine bind_getCtx fun c hc => ?_
  cases h : f c.txn with
  | error e => exact fail _
  | ok t =>
    intro s _ _ _ e
    cases e
    exact (hf _ _ h).trans hc

section
theorem setLamports {t t' : TxnCtx} {i : InstrInfo} {n v : Nat} (h : t.setLamports i n v = .ok t') : t'.stack = t.stack := by
  unfold TxnCtx.setLamports at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)
theorem setDataLength {t t' : TxnCtx} {i : InstrInfo} {n v : Nat} (h : t.setDataLength i n v = .ok t') :
    t'.stack = t.stack := by
  unfold TxnCtx.setDataLength at h
  cases hc : t.canDataBeResized i n v with
  | error e => rw [hc] at h; cases h
  | ok u =>
  rw [hc] at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)
theorem setDataFromSlice {t t' : TxnCtx} {i : InstrInfo} {n : Nat} {b : ByteArray}
    (h : t.setDataFromSlice i n b = .ok t') : t'.stack = t.stack := by
  unfold TxnCtx.setDataFromSlice at h
  cases hc : t.canDataBeResized i n b.size with
  | error e => rw [hc] at h; cases h
  | ok u =>
  rw [hc] at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)
theorem setOwner {t t' : TxnCtx} {i : InstrInfo} {n : Nat} {o : Pubkey} (h : t.setOwner i n o = .ok t') :
    t'.stack = t.stack := by
  unfold TxnCtx.setOwner at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)
end

/-! ### The functions of the syscall -/

attribute [local irreducible] Stays

open Lean Elab Tactic Meta in
/-- Close `Stays k x` with the lemma proved so far whose program is `x`'s head: `Stays.f` for `Svm.Sys.f`,
`Stays.T.f` for `Tracked.f`. -/
elab "stays_leaf" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless tgt.isAppOf ``Stays do throwError "stays_leaf: not a Stays goal"
  let .const n _ := tgt.appArg!.consumeMData.getAppFn | throwError "stays_leaf: no head"
  let ns ← if n.getPrefix == `Svm.Sys then Pure.pure `SolanaLift.Cpi.Stays
    else if n.getPrefix == `SolanaLift.Cpi.Tracked then Pure.pure `SolanaLift.Cpi.Stays.T
    else throwError "stays_leaf: no lemma"
  replaceMainGoal (← (← getMainGoal).apply (← mkConstWithFreshMVarLevels (ns ++ Name.mkSimple n.getString!)))

open Lean Elab Tactic Meta in
/-- `Stays.bind`, for a first step other than `get`. -/
elab "stays_bind" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless tgt.isAppOf ``Stays do throwError "stays_bind: not a Stays goal"
  let x := tgt.appArg!.consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do throwError "stays_bind: not a bind"
  if x.getAppArgs[4]!.isAppOf ``MonadState.get then throwError "stays_bind: get"
  evalTactic (← `(tactic| with_reducible apply Stays.bind))

/-- The rules on the shape of a program, as far as they go. -/
macro "stays" : tactic => `(tactic| repeat' (first
  | intro _
  | with_reducible exact Stays.pure _
  | with_reducible exact Stays.fail_bind _ _
  | with_reducible exact Stays.throw_bind _ _
  | with_reducible exact Stays.throw _
  | with_reducible exact Stays.fail _
  | with_reducible exact Stays.outside
  | with_reducible exact Stays.liftTxn fun _ _ h => Stays.setLamports h
  | with_reducible exact Stays.liftTxn fun _ _ h => Stays.setDataLength h
  | with_reducible exact Stays.liftTxn fun _ _ h => Stays.setDataFromSlice h
  | with_reducible exact Stays.liftTxn fun _ _ h => Stays.setOwner h
  | stays_leaf
  | stays_bind
  | with_reducible apply Stays.ite
  | with_reducible apply Stays.forIn_range
  | with_reducible apply Stays.forIn_array
  | with_reducible apply Stays.forIn'_range
  | split
  | dsimp only))

theorem pubkeyOf (b : ByteArray) : Stays k (Sys.pubkeyOf b) := by unfold Sys.pubkeyOf; stays
theorem T.readPubkey (l : Loc) : Stays k (Tracked.readPubkey K l) := by
  unfold Tracked.readPubkey; stays
theorem T.readSlice (l : Option Loc) (n : Nat) : Stays k (Tracked.readSlice K l n) := by
  unfold Tracked.readSlice; stays
theorem sliceLd (va al n : Nat) : Stays k (Sys.sliceLd va al n) := by unfold Sys.sliceLd; stays
theorem T.sliceSt (va al n : Nat) : Stays k (Tracked.sliceSt K va al n) := by unfold Tracked.sliceSt; stays
theorem T.readSerialized (l : Option Loc) (n : Nat) : Stays k (Tracked.readSerialized K l n) := by
  unfold Tracked.readSerialized Sys.readSerialized; stays

theorem T.readSliceDescs (va n : Nat) (m : Option (Nat × SyscallErr)) : Stays k (Tracked.readSliceDescs K va n m) := by
  unfold Tracked.readSliceDescs; stays
theorem T.readDescBytes (d : SliceDesc) : Stays k (Tracked.readDescBytes K d) := by unfold Tracked.readDescBytes; stays
theorem T.translateInstruction (abi : CpiAbi) (va : Nat) : Stays k (Tracked.translateInstruction K abi va) := by
  unfold Tracked.translateInstruction; stays
theorem T.translateSigners (va n : Nat) (p : Pubkey) : Stays k (Tracked.translateSigners K va n p) := by
  unfold Tracked.translateSigners
  stays
theorem T.writeSerialized (l : Option Loc) (b : ByteArray) : Stays k (Tracked.writeSerialized K l b) := by
  unfold Tracked.writeSerialized; stays
theorem T.zeroSerialized (l : Option Loc) (a b : Nat) : Stays k (Tracked.zeroSerialized K l a b) := by
  unfold Tracked.zeroSerialized; stays
theorem T.translateCallerAccount (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (j c : Nat) (w : Bool) :
    Stays k (Tracked.translateCallerAccount K abi iv raw j c w) := by
  unfold Tracked.translateCallerAccount; stays
theorem T.translateAccounts (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (ks : Array ByteArray) (i : InstrInfo) :
    Stays k (Tracked.translateAccounts K abi iv raw ks i) := by
  unfold Tracked.translateAccounts
  stays
theorem T.updateCalleeAccount (ca : CallerAccount) : Stays k (Tracked.updateCalleeAccount K ca) := by
  unfold Tracked.updateCalleeAccount
  stays
theorem T.updateCallerAccount (ca : CallerAccount) : Stays k (Tracked.updateCallerAccount K ca) := by
  unfold Tracked.updateCallerAccount
  stays
theorem T.updateCallerRegion (ca : CallerAccount) : Stays k (Tracked.updateCallerRegion K ca) := by
  unfold Tracked.updateCallerRegion Sys.updateCallerRegion; stays

theorem T.invokeSignedCore {o : Invoker} (ho : KeepsStack o) (abi : CpiAbi) (a b c d e : Nat) :
    Stays k (Tracked.invokeSignedCore K abi o a b c d e) := by
  unfold Tracked.invokeSignedCore
  stays
  -- What is left is the callee's execution.
  all_goals
    refine bind_get fun s hs => ?_
    generalize ht : ({ s.ctx.txn with trace := s.ctx.txn.trace.push _ } : TxnCtx) = T
    generalize hr : o T _ s.vm.cu = out
    have hT : T.stack = k := by rw [← ht]; exact hs
    cases ho' : out.result with
    | error e => exact set_throw _ _ _
    | ok _ =>
      have hk := ho _ _ _ (by rw [hr]; exact ho')
      rw [hr, hT] at hk
      refine bind (set hk) fun _ => ?_
      stays

end Stays

/-- A joined invocation keeps the caller's stack. -/
theorem join_stack {abi : CpiAbi} {o : Invoker} (ho : KeepsStack o) {r : PanZk.Zkvm.SbpfWordSem.CallRecord}
    {t : SysState} {env : InvokeCtx} (h : join abi o r t = some env) : env.txn.stack = t.ctx.txn.stack := by
  unfold join at h
  split at h
  case h_2 => cases h
  dsimp only at h
  split at h
  case isFalse => cases h
  split at h
  case h_2 => cases h
  rename_i run
  split at h
  case isFalse => cases h
  cases h
  exact Stays.T.invokeSignedCore ho _ _ _ _ _ _ _ _ _ rfl run

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.join_stack
