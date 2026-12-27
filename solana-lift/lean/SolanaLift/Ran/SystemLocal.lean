-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeSystem

/-!
# What a successful System instruction can observe

Two invocations may have different transaction traces, return data, unrelated
accounts, stacks and resize counters. The latter can prevent a resize, so the
theorem compares *two successes*. Only the keys and accounts addressed by
the instruction participate in its reading and writing. This is a two-run
version of the System interpreter induction in Layout.Builtins.
-/

namespace SolanaLift.Ran.SystemLocal
open Svm SolanaLift.Layout SolanaLift.Refine
open SolanaLift.Layout.Twin (run_bind run_instr run_txn)
set_option autoImplicit false

structure View (ix : InstrInfo) (t u : TxnCtx) : Prop where
  keys : t.keys = u.keys
  accounts : ∀ i, i < ix.accounts.size → t.accounts[idxOf ix i]? = u.accounts[idxOf ix i]?

variable {instr : InstrInfo} {T U : TxnCtx} {α β : Type}

theorem View.at_ (v : View instr T U) (i : Nat) : T.instrAcct? instr i = U.instrAcct? instr i := by
  rcases Nat.lt_or_ge i instr.accounts.size with hi | hi
  · rw [instrAcct_eq hi, instrAcct_eq hi, v.accounts i hi]
  · simp [TxnCtx.instrAcct?, Array.getElem?_eq_none hi]

theorem View.write (v : View instr T U) {k : Nat} {x : Account}
    (t : T.accounts[k]? = some x) (u : U.accounts[k]? = some x) (a b : Int) (y : Account) :
    View instr ({T with resizeDelta := a}.setAccount k y) ({U with resizeDelta := b}.setAccount k y) := by
  refine ⟨v.keys, fun i hi => ?_⟩
  rw [set_get (T := {T with resizeDelta := a}) t, set_get (T := {U with resizeDelta := b}) u]
  dsimp only
  rw [v.accounts i hi]

/-- Noninterference for successful System computations, including their return values. -/
def Local (instr : InstrInfo) (m : System.M α) : Prop :=
  ∀ T U a b t u, View instr T U → m.run.run (T, instr) = (.ok a, t) →
    m.run.run (U, instr) = (.ok b, u) → a = b ∧ t.2 = instr ∧ u.2 = instr ∧ View instr t.1 u.1

theorem pure (a : α) : Local instr (Pure.pure a : System.M α) :=
  fun _ _ _ _ _ _ v h k => by cases h; cases k; exact ⟨rfl, rfl, rfl, v⟩
theorem throw (e : InstrError) : Local instr (MonadExcept.throw e : System.M α) :=
  fun _ _ _ _ _ _ _ h => by cases h
theorem custom (c : U32) : Local instr (System.custom c : System.M α) := throw _
theorem bind {m : System.M α} {f : α → System.M β} (h : Local instr m) (hf : ∀ a, Local instr (f a)) :
    Local instr (m >>= f) := fun T U a b t u v e e' => by
  obtain ⟨x, ⟨T',i⟩, e1, e2⟩ := sys_bind e
  obtain ⟨y, ⟨U',j⟩, f1, f2⟩ := sys_bind e'
  obtain ⟨rfl, ei, ej, v'⟩ := h _ _ _ _ _ _ v e1 f1
  change i = instr at ei
  change j = instr at ej
  subst i j
  exact hf _ _ _ _ _ _ _ v' e2 f2

theorem ite {c : Prop} [Decidable c] {x y : System.M α} (h : Local instr x) (h' : Local instr y) :
    Local instr (if c then x else y) := by split <;> assumption
theorem throw_bind (e : InstrError) (f : α → System.M β) : Local instr ((MonadExcept.throw e : System.M α) >>= f) :=
  fun _ _ _ _ _ _ _ h => by cases h

theorem looks {m : System.M α} (F : TxnCtx → Except InstrError α)
    (hm : ∀ T, m.run.run (T,instr) = (F T, (T,instr)))
    (same : ∀ T U, View instr T U → F T = F U) : Local instr m := by
  intro T U a b t u v h k
  rw [hm, same T U v] at h
  rw [hm] at k
  exact ⟨Except.ok.inj ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj k).1),
    by rw [← (Prod.mk.inj h).2], by rw [← (Prod.mk.inj k).2],
    by rw [← (Prod.mk.inj h).2, ← (Prod.mk.inj k).2]; exact v⟩

theorem instr_ : Local instr System.instr := looks (fun _ => .ok instr) (fun _ => rfl) fun _ _ _ => rfl

def Moved (instr : InstrInfo) (F : TxnCtx → Except InstrError TxnCtx) : Prop :=
  ∀ T U t u, View instr T U → F T = .ok t → F U = .ok u → View instr t u

theorem lift {F : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : Moved instr (fun t => F t instr)) : Local instr (System.lift F) := by
  intro T U a b t u v e e'
  obtain ⟨_, hx, rfl⟩ := sys_lift e
  obtain ⟨_, hy, rfl⟩ := sys_lift e'
  exact ⟨Subsingleton.elim _ _, rfl, rfl, h _ _ _ _ v hx hy⟩

theorem moved_lamports (i n : Nat) : Moved instr (fun t => t.setLamports instr i n) := by
  intro T U t u v h k
  cases hx : T.instrAcct? instr i with
  | none => simp [TxnCtx.setLamports, hx] at h
  | some x =>
    obtain ⟨j,a⟩ := x
    obtain ⟨hi, rfl, ht⟩ := instrAcct_named hx
    have hu := (v.accounts _ hi).symm.trans ht
    obtain ⟨bt, atT⟩ := set_lamports hi ht h
    obtain ⟨bu, atU⟩ := set_lamports hi hu k
    refine ⟨bt.keys.trans (v.keys.trans bu.keys.symm), fun l hl => ?_⟩
    by_cases eq : idxOf instr l = idxOf instr i
    · rw [eq, atT, atU]
    · rw [bt.rest _ eq, bu.rest _ eq, v.accounts l hl]

theorem moved_length (i n : Nat) : Moved instr (fun t => t.setDataLength instr i n) := by
  intro T U t u v h k
  obtain ⟨j, x, hx, _⟩ := (TxnCtx.setDataLength_ok h).1
  have hy := (v.at_ i).symm.trans hx
  obtain ⟨hi, rfl, ht⟩ := instrAcct_named hx
  have hu := (v.accounts _ hi).symm.trans ht
  dsimp only [TxnCtx.setDataLength] at h k
  cases ha : T.canDataBeResized instr i n with
  | error e => rw [ha] at h; cases h
  | ok a =>
    cases hb : U.canDataBeResized instr i n with
    | error e => rw [hb] at k; cases k
    | ok b =>
      simp only [ha, hb, Bind.bind, Except.bind, hx, hy, Pure.pure, Except.pure] at h k
      by_cases he : x.data.size = n
      · rw [ite_eq_left he] at h k
        cases h; cases k; exact v
      · rw [ite_eq_right he] at h k
        cases h; cases k; exact v.write ht hu _ _ _

theorem moved_write (i off : Nat) (z : ByteArray) :
    Moved instr (fun t => t.writeDataAt instr i off z) := by
  intro T U t u v h k
  obtain ⟨j, x, hx, _, _, rfl⟩ := TxnCtx.writeDataAt_ok h
  obtain ⟨j', y, hy, _, _, rfl⟩ := TxnCtx.writeDataAt_ok k
  cases Option.some.inj (hx.symm.trans ((v.at_ i).trans hy))
  obtain ⟨hi, rfl, ht⟩ := instrAcct_named hx
  exact v.write ht ((v.accounts _ hi).symm.trans ht) T.resizeDelta U.resizeDelta _

theorem moved_owner (i : Nat) (n : Pubkey) : Moved instr (fun t => t.setOwner instr i n) := by
  intro T U t u v h k
  cases hx : T.instrAcct? instr i with
  | none => simp [TxnCtx.setOwner, hx] at h
  | some x =>
    obtain ⟨j,a⟩ := x
    obtain ⟨hi, rfl, ht⟩ := instrAcct_named hx
    have hu := (v.accounts _ hi).symm.trans ht
    obtain ⟨bt, atT⟩ := set_owner hi ht h
    obtain ⟨bu, atU⟩ := set_owner hi hu k
    refine ⟨bt.keys.trans (v.keys.trans bu.keys.symm), fun l hl => ?_⟩
    by_cases eq : idxOf instr l = idxOf instr i
    · rw [eq, atT, atU]
    · rw [bt.rest _ eq, bu.rest _ eq, v.accounts l hl]

theorem keyAt (i : Nat) : Local instr (System.keyAt i) :=
  looks (fun T => match instr.accounts[i]? with | none => .error .missingAccount | some ia => match T.keys[ia.indexInTxn]? with | none => .error .missingAccount | some k => .ok k)
    (fun T => by
      unfold System.keyAt
      rw [run_bind, run_instr]
      dsimp only
      cases instr.accounts[i]? with
      | none => rfl
      | some ia =>
        dsimp only
        rw [run_bind, run_txn]
        dsimp only
        cases T.keys[ia.indexInTxn]? <;> rfl)
    fun _ _ b => by rw [b.keys]

theorem requireAccts (n : Nat) : Local instr (System.requireAccts n) := bind instr_ fun _ => ite (throw _) (pure _)
theorem isSigner (i : Nat) : Local instr (System.isSigner i) := by
  unfold System.isSigner
  refine bind instr_ fun x => ?_
  cases x.accounts[i]? with
  | none => exact throw _
  | some _ => exact pure _
theorem anySigned (k : Pubkey) : Local instr (System.anySigned k) :=
  looks (fun T => .ok (instr.accounts.any fun ia => ia.isSigner && T.keys[ia.indexInTxn]? == some k)) (fun _ => rfl) fun _ _ b => by rw [b.keys]

theorem acctAt (i : Nat) : Local instr (System.acctAt i) :=
  looks (fun T => match T.instrAcct? instr i with | none => .error .missingAccount | some (_, a) => .ok a)
    (fun T => by
      unfold System.acctAt
      rw [run_bind, run_txn]
      dsimp only
      rw [run_bind, run_instr]
      dsimp only
      cases T.instrAcct? instr i <;> rfl)
    fun _ _ b => by rw [b.at_ i]

theorem setLamports (i n : Nat) : Local instr (System.setLamports i n) := lift (moved_lamports i n)
theorem checkedAdd (i n : Nat) : Local instr (System.checkedAdd i n) := bind (acctAt i) fun _ => ite (throw_bind _ _) (setLamports _ _)
theorem checkedSub (i n : Nat) : Local instr (System.checkedSub i n) := bind (acctAt i) fun _ => ite (throw_bind _ _) (setLamports _ _)

theorem verifySeedAddress (e b : Pubkey) (s : ByteArray) (o : Pubkey) : Local instr (System.verifySeedAddress e b s o) := by
  unfold System.verifySeedAddress System.createWithSeed
  refine bind ?_ fun _ => ite (custom _) (pure _)
  cases System.addressWithSeed b s o with
  | ok k => exact pure _
  | error x => exact throw _
theorem createWithSeed (b : Pubkey) (s : ByteArray) (o : Pubkey) : Local instr (System.createWithSeed b s o) := by
  unfold System.createWithSeed
  cases System.addressWithSeed b s o with
  | ok k => exact pure _
  | error x => exact throw _

theorem transferVerified (n i j : Nat) : Local instr (System.transferVerified n i j) :=
  bind (acctAt i) fun _ => ite (throw_bind _ _) (ite (bind (custom _) fun _ => bind (checkedSub _ _) fun _ => checkedAdd _ _) (bind (checkedSub _ _) fun _ => checkedAdd _ _))
theorem transfer (n i j : Nat) : Local instr (System.transfer n i j) := bind (isSigner i) fun _ => ite (throw_bind _ _) (transferVerified _ _ _)
theorem allocate (i n : Nat) (k : Pubkey) : Local instr (System.allocate i n k) := by
  unfold System.allocate
  have last : Local instr (System.lift fun t ins => t.setDataLength ins i n) := lift (moved_length i n)
  refine bind (anySigned k) fun _ => ite (throw_bind _ _) (bind (acctAt i) fun _ => ite (bind (custom _) fun _ => ite (bind (custom _) fun _ => last) last) (ite (bind (custom _) fun _ => last) last))
theorem assign (i : Nat) (o k : Pubkey) : Local instr (System.assign i o k) := by
  unfold System.assign
  exact bind (acctAt i) fun _ => ite (pure _) (bind (anySigned k) fun _ => ite (throw_bind _ _) (lift (moved_owner i o)))
theorem allocateAndAssign (i n : Nat) (o k : Pubkey) : Local instr (System.allocateAndAssign i n o k) := bind (allocate _ _ _) fun _ => assign _ _ _
theorem createAccount (i j n m : Nat) (o k : Pubkey) : Local instr (System.createAccount i j n m o k) := by
  unfold System.createAccount
  have last := bind (allocateAndAssign (instr := instr) j m o k) fun _ => transfer n i j
  exact bind (acctAt j) fun _ => ite (bind (custom _) fun _ => last) last

theorem requireKey (i : Nat) (k : Pubkey) : Local instr (System.requireKey i k) := bind (keyAt i) fun _ => ite (throw _) (pure _)
theorem requireRecentBlockhashes (i : Nat) (env : System.Env) : Local instr (System.requireRecentBlockhashes i env) := bind (requireKey _ _) fun _ => ite (throw _) (pure _)
theorem requireRent (i : Nat) (env : System.Env) : Local instr (System.requireRent i env) := by
  unfold System.requireRent
  refine bind (requireKey _ _) fun _ => ?_
  cases env.sysvars.rent with
  | none => exact throw _
  | some r => exact pure _
theorem setNonceState (i : Nat) (s : System.NonceState) : Local instr (System.setNonceState i s) := lift (moved_write i 0 _)
theorem decodeNonce (i : Nat) : Local instr (System.decodeNonce i) := by
  unfold System.decodeNonce
  refine bind (acctAt i) fun a => ?_
  cases System.NonceState.decode a.data with
  | none => exact throw _
  | some s => exact pure _

/-- Straight through a program of these. -/
macro "local_steps" : tactic => `(tactic| repeat' first
  | with_reducible exact pure _ | with_reducible exact throw _ | with_reducible exact throw_bind _ _ | with_reducible exact custom _ | with_reducible exact instr_ | with_reducible exact keyAt _ | with_reducible exact requireAccts _ | with_reducible exact isSigner _ | with_reducible exact anySigned _ | with_reducible exact requireKey _ _ | with_reducible exact requireRecentBlockhashes _ _ | with_reducible exact requireRent _ _
  | with_reducible exact verifySeedAddress _ _ _ _ | with_reducible exact createWithSeed _ _ _
  | with_reducible exact acctAt _ | with_reducible exact checkedAdd _ _ | with_reducible exact checkedSub _ _ | with_reducible exact transferVerified _ _ _ | with_reducible exact transfer _ _ _ | with_reducible exact allocate _ _ _ | with_reducible exact assign _ _ _ | with_reducible exact allocateAndAssign _ _ _ _
  | with_reducible exact createAccount _ _ _ _ _ _ | with_reducible exact setNonceState _ _ | with_reducible exact decodeNonce _
  | with_reducible refine bind ?_ fun _ => ?_ | with_reducible refine ite ?_ ?_ | (dsimp only; split))

theorem advanceNonce (env : System.Env) : Local instr (System.advanceNonce env) := by unfold System.advanceNonce; local_steps
theorem withdrawNonce (env : System.Env) (n : Nat) : Local instr (System.withdrawNonce env n) := by unfold System.withdrawNonce; local_steps
theorem initializeNonce (env : System.Env) (k : Pubkey) : Local instr (System.initializeNonce env k) := by unfold System.initializeNonce; local_steps
theorem authorizeNonce (k : Pubkey) : Local instr (System.authorizeNonce k) := by unfold System.authorizeNonce; local_steps
theorem upgradeNonce : Local instr System.upgradeNonce := by unfold System.upgradeNonce; local_steps

/-- **Every instruction of the System program.** -/
theorem execute (env : System.Env) (data : ByteArray) : Local instr (System.execute env data) := by
  unfold System.execute
  cases System.decode data with
  | none => exact throw _
  | some ix =>
    dsimp only
    cases ix with
    | advanceNonceAccount => exact advanceNonce env
    | withdrawNonceAccount n => exact withdrawNonce env n
    | initializeNonceAccount k => exact initializeNonce env k
    | authorizeNonceAccount k => exact authorizeNonce k
    | upgradeNonceAccount => exact upgradeNonce
    | _ => local_steps

/-- The System program leaves identical accounts for the caller to copy back.
The transaction tables need only agree on the instruction's view. -/
theorem depends_only_on {env : System.Env} {ix : InstrInfo} {t u : TxnCtx × InstrInfo}
    (same : View ix T U)
    (left : (System.execute env ix.data).run.run (T, ix) = (.ok (), t))
    (right : (System.execute env ix.data).run.run (U, ix) = (.ok (), u)) :
    ∀ j, j < ix.accounts.size → t.1.accounts[idxOf ix j]? = u.1.accounts[idxOf ix j]? :=
  (execute env ix.data _ _ _ _ _ _ same left right).2.2.2.accounts

#assert_std_axioms execute depends_only_on
end SolanaLift.Ran.SystemLocal
