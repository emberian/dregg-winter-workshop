-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Firm
import SolanaLift.Ran.InvokeSystem
import SolanaLift.Ran.OutputRest

/-!
# The System program leaves what is executable as it is

`system_firm`: what is executable is as it was (`Firm`) when an instruction of the System program went through, where no executable account is the System
program's own: it sets no flag, and gives another owner only to an account that it owns.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Refine SolanaLift.Layout

set_option autoImplicit false

namespace Firm
variable {T t : TxnCtx}
variable {t' : TxnCtx} {instr : InstrInfo}

theorem setLamports {i n : Nat} (h : Firm T t) (e : t.setLamports instr i n = .ok t') : Firm T t' := by
  unfold TxnCtx.setLamports at e
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    have hp := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.2
    have hi := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.1
    simp only [ha] at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact h)
      | (cases e; exact h.set (cur := p.2) (by rw [hi]; exact hp) rfl fun _ => rfl)

theorem setOwner {i : Nat} {o : Pubkey} (sys : T.programKey? instr = some Pubkey.systemProgram) (sane : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.executable = true → x.owner ≠ Pubkey.systemProgram)
    (h : Firm T t) (keys : t.keys = T.keys) (e : t.setOwner instr i o = .ok t') : Firm T t' := by
  unfold TxnCtx.setOwner at e
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    have hp := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.2
    have hi := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.1
    simp only [ha] at e
    split at e
    · cases e
    rename_i own
    have own : p.2.owner = Pubkey.systemProgram := by
      have key : t.programKey? instr = some Pubkey.systemProgram := by rw [← sys]; unfold TxnCtx.programKey?; rw [keys]
      unfold TxnCtx.isOwnedByCurrentProgram at own
      rw [ha, key] at own
      simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at own
      exact own
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact h)
      | (cases e
         refine h.set (cur := p.2) (by rw [hi]; exact hp) rfl fun x => ?_
         have b : p.1 < T.accounts.size := by rw [← h.size, hi]; exact (Array.getElem?_eq_some_iff.1 hp).1
         obtain ⟨a1, a2⟩ := h.each p.1 _ p.2 (Array.getElem?_eq_getElem b) (by rw [hi]; exact hp)
         exact absurd ((a2 (a1.symm.trans x)).symm.trans own) (sane _ _ (Array.getElem?_eq_getElem b) (a1.symm.trans x)))

theorem setDataLength {i n : Nat} (h : Firm T t) (e : t.setDataLength instr i n = .ok t') : Firm T t' := by
  unfold TxnCtx.setDataLength at e
  cases hr : t.canDataBeResized instr i n with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      have hp := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.2
      have hi := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.1
      simp only [hr, ha, bind, Except.bind] at e
      split at e
      · cases e; exact h
      · cases e
        exact (h.frame (u := { t with resizeDelta := t.resizeDelta + ((n : Int) - p.2.data.size) }) rfl).set (cur := p.2) (by rw [hi]; exact hp) rfl fun _ => rfl

theorem writeDataAt {i o : Nat} {d : ByteArray} (h : Firm T t) (e : t.writeDataAt instr i o d = .ok t') : Firm T t' := by
  unfold TxnCtx.writeDataAt at e
  cases hr : t.canDataBeChanged instr i with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      have hp := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.2
      have hi := (instrAcct_named (show t.instrAcct? instr i = some (p.1, p.2) from ha)).2.1
      simp only [hr, ha, bind, Except.bind] at e
      split at e
      · cases e
      · cases e; exact h.set (cur := p.2) (by rw [hi]; exact hp) rfl fun _ => rfl
end Firm

/-! ## While it runs -/

namespace FirmSystem
open Svm.System

def On (T : TxnCtx) (i₀ : InstrInfo) (s : TxnCtx × InstrInfo) : Prop := (Firm T s.1 ∧ s.1.keys = T.keys) ∧ s.2 = i₀

variable {T : TxnCtx} {i0 : InstrInfo}

theorem lift_on {f : TxnCtx → InstrInfo → Except InstrError TxnCtx} (h : ∀ t t', Firm T t ∧ t.keys = T.keys → f t i0 = .ok t' → Firm T t' ∧ t'.keys = T.keys) : Inv (On T i0) (lift f) := by
  constructor
  intro ⟨t, i⟩ ⟨hs, hi⟩
  cases hi
  show On T i ((match f t i with | .ok t => setTxn t | .error e => throw e : M Unit).run.run (t, i)).2
  cases e : f t i with
  | ok t' => exact ⟨h t t' hs e, rfl⟩
  | error x => exact ⟨hs, rfl⟩

section
variable {t t' : TxnCtx} {i n : Nat}
theorem keysL (e : t.setLamports i0 i n = .ok t') : t'.keys = t.keys := by
  unfold TxnCtx.setLamports at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; rfl)
theorem keysO {o : Pubkey} (e : t.setOwner i0 i o = .ok t') : t'.keys = t.keys := by
  unfold TxnCtx.setOwner at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; rfl)
theorem keysD (e : t.setDataLength i0 i n = .ok t') : t'.keys = t.keys := by
  unfold TxnCtx.setDataLength at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; rfl)
theorem keysW {d : ByteArray} (e : t.writeDataAt i0 i n d = .ok t') : t'.keys = t.keys := by
  unfold TxnCtx.writeDataAt at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e; rfl)
end

/-- It is the System program that runs, and it owns nothing executable. -/
structure Runs (T : TxnCtx) (i0 : InstrInfo) : Prop where
  sys : T.programKey? i0 = some Pubkey.systemProgram
  sane : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.executable = true → x.owner ≠ Pubkey.systemProgram

variable (far : Runs T i0)
include far

omit far in
@[inv] theorem lamports_on (i l : Nat) : Inv (On T i0) (lift fun t ins => t.setLamports ins i l) := lift_on fun _ _ h e => ⟨h.1.setLamports e, (keysL e).trans h.2⟩
@[inv] theorem owner_on (i : Nat) (o : Pubkey) : Inv (On T i0) (lift fun t ins => t.setOwner ins i o) := lift_on fun _ _ h e => ⟨h.1.setOwner far.sys far.sane h.2 e, (keysO e).trans h.2⟩
omit far in
@[inv] theorem length_on (i n : Nat) : Inv (On T i0) (lift fun t ins => t.setDataLength ins i n) := lift_on fun _ _ h e => ⟨h.1.setDataLength e, (keysD e).trans h.2⟩
omit far in
@[inv] theorem write_on (i o : Nat) (d : ByteArray) : Inv (On T i0) (lift fun t ins => t.writeDataAt ins i o d) := lift_on fun _ _ h e => ⟨h.1.writeDataAt e, (keysW e).trans h.2⟩
omit far in
@[inv] theorem same_on (i : Nat) : Inv (On T i0) (lift fun t ins => (t.canDataBeChanged ins i).map fun _ => t) := lift_on fun t t' h e => by
  cases c : t.canDataBeChanged i0 i with
  | error x => simp [c, Except.map] at e
  | ok u => simp only [c, Except.map, Except.ok.injEq] at e; subst e; exact h

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(derive_inv_for (On T i0) on $f)
  return ⟨Lean.mkNullNode cmds⟩

omit far in
still txn, instr, custom, keyAt, acctAt, requireAccts, isSigner, anySigned, createWithSeed, verifySeedAddress, requireKey, requireRecentBlockhashes, requireRent, decodeNonce
omit far in
still setLamports, checkedAdd, checkedSub, transferVerified, transfer, allocate
still assign, allocateAndAssign, createAccount
omit far in
still setNonceState, advanceNonce, withdrawNonce, initializeNonce, authorizeNonce, upgradeNonce
derive_inv_for (On T i0) on execute
end FirmSystem

/-- **What an instruction of the System program leaves**, when it went through. -/
theorem system_firm {senv : System.Env} {d : ByteArray} {T : TxnCtx} {i0 : InstrInfo} (far : FirmSystem.Runs T i0) {s' : TxnCtx × InstrInfo} {r : Except InstrError Unit} (h : (System.execute senv d).run.run (T, i0) = (r, s')) : Firm T s'.1 :=
  ((FirmSystem.execute_on far senv d).keep_of_eq h ⟨⟨.refl T, rfl⟩, rfl⟩).1.1

/-- The System program takes lamports from its own accounts alone. -/
theorem transfer_owner {T : TxnCtx} {I : InstrInfo} {n i j : Nat} {u : Unit} {s' : TxnCtx × InstrInfo} (sys : T.programKey? I = some Pubkey.systemProgram) (n0 : n ≠ 0) (h : (System.transfer n i j).run.run (T, I) = (.ok u, s')) :
    ∃ x, T.accounts[idxOf I i]? = some x ∧ x.owner = Pubkey.systemProgram := by
  unfold System.transfer at h
  obtain ⟨b, s1, h1, h⟩ := sys_bind h
  obtain rfl := sys_signer h1
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  unfold System.transferVerified at h
  obtain ⟨x, s1, h1, h⟩ := sys_bind h
  obtain ⟨rfl, hi, hx⟩ := sys_acct h1
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  obtain ⟨le, h⟩ := sys_if h fun k => sys_fail k
  obtain ⟨_, s1, h1, -⟩ := sys_bind h
  unfold System.checkedSub at h1
  obtain ⟨y, s2, h2, h1⟩ := sys_bind h1
  obtain ⟨rfl, -, hy⟩ := sys_acct h2
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  obtain ⟨-, h1⟩ := sys_if h1 fun k => by cases k
  obtain ⟨U1, e1, -⟩ := sys_lift h1
  refine ⟨x, hx, ?_⟩
  unfold TxnCtx.setLamports at e1
  cases ha : T.instrAcct? I i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e1
  | some p =>
    have hp := (instrAcct_named (show T.instrAcct? I i = some (p.1, p.2) from ha)).2.2
    rw [hx] at hp
    have px : p.2 = x := (Option.some.inj hp).symm
    simp only [ha, px] at e1
    split at e1
    · cases e1
    rename_i own
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_and, Bool.not_eq_false] at own
    have own : T.isOwnedByCurrentProgram I i = true := by
      cases k : T.isOwnedByCurrentProgram I i with
      | true => rfl
      | false => exact absurd (show x.lamports - n < x.lamports by omega) (own k)
    unfold TxnCtx.isOwnedByCurrentProgram at own
    rw [ha, sys] at own
    simpa [px] using own

/-- And so does an invocation of it, from the table that it is given. -/
theorem system_left {n : Nat} {env : ExecEnv} {U : TxnCtx} {callee : InstrInfo} {cu : Nat} (prog : U.programKey? callee = some Pubkey.systemProgram) (native : SystemNative U)
    (sane : ∀ (k : Nat) (x : Account), U.accounts[k]? = some x → x.executable = true → x.owner ≠ Pubkey.systemProgram) (ok : (executeInstrN n env U callee cu).result = .ok ()) : Firm U (executeInstrN n env U callee cu).txn := by
  obtain ⟨senv, T₁, s', run, acc, first, keys, -⟩ := system_ran prog native ok
  refine (first.trans (system_firm ⟨?_, fun k y hy ex => ?_⟩ run)).frame acc
  · unfold TxnCtx.programKey? at prog ⊢; rw [keys]; exact prog
  · have b : k < U.accounts.size := by rw [← first.size]; exact (Array.getElem?_eq_some_iff.1 hy).1
    obtain ⟨a1, a2⟩ := first.each k _ y (Array.getElem?_eq_getElem b) hy
    rw [a2 (a1.symm.trans ex)]
    exact sane k _ (Array.getElem?_eq_getElem b) (a1.symm.trans ex)

#assert_std_axioms system_firm system_left transfer_owner
end SolanaLift.Ran
