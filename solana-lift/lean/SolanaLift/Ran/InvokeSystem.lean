-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Firm
import SolanaLift.Ran.InvokeGiven
import Svm.Proof.Codec
import Svm.Proof.Exec.Context
import Svm.Proof.Exec.Executor

/-!
# What the System program leaves in the table

`Svm.System.execute` for the three instructions that the vault's program invokes, read backwards: what is so of the accounts before and after when it goes through. `system_outcome`: an invocation of the System program that comes back is a
run of `Svm.System.execute` on the accounts that the program was given.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-! ## The instruction's bytes -/

section
open Bincode Codec

theorem short_extract {d : ByteArray} (h : d.size ≤ 1232) : d.extract 0 txnMtuV0 = d := by
  apply Cpi.ba_ext
  · rw [ByteArray.size_extract]; show min 1232 d.size - 0 = _; omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    rw [Cpi.get_extract _ _ _ _ (by omega), Nat.zero_add]

theorem uint_there {d : ByteArray} {p n : Nat} (h : p + n ≤ d.size) : ({ b := d, pos := p } : Rd).uint n = some (loadLE d p n, { b := d, pos := p + n }) := by
  unfold Rd.uint; rw [ite_eq_right (by dsimp only; omega)]

theorem key_there {d : ByteArray} {p : Nat} (h : p + 32 ≤ d.size) : ∃ k : Pubkey, Rd.key { b := d, pos := p } = some (k, { b := d, pos := p + 32 }) ∧ k.bytes = d.extract p (p + 32) := by
  have sz : (d.extract p (p + 32)).size = 32 := by rw [ByteArray.size_extract]; omega
  refine ⟨⟨d.extract p (p + 32), sz⟩, ?_, rfl⟩
  have h := key_dec d p
  rw [ite_eq_right (by omega)] at h
  refine (show Rd.key { b := d, pos := p } = _ from h).trans ?_
  unfold Pubkey.ofBytes?
  rw [dif_pos sz]; rfl

/-- Straight through the decoder. -/
macro "decode_by " "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [show ∀ r : Rd, u32.dec r = Rd.u32 r from fun _ => rfl, show ∀ r : Rd, u64.dec r = Rd.u64 r from fun _ => rfl, show ∀ r : Rd, key.dec r = Rd.key r from fun _ => rfl, prod_dec, List.find?, Nat.reduceBEq, $ts,*, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]))

theorem decode_transfer {d : ByteArray} (sz : d.size = 12) (t : loadLE d 0 4 = 2) : System.decode d = some (.transfer (loadLE d 4 8)) := by
  simp only [System.decode, Codec.decode, System.Instruction.codec, variants_dec]
  rw [short_extract (by omega)]
  have h1 : Rd.u32 { b := d } = some (2, { b := d, pos := 4 }) := by rw [← t]; exact uint_there (by omega)
  have h2 : Rd.u64 { b := d, pos := 4 } = some (loadLE d 4 8, { b := d, pos := 12 }) := uint_there (by omega)
  decode_by [h1, h2]

theorem decode_assign {d : ByteArray} (sz : d.size = 36) (t : loadLE d 0 4 = 1) : ∃ k, System.decode d = some (.assign k) := by
  simp only [System.decode, Codec.decode, System.Instruction.codec, variants_dec]
  rw [short_extract (by omega)]
  have h1 : Rd.u32 { b := d } = some (1, { b := d, pos := 4 }) := by rw [← t]; exact uint_there (by omega)
  obtain ⟨k, h2, -⟩ := key_there (d := d) (p := 4) (by omega)
  exact ⟨k, by decode_by [h1, h2]⟩

theorem decode_create {d : ByteArray} (sz : d.size = 52) (t : loadLE d 0 4 = 13) : ∃ k, System.decode d = some (.createAccountAllowPrefund (loadLE d 4 8) (loadLE d 12 8) k) ∧ k.bytes = d.extract 20 52 := by
  simp only [System.decode, Codec.decode, System.Instruction.codec, variants_dec]
  rw [short_extract (by omega)]
  have h1 : Rd.u32 { b := d } = some (13, { b := d, pos := 4 }) := by rw [← t]; exact uint_there (by omega)
  have h2 : Rd.u64 { b := d, pos := 4 } = some (loadLE d 4 8, { b := d, pos := 12 }) := uint_there (by omega)
  have h3 : Rd.u64 { b := d, pos := 12 } = some (loadLE d 12 8, { b := d, pos := 20 }) := uint_there (by omega)
  obtain ⟨k, h4, e⟩ := key_there (d := d) (p := 20) (by omega)
  exact ⟨k, by decode_by [h1, h2, h3, h4], e⟩
end

/-! ## Its steps, read backwards -/

section
variable {I : InstrInfo} {T : TxnCtx} {s' : TxnCtx × InstrInfo} {α β : Type}

theorem sys_bind {m : System.M α} {f : α → System.M β} {b : β} (h : (m >>= f).run.run (T, I) = (.ok b, s')) : ∃ a s₁, m.run.run (T, I) = (.ok a, s₁) ∧ (f a).run.run s₁ = (.ok b, s') := by
  rw [Twin.run_bind] at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

theorem sys_lift {F : TxnCtx → InstrInfo → Except InstrError TxnCtx} {u : Unit} (h : (System.lift F).run.run (T, I) = (.ok u, s')) : ∃ U, F T I = .ok U ∧ s' = (U, I) := by
  have r : (System.lift F).run.run (T, I) = match F T I with | .ok U => (.ok (), (U, I)) | .error x => (.error x, (T, I)) := by
    unfold System.lift
    rw [Twin.run_bind, Twin.run_txn]
    dsimp only
    rw [Twin.run_bind, Twin.run_instr]
    dsimp only
    cases F T I <;> rfl
  rw [r] at h
  cases hf : F T I with
  | error x => rw [hf] at h; cases h
  | ok U => rw [hf] at h; cases h; exact ⟨U, rfl, rfl⟩

theorem sys_acct {i : Nat} {a : Account} (h : (System.acctAt i).run.run (T, I) = (.ok a, s')) : s' = (T, I) ∧ i < I.accounts.size ∧ T.accounts[idxOf I i]? = some a := by
  unfold System.acctAt at h
  rw [Twin.run_bind, Twin.run_txn] at h
  dsimp only at h
  rw [Twin.run_bind, Twin.run_instr] at h
  dsimp only at h
  cases hi : T.instrAcct? I i with
  | none => rw [hi] at h; cases h
  | some p =>
    obtain ⟨k, x⟩ := p
    rw [hi] at h
    cases h
    obtain ⟨h1, -, h2⟩ := instrAcct_named hi
    exact ⟨rfl, h1, h2⟩

theorem sys_fail {e : InstrError} {f : α → System.M β} {b : β} (h : ((MonadExcept.throw e : System.M α) >>= f).run.run (T, I) = (.ok b, s')) : False := by cases h

/-- What goes on did not fail at a test. -/
theorem sys_if {c : Prop} [Decidable c] {x y : System.M β} {b : β} (h : (if c then x else y).run.run (T, I) = (.ok b, s')) (dead : x.run.run (T, I) = (.ok b, s') → False) : ¬ c ∧ y.run.run (T, I) = (.ok b, s') := by
  split at h
  · exact (dead h).elim
  · exact ⟨‹_›, h⟩

/-- A step that only looks. -/
theorem sys_require {n : Nat} {u : Unit} (h : (System.requireAccts n).run.run (T, I) = (.ok u, s')) : s' = (T, I) := by
  unfold System.requireAccts at h
  rw [Twin.run_bind, Twin.run_instr] at h
  dsimp only at h
  split at h <;> cases h
  rfl
theorem sys_signer {i : Nat} {b : Bool} (h : (System.isSigner i).run.run (T, I) = (.ok b, s')) : s' = (T, I) := by
  unfold System.isSigner at h
  rw [Twin.run_bind, Twin.run_instr] at h
  dsimp only at h
  split at h <;> cases h
  rfl
theorem sys_key {i : Nat} {k : Pubkey} (h : (System.keyAt i).run.run (T, I) = (.ok k, s')) : s' = (T, I) := by
  unfold System.keyAt at h
  rw [Twin.run_bind, Twin.run_instr] at h
  dsimp only at h
  split at h
  · rw [Twin.run_bind, Twin.run_txn] at h
    dsimp only at h
    split at h <;> cases h
    rfl
  · cases h
theorem sys_any {k : Pubkey} {b : Bool} (h : (System.anySigned k).run.run (T, I) = (.ok b, s')) : s' = (T, I) := by cases h; rfl

/-- **`n` lamports go from account `i` to account `j`.** -/
theorem sys_transfer {n i j : Nat} {u : Unit} (ne : idxOf I i ≠ idxOf I j) (h : (System.transfer n i j).run.run (T, I) = (.ok u, s')) :
    ∃ U x y, s' = (U, I) ∧ T.accounts[idxOf I i]? = some x ∧ T.accounts[idxOf I j]? = some y ∧ x.data.size = 0 ∧ n ≤ x.lamports ∧ y.lamports + n < 2 ^ 64 ∧
      But (fun k => k = idxOf I i ∨ k = idxOf I j) T U ∧ U.accounts[idxOf I i]? = some { x with lamports := x.lamports - n } ∧ U.accounts[idxOf I j]? = some { y with lamports := y.lamports + n } := by
  unfold System.transfer at h
  obtain ⟨b, s1, h1, h⟩ := sys_bind h
  obtain rfl := sys_signer h1
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  unfold System.transferVerified at h
  obtain ⟨x, s1, h1, h⟩ := sys_bind h
  obtain ⟨rfl, hi, hx⟩ := sys_acct h1
  obtain ⟨d0, h⟩ := sys_if h fun k => by cases k
  obtain ⟨le, h⟩ := sys_if h fun k => by cases k
  obtain ⟨_, s1, h1, h⟩ := sys_bind h
  unfold System.checkedSub at h1
  obtain ⟨x', s2, h2, h1⟩ := sys_bind h1
  obtain ⟨rfl, -, hx'⟩ := sys_acct h2
  rw [hx] at hx'; cases hx'
  obtain ⟨-, h1⟩ := sys_if h1 fun k => by cases k
  obtain ⟨U1, e1, rfl⟩ := sys_lift h1
  obtain ⟨b1, a1⟩ := set_lamports hi hx e1
  unfold System.checkedAdd at h
  obtain ⟨y, s2, h2, h⟩ := sys_bind h
  obtain ⟨rfl, hj, hy⟩ := sys_acct h2
  obtain ⟨ov, h⟩ := sys_if h fun k => by cases k
  obtain ⟨U2, e2, rfl⟩ := sys_lift h
  obtain ⟨b2, a2⟩ := set_lamports hj hy e2
  refine ⟨U2, x, y, rfl, hx, by rw [← b1.rest _ ne.symm]; exact hy, by omega, by omega, by omega, (b1.mono fun _ h => .inl h).trans (b2.mono fun _ h => .inr h), by rw [b2.rest _ ne]; exact a1, a2⟩

/-- **Account `i` gets its length and its owner.** -/
theorem sys_allocate {i n : Nat} {o k : Pubkey} {u : Unit} (h : (System.allocateAndAssign i n o k).run.run (T, I) = (.ok u, s')) :
    ∃ U x, s' = (U, I) ∧ T.accounts[idxOf I i]? = some x ∧ x.data.size = 0 ∧ But (· = idxOf I i) T U ∧ U.accounts[idxOf I i]? = some { x with data := Bytes.zeros n, owner := o } := by
  unfold System.allocateAndAssign at h
  obtain ⟨_, s1, h1, h⟩ := sys_bind h
  unfold System.allocate at h1
  obtain ⟨b, s2, h2, h1⟩ := sys_bind h1
  obtain rfl := sys_any h2
  obtain ⟨-, h1⟩ := sys_if h1 fun k => by cases k
  obtain ⟨x, s2, h2, h1⟩ := sys_bind h1
  obtain ⟨rfl, hi, hx⟩ := sys_acct h2
  obtain ⟨c1, h1⟩ := sys_if h1 fun k => by cases k
  obtain ⟨-, h1⟩ := sys_if h1 fun k => by cases k
  obtain ⟨U1, e1, rfl⟩ := sys_lift h1
  have d0 : x.data.size = 0 := by simp at c1; rw [c1.1]; rfl
  -- The data.
  have len : But (· = idxOf I i) T U1 ∧ U1.accounts[idxOf I i]? = some { x with data := Bytes.zeros n } := by
    have ia : T.instrAcct? I i = some (idxOf I i, x) := by rw [instrAcct_eq hi, hx]; rfl
    unfold TxnCtx.setDataLength at e1
    cases hc : T.canDataBeResized I i n with
    | error e => rw [hc] at e1; cases e1
    | ok u =>
      rw [hc] at e1
      simp only [Bind.bind, Except.bind, ia, Pure.pure, Except.pure] at e1
      have empty : ∀ z : ByteArray, z.size = 0 → z = ByteArray.empty := fun z hz => Cpi.ba_ext (by simp [hz]) fun k hk => by omega
      split at e1
      · rename_i c
        cases e1
        refine ⟨.refl _ _, ?_⟩
        rw [hx, ← c, d0]
        have : x.data = Bytes.zeros 0 := (empty _ d0).trans (empty _ (Path.zeros_size _)).symm
        rw [← this]
      · cases e1
        refine ⟨but_set _ _, (set_get (T := { T with resizeDelta := T.resizeDelta + ((n : Int) - x.data.size) }) hx _).trans ((ite_eq_left rfl).trans ?_)⟩
        have : x.data.extract 0 n ++ Bytes.zeros (n - x.data.size) = Bytes.zeros n := by
          have e0 : (x.data.extract 0 n).size = 0 := by rw [ByteArray.size_extract]; omega
          refine Cpi.ba_ext (by rw [ByteArray.size_append, Path.zeros_size, Path.zeros_size, e0]; omega) fun i hi => ?_
          rw [ByteArray.size_append] at hi
          rw [Cpi.get_append _ _ _ hi, ite_eq_right (by omega), Cpi.get_zeros, Cpi.get_zeros]
        rw [this]
  obtain ⟨b1, a1⟩ := len
  -- The owner.
  unfold System.assign at h
  obtain ⟨y, s2, h2, h⟩ := sys_bind h
  obtain ⟨rfl, -, hy⟩ := sys_acct h2
  rw [a1] at hy; cases hy
  split at h
  · rename_i c
    cases h
    refine ⟨U1, x, rfl, hx, d0, b1, ?_⟩
    rw [a1, ← c]
  obtain ⟨b, s2, h2, h⟩ := sys_bind h
  obtain rfl := sys_any h2
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  obtain ⟨U2, e2, rfl⟩ := sys_lift h
  obtain ⟨b2, a2⟩ := set_owner hi a1 e2
  exact ⟨U2, x, rfl, hx, d0, b1.trans b2, a2⟩

theorem run_transfer {senv : System.Env} {d : ByteArray} {u : Unit} (sz : d.size = 12) (t : loadLE d 0 4 = 2) (h : (System.execute senv d).run.run (T, I) = (.ok u, s')) : (System.transfer (loadLE d 4 8) 0 1).run.run (T, I) = (.ok u, s') := by
  unfold System.execute at h
  rw [decode_transfer sz t] at h
  dsimp only at h
  obtain ⟨_, s1, h1, h⟩ := sys_bind h
  obtain rfl := sys_require h1
  exact h

/-- **`Assign`** leaves the lamports and the data. -/
theorem run_assign {senv : System.Env} {d : ByteArray} {u : Unit} (sz : d.size = 36) (t : loadLE d 0 4 = 1) (h : (System.execute senv d).run.run (T, I) = (.ok u, s')) :
    ∃ U x y, s' = (U, I) ∧ T.accounts[idxOf I 0]? = some x ∧ But (· = idxOf I 0) T U ∧ U.accounts[idxOf I 0]? = some y ∧ y.lamports = x.lamports ∧ y.data = x.data := by
  obtain ⟨k, hd⟩ := decode_assign sz t
  unfold System.execute at h
  rw [hd] at h
  dsimp only at h
  obtain ⟨_, s1, h1, h⟩ := sys_bind h
  obtain rfl := sys_require h1
  obtain ⟨x, s1, h1, h⟩ := sys_bind h
  obtain ⟨rfl, hi, hx⟩ := sys_acct h1
  obtain ⟨_, s1, h1, h⟩ := sys_bind h
  obtain rfl := sys_key h1
  unfold System.assign at h
  obtain ⟨y, s2, h2, h⟩ := sys_bind h
  obtain ⟨rfl, -, hy⟩ := sys_acct h2
  split at h
  · cases h; exact ⟨T, x, x, rfl, hx, .refl _ _, hx, rfl, rfl⟩
  obtain ⟨b, s2, h2, h⟩ := sys_bind h
  obtain rfl := sys_any h2
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  obtain ⟨U2, e2, rfl⟩ := sys_lift h
  obtain ⟨b2, a2⟩ := set_owner hi hx e2
  exact ⟨U2, x, _, rfl, hx, b2, a2, rfl, rfl⟩

/-- **`CreateAccountAllowPrefund`**: the account in place 0 gets its length and its owner, and then what is asked for it from the account in place 1. -/
theorem run_create {senv : System.Env} {d : ByteArray} {u : Unit} (sz : d.size = 52) (t : loadLE d 0 4 = 13) (h : (System.execute senv d).run.run (T, I) = (.ok u, s')) :
    ∃ U x k, T.accounts[idxOf I 0]? = some x ∧ x.data.size = 0 ∧ k.bytes = d.extract 20 52 ∧ But (· = idxOf I 0) T U ∧ U.accounts[idxOf I 0]? = some { x with data := Bytes.zeros (loadLE d 12 8), owner := k } ∧
      ((loadLE d 4 8 = 0 ∧ s' = (U, I)) ∨ (0 < loadLE d 4 8 ∧ 2 ≤ I.accounts.size ∧ (System.transfer (loadLE d 4 8) 1 0).run.run (U, I) = (.ok u, s'))) := by
  obtain ⟨k, hd, hk⟩ := decode_create sz t
  unfold System.execute at h
  rw [hd] at h
  dsimp only at h
  obtain ⟨-, h⟩ := sys_if h fun k => by cases k
  -- Who pays.
  have tail : ∀ (f : Nat) {b' : Unit}, (System.keyAt 0 >>= fun to => System.acctAt 0 >>= fun _ => System.allocateAndAssign 0 (loadLE d 12 8) k to >>= fun _ => if loadLE d 4 8 > 0 then System.transfer (loadLE d 4 8) f 0 else Pure.pure ()).run.run (T, I) = (.ok b', s') →
      ∃ U x, T.accounts[idxOf I 0]? = some x ∧ x.data.size = 0 ∧ But (· = idxOf I 0) T U ∧ U.accounts[idxOf I 0]? = some { x with data := Bytes.zeros (loadLE d 12 8), owner := k } ∧
        (if loadLE d 4 8 > 0 then System.transfer (loadLE d 4 8) f 0 else Pure.pure ()).run.run (U, I) = (.ok b', s') := fun f b' h => by
    obtain ⟨_, s1, h1, h⟩ := sys_bind h
    obtain rfl := sys_key h1
    obtain ⟨_, s1, h1, h⟩ := sys_bind h
    obtain ⟨rfl, -, -⟩ := sys_acct h1
    obtain ⟨_, s1, h1, h⟩ := sys_bind h
    obtain ⟨U, x, rfl, hx, d0, bt, a1⟩ := sys_allocate h1
    exact ⟨U, x, hx, d0, bt, a1, h⟩
  by_cases pos : loadLE d 4 8 > 0
  · rw [ite_eq_left pos] at h
    obtain ⟨_, s1, h1, h⟩ := sys_bind h
    have two : 2 ≤ I.accounts.size := by
      unfold System.requireAccts at h1
      rw [Twin.run_bind, Twin.run_instr] at h1
      dsimp only at h1
      split at h1
      · cases h1
      · omega
    obtain rfl := sys_require h1
    obtain ⟨U, x, hx, d0, bt, a1, h⟩ := tail 1 h
    rw [ite_eq_left pos] at h
    exact ⟨U, x, k, hx, d0, hk, bt, a1, .inr ⟨pos, two, h⟩⟩
  · rw [ite_eq_right pos] at h
    obtain ⟨_, s1, h1, h⟩ := sys_bind h
    obtain rfl := sys_require h1
    obtain ⟨U, x, hx, d0, bt, a1, h⟩ := tail 0 h
    rw [ite_eq_right pos] at h
    cases h
    exact ⟨U, x, k, hx, d0, hk, bt, a1, .inl ⟨by omega, rfl⟩⟩
end

/-! ## The executor -/

/-- The mark on the account of the instructions changes no other. -/
theorem mark_else {T : TxnCtx} {n k : Nat} (h : T.keys[k]? ≠ some Pubkey.sysvarInstructions) : (T.markCurrentInstr n).accounts[k]? = T.accounts[k]? := by
  unfold TxnCtx.markCurrentInstr
  cases hk : T.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => rfl
  | some i =>
    dsimp only
    cases T.accounts[i]? with
    | none => rfl
    | some a =>
      dsimp only
      split
      · rfl
      · refine TxnCtx.setAccount_get_ne _ _ fun e => h ?_
        subst e
        obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hk
        rw [Array.getElem?_eq_getElem h1]; simpa using h2

/-- **An invocation of the System program that comes back** is a run of it on the accounts that it was given. -/
theorem system_entry {n : Nat} {env : ExecEnv} {U : TxnCtx} {callee : InstrInfo} {cu : Nat} (prog : U.programKey? callee = some Pubkey.systemProgram) (native : SystemNative U) (ok : (executeInstrN n env U callee cu).result = .ok ()) :
    ∃ (V : TxnCtx) (s' : TxnCtx × InstrInfo), U.push callee = .ok V ∧
      (System.execute { sysvars := env.sysvars, lastBlockhash := env.lastBlockhash, allowPrefund := env.features.active .create_account_allow_prefund } callee.data).run.run
          ({ V with returnData := {} }, callee) = (.ok (), s') ∧
      (executeInstrN n env U callee cu).txn.accounts = s'.1.accounts ∧
      ∀ k : Nat, U.keys[k]? ≠ some Pubkey.sysvarInstructions → V.accounts[k]? = U.accounts[k]? := by
  cases n with
  | zero =>
    unfold executeInstrN at ok
    split at ok <;> cases ok
  | succ n =>
  cases hp : U.push callee with
  | error e => rw [executeInstrN_push_error n env U callee cu hp] at ok; cases ok
  | ok V =>
  obtain ⟨h1, h2⟩ := executeInstrN_succ n env U V callee cu hp
  have ok := h2 ok
  rw [h1]
  have hV := TxnCtx.push_ok hp
  have ctx := TxnCtx.markCurrentInstr_context { U with stack := { instr := callee, startLamports := U.instrLamports callee } :: U.stack } U.currentIdx
  rw [← hV] at ctx
  have keysV : V.keys = U.keys := by rw [ctx]
  have accV : ∀ k : Nat, U.keys[k]? ≠ some Pubkey.sysvarInstructions → V.accounts[k]? = U.accounts[k]? := fun k h => by rw [hV]; exact mark_else (T := { U with stack := _ }) h
  have pk : V.programKey? callee = some Pubkey.systemProgram := by unfold TxnCtx.programKey? at prog ⊢; rw [keysV]; exact prog
  have pop : ∀ T : TxnCtx, T.pop.1.accounts = T.accounts := fun T => by unfold TxnCtx.pop; split <;> rfl
  rw [pop]
  unfold dispatch at ok ⊢
  cases ha : V.accounts[callee.programIdx]? with
  | none => rw [pk, ha] at ok; cases ok
  | some a =>
    have nat : a.owner = Pubkey.nativeLoader := by
      have pk' : U.keys[callee.programIdx]? = some Pubkey.systemProgram := prog
      rw [accV _ (by rw [pk']; exact fun h => system_ne_sysvarInstructions (Option.some.inj h))] at ha
      exact native _ _ pk' ha
    have p1 : precompiles.contains Pubkey.systemProgram = false := by decide
    have p2 : bpfLoaders.contains Pubkey.systemProgram = false := bpfLoaders_not_system
    have p3 : ¬ Pubkey.systemProgram = Pubkey.computeBudgetProgram := by decide
    simp only [pk, ha, p1, nat, p2, p3, ite_true, ite_false, Bool.false_eq_true] at ok ⊢
    cases hc : consumeCu cu System.computeUnits with
    | error c => rw [hc] at ok; cases ok
    | ok c =>
      rw [hc] at ok
      dsimp only at ok ⊢
      generalize ({ sysvars := env.sysvars, lastBlockhash := env.lastBlockhash, allowPrefund := env.features.active .create_account_allow_prefund } : System.Env) = senv at ok ⊢
      rcases hr : (System.execute senv callee.data).run.run ({ V with returnData := {} }, callee) with ⟨res, s'⟩
      rw [hr] at ok
      have ok : Completion.ofExcept res = .ok () := ok
      obtain rfl := Completion.ofExcept_ok.1 ok
      exact ⟨V, s', by first | exact hp | rfl, hr, rfl, accV⟩

/-- What the System program began with has what is executable as it was: the runtime noted in its account of the instructions which one runs, and nothing else. -/
theorem system_ran {n : Nat} {env : ExecEnv} {U : TxnCtx} {callee : InstrInfo} {cu : Nat} (prog : U.programKey? callee = some Pubkey.systemProgram) (native : SystemNative U) (ok : (executeInstrN n env U callee cu).result = .ok ()) :
    ∃ (senv : System.Env) (T₁ : TxnCtx) (s' : TxnCtx × InstrInfo), (System.execute senv callee.data).run.run (T₁, callee) = (.ok (), s') ∧ (executeInstrN n env U callee cu).txn.accounts = s'.1.accounts ∧
      Firm U T₁ ∧ T₁.keys = U.keys ∧ ∀ k : Nat, U.keys[k]? ≠ some Pubkey.sysvarInstructions → T₁.accounts[k]? = U.accounts[k]? := by
  obtain ⟨V, s', hp, h, eq, acc⟩ := system_entry prog native ok
  have hV := TxnCtx.push_ok hp
  have ctx := TxnCtx.markCurrentInstr_context { U with stack := { instr := callee, startLamports := U.instrLamports callee } :: U.stack } U.currentIdx
  rw [← hV] at ctx
  have firm : Firm U V := by
    have a : Firm U { U with stack := { instr := callee, startLamports := U.instrLamports callee } :: U.stack } := (Firm.refl U).frame rfl
    rw [hV]; exact a.mark U.currentIdx
  exact ⟨_, { V with returnData := {} }, s', h, eq, firm.frame rfl, by show V.keys = _; rw [ctx], acc⟩

/-- **An invocation of the System program that comes back** is a run of it on the accounts that it was given. -/
theorem system_outcome {n : Nat} {env : ExecEnv} {U : TxnCtx} {callee : InstrInfo} {cu : Nat} (prog : U.programKey? callee = some Pubkey.systemProgram) (native : SystemNative U) (ok : (executeInstrN n env U callee cu).result = .ok ()) :
    ∃ (senv : System.Env) (T₁ : TxnCtx) (s' : TxnCtx × InstrInfo), (System.execute senv callee.data).run.run (T₁, callee) = (.ok (), s') ∧ (executeInstrN n env U callee cu).txn.accounts = s'.1.accounts ∧
      ∀ k : Nat, U.keys[k]? ≠ some Pubkey.sysvarInstructions → T₁.accounts[k]? = U.accounts[k]? := by
  obtain ⟨V, s', _, h, eq, acc⟩ := system_entry prog native ok
  exact ⟨_, { V with returnData := {} }, s', h, eq, acc⟩

#assert_std_axioms sys_transfer run_transfer run_assign run_create system_entry system_ran system_outcome
end SolanaLift.Ran
