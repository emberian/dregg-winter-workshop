-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Jaune
import Dsig.Tactics.StdAxioms

/-!
# Two invariants of Ethereum's state between block operations

`NoEmpty st`: no account present in Jaune's state map is empty (EIP-161: nonce 0, balance 0,
no code). Under it `AccountExists st a ↔ ¬ (st.get a).isEmpty`, which the account's words
determine, and an empty account holds no storage (it is absent, so `st.get a = .nil`).

`StorInv X st`: an account outside the public exception set `X` with nonce 0 and no code holds
no storage. EIP-7610 lists the mainnet accounts for which it is false; a creation at an address
outside `X` therefore clears nothing (`World.createSetUp`).

This module holds the definitions and their behaviour under Jaune's account writers
(`State.writeAccount` and the writers built on it). `StateInvFrame` carries them through a
frame, `StateInvBody` through `Body.step`.

`Mono w w'`: no account loses a nonzero nonce or nonempty code from `w` to `w'`. Every write a
frame makes is monotone in this sense; a frame's storage writes go to its recipient, which runs
code, so the recipient is `Live` (nonce or code) and stays so.
-/

namespace Dreggference.Evm.StateInv

open Jaune

/-- EIP-161: no account present in the state map is empty. -/
def NoEmpty (st : State) : Prop := ∀ a (acc : Account), st[a]? = some acc → ¬ acc.isEmpty

/-- An account with a nonce or code: the accounts a frame can run code at and write storage of. -/
def Live (st : State) (a : Address) : Prop := (st.get a).nonce ≠ 0 ∨ (st.get a).code.size ≠ 0

/-- No account outside `X` with nonce 0 and no code holds storage (EIP-7610 names the mainnet
accounts in `X`). -/
def StorInv (X : Address → Prop) (st : State) : Prop :=
  ∀ a, ¬ X a → (st.get a).nonce = 0 → (st.get a).code.size = 0 → (st.get a).storage = .empty

/-- No account loses a nonzero nonce or nonempty code from `st` to `st'`. -/
def Mono (st st' : State) : Prop :=
  ∀ a, ((st.get a).nonce ≠ 0 → (st'.get a).nonce ≠ 0) ∧
    ((st.get a).code.size ≠ 0 → (st'.get a).code.size ≠ 0)

theorem Mono.refl (st : State) : Mono st st := fun _ => ⟨id, id⟩

theorem Mono.trans {a b c : State} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  fun x => ⟨fun h => (h2 x).1 ((h1 x).1 h), fun h => (h2 x).2 ((h1 x).2 h)⟩

theorem Mono.live {a b : State} (h : Mono a b) {x : Address} (hl : Live a x) : Live b x :=
  hl.imp (h x).1 (h x).2

/-- The two invariants, with the monotone part read from `w0`. -/
def Inv (X : Address → Prop) (w0 st : State) : Prop := NoEmpty st ∧ StorInv X st ∧ Mono w0 st

theorem Inv.base {X : Address → Prop} {st : State} (h1 : NoEmpty st) (h2 : StorInv X st) :
    Inv X st st := ⟨h1, h2, Mono.refl st⟩

theorem Inv.rebase {X : Address → Prop} {w0 w1 st : State} (h : Inv X w1 st) (hm : Mono w0 w1) :
    Inv X w0 st := ⟨h.1, h.2.1, hm.trans h.2.2⟩

theorem get_congr {w w' : State} {b : Address} (h : w'[b]? = w[b]?) : w'.get b = w.get b := by
  rw [State.get_eq_getD, State.get_eq_getD, h]

theorem get_of_none {w : State} {a : Address} (h : w[a]? = none) : w.get a = .nil := by
  rw [State.get_eq_getD, h]; rfl

theorem get_of_some {w : State} {a : Address} {acc : Account} (h : w[a]? = some acc) :
    w.get a = acc := by
  rw [State.get_eq_getD, h]; rfl

/-- A live account is present. -/
theorem Live.present {w : State} {a : Address} (h : Live w a) : ∃ acc, w[a]? = some acc := by
  cases hw : w[a]? with
  | none =>
    rw [Live, get_of_none hw] at h
    exact absurd h (by simp [Account.nil])
  | some acc => exact ⟨acc, rfl⟩

/-- Under `NoEmpty`, a present account is not empty. -/
theorem NoEmpty.get {w : State} (h : NoEmpty w) {a : Address} {acc : Account} (ha : w[a]? = some acc) :
    ¬ (w.get a).isEmpty := by
  rw [get_of_some ha]; exact h a acc ha

/-- Under `NoEmpty`, existence is nonemptiness, which an account's words determine. -/
theorem NoEmpty.exists_iff {w : State} (h : NoEmpty w) (a : Address) :
    AccountExists w a ↔ ¬ (w.get a).isEmpty := by
  constructor
  · intro he
    obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.mp he
    exact h.get ha
  · intro hne
    cases hw : w[a]? with
    | none =>
      rw [get_of_none hw] at hne
      exact absurd (by decide) hne
    | some acc => simp [AccountExists, hw]

/-- Under `NoEmpty`, an empty account holds no storage. -/
theorem NoEmpty.storage_of_empty {w : State} (h : NoEmpty w) {a : Address}
    (he : (w.get a).isEmpty) : w.get a = .nil := by
  cases hw : w[a]? with
  | none => exact get_of_none hw
  | some acc => exact absurd he (h.get hw)

/-- A state that differs from `w` at `a` only keeps the invariants when `a` does. -/
theorem inv_point {X : Address → Prop} {w0 w w' : State} (a : Address) (h : Inv X w0 w)
    (hother : ∀ b, b ≠ a → w'[b]? = w[b]?)
    (hne : ∀ acc, w'[a]? = some acc → ¬ acc.isEmpty)
    (hst : ¬ X a → (w'.get a).nonce = 0 → (w'.get a).code.size = 0 → (w'.get a).storage = .empty)
    (hmono : ((w.get a).nonce ≠ 0 → (w'.get a).nonce ≠ 0) ∧
      ((w.get a).code.size ≠ 0 → (w'.get a).code.size ≠ 0)) :
    Inv X w0 w' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro b acc hb
    by_cases hba : b = a
    · subst hba; exact hne acc hb
    · rw [hother b hba] at hb; exact h1 b acc hb
  · intro b hx
    by_cases hba : b = a
    · subst hba; exact hst hx
    · rw [get_congr (hother b hba)]; exact h2 b hx
  · intro b
    by_cases hba : b = a
    · subst hba; exact ⟨fun h => hmono.1 ((h3 b).1 h), fun h => hmono.2 ((h3 b).2 h)⟩
    · rw [get_congr (hother b hba)]; exact h3 b

theorem getElem?_writeAccount_ne (w : State) (rule : EmptyRule) {a b : Address} (h : b ≠ a)
    (f : Account → Account) : (w.writeAccount rule a f)[b]? = w[b]? := by
  unfold State.writeAccount
  split <;> simp [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq,
    Ne.symm h]

theorem getElem?_writeAccount_self (w : State) (rule : EmptyRule) (a : Address)
    (f : Account → Account) : (w.writeAccount rule a f)[a]? =
      if (match rule with
          | .erase => decide (f (w.get a)).isEmpty
          | .keep => false
          | .eraseNil => decide (f (w.get a) = .nil)
          | .keepIfPresent => !(w[a]?).isSome && decide (f (w.get a) = .nil)) = true
      then none else some (f (w.get a)) := by
  unfold State.writeAccount
  split <;> simp [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]

theorem nil_isEmpty : Account.nil.isEmpty := by decide

/-- A write under the erasing rule keeps the invariants when the written account keeps a nonzero
nonce and nonempty code, and has storage only if it has a nonce or code (or is in `X`). -/
theorem inv_writeErase {X : Address → Prop} {w0 w : State} (a : Address) (f : Account → Account)
    (h : Inv X w0 w)
    (hmono : ((w.get a).nonce ≠ 0 → (f (w.get a)).nonce ≠ 0) ∧
      ((w.get a).code.size ≠ 0 → (f (w.get a)).code.size ≠ 0))
    (hst : ¬ X a → (f (w.get a)).nonce = 0 → (f (w.get a)).code.size = 0 →
      (f (w.get a)).storage = .empty) :
    Inv X w0 (w.writeAccount .erase a f) := by
  have hs := getElem?_writeAccount_self w .erase a f
  dsimp only at hs
  apply inv_point a h (fun b hb => getElem?_writeAccount_ne w _ hb f)
  · intro acc hacc
    rw [hs] at hacc
    split at hacc
    · cases hacc
    · cases hacc; simpa using (by assumption)
  · rw [get_congr (w := State.writeAccount w .erase a f) rfl]
    by_cases he : (f (w.get a)).isEmpty
    · rw [get_of_none (by rw [hs]; simp [he])]; intros; rfl
    · rw [get_of_some (by rw [hs]; simp [he])]; exact hst
  · by_cases he : (f (w.get a)).isEmpty
    · rw [get_of_none (by rw [hs]; simp [he])]
      obtain ⟨hc, hn, _⟩ := he
      exact ⟨fun h1 => absurd hn (hmono.1 h1), fun h1 => absurd hc (hmono.2 h1)⟩
    · rw [get_of_some (by rw [hs]; simp [he])]; exact hmono

theorem inv_setBalance {X : Address → Prop} {w0 w : State} (h : Inv X w0 w) (a : Address)
    (v : U256) : Inv X w0 (w.setBalance a v) :=
  inv_writeErase a _ h ⟨id, id⟩ (fun hx => h.2.1 a hx)

theorem inv_addBalance {X : Address → Prop} {w0 w : State} (h : Inv X w0 w) (a : Address)
    (v : U256) : Inv X w0 (w.addBalance a v) := inv_setBalance h a _

theorem inv_subtractBalance {X : Address → Prop} {w0 w w' : State} (h : Inv X w0 w) {a : Address}
    {v : U256} (hw : w.subtractBalance a v = some w') : Inv X w0 w' := by
  unfold State.subtractBalance at hw
  split at hw
  · cases hw
  · cases hw; exact inv_setBalance h a _

/-- A nonce increment below the largest nonce. -/
theorem inv_incrementNonce {X : Address → Prop} {w0 w : State} (h : Inv X w0 w) (a : Address)
    (hmax : (w.get a).nonce ≠ UInt64.max) : Inv X w0 (w.incrementNonce a) := by
  have hn : (w.get a).nonce + 1 ≠ 0 := by
    intro h0
    apply hmax
    have := congrArg (· - 1) h0
    simpa using this
  exact inv_writeErase a _ h ⟨fun _ => hn, id⟩ (fun _ h0 => absurd h0 hn)

/-- A storage write to a live account. -/
theorem inv_setStorageValue {X : Address → Prop} {w0 w : State} (h : Inv X w0 w) {a : Address}
    (hl : Live w a) (k v : U256) : Inv X w0 (w.setStorageValue a k v) := by
  obtain ⟨acc, ha⟩ := hl.present
  have hs := getElem?_writeAccount_self w .keepIfPresent a
    (fun ac => {ac with storage := ac.storage.set k v})
  simp only [ha, Option.isSome_some, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at hs
  have hget : (w.setStorageValue a k v).get a =
      {w.get a with storage := (w.get a).storage.set k v} := get_of_some hs
  apply inv_point a h (fun b hb => getElem?_writeAccount_ne w _ hb _)
  · intro acc' hacc
    rw [State.setStorageValue, hs] at hacc
    cases hacc
    exact h.1.get ha
  · intro _ hn hc
    rw [hget] at hn hc
    exact absurd hl (by simp [Live, hn, hc])
  · rw [hget]; exact ⟨id, id⟩

/-- Clearing an account's storage. -/
theorem inv_setStorage_empty {X : Address → Prop} {w0 w : State} (h : Inv X w0 w) (a : Address) :
    Inv X w0 (w.setStorage a .empty) := by
  have hs := getElem?_writeAccount_self w .keepIfPresent a (fun ac => {ac with storage := .empty})
  apply inv_point a h (fun b hb => getElem?_writeAccount_ne w _ hb _)
  · intro acc hacc
    rw [State.setStorage, hs] at hacc
    split at hacc
    · cases hacc
    · cases hacc
      rename_i hk
      cases hw : w[a]? with
      | none =>
        rw [get_of_none hw]
        simp [hw] at hk
        exact absurd rfl hk
      | some acc => exact h.1.get hw
  · intro _ _ _
    cases hw : (w.setStorage a .empty)[a]? with
    | none => rw [get_of_none hw]; rfl
    | some acc =>
      rw [get_of_some hw]
      rw [State.setStorage, hs] at hw
      split at hw
      · cases hw
      · cases hw; rfl
  · cases hw : (w.setStorage a .empty)[a]? with
    | none =>
      rw [get_of_none hw]
      rw [State.setStorage, hs] at hw
      split at hw
      · rename_i hk
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, decide_eq_true_eq] at hk
        rw [get_of_none hk.1]; exact ⟨id, id⟩
      · cases hw
    | some acc =>
      rw [get_of_some hw]
      rw [State.setStorage, hs] at hw
      split at hw
      · cases hw
      · cases hw; exact ⟨id, id⟩

theorem inv_destroyAccount_ne {X : Address → Prop} {st : State} (h1 : NoEmpty st)
    (h2 : StorInv X st) (a : Address) :
    NoEmpty (destroyAccount st a) ∧ StorInv X (destroyAccount st a) := by
  have hother : ∀ b, b ≠ a → (destroyAccount st a)[b]? = st[b]? := by
    intro b hb; simp [destroyAccount, State.getElem?_erase, Ne.symm hb]
  have hself : (destroyAccount st a)[a]? = none := by simp [destroyAccount, State.getElem?_erase]
  refine ⟨?_, ?_⟩
  · intro b acc hb
    by_cases hba : b = a
    · subst hba; rw [hself] at hb; cases hb
    · rw [hother b hba] at hb; exact h1 b acc hb
  · intro b hx
    by_cases hba : b = a
    · subst hba; rw [get_of_none hself]; intros; rfl
    · rw [get_congr (hother b hba)]; exact h2 b hx

end Dreggference.Evm.StateInv
