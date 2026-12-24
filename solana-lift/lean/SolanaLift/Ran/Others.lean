-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Proof.Exec.Txn
import SolanaLift.Layout.Transaction

/-!
# What the other programs do to a program's accounts

A transaction runs many programs. While `I` is not the one that runs, an account that it owns keeps its owner and its data and loses no lamports, and an account that becomes its has zeros for data (`Others`). While the System
program is not the one that runs, an account of the System program's stays that (`Quiet`). Both follow from the rules by which the specification lets a program store an account (`Svm.AllowedStore`), for whatever code runs.
Of the account of the instructions, which the runtime writes itself, nothing is said.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Layout

set_option autoImplicit false

/-- What becomes of one account while `I` does not run. -/
structure Between (I : Pubkey) (a a' : Account) : Prop where
  kept : a.owner = I → a'.owner = I ∧ a'.data = a.data ∧ a.lamports ≤ a'.lamports
  blank : a.owner ≠ I → a'.owner = I → a'.data.AllZero

theorem Between.refl (I : Pubkey) (a : Account) : Between I a a := ⟨fun h => ⟨h, rfl, Nat.le_refl _⟩, fun h h' => absurd h' h⟩

theorem Between.trans {I : Pubkey} {a b c : Account} (h : Between I a b) (k : Between I b c) : Between I a c where
  kept e := by
    obtain ⟨h1, h2, h3⟩ := h.kept e
    obtain ⟨k1, k2, k3⟩ := k.kept h1
    exact ⟨k1, k2.trans h2, Nat.le_trans h3 k3⟩
  blank e e' := by
    by_cases m : b.owner = I
    · rw [(k.kept m).2.1]; exact h.blank e m
    · exact k.blank m e'

/-- **What becomes of the table `T` while `I` does not run.** -/
structure Others (I : Pubkey) (T t : TxnCtx) : Prop where
  keys : t.keys = T.keys
  size : t.accounts.size = T.accounts.size
  each : ∀ (i : Nat) (a a' : Account), T.accounts[i]? = some a → t.accounts[i]? = some a' → T.keys[i]? ≠ some Pubkey.sysvarInstructions → Between I a a'

theorem Others.refl (I : Pubkey) (T : TxnCtx) : Others I T T := ⟨rfl, rfl, fun i a a' h h' _ => by rw [h] at h'; cases h'; exact .refl I a⟩

theorem Others.trans {I : Pubkey} {T t u : TxnCtx} (h : Others I T t) (k : Others I t u) : Others I T u :=
  ⟨k.keys.trans h.keys, k.size.trans h.size, fun i a a' ha ha' ne => by
    have hi : i < t.accounts.size := by rw [h.size]; exact (Array.getElem?_eq_some_iff.1 ha).1
    have hb := Array.getElem?_eq_getElem hi
    exact (h.each i a _ ha hb ne).trans (k.each i _ a' hb ha' (by rw [h.keys]; exact ne))⟩

/-- The same accounts and keys. -/
theorem Others.of_eq {I : Pubkey} {T t : TxnCtx} (ha : t.accounts = T.accounts) (hk : t.keys = T.keys) : Others I T t :=
  ⟨hk, by rw [ha], fun i a a' h h' _ => by rw [ha, h] at h'; cases h'; exact .refl I a⟩

theorem Others.frame {I : Pubkey} {T t t' : TxnCtx} (h : Others I T t) (ha : t'.accounts = t.accounts) (hk : t'.keys = t.keys) : Others I T t' := h.trans (.of_eq ha hk)

/-- **No account at one of the addresses `Ours` stopped being the System program's.** -/
def Quiet (Ours : Pubkey → Prop) (T t : TxnCtx) : Prop :=
  ∀ (i : Nat) (k : Pubkey) (a a' : Account), T.keys[i]? = some k → Ours k → T.accounts[i]? = some a → t.accounts[i]? = some a' → a.owner = Pubkey.systemProgram → a'.owner = Pubkey.systemProgram

theorem Quiet.refl (Ours : Pubkey → Prop) (T : TxnCtx) : Quiet Ours T T := fun _ _ _ _ _ _ h h' e => by rw [h] at h'; cases h'; exact e

theorem Quiet.trans {Ours : Pubkey → Prop} {T t u : TxnCtx} (hk : t.keys = T.keys) (hs : t.accounts.size = T.accounts.size) (h : Quiet Ours T t) (k : Quiet Ours t u) : Quiet Ours T u := fun i key a a' h1 h2 h3 h4 h5 => by
  have hi : i < t.accounts.size := by rw [hs]; exact (Array.getElem?_eq_some_iff.1 h3).1
  have hb := Array.getElem?_eq_getElem hi
  exact k i key _ a' (by rw [hk]; exact h1) h2 hb h4 (h i key a _ h1 h2 h3 hb h5)

theorem Quiet.frame {Ours : Pubkey → Prop} {T t t' : TxnCtx} (h : Quiet Ours T t) (ha : t'.accounts = t.accounts) : Quiet Ours T t' := fun i k a a' h1 h2 h3 h4 => h i k a a' h1 h2 h3 (ha ▸ h4)

/-! ## The rules keep them -/

theorem running_frame {t t' : TxnCtx} (hk : t'.keys = t.keys) (hs : t'.stack = t.stack) : t'.running = t.running := by unfold TxnCtx.running; rw [hk, hs]

theorem others_store {I : Pubkey} {t : TxnCtx} {idx : Nat} {a : Account} (no : t.running ≠ some I) (h : AllowedStore t idx a) : Others I t (t.setAccount idx a) := by
  refine ⟨rfl, by simp [TxnCtx.setAccount], fun i x x' hx hx' ne => ?_⟩
  by_cases e : i = idx
  · subst e
    obtain ⟨rfl, -⟩ := TxnCtx.setAccount_get_self hx'
    rcases (h x hx).2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | h1
    · exact ⟨fun o => ⟨h2.trans o, h1, h3⟩, fun o o' => absurd (h2.symm.trans o') o⟩
    · have away : x.owner ≠ I := fun o => no (o ▸ h1)
      refine ⟨fun o => absurd o away, fun _ o' => ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact absurd (h2.symm.trans o') away
      · rw [h2]; exact ByteArray.allZero_of_any_ne_zero h3
    · exact absurd h1 ne
  · rw [TxnCtx.setAccount_get_ne t a e, hx] at hx'
    cases hx'; exact .refl I x

theorem quiet_store {Ours : Pubkey → Prop} (apart : ¬ Ours Pubkey.sysvarInstructions) {t : TxnCtx} {idx : Nat} {a : Account} (no : t.running ≠ some Pubkey.systemProgram) (h : AllowedStore t idx a) : Quiet Ours t (t.setAccount idx a) := by
  intro i k x x' hk ho hx hx' own
  by_cases e : i = idx
  · subst e
    obtain ⟨rfl, -⟩ := TxnCtx.setAccount_get_self hx'
    rcases (h x hx).2 with ⟨-, h2, -⟩ | ⟨h1, -⟩ | h1
    · exact h2.trans own
    · exact absurd (own ▸ h1) no
    · rw [hk] at h1; cases h1; exact absurd ho apart
  · rw [TxnCtx.setAccount_get_ne t a e, hx] at hx'
    cases hx'; exact own

/-- **While a program runs that is not `I`**, whatever it does keeps this. -/
theorem others_inv (W : StoreRule) (I : Pubkey) (T : TxnCtx) : CtxInv W fun t => t.running ≠ some I ∧ Others I T t where
  store t idx a h _ k := ⟨k.1, k.2.trans (others_store k.1 h)⟩
  frame t t' ha hk hs k := ⟨by rw [running_frame hk hs]; exact k.1, k.2.frame ha hk⟩

/-- **While a program runs that is neither `I` nor the System program.** -/
theorem quiet_inv (W : StoreRule) (I : Pubkey) {Ours : Pubkey → Prop} (apart : ¬ Ours Pubkey.sysvarInstructions) (T : TxnCtx) :
    CtxInv W fun t => (t.running ≠ some I ∧ t.running ≠ some Pubkey.systemProgram) ∧ Others I T t ∧ Quiet Ours T t where
  store t idx a h _ k := ⟨k.1, k.2.1.trans (others_store k.1.1 h), k.2.2.trans k.2.1.keys k.2.1.size (quiet_store apart k.1.2 h)⟩
  frame t t' ha hk hs k := ⟨by rw [running_frame hk hs]; exact k.1, k.2.1.frame ha hk, k.2.2.frame ha⟩

#assert_std_axioms others_inv quiet_inv
end SolanaLift.Ran
