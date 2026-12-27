-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeGiven

/-!
# What is executable stays so

`Firm T t`: the accounts of `t` are executable where those of `T` are, and those that are have their owners.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Refine SolanaLift.Layout

set_option autoImplicit false

/-- What is executable is as it was. -/
structure Firm (T t : TxnCtx) : Prop where
  size : t.accounts.size = T.accounts.size
  each : ∀ (k : Nat) (x y : Account), T.accounts[k]? = some x → t.accounts[k]? = some y → y.executable = x.executable ∧ (x.executable = true → y.owner = x.owner)

namespace Firm
variable {T t u : TxnCtx}

theorem refl (T : TxnCtx) : Firm T T := ⟨rfl, fun k x y h1 h2 => by cases h1.symm.trans h2; exact ⟨rfl, fun _ => rfl⟩⟩

theorem trans (h : Firm T t) (g : Firm t u) : Firm T u := by
  refine ⟨g.size.trans h.size, fun k x z h1 h3 => ?_⟩
  have b : k < t.accounts.size := by rw [← g.size]; exact (Array.getElem?_eq_some_iff.1 h3).1
  have h2 := Array.getElem?_eq_getElem b
  obtain ⟨a1, a2⟩ := h.each k x _ h1 h2
  obtain ⟨b1, b2⟩ := g.each k _ z h2 h3
  exact ⟨b1.trans a1, fun e => (b2 (a1.trans e)).trans (a2 e)⟩

theorem frame (h : Firm T t) (a : u.accounts = t.accounts) : Firm T u :=
  ⟨by rw [a]; exact h.size, by rw [a]; exact h.each⟩

theorem set (h : Firm T t) {idx : Nat} {cur a : Account} (hc : t.accounts[idx]? = some cur) (e : a.executable = cur.executable) (o : cur.executable = true → a.owner = cur.owner) : Firm T (t.setAccount idx a) := by
  refine ⟨by unfold TxnCtx.setAccount; simpa using h.size, fun k x y h1 h2 => ?_⟩
  by_cases ne : k = idx
  · subst ne
    have b := (Array.getElem?_eq_some_iff.1 hc).1
    have : (t.setAccount k a).accounts[k]? = some a := by unfold TxnCtx.setAccount; simp [b]
    rw [this] at h2; cases h2
    obtain ⟨a1, a2⟩ := h.each k x cur h1 hc
    exact ⟨e.trans a1, fun z => (o (a1.trans z)).trans (a2 z)⟩
  · rw [TxnCtx.setAccount_get_ne t a ne] at h2
    exact h.each k x y h1 h2

/-- The runtime notes in its account of the instructions which one runs. -/
theorem mark (h : Firm T t) (n : Nat) : Firm T (t.markCurrentInstr n) := by
  unfold TxnCtx.markCurrentInstr
  cases t.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => exact h
  | some i =>
    dsimp only
    cases ha : t.accounts[i]? with
    | none => exact h
    | some a =>
      dsimp only
      split
      · exact h
      · exact h.set ha rfl fun _ => rfl
end Firm

#assert_std_axioms Firm.trans Firm.set
end SolanaLift.Ran
