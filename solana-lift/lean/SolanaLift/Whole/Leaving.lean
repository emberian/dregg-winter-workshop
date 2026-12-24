-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Batch
import SolanaLift.Vault.PaidOutMore

/-!
# What an account of the settled ledger shows to leave a frozen vault

`PaidOutMore.anyone_escapes` asks for an opening of the vault's root. Here is where it comes from: whoever has the ledger under the root has the opening of each account in it (`openingOf`, `opening_opens`), an
account of Solana's kind is of the form that the program reads (`solanas_record`), and what the vault has for the accounts of that ledger is enough for each that was not paid (`left_fits`).
-/

namespace SolanaLift.SolanaSquared.Whole
open PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book SolanaLift.Vault SolanaLift.Vault.Life SolanaLift.Vault.Kit SolanaLift.Vault.Crossing
open PanZk.Zkvm.SolanaSquared (L2State Account Key Ledger native net supply)
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-- What opens the record of the account `a` at the key `k` in the state `l`. -/
def openingOf (l : L2State) (k : Key) (a : Account) : Opened where
  done := treeRoot turbo depth (setLeaf l.done)
  registry := treeRoot turbo depth (setLeaf l.registry)
  vault := .ofBitVec (vaultW l.vault)
  fees := .ofBitVec (w64 l.fees)
  slot := .ofBitVec (w64 l.slot)
  bond := .ofBitVec (w64 l.bondPool)
  record := enc k a
  sibs := treeSibs turbo depth (accLeaf turbo l.accounts) (slot k)

theorem leaf_of {H : Comp} {k : Key} {a : Account} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → (k, a) ∈ l → accLeaf H l (slot k) = chain H (enc k a)
  | x :: l, p, h => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    unfold accLeaf
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have ne : (slot x.1 == slot k) = false := beq_eq_false_iff_ne.2 (p1 _ h)
      rw [List.find?_cons, ne]
      exact leaf_of p2 h

/-- **The opening is one of the ledger's root.** -/
theorem opening_opens {l : L2State} (g : Good l) {k : Key} {a : Account} (h : (k, a) ∈ l.accounts) : (openingOf l k a).root (slot k) l.inbox = rootOf turbo l := by
  have c := climb_sibs turbo depth (accLeaf turbo l.accounts) (slot k) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [leaf_of g.ledger.slots h] at c
  unfold Opened.root openingOf
  simp only [c]
  simp only [rootOf, headerRoot, PanZk.Zkvm.SolanaSquared.header, commit, nar_wide]
  rfl

/-- An account of Solana's: not one under a key of the ledger's own. -/
def Solanas (a : Account) : Prop := ∀ v, a ≠ .vk v

/-- **Its record is of the form that the program reads**, with what it has. -/
theorem solanas_record {k : Key} {a : Account} (g : GoodAcc a) (s : Solanas a) :
    ∃ (x : Dg) (kd n : UInt64) (u v : BitVec 64), enc k a = [nar k, x, ⟨kd.toBitVec, n.toBitVec, u, v⟩, Dg.zero, Dg.zero, Dg.zero] ∧ kd ≠ 0 ∧ kd ≤ 3 ∧ n.toNat = PanZk.Zkvm.SolanaSquared.Book.lam a ∧ n < limit := by
  have small : ∀ {l : Nat}, l < lim → (UInt64.ofNat l).toNat = l ∧ UInt64.ofNat l < limit := fun {l} h => by
    have e : lim = 2 ^ 62 := rfl
    have t : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; omega
    exact ⟨t, UInt64.lt_iff_toNat_lt.2 (by rw [t]; exact h)⟩
  cases g with
  | svm l x h hx => exact ⟨nar x, 1, .ofNat l, 0#64, 0#64, rfl, by decide, by decide, by rw [(small h).1]; simp [PanZk.Zkvm.SolanaSquared.Book.lam, Account.holds, net], (small h).2⟩
  | token l b n x h hb hn hx => exact ⟨nar x, 2, .ofNat l, b, w64 n, rfl, by decide, by decide, by rw [(small h).1]; simp [PanZk.Zkvm.SolanaSquared.Book.lam, Account.holds, net, hb], (small h).2⟩
  | mint l b n x h hb hn hx => exact ⟨nar x, 3, .ofNat l, b, w64 n, rfl, by decide, by decide, by rw [(small h).1]; simp [PanZk.Zkvm.SolanaSquared.Book.lam, Account.holds, net, hb], (small h).2⟩
  | vk v h => exact absurd rfl (s v)

/-- **What the vault has for the accounts of its last state covers each that was not paid.** -/
theorem left_fits {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) {l : L2State} (u : Under H Q v l) {k : Key} {a : Account} (he : (k, a) ∈ l.accounts)
    (fresh : out v.escaped (slot k) = 0) : v.left + PanZk.Zkvm.SolanaSquared.Book.lam a ≤ v.taken - amt v.exits := by
  obtain ⟨e, low⟩ := left_is nb h u
  have c := outOf_stays u.good.ledger.accounts low
  have here := stays_ge (m := v.escaped) he
  have b := u.backed
  have f := u.vault
  have i := (reached_kept h).covered
  unfold Backed supply at b
  simp only [ite_true] at b
  simp only [fresh] at here
  omega

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.opening_opens SolanaLift.SolanaSquared.Whole.solanas_record SolanaLift.SolanaSquared.Whole.left_fits
