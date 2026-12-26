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
open PanZk.Zkvm.SolanaSquared (Book.placeOf Book.level)

set_option autoImplicit false

/-! ## The way from an account to the root -/

open Classical in
/-- The siblings on the way of the key numbered `i` in a map `f`, whose keys share their digits before `q`: in the tree of the digit `q`, and in the one under its leaf there where others have that digit too. `n` digits are left. -/
noncomputable def treesOf (H : Comp) (i : Nat) : Nat → Nat → (Nat → Dg) → List (List Dg)
  | 0, _, _ => []
  | n + 1, q, f => treeSibs H 32 (fun d => cell H n (q + 1) (only H q d f)) (digit q (Book.placeOf H i)) ::
      if Two (only H q (digit q (Book.placeOf H i)) f) then treesOf H i n (q + 1) (only H q (digit q (Book.placeOf H i)) f) else []

theorem only_self {H : Comp} {i q : Nat} {f : Nat → Dg} : only H q (digit q (Book.placeOf H i)) f i = f i := ite_eq_left rfl

theorem treesOf_all {H : Comp} {i : Nat} : ∀ {n q : Nat} {f : Nat → Dg}, (∀ s ∈ treesOf H i n q f, s.length = 32) ∧ (treesOf H i n q f).length ≤ n
  | 0, _, _ => ⟨fun _ h => (by cases h), Nat.le_refl _⟩
  | n + 1, q, f => by
    unfold treesOf
    split
    · obtain ⟨a, b⟩ := treesOf_all (H := H) (i := i) (n := n) (q := q + 1) (f := only H q (digit q (Book.placeOf H i)) f)
      exact ⟨fun s hs => (List.mem_cons.1 hs).elim (fun e => e ▸ treeSibs_length ..) (a s), by rw [List.length_cons]; omega⟩
    · exact ⟨fun s hs => by cases List.mem_singleton.1 hs; exact treeSibs_length .., by simp⟩

/-- **They lead from the record's digest to the root of the tree.** -/
theorem treesOf_climb {Q : Asked} (nb : ¬ Broken turbo Q) {i : Nat} : ∀ {n q : Nat} {f : Nat → Dg}, q + (n + 1) = 8 → (∀ j, f j ≠ Dg.zero → Val turbo Q j (f j)) → KeysUnder turbo q (Book.placeOf turbo i) f → f i ≠ Dg.zero →
    climbs turbo i (f i) q (treesOf turbo i (n + 1) q f) = Book.level turbo n q f := by
  intro n
  induction n with
  | zero =>
    intro q f hn vals fits hi
    have under := fits.only
    have no : ¬ Two (only turbo q (digit q (Book.placeOf turbo i)) f) := Alike.not_two nb (vals_only vals) fun a b ha hb r hr => by
      rw [under a ha r (by omega), under b hb r (by omega)]
    have sole : Sole (only turbo q (digit q (Book.placeOf turbo i)) f) i := by
      rcases forms (only turbo q (digit q (Book.placeOf turbo i)) f) with z | ⟨j, s⟩ | t
      · exact absurd ((only_self (f := f)).symm.trans (z i)) hi
      · have e := s.2 i (by rw [only_self]; exact hi); rwa [← e] at s
      · exact absurd t no
    unfold treesOf
    rw [ite_eq_right no, climbs_more]
    have c := climb_sibs turbo 32 (fun d => cell turbo 0 (q + 1) (only turbo q d f)) (digit q (Book.placeOf turbo i)) (digit_lt _ _)
    simp only [cell_sole sole, only_self] at c
    exact c
  | succ n ih =>
    intro q f hn vals fits hi
    have c := climb_sibs turbo 32 (fun d => cell turbo (n + 1) (q + 1) (only turbo q d f)) (digit q (Book.placeOf turbo i)) (digit_lt _ _)
    unfold treesOf
    by_cases t : Two (only turbo q (digit q (Book.placeOf turbo i)) f)
    · have deeper := ih (q := q + 1) (f := only turbo q (digit q (Book.placeOf turbo i)) f) (by omega) (vals_only vals) fits.only (by rw [only_self]; exact hi)
      rw [only_self] at deeper
      rw [ite_eq_left t, climbs_more]
      obtain ⟨s, l, e⟩ : ∃ s l, treesOf turbo i (n + 1) (q + 1) (only turbo q (digit q (Book.placeOf turbo i)) f) = s :: l := by unfold treesOf; exact ⟨_, _, rfl⟩
      rw [e] at deeper ⊢
      simp only [cell_two t] at c
      show Vault.climb turbo _ _ (turbo Dg.zero (climbs turbo i (f i) (q + 1) (s :: l))) = _
      rw [deeper]; exact c
    · have sole : Sole (only turbo q (digit q (Book.placeOf turbo i)) f) i := by
        rcases forms (only turbo q (digit q (Book.placeOf turbo i)) f) with z | ⟨j, s⟩ | t'
        · exact absurd ((only_self (f := f)).symm.trans (z i)) hi
        · have e := s.2 i (by rw [only_self]; exact hi); rwa [← e] at s
        · exact absurd t' t
      rw [ite_eq_right t, climbs_more]
      simp only [cell_sole sole, only_self] at c
      exact c

/-- What opens the record of the account `a` at the key `k` in the state `l`. -/
noncomputable def openingOf (l : L2State) (k : Key) (a : Account) : Opened where
  done := mapRoot turbo (setLeaf turbo l.done)
  registry := mapRoot turbo (setLeaf turbo l.registry)
  vault := .ofBitVec (vaultW l.vault)
  fees := .ofBitVec (w64 l.fees)
  slot := .ofBitVec (w64 l.slot)
  bond := .ofBitVec (w64 l.bondPool)
  record := enc k a
  trees := treesOf turbo (slot k) 8 0 (accLeaf turbo l.accounts)

/-- It goes up through one tree at least, and eight at most. -/
theorem openingOf_few (l : L2State) (k : Key) (a : Account) : (∀ s ∈ (openingOf l k a).trees, s.length = 32) ∧ 1 ≤ (openingOf l k a).trees.length ∧ (openingOf l k a).trees.length ≤ 8 :=
  ⟨treesOf_all.1, by show 1 ≤ (treesOf ..).length; unfold treesOf; rw [List.length_cons]; omega, treesOf_all.2⟩

theorem leaf_of {H : Comp} {k : Key} {a : Account} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → (k, a) ∈ l → accLeaf H l (slot k) = chain H (enc k a)
  | x :: l, p, h => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    unfold accLeaf
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have ne : (slot x.1 == slot k) = false := beq_eq_false_iff_ne.2 (p1 _ h)
      rw [List.find?_cons, ne]
      exact leaf_of p2 h

/-- **The opening is one of the ledger's root**, however many of its accounts share digits of that place. -/
theorem opening_opens {Q : Asked} (nb : ¬ Broken turbo Q) {l : L2State} (g : Good l) (within : LedgerIn turbo Q l.accounts) {k : Key} {a : Account} (h : (k, a) ∈ l.accounts) : (openingOf l k a).root (slot k) l.inbox = rootOf turbo l := by
  have leaf := leaf_of (H := turbo) g.ledger.slots h
  have some_ : accLeaf turbo l.accounts (slot k) ≠ Dg.zero := by
    rw [leaf]; exact chain_ne_zero nb (within.records _ h) fun e => by have := enc_two k a; rw [show enc k a = [] from e] at this; simp at this
  have c := treesOf_climb nb (i := slot k) (n := 7) (q := 0) rfl within.tree.vals (fun _ _ r hr => absurd hr (Nat.not_lt_zero r)) some_
  rw [leaf] at c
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
