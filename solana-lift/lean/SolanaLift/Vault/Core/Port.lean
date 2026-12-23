-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Read
import PanZk.Zkvm.SolanaSquaredBook.Boundary

/-!
# The vault's words as the model's port

`Holds P L f`: the vault whose words are `f`, in an account of `L` lamports, is the port `P` of `PanZk.Zkvm.SolanaSquared.Book.Boundary`, the machine whose solvency and
liveness are proved there. The port keeps every entry ever made; the account keeps the last 128, which is enough, since a deposit is refused when as many wait.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- Place of entry `i` in the queue: its first word among the vault's. -/
def ent (i : Nat) : Nat := 64 + 16 * (i % queue)

/-- What a waiting entry's words say. -/
structure Entry (P : Port) (f : Nat → UInt64) (i : Nat) (to : Dg) (n t : Nat) : Prop where
  back : dgF f (ent i + 4) = to
  amount : (f (ent i + 12)).toNat = n
  slot : (f (ent i + 13)).toNat = t
  sum : (f (ent i + 14)).toNat = amt (P.v.deposits.take (i + 1))
  due : f (ent i + 15) = if i ∈ P.v.reclaimed then 0 else 1

structure Holds (P : Port) (L : UInt64) (f : Nat → UInt64) : Prop where
  tag : f 0 = .ofNat tagVault
  frozen : f 1 = if P.v.frozen then 1 else 0
  held : (f 3).toNat = P.v.lamports
  /-- The account has its rent beside what it holds. -/
  rent : (f 2).toNat + (f 3).toNat ≤ L.toNat
  root : dgF f 4 = P.v.root
  window : (f 20).toNat = P.window
  lease : (f 21).toNat = P.v.lease
  wind : (f 22).toNat = P.v.wind
  bounds : (f 20).toNat ≤ 2 ^ 26 ∧ (f 21).toNat ≤ 2 ^ 26 ∧ (f 22).toNat ≤ 2 ^ 26
  settled : (f 23).toNat = P.v.settledAt
  early : (f 23).toNat < 2 ^ 62
  made : (f 24).toNat = P.v.deposits.length
  inbox : (f 25).toNat = P.v.inbox
  sum : (f 26).toNat = amt P.v.deposits
  sum62 : (f 26).toNat < 2 ^ 62
  taken : (f 27).toNat = P.v.taken
  exits : (f 29).toNat = amt P.v.exits
  left : (f 32).toNat = P.v.left
  few : P.v.deposits.length ≤ P.v.inbox + queue
  /-- An entry is counted from the slot it was made in: this vault has a queue of its own size. -/
  gap : P.gap = 0
  /-- The entries no batch took. -/
  waits : ∀ i to n t, P.v.inbox ≤ i → P.v.deposits[i]? = some (to, n) → P.sent[i]? = some t → Entry P f i to n t

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- The vault's words in an input. -/
def vw (g : Nat → UInt64) : Nat → UInt64 := fun i => g (v i)

theorem dgF_congr {f g : Nat → UInt64} {i j : Nat} (h : ∀ k, k < 4 → f (i + k) = g (j + k)) : dgF f i = dgF g j := by
  unfold dgF; have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  simp only [Nat.add_zero] at *; simp [*]

theorem ent_range (i : Nat) : 64 ≤ ent i ∧ ent i + 16 ≤ vaultWords := by
  have := Nat.mod_lt i (show 0 < queue by decide)
  unfold ent vaultWords queue at *; omega

/-- Entries that wait together have places of their own. -/
theorem ent_apart {a i j : Nat} (ha : a ≤ i) (hi : i < a + queue) (hj : a ≤ j) (hj' : j < a + queue) (h : i ≠ j) : ent i + 16 ≤ ent j ∨ ent j + 16 ≤ ent i := by
  unfold ent queue at *; omega

/-- A change of words that says nothing of the queue, nor of the counters, but for those given. -/
theorem Entry.congr {P P' : Port} {f g : Nat → UInt64} {i n t : Nat} {to : Dg} (E : Entry P f i to n t) (h : ∀ k, k < 16 → g (ent i + k) = f (ent i + k))
    (hs : amt (P'.v.deposits.take (i + 1)) = amt (P.v.deposits.take (i + 1))) (hr : i ∈ P'.v.reclaimed ↔ i ∈ P.v.reclaimed) : Entry P' g i to n t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← E.back]; exact dgF_congr fun k hk => by rw [Nat.add_assoc]; exact h _ (by omega)
  · rw [h 12 (by omega)]; exact E.amount
  · rw [h 13 (by omega)]; exact E.slot
  · rw [h 14 (by omega), hs]; exact E.sum
  · rw [h 15 (by omega), E.due]; simp only [hr]

/-- Words read past others that were written. -/
macro "far" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [put1_ne, put1_eq, $ls,*])

/-- The Clock sysvar's address is that of the account at `a`. -/
def ClockAt (g : Nat → UInt64) (a : Nat) : Prop := ∀ i, i < 4 → g (key a + i) = .ofNat (clockKey.getD i 0)

theorem clockAt {g : Nat → UInt64} (h0 : .ofNat (clockKey.getD 0 0) = g 3406) (h1 : .ofNat (clockKey.getD 1 0) = g 3407) (h2 : .ofNat (clockKey.getD 2 0) = g 3408)
    (h3 : .ofNat (clockKey.getD 3 0) = g 3409) : ClockAt g A1 := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

theorem Holds.live {P : Port} {L : UInt64} {f : Nat → UInt64} (h : Holds P L f) (e : f 1 = 0) : P.v.frozen = false := by
  have := h.frozen
  rw [e] at this
  cases f : P.v.frozen with
  | false => rfl
  | true => rw [f] at this; exact absurd this (by decide)

theorem Holds.ended {P : Port} {L : UInt64} {f : Nat → UInt64} (h : Holds P L f) (e : f 1 = 1) : P.v.frozen = true := by
  have := h.frozen
  rw [e] at this
  cases f : P.v.frozen with
  | true => rfl
  | false => rw [f] at this; exact absurd this (by decide)

/-! ## The end begins -/

theorem Holds.freeze {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) (l : L' = L) (e : g 1 = 1) (same : ∀ i, i ≠ 1 → i < vaultWords → g i = f i) :
    Holds ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ L' g := by
  subst l
  have s : ∀ i, i ≠ 1 → i < 2112 → g i = f i := same
  refine ⟨?_, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, h.gap, fun i to n t a b c => (h.waits i to n t a b c).congr (fun k hk => ?_) rfl .rfl⟩
  · rw [s 0 (by decide) (by decide)]; exact h.tag
  · rw [s 3 (by decide) (by decide)]; exact h.held
  · rw [s 2 (by decide) (by decide), s 3 (by decide) (by decide)]; exact h.rent
  · exact (dgF_congr fun k hk => s _ (by omega) (by omega)).trans h.root
  · rw [s 20 (by decide) (by decide)]; exact h.window
  · rw [s 21 (by decide) (by decide)]; exact h.lease
  · rw [s 22 (by decide) (by decide)]; exact h.wind
  · rw [s 20 (by decide) (by decide), s 21 (by decide) (by decide), s 22 (by decide) (by decide)]; exact h.bounds
  · rw [s 23 (by decide) (by decide)]; exact h.settled
  · rw [s 23 (by decide) (by decide)]; exact h.early
  · rw [s 24 (by decide) (by decide)]; exact h.made
  · rw [s 25 (by decide) (by decide)]; exact h.inbox
  · rw [s 26 (by decide) (by decide)]; exact h.sum
  · rw [s 26 (by decide) (by decide)]; exact h.sum62
  · rw [s 27 (by decide) (by decide)]; exact h.taken
  · rw [s 29 (by decide) (by decide)]; exact h.exits
  · rw [s 32 (by decide) (by decide)]; exact h.left
  · have := ent_range i; unfold vaultWords queue at this; exact s _ (by omega) (by omega)


/-! ## A deposit -/

theorem Holds.deposit {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) (timed : P.sent.length = P.v.deposits.length) (inb : P.v.inbox ≤ P.v.deposits.length)
    (fresh_ : ∀ i ∈ P.v.reclaimed, i < P.v.deposits.length) (l : L' = L) {n t : UInt64} {b : Dg}
    (some_ : (f 24 - f 25).toNat < queue) (paid : n.toNat ≤ (L - f 2 - f 3).toNat) (n60 : n.toNat < 2 ^ 60) (few : (f 24).toNat < 2 ^ 62)
    (small : (f 26 + n).toNat < 2 ^ 62)
    (g3 : g 3 = f 3 + n) (g24 : g 24 = f 24 + 1) (g26 : g 26 = f 26 + n)
    (gb : dgF g (ent (f 24).toNat + 4) = b) (gn : g (ent (f 24).toNat + 12) = n) (gt : g (ent (f 24).toNat + 13) = t)
    (gs : g (ent (f 24).toNat + 14) = f 26 + n) (gd : g (ent (f 24).toNat + 15) = 1)
    (same : ∀ i, i < 2112 → i ≠ 3 → i ≠ 24 → i ≠ 26 → (i < ent (f 24).toNat ∨ ent (f 24).toNat + 16 ≤ i) → g i = f i) :
    Holds ⟨{ P.v with deposits := P.v.deposits ++ [(b, n.toNat)], lamports := P.v.lamports + n.toNat }, P.sent ++ [t.toNat], P.window, P.gap⟩ L' g := by
  subst l
  have a := h.rent; have a3 := h.held; have a24 := h.made; have a25 := h.inbox; have a26 := h.sum; have aL := L'.toNat_lt; have sum62 := h.sum62
  have in_ : (f 25).toNat ≤ (f 24).toNat := by omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr in_)] at some_
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at paid
  have er := ent_range (f 24).toNat
  have low : ∀ i, i < 64 → i ≠ 3 → i ≠ 24 → i ≠ 26 → g i = f i := fun i hi a b c => same i (by omega) a b c (.inl (by omega))
  have s1 : (f 3 + n).toNat = (f 3).toNat + n.toNat := by rw [UInt64.toNat_add]; omega
  have s2 : (f 26 + n).toNat = (f 26).toNat + n.toNat := by rw [UInt64.toNat_add]; omega
  have s3 : (f 24 + 1).toNat = (f 24).toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have tk : ∀ i, i ≤ P.v.deposits.length → (P.v.deposits ++ [(b, n.toNat)]).take i = P.v.deposits.take i := fun i hi => List.take_append_of_le_length hi
  have all : amt (P.v.deposits ++ [(b, n.toNat)]) = amt P.v.deposits + n.toNat := by rw [amt_append]; simp [amt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.gap, fun i to m u hi hd hs => ?_⟩
  · rw [low 0 (by decide) (by decide) (by decide) (by decide)]; exact h.tag
  · rw [low 1 (by decide) (by decide) (by decide) (by decide)]; exact h.frozen
  · rw [g3, s1, a3]
  · rw [low 2 (by decide) (by decide) (by decide) (by decide), g3, s1]; omega
  · exact (dgF_congr fun k hk => low _ (by omega) (by omega) (by omega) (by omega)).trans h.root
  · rw [low 20 (by decide) (by decide) (by decide) (by decide)]; exact h.window
  · rw [low 21 (by decide) (by decide) (by decide) (by decide)]; exact h.lease
  · rw [low 22 (by decide) (by decide) (by decide) (by decide)]; exact h.wind
  · rw [low 20 (by decide) (by decide) (by decide) (by decide), low 21 (by decide) (by decide) (by decide) (by decide), low 22 (by decide) (by decide) (by decide) (by decide)]; exact h.bounds
  · rw [low 23 (by decide) (by decide) (by decide) (by decide)]; exact h.settled
  · rw [low 23 (by decide) (by decide) (by decide) (by decide)]; exact h.early
  · rw [g24, s3, a24]; simp
  · rw [low 25 (by decide) (by decide) (by decide) (by decide)]; exact h.inbox
  · rw [g26, s2, a26]; exact all.symm
  · rw [g26]; exact small
  · rw [low 27 (by decide) (by decide) (by decide) (by decide), h.taken]; show amt _ = amt _; rw [tk _ inb]
  · rw [low 29 (by decide) (by decide) (by decide) (by decide)]; exact h.exits
  · rw [low 32 (by decide) (by decide) (by decide) (by decide)]; exact h.left
  · simp only [List.length_append, List.length_singleton]; omega
  · have hd : (P.v.deposits ++ [(b, n.toNat)])[i]? = some (to, m) := hd
    have hs : (P.sent ++ [t.toNat])[i]? = some u := hs
    have hi : P.v.inbox ≤ i := hi
    by_cases c : i < P.v.deposits.length
    · rw [List.getElem?_append_left c] at hd
      rw [List.getElem?_append_left (by omega)] at hs
      refine (h.waits i to m u hi hd hs).congr (fun k hk => ?_) (by show amt _ = _; rw [tk _ (by omega)]) .rfl
      have := ent_apart (a := P.v.inbox) (i := i) (j := (f 24).toNat) hi (by unfold queue at *; omega) (by omega) (by omega) (by omega)
      have := ent_range i
      unfold vaultWords queue at *
      exact same _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [List.getElem?_append_right (by omega)] at hd hs
      have e : i = P.v.deposits.length := by
        have := (List.getElem?_eq_some_iff.1 hd).1; simp only [List.length_singleton] at this; omega
      subst e
      rw [Nat.sub_self] at hd
      rw [timed, Nat.sub_self] at hs
      cases hd; cases hs
      rw [← a24]
      refine ⟨gb, by rw [gn], by rw [gt], ?_, ?_⟩
      · rw [gs, s2, a26, a24, List.take_of_length_le (by simp)]; exact all.symm
      · rw [gd, ite_eq_right]; intro hr; have := fresh_ _ hr; omega


/-! ## Paying -/

/-- An entry goes back. -/
theorem Holds.reclaim {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) {i m : Nat} {to : Dg} {a : UInt64} (hi : P.v.inbox ≤ i)
    (is : P.v.deposits[i]? = some (to, m)) (am : a.toNat = m) (rich : m ≤ P.v.lamports) (l : L' = L - a) (g3 : g 3 = f 3 - a) (gd : g (ent i + 15) = 0)
    (same : ∀ j, j < 2112 → j ≠ 3 → j ≠ 31 → j ≠ ent i + 15 → g j = f j) :
    Holds ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ L' g := by
  subst l; subst am
  have r := h.rent; have a3 := h.held
  have lt := (List.getElem?_eq_some_iff.1 is).1
  have := h.few
  have er := ent_range i
  have s1 : (f 3 - a).toNat = (f 3).toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have s2 : (L - a).toNat = L.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have low : ∀ j, j < 64 → j ≠ 3 → j ≠ 31 → g j = f j := fun j hj a b => same j (by omega) a b (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, h.gap, fun j to' m' u hj hd hs => ?_⟩
  · rw [low 0 (by decide) (by decide) (by decide)]; exact h.tag
  · rw [low 1 (by decide) (by decide) (by decide)]; exact h.frozen
  · rw [g3, s1, a3]
  · rw [low 2 (by decide) (by decide) (by decide), g3, s1, s2]; omega
  · exact (dgF_congr fun k hk => low _ (by omega) (by omega) (by omega)).trans h.root
  · rw [low 20 (by decide) (by decide) (by decide)]; exact h.window
  · rw [low 21 (by decide) (by decide) (by decide)]; exact h.lease
  · rw [low 22 (by decide) (by decide) (by decide)]; exact h.wind
  · rw [low 20 (by decide) (by decide) (by decide), low 21 (by decide) (by decide) (by decide), low 22 (by decide) (by decide) (by decide)]; exact h.bounds
  · rw [low 23 (by decide) (by decide) (by decide)]; exact h.settled
  · rw [low 23 (by decide) (by decide) (by decide)]; exact h.early
  · rw [low 24 (by decide) (by decide) (by decide)]; exact h.made
  · rw [low 25 (by decide) (by decide) (by decide)]; exact h.inbox
  · rw [low 26 (by decide) (by decide) (by decide)]; exact h.sum
  · rw [low 26 (by decide) (by decide) (by decide)]; exact h.sum62
  · rw [low 27 (by decide) (by decide) (by decide)]; exact h.taken
  · rw [low 29 (by decide) (by decide) (by decide)]; exact h.exits
  · rw [low 32 (by decide) (by decide) (by decide)]; exact h.left
  · have hd : P.v.deposits[j]? = some (to', m') := hd
    have hs : P.sent[j]? = some u := hs
    have hj : P.v.inbox ≤ j := hj
    have ej := ent_range j
    have E := h.waits j to' m' u hj hd hs
    have lj := (List.getElem?_eq_some_iff.1 hd).1
    unfold vaultWords queue at *
    by_cases c : j = i
    · subst c
      refine ⟨(dgF_congr fun k hk => ?_).trans E.back, by rw [same _ (by omega) (by omega) (by omega) (by omega)]; exact E.amount,
        by rw [same _ (by omega) (by omega) (by omega) (by omega)]; exact E.slot, by rw [same _ (by omega) (by omega) (by omega) (by omega)]; exact E.sum, ?_⟩
      · exact same _ (by omega) (by omega) (by omega) (by omega)
      · rw [gd, ite_eq_left (List.mem_cons_self)]
    · have := ent_apart (a := P.v.inbox) (i := j) (j := i) hj (by unfold queue; omega) hi (by unfold queue; omega) c
      refine E.congr (fun k hk => same _ (by omega) (by omega) (by omega) (by omega)) rfl ?_
      show j ∈ i :: P.v.reclaimed ↔ _
      rw [List.mem_cons]; exact ⟨fun h => h.resolve_left c, .inr⟩

#assert_std_axioms Holds.freeze Holds.deposit Holds.reclaim

end SolanaLift.Vault.Core
