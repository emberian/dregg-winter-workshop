-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-! # The record of a batch's exits, claims of them, and its closing -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- How many of `c` exits from `base` on are not claimed. -/
def unpaid (claimed : List Nat) (base : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => unpaid claimed base c + if base + c ∈ claimed then 0 else 1

theorem unpaid_low {claimed : List Nat} {base j : Nat} : ∀ {c : Nat}, base + c ≤ j → unpaid (j :: claimed) base c = unpaid claimed base c
  | 0, _ => rfl
  | c + 1, h => by
    have : base + c ≠ j := by omega
    have ih := unpaid_low (claimed := claimed) (base := base) (j := j) (c := c) (by omega)
    simp only [unpaid, ih, List.mem_cons, this, false_or]

theorem unpaid_claim {claimed : List Nat} {base i : Nat} (fresh_ : base + i ∉ claimed) : ∀ {c : Nat}, i < c → unpaid ((base + i) :: claimed) base c + 1 = unpaid claimed base c
  | c + 1, h => by
    by_cases e : i = c
    · subst e; simp only [unpaid, unpaid_low (Nat.le_refl _), List.mem_cons, true_or, ite_true, fresh_, ite_false]
    · have : base + c ≠ base + i := by omega
      have := unpaid_claim fresh_ (c := c) (by omega)
      simp only [unpaid, List.mem_cons, ‹base + c ≠ base + i›, false_or]; omega

theorem unpaid_none {claimed : List Nat} {base : Nat} : ∀ {c : Nat}, unpaid claimed base c = 0 → ∀ i, i < c → base + i ∈ claimed
  | c + 1, h, i, hi => by
    simp only [unpaid] at h
    by_cases e : i = c
    · subst e; by_cases m : base + i ∈ claimed
      · exact m
      · rw [ite_eq_right m] at h; omega
    · exact unpaid_none (c := c) (by omega) i (by omega)

/-- The words `r` are the record, made by a vault at `at_`, of the exits of the port from number `base` on. -/
structure Records (P : Port) (at_ : Nat → UInt64) (base : Nat) (r : Nat → UInt64) : Prop where
  tag : r 0 = .ofNat tagRecord
  vault : ∀ k, k < 4 → r (1 + k) = at_ k
  most : (r 6).toNat ≤ exitsMost
  left : (r 7).toNat = unpaid P.v.claimed base (r 6).toNat
  exits : ∀ i, i < (r 6).toNat → P.v.exits[base + i]? = some (dgF r (16 + 8 * i), (r (16 + 8 * i + 4)).toNat) ∧
    r (16 + 8 * i + 5) = if base + i ∈ P.v.claimed then 0 else 1

/-- The words of the record at the second account. -/
def rw1 (g : Nat → UInt64) : Nat → UInt64 := fun i => g (dat A1 + i)

theorem Holds.claim {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) {a : UInt64} {j : Nat} (rich : a.toNat ≤ P.v.lamports) (l : L' = L - a) (g3 : g 3 = f 3 - a)
    (same : ∀ i, i < 2112 → i ≠ 3 → i ≠ 30 → g i = f i) : Holds ⟨{ P.v with claimed := j :: P.v.claimed, lamports := P.v.lamports - a.toNat }, P.sent, P.window, P.gap⟩ L' g := by
  subst l
  have r := h.rent; have a3 := h.held
  have s1 : (f 3 - a).toNat = (f 3).toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have s2 : (L - a).toNat = L.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have low : ∀ i, i < 64 → i ≠ 3 → i ≠ 30 → g i = f i := fun i hi a b => same i (by omega) a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, h.gap, fun i to n t a b c => (h.waits i to n t a b c).congr (fun k hk => ?_) rfl .rfl⟩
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
  · have := ent_range i; unfold vaultWords queue at this; exact same _ (by omega) (by omega) (by omega)

/-- The address of an exit's place in the record. -/
theorem exit_addr {i : UInt64} (h : i.toNat < 64) : UInt64.ofNat (inputBase + 8 * 3432) + Imm.val .lsh i 6 = ia (3432 + 8 * i.toNat) := by
  have b : (Imm.val .lsh i 6).toNat = 64 * i.toNat := by
    show (_ <<< (sext32To64 6 &&& 63)).toNat = _
    rw [show (sext32To64 6 &&& 63) = 6 by decide, UInt64.toNat_shiftLeft, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftLeft_eq]
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, b, UInt64.toNat_ofNat', ia_nat (by omega)]
  simp only [inputBase]; omega

/-- **An accepted claim is the model's**: an exit of a settled batch goes to whom it is for, and once. -/
theorem claim_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (after : 6517 ≤ k) (h : claimF.on callsOn p = .ok q) {P : Port}
    (hP : Holds P (p.inp (lamports V)) (vw p.inp)) {base : Nat} (hR : Records P (fun i => p.inp (key V + i)) base (rw1 p.inp)) (now : Nat) :
    ∃ m P', Acts H Q N name now P [(dgF p.inp (key (A1 + room recordWords)), m)] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) ∧
      Records P' (fun i => p.inp (key V + i)) base (rw1 q.inp) ∧
      q.inp (lamports (A1 + room recordWords)) = p.inp (lamports (A1 + room recordWords)) + .ofNat m := by
  unfold claimF at h
  simp only [on_append] at h
  obtain ⟨r, h1, h⟩ := h
  unfold claimChecks shape mine sameX sameW at h1
  places at h1
  take_apart [] at h1
  subst h1
  have lt : (p.inp (k + 2)).toNat < (p.inp 3422).toNat := by assumption
  have ad := exit_addr (i := p.inp (k + 2)) (by have := hR.most; unfold rw1 at this; places at this; omega)
  have small : (p.inp (k + 2)).toNat < 64 := by have := hR.most; unfold rw1 at this; places at this; omega
  generalize hi : (p.inp (k + 2)).toNat = i at *
  unfold claimPays pay at h
  places at h
  take_apart [ad] at h
  subst h
  obtain ⟨ex, due⟩ := hR.exits i (by unfold rw1; places; exact lt)
  unfold rw1 at ex due
  places at ex due
  simp only [← Nat.add_assoc, Nat.reduceAdd] at ex due
  have some_ : UInt64.ofNat 1 = p.inp (3432 + 8 * i + 5) := by assumption
  have fresh_ : base + i ∉ P.v.claimed := fun h => by rw [ite_eq_left h, ← some_] at due; exact absurd due (by decide)
  have rich : (p.inp (3432 + 8 * i + 4)).toNat ≤ (p.inp 15).toNat := by assumption
  have a3 := hP.held
  unfold vw at a3; places at a3
  have who : dgF p.inp (key (A1 + room recordWords)) = dgF (fun j => p.inp (3416 + j)) (16 + 8 * i) := by
    refine dgF_congr fun j hj => ?_
    places
    simp only [← Nat.add_assoc, Nat.reduceAdd]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.add_zero] at * <;> assumption
  refine ⟨(p.inp (3432 + 8 * i + 4)).toNat, _, .rest P [(_, _)] _ (.claim P.v (base + i) _ _ (by rw [who]; exact ex) fresh_ (by omega)) rfl rfl rfl,
    hP.claim (a := p.inp (3432 + 8 * i + 4)) (by omega) ?_ ?_ fun j hj a b => ?_, ⟨?_, fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · places; far []
  · unfold vw; places; far []
  · unfold vw; places; far []
  · have := hR.tag; unfold rw1 at *; places at *; far []; exact this
  · have := hR.vault j hj; unfold rw1 at *; places at *; far []; exact this
  · have := hR.most; unfold rw1 at *; places at *; far []; exact this
  · have := hR.left; have u := unpaid_claim (claimed := P.v.claimed) fresh_ lt
    unfold rw1 at *; places at *; far []
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat, UInt64.reduceOfNat]; omega))]
    simp only [UInt64.reduceToNat, UInt64.reduceOfNat]
    show _ = unpaid ((base + i) :: P.v.claimed) base _
    omega
  · have hj : j < (p.inp 3422).toNat := by unfold rw1 at hj; places at hj; revert hj; far []; exact id
    obtain ⟨e1, e2⟩ := hR.exits j (by unfold rw1; places; exact hj)
    have most := hR.most
    unfold rw1 at *; places at *
    constructor
    · refine e1.trans ?_
      unfold dgF; far []
    · by_cases c : j = i
      · subst c; rw [show 3416 + (16 + 8 * j + 5) = 3432 + 8 * j + 5 by omega]; far []
        rw [ite_eq_left (List.mem_cons_self)]; rfl
      · far []
        rw [e2]; simp only [List.mem_cons, show base + j ≠ base + i by omega, false_or]
  · places; far []; rw [UInt64.ofNat_toNat]

/-- **A record is closed only when each of its exits is claimed.** -/
theorem close_ok {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (h : closeF.on callsOn p = .ok q) {P : Port} {at_ : Nat → UInt64} {base : Nat}
    (hR : Records P at_ base fun i => p.inp (dat V + i)) : ∀ i, i < (p.inp (dat V + 6)).toNat → base + i ∈ P.v.claimed := by
  unfold closeF shape mine sameX sameW at h
  places at h
  take_apart [] at h
  have z : UInt64.ofNat 0 = p.inp 19 := by assumption
  have := hR.left
  places at this ⊢
  rw [← z] at this
  exact unpaid_none this.symm

#assert_std_axioms claim_acts close_ok

end SolanaLift.Vault.Core
