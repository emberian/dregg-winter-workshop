-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Alone
import SolanaLift.Vault.Sweep

/-!
# Every way the accounts can be the same

Whoever sends an instruction names its accounts, and may name one twice. `shapes c` are all the ways in which `c` accounts can coincide, and `shaped` that the accounts of a run are in one of them. So
a check of each of these, by running the handler, is one of whatever anybody sends, and no premise says that accounts differ.

`swept` runs a handler from where it begins; `leaves` is that no state it comes to has written a word that the vault's port is read from.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

/-- Each account's first of its kind. -/
def whoOf (l : List Nat) (i : Nat) : Nat := l.getD i i

def shapes : Nat → List (List Nat)
  | 0 => [[]]
  | c + 1 => (shapes c).flatMap fun l => (l ++ [c]) :: ((List.range c).filter fun j => whoOf l j = j).map fun j => l ++ [j]

theorem shaped (A : Nat → Nat) : ∀ c, ∃ l ∈ shapes c, l.length = c ∧ Same c A (whoOf l)
  | 0 => ⟨[], List.mem_singleton_self _, rfl, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | c + 1 => by
    obtain ⟨l, hl, len, S⟩ := shaped A c
    have old : ∀ x i, i < c → whoOf (l ++ [x]) i = whoOf l i := fun x i hi => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have new : ∀ x, whoOf (l ++ [x]) c = x := fun x => by
      unfold whoOf; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
    by_cases h : ∃ j, j < c ∧ whoOf l j = j ∧ A j = A c
    · obtain ⟨j, hj, e, a⟩ := h
      refine ⟨l ++ [j], ?_, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · exact List.mem_flatMap.2 ⟨l, hl, List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [e]⟩, rfl⟩)⟩
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, old _ j hj]; exact ⟨by omega, e, a.symm⟩
      · have no : ∀ {i}, i < c + 1 → whoOf (l ++ [j]) i = i → i < c := fun {i} hi e => by
          by_cases c' : i < c
          · exact c'
          · obtain rfl : i = c := by omega
            rw [new] at e; omega
        have hi := no hi ei; have hk := no hk ek
        rw [old _ _ hi] at ei; rw [old _ _ hk] at ek
        exact S.apart i k hi hk ei ek ne
    · refine ⟨l ++ [c], List.mem_flatMap.2 ⟨l, hl, List.mem_cons_self⟩, by simp [len], ⟨fun i hi => ?_, fun i k hi hk ei ek ne => ?_⟩⟩
      · by_cases c' : i < c
        · have := S.first i c'
          rw [old _ i c', old _ _ (by omega)]; exact this
        · obtain rfl : i = c := by omega
          rw [new, new]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      · by_cases c1 : i < c <;> by_cases c2 : k < c
        · rw [old _ _ c1] at ei; rw [old _ _ c2] at ek; exact S.apart i k c1 c2 ei ek ne
        · obtain rfl : k = c := by omega
          rw [old _ _ c1] at ei; exact fun a => h ⟨i, c1, ei, a⟩
        · obtain rfl : i = c := by omega
          rw [old _ _ c2] at ek; exact fun a => h ⟨k, c2, ek, a.symm⟩
        · omega

/-- The loops of a statement. -/
def Stm.loops : Stm → List Stm
  | .seq a b => a.loops ++ b.loops
  | .unless _ s => s.loops
  | .loop s t => .loop s t :: s.loops
  | _ => []

/-- Two things were found that cannot both be: a word is two constants. -/
def absurd_ (s : Sym) : Bool := s.facts.any fun l => match l with
  | [⟨.eq, v, .lit x, true⟩] => s.facts.any fun m => match m with
    | [⟨.eq, u, .lit y, true⟩] => decide (u = v ∧ x ≠ y)
    | _ => false
  | _ => false

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

theorem not_absurd {ε : Env} {U : List Nat} {s : Sym} (H : Holds ε U s g) : absurd_ s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  split at h
  · rename_i v x
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    split at h
    · rename_i u y
      have a := H.fact hl; have b := H.fact hm
      obtain ⟨rfl, ne⟩ := of_decide_eq_true h
      simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val] at a b
      exact ne (a.symm.trans b)
    · cases h
  · cases h

theorem start_tight (c : Nat) (who : Nat → Nat) {k : List Stm} : Trail.tight ⟨⟨start c who, [], k⟩, []⟩ = true := by
  simp only [Trail.tight, Sym.scoped, start, List.all_cons, List.all_nil, List.all_map, Bool.and_true, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

/-- **A handler, run from where it begins to its end.** -/
theorem swept (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (q : Same c A who) {J : List Join} {h : Stm} {n k d : Nat} {outs : List Trail}
    (e : sweep (regions c who) J n ⟨⟨start c who, [], [h]⟩, []⟩ = some outs) (r : h.eval S statements (k + 1) d g = .ok g') :
    ∃ o ∈ outs, ∃ ε, ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regions c who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regions c who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regions c who) := by
  have low : ∀ r ∈ regions c who, 1 ≤ r → r ≤ 32 → input ≤ baseOf A D l r := fun r hr h1 h2 => by
    have := B.walked.few
    rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · rw [base_acct (by omega)]; have := B.walked.walk.low i hi; omega
  obtain ⟨o, ho, ε, G, H, l, v⟩ := sweep_sound T Y n e (start_tight c who) (start_holds B.flat B.walked q) ⟨start_long B.walked, low⟩ (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one r)
  exact ⟨o, ho, ε, G.base, G.ext, G.g0, H, l, v⟩

/-- Run for `c` accounts in every shape, each state that it comes to is as `ok` says, but for those that cannot be. -/
def sweeps (c : Nat) (J : (Nat → Nat) → List Join) (h : Stm) (n : Nat) (ok : (Nat → Nat) → Trail → Bool) : Bool :=
  (shapes c).all fun l => match sweep (regions c (whoOf l)) (J (whoOf l)) n ⟨⟨start c (whoOf l), [], [h]⟩, []⟩ with
    | some outs => outs.all fun o => absurd_ o.at_.sym || ok (whoOf l) o
    | none => false

theorem sweeps_ok (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {J : (Nat → Nat) → List Join} {h : Stm} {n k d : Nat} {ok : (Nat → Nat) → Trail → Bool} (e : sweeps c J h n ok = true)
    (r : h.eval S statements (k + 1) d g = .ok g') : ∃ who o ε, Same c A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regions c who) o.at_.sym g' ∧
      (∀ x ∈ o.at_.log, x.holds S ε (regions c who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regions c who) := by
  obtain ⟨w, hw, -, q⟩ := shaped A c
  have := List.all_eq_true.mp e w hw
  split at this
  · rename_i outs ho
    obtain ⟨o, hm, ε, r⟩ := swept T Y B q ho r
    have k := List.all_eq_true.mp this o hm
    rw [not_absurd r.2.2.2.1, Bool.false_or] at k
    exact ⟨_, o, ε, q, k, r⟩
  · cases this

/-- **Whatever accounts are given, such a handler leaves the port**: the vault, which is account `i`, or the one before it that is the same. -/
theorem leaves_port (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {J : (Nat → Nat) → List Join} {h : Stm} {n k d i : Nat} (hi : i < c) (e : sweeps c J h n (fun who o => untouches o.at_ (who i + 1)) = true)
    (r : h.eval S statements (k + 1) d g = .ok g') {P : Port} {rent : Nat} (hV : Held P rent g (A i)) : Held P rent g' (A i) ∧ TagSame g g' := by
  obtain ⟨who, o, ε, q, says, eb, -, e0, K, -, -⟩ := sweeps_ok T Y B e r
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first i hi
  rw [f3] at hV ⊢
  exact untouched K eb e0 (i := who i) (by omega) (mem_regions.2 (.inl rfl)) (mem_regions.2 (.inr (.inr (.inr ⟨who i, by omega, f2, rfl⟩)))) says hV

end
#assert_std_axioms shaped sweeps_ok leaves_port
end SolanaLift.Vault
