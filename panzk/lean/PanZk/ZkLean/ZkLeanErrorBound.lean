-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.Counting
import PanZk.ZkLean.ZkLeanTraceReceiver

/-!
# `PanZk.ZkLean.ZkLeanErrorBound`: how likely the two exceptions of the receiver's theorem are

`trace_receiver_sound` leaves a hash event and a link check that passes on few coins. This module counts both.
A function with random values answers `q` distinct queries with a uniform word of `q` hash values, whatever
strategy chose the queries, so a probability is a count of words divided by their number.
-/

namespace PanZk.ZkLean.ErrorBound

open Dsig.ConcreteSecurity Dsig.Piop Dsig.Piop.Twist PanZk.Zkvm.SemVmLinks
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- A hash value as a number below `2^256`, first word on top. -/
def code (h : Hash256) : Nat :=
  h.1.toNat * 2 ^ 192 + h.2.1.toNat * 2 ^ 128 + h.2.2.1.toNat * 2 ^ 64 + h.2.2.2.toNat

theorem code_lt (h : Hash256) : code h < 2 ^ 256 := by
  have := h.1.isLt; have := h.2.1.isLt; have := h.2.2.1.isLt; have := h.2.2.2.isLt
  unfold code
  omega

theorem code_inj {h k : Hash256} (e : code h = code k) : h = k := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', c', d'⟩ := k
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  have := a'.isLt; have := b'.isLt; have := c'.isLt; have := d'.isLt
  simp only [code] at e
  simp only [Prod.mk.injEq]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_,
    BitVec.eq_of_toNat_eq ?_⟩ <;> omega

/-- Only a repeated answer or the empty-slot digest. -/
def badAnswers (w : List Nat) : Bool :=
  hasDup w || w.any (fun v => v == 0)

theorem badAnswers_examples :
    badAnswers [code (domExprNode, 1#64, 0#64, 0#64), 1] = false ∧
    badAnswers [1, 1] = true ∧ badAnswers [0] = true := by decide

private theorem hasDup_of_two {α : Type} (f : α → Nat) {x y : α} (ne : x ≠ y) (e : f x = f y) :
    ∀ {l : List α}, x ∈ l → y ∈ l → hasDup (l.map f) = true
  | [], hx, _ => absurd hx List.not_mem_nil
  | a :: l, hx, hy => by
    simp only [List.map_cons, hasDup, Bool.or_eq_true, List.any_eq_true, List.mem_map, beq_iff_eq]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl ne
      · exact .inl ⟨_, ⟨y, hy', rfl⟩, e.symm⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inl ⟨_, ⟨x, hx', rfl⟩, e⟩
      · exact .inr (hasDup_of_two f ne e hx' hy')

/-- **The answers show that no hash event occurred.** The blocks may have been chosen one after another, each from
the answers before it. -/
theorem no_hashEvent (H : Sponge64) (blocks : List Block64)
    (good : badAnswers (blocks.map fun x => code (H x)) = false) : ¬ HashEvent H (fun x => x ∈ blocks) := by
  intro h
  suffices bad : badAnswers (blocks.map fun x => code (H x)) = true from
    absurd (good.symm.trans bad) (by decide)
  simp only [badAnswers, Bool.or_eq_true, List.any_eq_true, List.mem_map, beq_iff_eq]
  rcases h with ⟨x, y, hx, hy, ne, e⟩ | ⟨x, hx, e⟩
  · exact .inl (hasDup_of_two (fun x => code (H x)) ne (congrArg code e) hx hy)
  · refine .inr ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    simp only [e, code, zeroHash256, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem badCount_le (D q : Nat) (hD : 0 < D) :
    (words D q).countP badAnswers * (2 * D) ≤
      (q * (q - 1) + 2 * q) * D ^ q := by
  have dup := dup_words_le D q
  have zero := hit_words_le D q (fun v => v == 0)
  rw [countP_beq_range hD, Nat.mul_one] at zero
  have all : (words D q).countP badAnswers ≤ dupCount D q + hitCount D q (fun v => v == 0) :=
    countP_or_le _ _ _
  have scale := Nat.mul_le_mul_right D all
  rw [Nat.add_mul] at scale
  rw [Nat.mul_assoc] at dup
  rw [Nat.add_mul, Nat.mul_assoc 2 q, Nat.mul_left_comm]
  omega

/-- Of the equally likely words of `q` answers on distinct queries, at most the
fraction `q (q - 1) / 2^257 + q / 2^256` contains a collision or zero. -/
theorem badAnswers_le (q : Nat) :
    (words (2 ^ 256) q).countP badAnswers * 2 ^ 257 ≤
      (q * (q - 1) + 2 * q) * (2 ^ 256) ^ q := by
  exact badCount_le (2 ^ 256) q (Nat.two_pow_pos 256)

private theorem sum_le_const {α : Type} (f : α → Nat) (s B : Nat) (h : ∀ a, f a * s ≤ B) :
    ∀ l : List α, (l.map f).sum * s ≤ l.length * B
  | [] => by simp
  | a :: l => by
    have := sum_le_const f s B h l
    have := h a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **An attempt that depends on the past.** Each history fixes a table and so a link check that passes on few
coins. Over all histories and all coins, the check passes on the same fraction. -/
theorem attempt_passes_le {R History : Type} (S : List R) (histories : List History) (k : Nat)
    (check : History → CoinCheck R) (hk : ∀ h, (check h).coins = k) (small : ∀ h, (check h).Small S) :
    (histories.flatMap fun h => ((tuples S k).map fun z => (h, z))).countP
        (fun o => (check o.1).pass o.2) * S.length ≤
      k * (histories.length * S.length ^ k) := by
  have each (h : History) : ((tuples S k).map fun z => (h, z)).countP (fun o => (check o.1).pass o.2) * S.length ≤
      k * S.length ^ k := by
    have := small h
    unfold CoinCheck.Small at this
    rw [hk h] at this
    rwa [List.countP_map, List.countP_eq_length_filter]
  have := sum_le_const _ _ _ each histories
  rw [List.countP_flatMap]
  calc _ ≤ histories.length * (k * S.length ^ k) := this
    _ = _ := Nat.mul_left_comm ..

private theorem union_count {Ω : Type} (outcomes : List Ω) (s N : Nat) :
    ∀ l : List ((Ω → Bool) × Nat), (∀ p ∈ l, outcomes.countP p.1 * s ≤ p.2 * N) →
      outcomes.countP (fun o => l.any fun p => p.1 o) * s ≤ (l.map (·.2)).sum * N
  | [], _ => by simp
  | p :: l, h => by
    have head := h p List.mem_cons_self
    have tail := union_count outcomes s N l fun p hp => h p (List.mem_cons_of_mem _ hp)
    have := Nat.mul_le_mul_right s (countP_or_le outcomes p.1 (fun o => l.any fun p => p.1 o))
    simp only [List.any_cons, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

/-- **The total error.** `outcomes` lists the equally likely outcomes of an experiment with `q` attempts and `q`
hash queries. A wrong acceptance is a failure of the argument system, one of the listed link checks that passes in one
of the attempts although its link does not hold, or a hash event. If each link check passes on its fraction `k / s` of
the outcomes, and the hash event has the bound of `badAnswers_le`, then the fraction of wrong acceptances is at most
the sum: the argument system's, `q · Σ k / s`, and the hash term. -/
theorem total_error_le {Ω : Type} (outcomes : List Ω) (q s : Nat) (wrong argument event : Ω → Bool)
    (links : List ((Nat → Ω → Bool) × Nat))
    (cases : ∀ o, wrong o = true → argument o = true ∨
      (∃ j, j < q ∧ ∃ c ∈ links, c.1 j o = true) ∨ event o = true)
    (link : ∀ j, j < q → ∀ c ∈ links, outcomes.countP (c.1 j) * s ≤ c.2 * outcomes.length)
    (hash : outcomes.countP event * 2 ^ 257 ≤
      (q * (q - 1) + 2 * q) * outcomes.length) :
    outcomes.countP wrong * (s * 2 ^ 257) ≤
      outcomes.countP argument * (s * 2 ^ 257) +
      q * (links.map (·.2)).sum * outcomes.length * 2 ^ 257 +
      (q * (q - 1) + 2 * q) * outcomes.length * s := by
  have attempts : ∀ m, m ≤ q →
      outcomes.countP (fun o => (List.range m).any fun j => links.any fun c => c.1 j o) * s ≤
        m * (links.map (·.2)).sum * outcomes.length := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have one := union_count outcomes s outcomes.length (links.map fun c => (c.1 m, c.2)) (by
        intro p hp
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact link m (by omega) c hc)
      have rest := ih (by omega)
      have both := Nat.mul_le_mul_right s (countP_or_le outcomes
        (fun o => (List.range m).any fun j => links.any fun c => c.1 j o) (fun o => links.any fun c => c.1 m o))
      simp only [List.any_map, List.map_map, Function.comp_def] at one
      simp only [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        Nat.add_mul, Nat.one_mul] at *
      omega
  have cover : outcomes.countP wrong ≤ outcomes.countP argument +
      (outcomes.countP (fun o => (List.range q).any fun j => links.any fun c => c.1 j o) +
        outcomes.countP event) := by
    refine Nat.le_trans (countP_mono (r := fun o => argument o ||
      (((List.range q).any fun j => links.any fun c => c.1 j o) || event o)) ?_)
      (Nat.le_trans (countP_or_le _ _ _) (Nat.add_le_add_left (countP_or_le _ _ _) _))
    intro o ho
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
    exact cases o ho
  have a := Nat.mul_le_mul_right (2 ^ 257) (attempts q (Nat.le_refl q))
  have b := Nat.mul_le_mul_right s hash
  calc outcomes.countP wrong * (s * 2 ^ 257)
      ≤ _ := Nat.mul_le_mul_right _ cover
    _ = outcomes.countP argument * (s * 2 ^ 257) +
        (outcomes.countP (fun o => (List.range q).any fun j => links.any fun c => c.1 j o) * s * 2 ^ 257 +
          outcomes.countP event * 2 ^ 257 * s) := by
        rw [Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc (outcomes.countP fun o => (List.range q).any _) s,
          Nat.mul_assoc (outcomes.countP event), Nat.mul_comm (2 ^ 257) s]
    _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add a b) _

end PanZk.ZkLean.ErrorBound

#assert_std_axioms PanZk.ZkLean.ErrorBound.badAnswers_examples
  PanZk.ZkLean.ErrorBound.no_hashEvent PanZk.ZkLean.ErrorBound.badAnswers_le
  PanZk.ZkLean.ErrorBound.attempt_passes_le PanZk.ZkLean.ErrorBound.total_error_le
