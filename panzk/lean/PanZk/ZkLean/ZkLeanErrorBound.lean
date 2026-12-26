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

/-- The hash values that begin like an expression entry. They are `2^160` consecutive numbers. -/
def nodeLike (v : Nat) : Bool :=
  decide (domExprNode.toNat * 2 ^ 192 ≤ v ∧ v < domExprNode.toNat * 2 ^ 192 + 2 ^ 160)

private theorem nodeLike_code (h : Hash256) (tag : h.1 = domExprNode) (small : h.2.1.toNat < 2 ^ 32) :
    nodeLike (code h) = true := by
  have c := h.2.2.1.isLt
  have d := h.2.2.2.isLt
  unfold nodeLike code
  rw [tag]
  generalize domExprNode.toNat = t at *
  generalize h.2.1.toNat = b at *
  generalize h.2.2.1.toNat = c at *
  generalize h.2.2.2.toNat = d at *
  exact decide_eq_true ⟨by omega, by omega⟩

/-- A repeated answer, the answer zero, or an answer that begins like an expression entry. -/
def badAnswers (w : List Nat) : Bool :=
  hasDup w || (w.any (fun v => v == 0) || w.any nodeLike)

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
  rcases h with ⟨x, y, hx, hy, ne, e⟩ | ⟨x, hx, e⟩ | ⟨x, hx, tag, small⟩
  · exact .inl (hasDup_of_two (fun x => code (H x)) ne (congrArg code e) hx hy)
  · refine .inr (.inl ⟨_, ⟨x, hx, rfl⟩, ?_⟩)
    simp only [e, code, zeroHash256, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
  · refine .inr (.inr ⟨_, ⟨x, hx, rfl⟩, ?_⟩)
    exact nodeLike_code (H x) tag small

private theorem interval_count (lo T : Nat) : ∀ D : Nat,
    (List.range D).countP (fun v => decide (lo ≤ v ∧ v < lo + T)) = min D (lo + T) - min D lo
  | 0 => by simp
  | D + 1 => by
    rw [List.range_succ, List.countP_append, interval_count lo T D]
    by_cases h : lo ≤ D ∧ D < lo + T
    · simp only [List.countP_cons, List.countP_nil, h, and_self, decide_true, ite_true]
      omega
    · simp only [List.countP_cons, List.countP_nil, h, decide_false, Bool.false_eq_true, ite_false]
      omega

/-- The three unions over an alphabet of `D` values of which at most `T` are in the last target. -/
private theorem badCount_le (D q T : Nat) (hD : 0 < D) (node : Nat → Bool) (width : (List.range D).countP node ≤ T) :
    (words D q).countP (fun w => hasDup w || (w.any (fun v => v == 0) || w.any node)) * (2 * D) ≤
      (q * (q - 1) + 2 * q * (1 + T)) * D ^ q := by
  have dup := dup_words_le D q
  have zero := hit_words_le D q (fun v => v == 0)
  have last := Nat.le_trans (hit_words_le D q node) (Nat.mul_le_mul_right (D ^ q) (Nat.mul_le_mul_left q width))
  rw [countP_beq_range hD] at zero
  have all : (words D q).countP (fun w => hasDup w || (w.any (fun v => v == 0) || w.any node)) ≤
      dupCount D q + (hitCount D q (fun v => v == 0) + hitCount D q node) :=
    Nat.le_trans (countP_or_le _ _ _) (Nat.add_le_add_left (countP_or_le _ _ _) _)
  have scale := Nat.mul_le_mul_right D all
  rw [Nat.add_mul, Nat.add_mul] at scale
  have split : (q * (q - 1) + 2 * q * (1 + T)) * D ^ q =
      q * (q - 1) * D ^ q + 2 * (q * 1 * D ^ q) + 2 * (q * T * D ^ q) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]
  rw [split, Nat.mul_left_comm]
  rw [Nat.mul_assoc] at dup
  omega

private theorem nodeLike_count : (List.range (2 ^ 256)).countP nodeLike ≤ 2 ^ 160 := by
  unfold nodeLike
  generalize domExprNode.toNat * 2 ^ 192 = lo
  generalize 2 ^ 160 = T
  generalize 2 ^ 256 = D
  rw [interval_count]
  omega

/-- **The bound for a random function.** Of the words of `q` answers, the fraction with a hash event is at most
`(q (q - 1) + 2 q (1 + 2^160)) / 2^257`. -/
theorem badAnswers_le (q : Nat) :
    (words (2 ^ 256) q).countP badAnswers * 2 ^ 257 ≤
      (q * (q - 1) + 2 * q * (1 + 2 ^ 160)) * (2 ^ 256) ^ q := by
  have h := badCount_le (2 ^ 256) q (2 ^ 160) (Nat.two_pow_pos 256) nodeLike nodeLike_count
  have e : 2 * 2 ^ 256 = 2 ^ 257 := by decide
  rw [e] at h
  unfold badAnswers
  exact h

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
      (q * (q - 1) + 2 * q * (1 + 2 ^ 160)) * outcomes.length) :
    outcomes.countP wrong * (s * 2 ^ 257) ≤
      outcomes.countP argument * (s * 2 ^ 257) +
      q * (links.map (·.2)).sum * outcomes.length * 2 ^ 257 +
      (q * (q - 1) + 2 * q * (1 + 2 ^ 160)) * outcomes.length * s := by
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

#assert_std_axioms PanZk.ZkLean.ErrorBound.no_hashEvent PanZk.ZkLean.ErrorBound.badAnswers_le
  PanZk.ZkLean.ErrorBound.attempt_passes_le PanZk.ZkLean.ErrorBound.total_error_le
