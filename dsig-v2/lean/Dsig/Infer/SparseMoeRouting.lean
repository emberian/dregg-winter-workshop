import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Infer.SparseMoeRouting`: which experts a mixture-of-experts router selects

A router gives `E` experts integer logits `g`. Expert `a` ranks above expert `b` when its logit is
larger, or when the logits are equal and `a < b` (`Beats`); this is a strict total order, so for
every `k ≤ E` there is one set of `k` experts that all rank above the rest (`IsTopK`,
`topK_routing_sound`).

A claimed set `S` is checked with one integer per expert. Fix a threshold expert `t ∈ S`, and let
the slack of `e` be `(g e - g t) E + (t - e)` for `e ∈ S` and `(g t - g e) E + (e - t) - 1`
otherwise (`slack`). All `E` slacks are nonnegative for some `t ∈ S` exactly when every member of `S`
ranks above every other expert (`threshold_characterizes_topK`). Comparing all pairs would take
`k (E - k)` checks.

`slack_of_field` moves a check to a prime field: a slack known only modulo `p` is nonnegative when a
range-checked representative below `2^w` exists and the slack is above `2^w - p`.
-/
namespace Dsig.Infer.SparseMoeRouting

set_option autoImplicit false

/-- `a` ranks above `b`: a larger logit, or an equal logit and a smaller index. -/
def Beats (g : Nat → Int) (a b : Nat) : Prop := g b < g a ∨ (g a = g b ∧ a < b)

instance (g : Nat → Int) (a b : Nat) : Decidable (Beats g a b) := by
  unfold Beats; infer_instance

theorem Beats.asymm {g : Nat → Int} {a b : Nat} (h : Beats g a b) : ¬ Beats g b a := by
  unfold Beats at *; omega

theorem Beats.trans {g : Nat → Int} {a b c : Nat} (h : Beats g a b) (h' : Beats g b c) :
    Beats g a c := by
  unfold Beats at *; omega

theorem beats_total (g : Nat → Int) (a b : Nat) : a = b ∨ Beats g a b ∨ Beats g b a := by
  unfold Beats; omega

/-- `S` lists `k` distinct experts below `E`, each ranking above every expert outside `S`. -/
structure IsTopK (g : Nat → Int) (E k : Nat) (S : List Nat) : Prop where
  nodup : S.Nodup
  length : S.length = k
  bound : ∀ e ∈ S, e < E
  above : ∀ e ∈ S, ∀ j, j < E → j ∉ S → Beats g e j

theorem length_le_of_subset : ∀ (l m : List Nat), l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a (by simp)
    have hn' := List.nodup_cons.mp hn
    have := length_le_of_subset l (m.erase a) hn'.2 (fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => hn'.1 (by rw [← h]; exact hx))).mpr (hs x (by simp [hx])))
    have hl := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- A list of distinct elements of `m`, as long as `m`, has every element of `m`. -/
theorem subset_of_length {l m : List Nat} (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ m)
    (hlen : m.length ≤ l.length) : ∀ x ∈ m, x ∈ l := by
  intro x hx
  refine Classical.byContradiction fun hxl => ?_
  have := length_le_of_subset (x :: l) m (List.nodup_cons.mpr ⟨hxl, hn⟩) (by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact h ▸ hx
    · exact hs y h)
  simp only [List.length_cons] at this
  omega

/-- Two top-`k` sets of the same logits have the same members. -/
theorem topK_routing_sound {g : Nat → Int} {E k : Nat} {S S' : List Nat}
    (h : IsTopK g E k S) (h' : IsTopK g E k S') : ∀ e, e ∈ S ↔ e ∈ S' := by
  have key : ∀ {A B : List Nat}, IsTopK g E k A → IsTopK g E k B → ∀ e ∈ A, e ∈ B := by
    intro A B hA hB e he
    refine Classical.byContradiction fun heB => ?_
    have hBA : ∀ x ∈ B, x ∈ A := fun x hx =>
      Classical.byContradiction fun hxA =>
        (hA.above e he x (hB.bound x hx) hxA).asymm (hB.above x hx e (hA.bound e he) heB)
    exact heB (subset_of_length hB.nodup hBA (by rw [hA.length, hB.length]; exact Nat.le_refl _) e he)
  exact fun e => ⟨key h h' e, key h' h e⟩

/-! ## One threshold, `E` comparisons -/

/-- The integer checked for expert `e` against threshold expert `t`. -/
def slack (g : Nat → Int) (E : Nat) (S : List Nat) (t e : Nat) : Int :=
  if e ∈ S then (g e - g t) * E + ((t : Int) - e) else (g t - g e) * E + ((e : Int) - t) - 1

/-- The checked integers, one per expert. -/
def slacks (g : Nat → Int) (E : Nat) (S : List Nat) (t : Nat) : List Int :=
  (List.range E).map (slack g E S t)

theorem slacks_length (g : Nat → Int) (E : Nat) (S : List Nat) (t : Nat) :
    (slacks g E S t).length = E := by simp [slacks]

theorem lex_nonneg {d r E : Int} (h1 : -E ≤ r) (h2 : r < E) :
    0 ≤ d * E + r ↔ 0 < d ∨ (d = 0 ∧ 0 ≤ r) := by
  have hE : 0 ≤ E := by omega
  rcases Int.lt_trichotomy d 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show d ≤ -1 by omega) hE
    omega
  · subst h; simp
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hE
    omega

theorem slack_in {g : Nat → Int} {E : Nat} {S : List Nat} {t e : Nat} (ht : t < E) (he : e < E)
    (hS : e ∈ S) : 0 ≤ slack g E S t e ↔ e = t ∨ Beats g e t := by
  unfold slack Beats
  rw [ite_eq_left hS, lex_nonneg (by omega) (by omega)]
  constructor
  · intro h
    omega
  · rintro (h | h)
    · subst h; omega
    · omega

theorem slack_out {g : Nat → Int} {E : Nat} {S : List Nat} {t e : Nat} (ht : t < E) (he : e < E) (hS : e ∉ S) :
    0 ≤ slack g E S t e ↔ Beats g t e := by
  unfold slack Beats
  rw [ite_eq_right hS, Int.add_sub_assoc, lex_nonneg (by omega) (by omega)]
  constructor <;> intro h <;> rcases h with h | h <;> omega

/-- A nonempty list has a member that every other member ranks above. -/
theorem exists_last (g : Nat → Int) : ∀ (S : List Nat), S ≠ [] →
    ∃ t ∈ S, ∀ e ∈ S, e = t ∨ Beats g e t
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨t, ht, hall⟩ := exists_last g (b :: l) (by simp)
    rcases beats_total g a t with h | h | h
    · exact ⟨t, List.mem_cons_of_mem _ ht, fun e he => by
        rcases List.mem_cons.mp he with h' | h'
        · exact .inl (h'.trans h)
        · exact hall e h'⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, fun e he => by
        rcases List.mem_cons.mp he with h' | h'
        · exact .inr (h' ▸ h)
        · exact hall e h'⟩
    · exact ⟨a, by simp, fun e he => by
        rcases List.mem_cons.mp he with h' | h'
        · exact .inl h'
        · rcases hall e h' with h'' | h''
          · exact .inr (h'' ▸ h)
          · exact .inr (h''.trans h)⟩

/-- `k` distinct experts are the top `k` exactly when some member serves as a threshold for which
all `E` slacks are nonnegative. -/
theorem threshold_characterizes_topK {g : Nat → Int} {E k : Nat} {S : List Nat} (hk : 0 < k)
    (hn : S.Nodup) (hl : S.length = k) (hb : ∀ e ∈ S, e < E) :
    (∃ t ∈ S, ∀ v ∈ slacks g E S t, 0 ≤ v) ↔ IsTopK g E k S := by
  constructor
  · rintro ⟨t, ht, hv⟩
    have hs : ∀ e, e < E → 0 ≤ slack g E S t e := fun e he =>
      hv _ (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩)
    refine ⟨hn, hl, hb, fun e he j hj hjS => ?_⟩
    have h1 := (slack_out (hb t ht) hj hjS).mp (hs j hj)
    rcases (slack_in (hb t ht) (hb e he) he).mp (hs e (hb e he)) with h | h
    · exact h ▸ h1
    · exact h.trans h1
  · intro h
    obtain ⟨t, ht, hall⟩ := exists_last g S (by intro h0; simp [h0] at hl; omega)
    refine ⟨t, ht, fun v hv => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have he := List.mem_range.mp he
    by_cases hS : e ∈ S
    · exact (slack_in (hb t ht) he hS).mpr (hall e hS)
    · exact (slack_out (hb t ht) he hS).mpr (h.above t ht e he hS)

/-- What a receiver concludes: a set that passes has exactly the members of any top-`k` set. -/
theorem accepted_routing_exact {g : Nat → Int} {E k : Nat} {S R : List Nat} {t : Nat} (hk : 0 < k)
    (hn : S.Nodup) (hl : S.length = k) (hb : ∀ e ∈ S, e < E) (ht : t ∈ S)
    (hv : ∀ v ∈ slacks g E S t, 0 ≤ v) (hR : IsTopK g E k R) : ∀ e, e ∈ S ↔ e ∈ R :=
  topK_routing_sound ((threshold_characterizes_topK hk hn hl hb).mp ⟨t, ht, hv⟩) hR

/-- A slack `s` known modulo `p` is its range-checked representative `v`, hence nonnegative. -/
theorem slack_of_field {p s v : Int} {w : Nat} (hmod : (s - v) % p = 0) (h0 : 0 ≤ v)
    (hw : v < 2 ^ w) (hlo : 2 ^ w - p < s) (hhi : s < p) : s = v := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hmod
  have hp : 0 < p := by omega
  rcases Int.lt_trichotomy c 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.le_of_lt hp)
    omega
  · subst h; simp at hc; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.le_of_lt hp)
    omega

/-! ## Weakened checks -/

/-- Logits of the examples: experts 1 and 3 tie at 7. -/
def demo (e : Nat) : Int := [5, 7, 2, 7, 6].getD e 0

example : ∀ v ∈ slacks demo 5 [1, 3] 3, 0 ≤ v := by decide

/-- Expert 4 (the third) put in place of expert 3 (the second) fails at every threshold. -/
#tooth tooth_swap_to_next_expert :
    ∀ t ∈ [1, 4], ∃ v ∈ slacks demo 5 [1, 4] t, v < 0 := by decide

/-- Without the index term, both ends of a tie pass as the top one. -/
#tooth tooth_tie_without_index :
    (∀ j, j < 5 → j ≠ 1 → demo j ≤ demo 1) ∧ (∀ j, j < 5 → j ≠ 3 → demo j ≤ demo 3) := by decide

/-- Without distinctness, one expert listed twice passes as the top two. -/
#tooth tooth_duplicate_expert :
    [1, 1].length = 2 ∧ ∀ v ∈ slacks demo 5 [1, 1] 1, 0 ≤ v := by decide

/-- Without the lower bound on the slack, `-1` modulo 17 passes a 5-bit range check. -/
#tooth tooth_field_wrap : ((-1 : Int) - 16) % 17 = 0 ∧ (0 : Int) ≤ 16 ∧ (16 : Int) < 2 ^ 5 := by
  decide

#assert_std_axioms topK_routing_sound threshold_characterizes_topK accepted_routing_exact
  slack_of_field slacks_length tooth_swap_to_next_expert tooth_tie_without_index
  tooth_duplicate_expert tooth_field_wrap

end Dsig.Infer.SparseMoeRouting
