-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.PermutationWorlds
import Dsig.Prelude.CountingGame

/-!
# Lazy sampling of the two directions of the opening's random permutation

Condition on a list of already exposed edges. The fibers of a fresh
query have exactly equal sizes over unused replies. The change of world
exchanges output labels for forward queries and input labels for inverse
queries. The log always contains pairs in forward order.
-/

namespace Dsig.Spine.FiatShamir.Lazy
open Dsig.Emit Dsig.ConcreteSecurity Dsig.Prelude.CountingGame
set_option autoImplicit false
set_option exponentiation.threshold 2048

abbrev S := KeccakState
abbrev Log := List (S × S)

open scoped Classical

/-- `true` selects the inverse direction. -/
def answer (b : Bool) (σ : World) : S → S :=
  if b then ofOrderingInv σ else ofOrdering σ

def edge (b : Bool) (x y : S) : S × S := if b then (y, x) else (x, y)

def key (b : Bool) (e : S × S) : S := if b then e.2 else e.1

def Seen (l : Log) (b : Bool) (x : S) : Prop := x ∈ l.map (key b)

def Matches (l : Log) (σ : World) : Prop :=
  ∀ e ∈ l, ofOrdering σ e.1 = e.2

noncomputable def worlds (l : Log) := (orderings allStates).filter fun σ => decide (Matches l σ)

theorem mem_worlds {l : Log} {σ : World} :
    σ ∈ worlds l ↔ σ ∈ orderings allStates ∧ Matches l σ := by
  rw [worlds, List.mem_filter, decide_eq_true_eq]

theorem worlds_nil : worlds [] = orderings allStates := by
  simp [worlds, Matches]

theorem edge_iff {σ : World} (hs : σ ∈ orderings allStates) (b : Bool) (x y : S) :
    ofOrdering σ (edge b x y).1 = (edge b x y).2 ↔ answer b σ x = y := by
  cases b
  · exact Iff.rfl
  · change ofOrdering σ y = x ↔ ofOrderingInv σ x = y
    exact ⟨fun h => h ▸ world_left hs y, fun h => h ▸ world_right hs x⟩

private theorem edge_keys (b : Bool) (e : S × S) :
    edge b (key b e) (key (!b) e) = e := by cases b <;> rfl

theorem worlds_step (l : Log) (b : Bool) (x y : S) :
    worlds (edge b x y :: l) = (worlds l).filter (fun σ => decide (answer b σ x = y)) := by
  rw [worlds, worlds, List.filter_filter]
  apply List.filter_congr
  intro σ hσ
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Matches, List.forall_mem_cons, edge_iff hσ]

private noncomputable def exchange (y z v : S) : S :=
  if v = y then z else if v = z then y else v

private theorem exchange_twice (y z v : S) : exchange y z (exchange y z v) = v := by
  unfold exchange
  split <;> split <;> grind

private theorem exchange_inj (y z : S) : Function.Injective (exchange y z) := by
  intro a b e
  rw [← exchange_twice y z a, e, exchange_twice]

private def label (b : Bool) (σ : World) (y : S) : S := if b then ofOrdering σ y else y

/-- Change the answer labels in the chosen direction. -/
private noncomputable def changeWorld (b : Bool) (y z : S) (σ : World) : World :=
  σ.map (exchange (label b σ y) (label b σ z))

private theorem change_mem {σ : World} (hs : σ ∈ orderings allStates) (b : Bool) (y z : S) :
    changeWorld b y z σ ∈ orderings allStates := by
  let f := exchange (label b σ y) (label b σ z)
  have nd := (mem_orderings.mp hs).symm.nodup allStates_nodup
  have nd' : (σ.map f).Nodup := nd.map f fun _ _ h e => h (exchange_inj _ _ e)
  apply mem_orderings.mpr
  apply (List.perm_ext_iff_of_nodup nd' allStates_nodup).mpr
  intro a
  exact ⟨fun _ => allStates_mem a, fun _ =>
    List.mem_map.mpr ⟨f a, (mem_orderings.mp hs).symm.subset (allStates_mem _), exchange_twice _ _ _⟩⟩

private theorem change_fwd {σ : World} (hs : σ ∈ orderings allStates) (b : Bool) (y z x : S) :
    ofOrdering (changeWorld b y z σ) x =
      exchange (label b σ y) (label b σ z) (ofOrdering σ x) := by
  simp only [ofOrdering, changeWorld, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (world_index hs x), Option.map_some, Option.getD_some]

private theorem change_answer {σ : World} (hs : σ ∈ orderings allStates) (b : Bool) (y z x : S) :
    answer b (changeWorld b y z σ) x = exchange y z (answer b σ x) := by
  cases b
  · exact change_fwd hs false y z x
  · change ofOrderingInv (changeWorld true y z σ) x = exchange y z (ofOrderingInv σ x)
    apply world_inj (change_mem hs true y z)
    rw [world_right (change_mem hs true y z), change_fwd hs]
    have commute (v : S) : ofOrdering σ (exchange y z v) =
        exchange (ofOrdering σ y) (ofOrdering σ z) (ofOrdering σ v) := by
      simp only [exchange, show ∀ a b, ofOrdering σ a = ofOrdering σ b ↔ a = b from
        fun _ _ => ⟨world_inj hs, congrArg _⟩]
      split <;> try rfl
      split <;> rfl
    rw [commute, world_right hs]
    exact (exchange_twice (ofOrdering σ y) (ofOrdering σ z) x).symm

private theorem change_twice {σ : World} (hs : σ ∈ orderings allStates) (b : Bool) (y z : S) :
    changeWorld b y z (changeWorld b y z σ) = σ := by
  have same (a c : S) : exchange a c ∘ exchange a c = id := funext (exchange_twice _ _)
  cases b
  · simp only [changeWorld, label, Bool.false_eq_true, ↓reduceIte, List.map_map, same, List.map_id]
  have first : ofOrdering (changeWorld true y z σ) y = ofOrdering σ z := by
    rw [change_fwd hs]
    simp [label, exchange]
  have second : ofOrdering (changeWorld true y z σ) z = ofOrdering σ y := by
    rw [change_fwd hs]
    simp [label, exchange]
  rw [changeWorld]
  simp only [label, ↓reduceIte, first, second]
  have symm (a c : S) : exchange a c = exchange c a := by
    funext v
    unfold exchange
    split <;> split <;> grind
  rw [symm (ofOrdering σ z)]
  simp only [changeWorld, label, ↓reduceIte, List.map_map, same, List.map_id]

private theorem move {σ : World} {l : Log} {b : Bool} {x y z : S}
    (hy : ¬ Seen l (!b) y) (hz : ¬ Seen l (!b) z)
    (h : σ ∈ worlds (edge b x y :: l)) :
    changeWorld b y z σ ∈ worlds (edge b x z :: l) := by
  obtain ⟨hs, hl⟩ := mem_worlds.mp h
  have hs' := change_mem hs b y z
  refine mem_worlds.mpr ⟨hs', ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · rw [edge_iff hs', change_answer hs, (edge_iff hs b x y).mp (hl _ List.mem_cons_self)]
    simp [exchange]
  · have hkey := hl e (List.mem_cons_of_mem _ he)
    rw [← edge_keys b e, edge_iff hs] at hkey
    rw [← edge_keys b e, edge_iff hs', change_answer hs, hkey]
    have hmem : Seen l (!b) (key (!b) e) := List.mem_map_of_mem he
    simp [exchange, show key (!b) e ≠ y from fun e => hy (e ▸ hmem),
      show key (!b) e ≠ z from fun e => hz (e ▸ hmem)]

/-- All unused replies have equally many completions of a partial permutation,
even when previous queries mixed the two directions. -/
theorem equal_fibers (l : Log) (b : Bool) (x y z : S)
    (hy : ¬ Seen l (!b) y) (hz : ¬ Seen l (!b) z) :
    (worlds (edge b x y :: l)).length = (worlds (edge b x z :: l)).length := by
  suffices le : ∀ u v, ¬ Seen l (!b) u → ¬ Seen l (!b) v →
      (worlds (edge b x u :: l)).length ≤ (worlds (edge b x v :: l)).length from
    Nat.le_antisymm (le y z hy hz) (le z y hz hy)
  intro u v hu hv
  let ws := worlds (edge b x u :: l)
  have nd : ws.Nodup := (nodup_orderings allStates_nodup).filter _
  have nd' : (ws.map (changeWorld b u v)).Nodup := by
    apply List.pairwise_map.mpr
    refine nd.imp_of_mem ?_
    intro σ τ hσ hτ ne eq
    exact ne ((change_twice (mem_worlds.mp hσ).1 b u v).symm.trans
      ((congrArg (changeWorld b u v) eq).trans (change_twice (mem_worlds.mp hτ).1 b u v)))
  rw [← List.length_map (f := changeWorld b u v)]
  apply nd'.length_le_of_subset
  intro τ ht
  obtain ⟨σ, hs, rfl⟩ := List.mem_map.mp ht
  exact move hu hv hs

/-- The same count as the finite counting game with a uniform index into
the list. No choice of a default element is needed for empty fibers. -/
theorem count_index {α : Type} (xs : List α) (f : α → Bool) :
    countBad xs.length xs.get f = xs.countP f := by
  have aux (n : Nat) (g : Fin n → α) : countBad n g f = (List.ofFn g).countP f := by
    induction n with
    | zero => simp [countBad]
    | succ n ih =>
      rw [List.ofFn_succ_last, List.countP_append, ← ih]
      simp only [countBad, qsum_succ, List.countP_cons, List.countP_nil, Nat.zero_add]
  rw [aux]
  exact congrArg (List.countP f) (List.ofFn_getElem (xs := xs))

theorem append_fibers (l : Log) (b : Bool) (x : S) (ys : List S)
    (nd : ys.Nodup) (cover : ∀ σ ∈ worlds l, answer b σ x ∈ ys) :
    (ys.flatMap fun y => worlds (edge b x y :: l)).Perm (worlds l) := by
  have hn : (worlds l).Nodup := (nodup_orderings allStates_nodup).filter _
  have hm (σ : World) (y : S) :
      σ ∈ worlds (edge b x y :: l) ↔ σ ∈ worlds l ∧ answer b σ x = y := by
    rw [worlds_step, List.mem_filter, decide_eq_true_eq]
  apply (List.perm_ext_iff_of_nodup _ hn).mpr
  · intro σ
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨y, _, hy⟩
      exact ((hm σ y).mp hy).1
    · intro h
      exact ⟨_, cover σ h, (hm _ _).mpr ⟨h, rfl⟩⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun y _ => by rw [worlds_step]; exact hn.filter _, nd.imp ?_⟩
    intro y z ne σ hσ τ hτ eq
    subst τ
    exact ne (((hm _ _).mp hσ).2.symm.trans ((hm _ _).mp hτ).2)

noncomputable def unused (l : Log) (b : Bool) : List S :=
  allStates.filter fun y => decide (¬ Seen l (!b) y)

private theorem fresh_reply {l : Log} {b : Bool} {x : S} (hx : ¬ Seen l b x)
    (σ : World) (hs : σ ∈ worlds l) : answer b σ x ∈ unused l b := by
  obtain ⟨hσ, hl⟩ := mem_worlds.mp hs
  refine List.mem_filter.mpr ⟨allStates_mem _, decide_eq_true ?_⟩
  intro he
  obtain ⟨e, he, h⟩ := List.mem_map.mp he
  have h₀ := hl e he
  rw [← edge_keys b e, edge_iff hσ, h] at h₀
  apply hx
  refine List.mem_map.mpr ⟨e, he, ?_⟩
  cases b
  · exact world_inj hσ h₀
  · exact (world_right hσ _).symm.trans ((congrArg (ofOrdering σ) h₀).trans (world_right hσ x))

/-- Exact lazy sampling. Given a fresh input, each unused answer has the
same multiplicity in the conditional space, for every test of that answer.
The equations are valid even for inconsistent logs of zero mass. -/
theorem fresh_uniform (l : Log) (b : Bool) (x : S) (hx : ¬ Seen l b x) :
    ∃ k, (worlds l).length = (unused l b).length * k ∧
      ∀ f : S → Bool, (worlds l).countP (fun σ => f (answer b σ x)) =
        (unused l b).countP f * k := by
  let fiber := fun y => worlds (edge b x y :: l)
  have he : ∃ k, ∀ y ∈ unused l b, (fiber y).length = k := by
    by_cases h : ∃ y, y ∈ unused l b
    · obtain ⟨y, hy⟩ := h
      exact ⟨(fiber y).length, fun z hz => equal_fibers l b x z y
        (of_decide_eq_true (List.mem_filter.mp hz).2) (of_decide_eq_true (List.mem_filter.mp hy).2)⟩
    · exact ⟨0, fun y hy => False.elim (h ⟨y, hy⟩)⟩
  obtain ⟨k, hk⟩ := he
  have perm := append_fibers l b x (unused l b) (allStates_nodup.filter _) (fresh_reply hx)
  have counts (f : S → Bool) (ys : List S) (hys : ys ⊆ unused l b) :
      (ys.flatMap fiber).countP (fun σ => f (answer b σ x)) = ys.countP f * k := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have same : (fiber y).countP (fun σ => f (answer b σ x)) = if f y then k else 0 := by
        have e : ∀ σ ∈ fiber y, answer b σ x = y := by
          intro σ hs
          exact (edge_iff (mem_worlds.mp hs).1 _ _ _).mp ((mem_worlds.mp hs).2 _ List.mem_cons_self)
        split
        · rename_i hf
          rw [← hk y (hys List.mem_cons_self)]
          exact List.countP_eq_length.mpr fun σ hs => (e σ hs).symm ▸ hf
        · rename_i hf
          exact List.countP_eq_zero.mpr fun σ hs => by rw [e σ hs]; exact hf
      rw [List.flatMap_cons, List.countP_append, same, ih (fun _ h => hys (List.mem_cons_of_mem _ h)),
        List.countP_cons, Nat.add_mul]
      split <;> simp [Nat.add_comm]
  have full (f : S → Bool) :
      (worlds l).countP (fun σ => f (answer b σ x)) = (unused l b).countP f * k := by
    rw [← counts f _ (fun _ h => h), List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact (perm.filter _).length_eq.symm
  exact ⟨k, by simpa using full (fun _ => true), full⟩

theorem unused_length (l : Log) (b : Bool) :
    allStates.length ≤ (unused l b).length + l.length := by
  let used := fun y => decide (Seen l (!b) y)
  have part (xs : List S) :
      xs.length = (xs.filter fun y => decide (¬ Seen l (!b) y)).length +
        (xs.filter used).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : Seen l (!b) a <;> simp [used, h] at * <;> omega
  have sub : allStates.filter used ⊆ l.map (key (!b)) :=
    by
      intro a h
      change Seen l (!b) a
      exact of_decide_eq_true (List.mem_filter.mp h).2
  have h := (show (allStates.filter used).Nodup from allStates_nodup.filter _).length_le_of_subset sub
  rw [List.length_map] at h
  exact Nat.le_trans (Nat.le_of_eq (part allStates)) (Nat.add_le_add_left h _)

/-- A without-replacement draw costs at most the full-domain count plus
the number of earlier calls, in units of one state out of `2^1600`. -/
theorem fresh_count (l : Log) (b : Bool) (x : S) (hx : ¬ Seen l b x) (f : S → Bool) :
    (worlds l).countP (fun σ => f (answer b σ x)) * allStates.length ≤
      (allStates.countP f + l.length) * (worlds l).length := by
  obtain ⟨k, hk, he⟩ := fresh_uniform l b x hx
  have sub : (unused l b).countP f ≤ allStates.countP f := by
    rw [unused, List.countP_filter]
    apply List.countP_mono_left
    intro _ _ h
    rw [Bool.and_eq_true] at h
    exact h.1
  let a := (worlds l).countP (fun σ => f (answer b σ x))
  have cap : a ≤ (worlds l).length := List.countP_le_length
  apply Nat.le_trans (Nat.mul_le_mul_left a (unused_length l b))
  rw [Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add
  · unfold a
    rw [he, hk, Nat.mul_right_comm, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ sub
  · rw [Nat.mul_comm l.length]
    exact Nat.mul_le_mul_right _ cap

/-- A local test sees the earlier edges (most recent first), direction,
input and reply. Only the last argument depends on the new sample. -/
abbrev Test := Log → Bool → S → S → Bool

noncomputable def charge (test : Test) (l : Log) (b : Bool) (x y : S) : Bool :=
  if Seen l b x then false else test l b x y

variable {α : Type}

noncomputable def hit (test : Test) (p pinv : S → S) : Strategy α → Log → Bool
  | .done _, _ => false
  | .fwd x k, l => charge test l false x (p x) || hit test p pinv (k (p x)) ((x, p x) :: l)
  | .inv x k, l => charge test l true x (pinv x) || hit test p pinv (k (pinv x)) ((pinv x, x) :: l)

/-- Sum conditional bounds at any common denominator over the reply fibers. -/
theorem continuations (l : Log) (b : Bool) (x : S) (f : World → Bool) {den : Nat} (m : Nat)
    (h : ∀ y, (worlds (edge b x y :: l)).countP f * den ≤
      m * (worlds (edge b x y :: l)).length) :
    (worlds l).countP f * den ≤ m * (worlds l).length := by
  have p := append_fibers l b x allStates allStates_nodup (fun _ _ => allStates_mem _)
  rw [List.countP_eq_length_filter, ← (p.filter f).length_eq, ← p.length_eq,
    ← List.countP_eq_length_filter]
  suffices aux : ∀ ys : List S,
      (ys.flatMap fun y => worlds (edge b x y :: l)).countP f * den ≤
        m * (ys.flatMap fun y => worlds (edge b x y :: l)).length from aux allStates
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.countP_append, List.length_append, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (h y) ih

private theorem count_union {β : Type} (xs : List β) (f g : β → Bool) :
    xs.countP (fun a => f a || g a) ≤ xs.countP f + xs.countP g := by
  rw [← count_index, ← count_index, ← count_index]
  exact countBad_or_le _ _ _ _

/-- Induct over the remaining query budget. The continuation may depend
on the reply, so use a different conditional space in each branch. -/
theorem adaptive_count (test : Test) (d Q : Nat)
    (localCount : ∀ (l : Log) b x, l.length < Q → ¬ Seen l b x → allStates.countP (test l b x) ≤ d)
    (q : Nat) (A : Strategy α) (l : Log) (ha : A.Within q) (hl : l.length + q ≤ Q) :
    (worlds l).countP (fun σ => hit test (ofOrdering σ) (ofOrderingInv σ) A l) *
      allStates.length ≤ q * (d + Q) * (worlds l).length := by
  induction q generalizing A l with
  | zero =>
    cases A with
    | done => simp [hit]
    | fwd => exact False.elim ha
    | inv => exact False.elim ha
  | succ q ih =>
    have step (b : Bool) (x : S) (k : S → Strategy α) (hk : ∀ y, (k y).Within q) :
        (worlds l).countP (fun σ =>
          charge test l b x (answer b σ x) ||
          hit test (ofOrdering σ) (ofOrderingInv σ) (k (answer b σ x))
            (edge b x (answer b σ x) :: l)) * allStates.length ≤
          (q + 1) * (d + Q) * (worlds l).length := by
      let now := fun σ => charge test l b x (answer b σ x)
      let later := fun σ => hit test (ofOrdering σ) (ofOrderingInv σ) (k (answer b σ x))
        (edge b x (answer b σ x) :: l)
      apply Nat.le_trans (Nat.mul_le_mul_right _ (count_union (worlds l) now later))
      rw [Nat.add_mul, Nat.succ_mul, Nat.add_mul, Nat.add_comm (q * (d + Q) * _)]
      apply Nat.add_le_add
      · by_cases seen : Seen l b x
        · simp [now, charge, seen]
        · simp only [now, charge, seen, ↓reduceIte]
          exact Nat.le_trans (fresh_count l b x seen (test l b x)) (Nat.mul_le_mul_right _
            (Nat.add_le_add (localCount l b x (by omega) seen) (by omega)))
      · apply continuations l b x later
        intro y
        have eq : (worlds (edge b x y :: l)).countP later =
            (worlds (edge b x y :: l)).countP fun σ =>
              hit test (ofOrdering σ) (ofOrderingInv σ) (k y) (edge b x y :: l) := by
          apply List.countP_congr
          intro σ hσ
          have h := (edge_iff (mem_worlds.mp hσ).1 b x y).mp ((mem_worlds.mp hσ).2 _ List.mem_cons_self)
          simp only [later, h]
        rw [eq]
        exact ih (k y) _ (hk y) (by rw [List.length_cons]; omega)
    cases A with
    | done => simp [hit]
    | fwd x k => exact step false x k ha
    | inv x k => exact step true x k ha

/-- A union bound in the original eager experiment. On a fresh query the
test may inspect the entire prior log. The extra term is at most
`Q² / 2^1600` for sampling without replacement. -/
theorem permFrac_hit (test : Test) (d Q : Nat)
    (localCount : ∀ (l : Log) b x, l.length < Q → ¬ Seen l b x → allStates.countP (test l b x) ≤ d)
    (A : Strategy α) (ha : A.Within Q) :
    permFrac (fun p pinv => hit test p pinv A [] = true) ≤
      Frac.ofDiv (Q * (d + Q)) (2 ^ 1600) := by
  have h := adaptive_count test d Q localCount Q A [] ha (by simp)
  rw [worlds_nil, allStates_length] at h
  have lift (ws : List World) (hw : 0 < ws.length) (f g : World → Bool)
      (eq : ∀ σ, f σ = true ↔ g σ = true)
      (bound : ws.countP g * 2 ^ 1600 ≤ Q * (d + Q) * ws.length) :
      Frac.ofDiv (ws.countP f) ws.length ≤ Frac.ofDiv (Q * (d + Q)) (2 ^ 1600) := by
    rw [List.countP_congr (fun σ _ => eq σ), Frac.ofDiv, Frac.ofDiv,
      dite_eq_left hw, dite_eq_left (Nat.two_pow_pos 1600)]
    exact bound
  unfold permFrac
  exact lift _ (orderings_pos allStates) _ (fun σ => hit test (ofOrdering σ) (ofOrderingInv σ) A [])
    (fun _ => iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))) h

/-- A genuinely fresh query has positive mass for every answer. Reversing
its logged edge is cached and therefore incurs no second charge. -/
theorem fresh_then_cached (b : Bool) (x y : S) (test : Test) :
    0 < (worlds [edge b x y]).length ∧
      ∀ v, charge test [edge b x y] (!b) y v = false := by
  have h := identity_world x
  have hx : allStates ∈ worlds [edge b x x] := by
    rw [worlds_step, worlds_nil, List.mem_filter, decide_eq_true_eq]
    exact ⟨h.1, by cases b; exact h.2.1; exact h.2.2⟩
  constructor
  · rw [equal_fibers [] b x y x (by simp [Seen]) (by simp [Seen])]
    exact List.length_pos_of_mem hx
  · intro v
    have hy : Seen [edge b x y] (!b) y := by cases b <;> simp [Seen, key, edge]
    simp [charge, hy]

#assert_std_axioms equal_fibers fresh_uniform fresh_count adaptive_count permFrac_hit fresh_then_cached
end Dsig.Spine.FiatShamir.Lazy
