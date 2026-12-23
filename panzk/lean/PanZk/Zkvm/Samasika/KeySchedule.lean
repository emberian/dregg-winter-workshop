-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# A producer's key that forgets

A producer's key for a span of epochs is the root of a tree with a leaf for each slot (`SamasikaBook.SpanProgram`): the leaf of a
slot commits the slot's secret `rho`, whose hash with the epoch's seed is the producer's output for the slot, and a one-time key
of hash chains that signs the slot's block. This file is the rule that derives every leaf from one seed, so that what a producer
keeps after a slot cannot remake the secrets of that slot or of any before it.

**The rule.** The seeds are a tree over the same places as the key's tree. The node of height `ht` whose first place is `lo`
covers the places `[lo, lo + 2 ^ ht)`; the root holds the key's seed, and a node's seed is its parent's hashed with the node's
height and first place (`child`). The seed at height `0` is the place's own (`leafSeed`), and from it come the slot's secret
(`rho`) and the secret of each chain (`chainSecret`). Every call is labelled with what it is for and where (`Label`), so no two
calls of the schedule are of the same blocks.

**What is kept.** After every place below `n` is erased a producer holds `frontier n`: the seeds of the fewest nodes that cover
the places from `n` on, at most one a level and one more. Nothing in it lies above a place below `n`.

* `advance_frontier`: the frontier of a later place is computed from the frontier of an earlier one, without the key's seed.
* `frontier_covers`: every place from `n` on has its seed under one node of the frontier.
* `frontier_reach`: a node of the frontier is a node of the tree whose first place is `n` or later.
* `climb_siblings`: the siblings of a place take its leaf to the key's root, as a reader of a block computes it.

`Samasika.ForwardSecure` says what somebody who learns the frontier can and cannot do with it.
-/

namespace PanZk.Zkvm.Samasika.Keys

set_option autoImplicit false

/-- What a call of the hash is for. It is the second block of the call, or for `zero` the digest the ends of a one-time key's
chains are gathered from. -/
inductive Label where
  /-- The seed of the node of height `ht` whose first place is `lo`, from its parent's. -/
  | ggm (ht lo : Nat)
  /-- The secret of place `p`, from the place's seed. -/
  | rho (p : Nat)
  /-- The secret of chain `n` of place `p`'s one-time key, from the place's seed. -/
  | sec (p n : Nat)
  /-- Step `k` of chain `n`. -/
  | step (n k : Nat)
  | zero
  deriving DecidableEq, Repr

/-- A hash of two blocks, and the block of a label. -/
structure Alg (D : Type) where
  h : D → D → D
  pub : Label → D

/-- Chains of a one-time key (`SamasikaBook.Wots.wotsChains`). -/
def chains : Nat := 128
/-- Steps of a chain: a digit is at most this. -/
def top : Nat := 3

/-- A node of the tree of seeds: its height, its first place and its seed. -/
structure Node (D : Type) where
  ht : Nat
  lo : Nat
  seed : D

section
variable {D : Type} (A : Alg D)

/-! ## The seeds -/

/-- The seed of the node of height `ht` at `lo`, from its parent's seed `s`. -/
def child (s : D) (ht lo : Nat) : D := A.h s (A.pub (.ggm ht lo))

/-- The seed of place `p`, from the seed `s` of the node of height `ht` at `lo` that covers it. -/
def leafSeed : Nat → D → Nat → Nat → D
  | 0, s, _, _ => s
  | ht + 1, s, lo, p =>
    if p < lo + 2 ^ ht then leafSeed ht (child A s ht lo) lo p
    else leafSeed ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) p

/-! ## A slot's secrets, from its seed `σ` -/

/-- The slot's secret: its hash with the epoch's seed is the producer's output for the slot. -/
def rho (σ : D) (p : Nat) : D := A.h σ (A.pub (.rho p))

/-- The secret of chain `n` of the slot's one-time key. -/
def chainSecret (σ : D) (p n : Nat) : D := A.h σ (A.pub (.sec p n))

/-- The value of chain `n` after `e` steps from `x`. -/
def chainAt (n : Nat) (x : D) : Nat → D
  | 0 => x
  | e + 1 => A.h (chainAt n x e) (A.pub (.step n (e + 1)))

/-- The end of chain `n`. -/
def chainEnd (σ : D) (p n : Nat) : D := chainAt A n (chainSecret A σ p n) top

/-- The digest of the ends of the first `i` chains. They are numbered as a reader counts them: from `chains` down to `1`. -/
def gathered (σ : D) (p : Nat) : Nat → D
  | 0 => A.pub .zero
  | i + 1 => A.h (gathered σ p i) (chainEnd A σ p (chains - i))

/-- The slot's one-time key. -/
def oneTimeKey (σ : D) (p : Nat) : D := gathered A σ p chains

/-- The slot's leaf in the key's tree. -/
def leaf (σ : D) (p : Nat) : D := A.h (rho A σ p) (oneTimeKey A σ p)

/-! ## The key's tree -/

/-- The digest of the leaves under the node of height `ht` at `lo` whose seed is `s`. -/
def sub : Nat → D → Nat → D
  | 0, s, lo => leaf A s lo
  | ht + 1, s, lo => A.h (sub ht (child A s ht lo) lo) (sub ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht))

/-- The root of the tree of `2 ^ d` places of the key whose seed is `k`: what the stake table commits. -/
def keyRoot (d : Nat) (k : D) : D := sub A d k 0

/-- The siblings of place `p` under the node of height `ht` at `lo`, lowest first. -/
def siblings : Nat → D → Nat → Nat → List D
  | 0, _, _, _ => []
  | ht + 1, s, lo, p =>
    if p < lo + 2 ^ ht then siblings ht (child A s ht lo) lo p ++ [sub A ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht)]
    else siblings ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) p ++ [sub A ht (child A s ht lo) lo]

/-! ## What is kept -/

/-- The nodes of the fewest that cover the places from `n` on, under the node of height `ht` at `lo` whose seed is `s`. -/
def frontier : Nat → D → Nat → Nat → List (Node D)
  | 0, s, lo, n => if n ≤ lo then [⟨0, lo, s⟩] else []
  | ht + 1, s, lo, n =>
    if n ≤ lo then [⟨ht + 1, lo, s⟩]
    else if n < lo + 2 ^ ht then
      frontier ht (child A s ht lo) lo n ++ [⟨ht, lo + 2 ^ ht, child A s ht (lo + 2 ^ ht)⟩]
    else frontier ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) n

/-- What a producer who holds `f` keeps once every place below `n` is erased. -/
def advance (f : List (Node D)) (n : Nat) : List (Node D) := f.flatMap fun x => frontier A x.ht x.seed x.lo n

theorem frontier_whole (ht : Nat) (s : D) {lo n : Nat} (h : n ≤ lo) : frontier A ht s lo n = [⟨ht, lo, s⟩] := by
  cases ht <;> simp only [frontier, ite_eq_left h]

theorem frontier_none : ∀ (ht : Nat) (s : D) (lo n : Nat), lo + 2 ^ ht ≤ n → frontier A ht s lo n = []
  | 0, s, lo, n, h => by
    have h1 : ¬ n ≤ lo := by rw [Nat.pow_zero] at h; omega
    simp only [frontier, ite_eq_right h1]
  | ht + 1, s, lo, n, h => by
    have pos : 0 < 2 ^ ht := Nat.two_pow_pos ht
    rw [Nat.pow_succ] at h
    have h1 : ¬ n ≤ lo := by omega
    have h2 : ¬ n < lo + 2 ^ ht := by omega
    simp only [frontier, ite_eq_right h1, ite_eq_right h2]
    exact frontier_none ht _ _ n (by omega)

/-- **Advancing needs no more than what is kept**: the frontier of a later place, from the frontier of an earlier one. -/
theorem advance_frontier : ∀ (ht : Nat) (s : D) (lo : Nat) {a b : Nat}, a ≤ b →
    advance A (frontier A ht s lo a) b = frontier A ht s lo b
  | 0, s, lo, a, b, h => by
    by_cases c : a ≤ lo
    · rw [frontier_whole A 0 s c]
      simp only [advance, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · have c' : ¬ b ≤ lo := by omega
      simp only [frontier, ite_eq_right c, ite_eq_right c', advance, List.flatMap_nil]
  | ht + 1, s, lo, a, b, h => by
    by_cases c : a ≤ lo
    · rw [frontier_whole A (ht + 1) s c]
      simp only [advance, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · have cb : ¬ b ≤ lo := by omega
      by_cases c' : a < lo + 2 ^ ht
      · have e : frontier A (ht + 1) s lo a =
            frontier A ht (child A s ht lo) lo a ++ [⟨ht, lo + 2 ^ ht, child A s ht (lo + 2 ^ ht)⟩] := by
          simp only [frontier, ite_eq_right c, ite_eq_left c']
        have ih := advance_frontier ht (child A s ht lo) lo h
        unfold advance at ih ⊢
        rw [e, List.flatMap_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases c'' : b < lo + 2 ^ ht
        · rw [frontier_whole A ht _ (Nat.le_of_lt c'')]
          simp only [frontier, ite_eq_right cb, ite_eq_left c'']
        · rw [frontier_none A ht _ lo b (by omega)]
          simp only [frontier, ite_eq_right cb, ite_eq_right c'', List.nil_append]
      · have e : frontier A (ht + 1) s lo a = frontier A ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) a := by
          simp only [frontier, ite_eq_right c, ite_eq_right c']
        have c'' : ¬ b < lo + 2 ^ ht := by omega
        rw [e, advance_frontier ht _ _ h]
        simp only [frontier, ite_eq_right cb, ite_eq_right c'']

/-- A producer keeps at most one seed a level, and one more. -/
theorem frontier_length : ∀ (ht : Nat) (s : D) (lo n : Nat), (frontier A ht s lo n).length ≤ ht + 1
  | 0, s, lo, n => by
    by_cases c : n ≤ lo
    · simp only [frontier, ite_eq_left c, List.length_cons, List.length_nil]; omega
    · simp only [frontier, ite_eq_right c, List.length_nil]; omega
  | ht + 1, s, lo, n => by
    by_cases c : n ≤ lo
    · simp only [frontier, ite_eq_left c, List.length_cons, List.length_nil]; omega
    · by_cases c' : n < lo + 2 ^ ht
      · have := frontier_length ht (child A s ht lo) lo n
        simp only [frontier, ite_eq_right c, ite_eq_left c', List.length_append, List.length_cons, List.length_nil]; omega
      · have := frontier_length ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) n
        simp only [frontier, ite_eq_right c, ite_eq_right c']; omega

/-- **Every place that is not erased can still be led**: its seed is under one node of the frontier. -/
theorem frontier_covers : ∀ (ht : Nat) (s : D) (lo n p : Nat), lo ≤ p → n ≤ p → p < lo + 2 ^ ht →
    ∃ x ∈ frontier A ht s lo n, x.lo ≤ p ∧ p < x.lo + 2 ^ x.ht ∧ leafSeed A x.ht x.seed x.lo p = leafSeed A ht s lo p
  | 0, s, lo, n, p, h₁, h₂, h₃ => by
    rw [Nat.pow_zero] at h₃
    have c : n ≤ lo := by omega
    exact ⟨⟨0, lo, s⟩, by simp only [frontier, ite_eq_left c, List.mem_singleton], h₁, by rw [Nat.pow_zero]; exact h₃, rfl⟩
  | ht + 1, s, lo, n, p, h₁, h₂, h₃ => by
    rw [Nat.pow_succ] at h₃
    by_cases c : n ≤ lo
    · exact ⟨⟨ht + 1, lo, s⟩, by simp only [frontier, ite_eq_left c, List.mem_singleton], h₁, by rw [Nat.pow_succ]; exact h₃, rfl⟩
    · by_cases c' : n < lo + 2 ^ ht
      · by_cases q : p < lo + 2 ^ ht
        · obtain ⟨x, hx, a, b, e⟩ := frontier_covers ht (child A s ht lo) lo n p h₁ h₂ q
          refine ⟨x, ?_, a, b, ?_⟩
          · simp only [frontier, ite_eq_right c, ite_eq_left c', List.mem_append]; exact .inl hx
          · rw [e]; simp only [leafSeed, ite_eq_left q]
        · refine ⟨⟨ht, lo + 2 ^ ht, child A s ht (lo + 2 ^ ht)⟩, ?_, by show lo + 2 ^ ht ≤ p; omega,
            by show p < lo + 2 ^ ht + 2 ^ ht; omega, ?_⟩
          · simp only [frontier, ite_eq_right c, ite_eq_left c', List.mem_append, List.mem_singleton, or_true]
          · simp only [leafSeed, ite_eq_right q]
      · have q : ¬ p < lo + 2 ^ ht := by omega
        obtain ⟨x, hx, a, b, e⟩ := frontier_covers ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) n p (by omega) h₂ (by omega)
        refine ⟨x, ?_, a, b, ?_⟩
        · simp only [frontier, ite_eq_right c, ite_eq_right c']; exact hx
        · rw [e]; simp only [leafSeed, ite_eq_right q]

/-! ## The nodes of a key's tree -/

/-- The nodes under `root`, each with its own seed. -/
inductive Reach (root : Node D) : Node D → Prop
  | root : Reach root root
  | left {ht lo : Nat} {s : D} : Reach root ⟨ht + 1, lo, s⟩ → Reach root ⟨ht, lo, child A s ht lo⟩
  | right {ht lo : Nat} {s : D} : Reach root ⟨ht + 1, lo, s⟩ → Reach root ⟨ht, lo + 2 ^ ht, child A s ht (lo + 2 ^ ht)⟩

variable {A}

/-- **Nothing kept lies above an erased place**: a node of the frontier is a node of the tree that starts at `n` or later. -/
theorem frontier_reach {r : Node D} : ∀ (ht : Nat) (s : D) (lo n : Nat) (x : Node D), Reach A r ⟨ht, lo, s⟩ →
    x ∈ frontier A ht s lo n → Reach A r x ∧ n ≤ x.lo
  | 0, s, lo, n, x, hr, hx => by
    by_cases c : n ≤ lo
    · simp only [frontier, ite_eq_left c, List.mem_singleton] at hx
      subst hx
      exact ⟨hr, c⟩
    · simp only [frontier, ite_eq_right c, List.not_mem_nil] at hx
  | ht + 1, s, lo, n, x, hr, hx => by
    by_cases c : n ≤ lo
    · simp only [frontier, ite_eq_left c, List.mem_singleton] at hx
      subst hx
      exact ⟨hr, c⟩
    · by_cases c' : n < lo + 2 ^ ht
      · simp only [frontier, ite_eq_right c, ite_eq_left c', List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact frontier_reach ht _ _ n x hr.left hx
        · subst hx
          exact ⟨hr.right, Nat.le_of_lt c'⟩
      · simp only [frontier, ite_eq_right c, ite_eq_right c'] at hx
        exact frontier_reach ht _ _ n x hr.right hx

/-- A place's seed is the seed of a node of the tree. -/
theorem leaf_reach {r : Node D} : ∀ (ht : Nat) (s : D) (lo p : Nat), Reach A r ⟨ht, lo, s⟩ → lo ≤ p → p < lo + 2 ^ ht →
    Reach A r ⟨0, p, leafSeed A ht s lo p⟩
  | 0, s, lo, p, hr, h₁, h₂ => by
    rw [Nat.pow_zero] at h₂
    have e : p = lo := by omega
    subst e
    exact hr
  | ht + 1, s, lo, p, hr, h₁, h₂ => by
    rw [Nat.pow_succ] at h₂
    by_cases q : p < lo + 2 ^ ht
    · simp only [leafSeed, ite_eq_left q]
      exact leaf_reach ht _ _ p hr.left h₁ q
    · simp only [leafSeed, ite_eq_right q]
      exact leaf_reach ht _ _ p hr.right (by omega) (by omega)

theorem dbl (m x : Nat) : m * (x * 2) = 2 * m * x := by
  rw [Nat.mul_comm x 2, ← Nat.mul_assoc, Nat.mul_comm m 2]

theorem dbl_add (m x : Nat) : m * (x * 2) + x = (2 * m + 1) * x := by
  rw [Nat.add_mul, Nat.one_mul, dbl]

/-- A node of the tree under a root whose first place is a multiple of its size starts at a multiple of its own size. -/
theorem reach_aligned {r x : Node D} (hr : Reach A r x) (h : ∃ m, r.lo = m * 2 ^ r.ht) : ∃ m, x.lo = m * 2 ^ x.ht := by
  induction hr with
  | root => exact h
  | left _ ih =>
    obtain ⟨m, e⟩ := ih
    dsimp only at e
    exact ⟨2 * m, by dsimp only; rw [e, Nat.pow_succ, dbl]⟩
  | right _ ih =>
    obtain ⟨m, e⟩ := ih
    dsimp only at e
    exact ⟨2 * m + 1, by dsimp only; rw [e, Nat.pow_succ, dbl_add]⟩

variable (A)

/-! ## What a reader of a block computes -/

/-- The digest `sibs` take `v` to, from place `i`: lowest sibling first, and a place's low bit says which side it is on
(`SolanaSquaredBook.Commit.Path`). -/
def climb : List D → Nat → D → D
  | [], _, v => v
  | s :: l, i, v => if i % 2 = 1 then climb l (i / 2) (A.h s v) else climb l (i / 2) (A.h v s)

/-- The calls of `climb`, in order. -/
def climbCalls : List D → Nat → D → List (D × D)
  | [], _, _ => []
  | s :: l, i, v => if i % 2 = 1 then (s, v) :: climbCalls l (i / 2) (A.h s v) else (v, s) :: climbCalls l (i / 2) (A.h v s)

theorem div_pow_succ (i n : Nat) : i / 2 / 2 ^ n = i / 2 ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The last sibling is the highest. -/
theorem climb_snoc (t : D) : ∀ (l : List D) (i : Nat) (v : D), climb A (l ++ [t]) i v =
    if i / 2 ^ l.length % 2 = 1 then A.h t (climb A l i v) else A.h (climb A l i v) t
  | [], i, v => by simp only [List.nil_append, climb, List.length_nil, Nat.pow_zero, Nat.div_one]
  | s :: l, i, v => by
    simp only [List.cons_append, climb, List.length_cons]
    by_cases c : i % 2 = 1
    · simp only [ite_eq_left c, climb_snoc t l, div_pow_succ]
    · simp only [ite_eq_right c, climb_snoc t l, div_pow_succ]

theorem climbCalls_snoc (t : D) : ∀ (l : List D) (i : Nat) (v : D), climbCalls A (l ++ [t]) i v =
    climbCalls A l i v ++ [if i / 2 ^ l.length % 2 = 1 then (t, climb A l i v) else (climb A l i v, t)]
  | [], i, v => by
    simp only [List.nil_append, climbCalls, climb, List.length_nil, Nat.pow_zero, Nat.div_one]
    by_cases c : i % 2 = 1
    · simp only [ite_eq_left c]
    · simp only [ite_eq_right c]
  | s :: l, i, v => by
    simp only [List.cons_append, climbCalls, climb, List.length_cons]
    by_cases c : i % 2 = 1
    · simp only [ite_eq_left c, climbCalls_snoc t l, div_pow_succ, List.cons_append]
    · simp only [ite_eq_right c, climbCalls_snoc t l, div_pow_succ, List.cons_append]

/-- Which half of a node a place is in, as a reader's bit of the place. -/
theorem side_bit {ht lo p m : Nat} (e : lo = m * 2 ^ (ht + 1)) (h₁ : lo ≤ p) (h₂ : p < lo + 2 ^ (ht + 1)) :
    (p / 2 ^ ht % 2 = 1) ↔ ¬ p < lo + 2 ^ ht := by
  have pos : 0 < 2 ^ ht := Nat.two_pow_pos ht
  rw [Nat.pow_succ] at e h₂
  obtain ⟨r, rfl⟩ : ∃ r, p = lo + r := ⟨p - lo, by omega⟩
  have e' : lo + r = r + 2 * m * 2 ^ ht := by rw [e, dbl, Nat.add_comm]
  rw [e', Nat.add_mul_div_right _ _ pos]
  by_cases q : r < 2 ^ ht
  · rw [Nat.div_eq_of_lt q]
    constructor
    · intro h; omega
    · intro h; omega
  · have : r / 2 ^ ht = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
    constructor
    · intro _; omega
    · intro _; omega

theorem siblings_length : ∀ (ht : Nat) (s : D) (lo p : Nat), (siblings A ht s lo p).length = ht
  | 0, _, _, _ => rfl
  | ht + 1, s, lo, p => by
    by_cases q : p < lo + 2 ^ ht
    · simp only [siblings, ite_eq_left q, List.length_append, siblings_length ht, List.length_cons, List.length_nil]
    · simp only [siblings, ite_eq_right q, List.length_append, siblings_length ht, List.length_cons, List.length_nil]

/-- **A producer's own opening is accepted**: the siblings of a place take its leaf to the digest of the node. -/
theorem climb_siblings : ∀ (ht : Nat) (s : D) (lo p : Nat), (∃ m, lo = m * 2 ^ ht) → lo ≤ p → p < lo + 2 ^ ht →
    climb A (siblings A ht s lo p) p (leaf A (leafSeed A ht s lo p) p) = sub A ht s lo
  | 0, s, lo, p, _, h₁, h₂ => by
    rw [Nat.pow_zero] at h₂
    have e : p = lo := by omega
    subst e
    rfl
  | ht + 1, s, lo, p, ⟨m, e⟩, h₁, h₂ => by
    have bit := side_bit e h₁ h₂
    rw [Nat.pow_succ] at h₂
    by_cases q : p < lo + 2 ^ ht
    · have nb : ¬ p / 2 ^ ht % 2 = 1 := fun h => bit.1 h q
      have ih := climb_siblings ht (child A s ht lo) lo p ⟨2 * m, by rw [e, Nat.pow_succ, dbl]⟩ h₁ q
      simp only [siblings, leafSeed, ite_eq_left q, climb_snoc, siblings_length, ite_eq_right nb, ih, sub]
    · have b : p / 2 ^ ht % 2 = 1 := bit.2 q
      have ih := climb_siblings ht (child A s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) p
        ⟨2 * m + 1, by rw [e, Nat.pow_succ, dbl_add]⟩ (by omega) (by omega)
      simp only [siblings, leafSeed, ite_eq_right q, climb_snoc, siblings_length, ite_eq_left b, ih, sub]

end

#assert_std_axioms advance_frontier frontier_length frontier_covers frontier_reach leaf_reach climb_snoc climbCalls_snoc
  climb_siblings

end PanZk.Zkvm.Samasika.Keys
