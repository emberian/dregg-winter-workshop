-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCSort
import Dsig.Prelude.CollisionIn
import Dsig.Tooth

/-! # The compiled WHIR verifier's Merkle openings

`rootCheck` climbs from a round's opened leaves (fiber index, leaf digest) to the round's root,
level by level, a node with its partner when the partner is opened too and with the next sibling
of the opening otherwise. At the model instance:

* `mrkStep`, `mrkClimb`: one level and `h` levels of that climb on lists, with the pairs hashed;
  `openedPairs`: the pairs a climb from the leaves hashed. `treePairs tree h`: the child pairs of
  the inner nodes of a tree of height `h` given by its heap-indexed digests.
* `mrk_climb_bind`: when a climb from strictly increasing nodes of one level ends at a digest that
  is a tree's root, every node's digest is the tree's at its index, or two different pairs among
  the tree's and the climb's have one hash.
* `climbGo_model`, `climbAll_model`: the code's level and its climb compute `mrkStep`, `mrkClimb`.
* `rootCheck_frame`: `rootCheck`, when it ends live, only pushed words and digests onto a live
  token. `rootCheck_bind`: when it ends live on leaves whose fiber indices increase strictly below
  `2^h`, every opened leaf digest is the digest at its leaf of any tree whose root is the round's
  root, or the hash of a node collides among the tree's pairs and the pairs the climb hashed.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps

/-! ## The climb on lists -/

section climb

variable {Dg : Type} (node : Dg → Dg → Dg)

/-- A parent `q` of the pair `pr` put before the rest of a level's result. -/
def mrkCons (q : Nat) (pr : Dg × Dg) (r : List (Nat × Dg) × List Dg × List (Dg × Dg)) :
    List (Nat × Dg) × List Dg × List (Dg × Dg) :=
  ((q, node pr.1 pr.2) :: r.1, r.2.1, pr :: r.2.2)

/-- The pair of a node `p` with digest `d` and a sibling `s`: `d` on the left at an even index. -/
def mrkLp (p : Nat) (d s : Dg) : Dg × Dg := if p % 2 = 0 then (d, s) else (s, d)

/-- **One level of a climb** on the nodes `L` (heap index, digest), the opening's siblings `ss`:
a node and the next node when that is its partner (`p ^^^ 1`), else the node and the next
sibling. The next level, the siblings left and the pairs hashed; `none` when a node has neither. -/
def mrkStep : List (Nat × Dg) → List Dg → Option (List (Nat × Dg) × List Dg × List (Dg × Dg))
  | [], ss => some ([], ss, [])
  | [_], [] => none
  | [(p, d)], s :: ss => some (mrkCons node (p / 2) (mrkLp p d s) ([], ss, []))
  | (p, d) :: (p2, d2) :: rest, ss =>
    if p2 = p ^^^ 1 then (mrkStep rest ss).map (mrkCons node (p / 2) (d, d2))
    else match ss with
      | [] => none
      | s :: ss' => (mrkStep ((p2, d2) :: rest) ss').map (mrkCons node (p / 2) (mrkLp p d s))

/-- **`l` levels of a climb**: the last level, the siblings left and every pair hashed. -/
def mrkClimb : Nat → List (Nat × Dg) → List Dg → Option (List (Nat × Dg) × List Dg × List (Dg × Dg))
  | 0, L, ss => some (L, ss, [])
  | l + 1, L, ss => (mrkStep node L ss).bind fun r =>
      (mrkClimb l r.1 r.2.1).map fun q => (q.1, q.2.1, r.2.2 ++ q.2.2)

/-- The child pairs of the inner nodes `1, …, 2^h - 1` of a tree given by its heap-indexed
digests. -/
def treePairs (tree : Nat → Dg) (h : Nat) : List (Dg × Dg) :=
  (List.range (2 ^ h - 1)).map fun i => (tree (2 * (i + 1)), tree (2 * (i + 1) + 1))

/-- The pairs `(a, b)` for which a climb of `h` levels from the leaves `(index, digest)` with the
siblings `sibs` computes `node a b` (none when the climb stops). -/
def openedPairs (h : Nat) (leaves : List (Nat × Dg)) (sibs : List Dg) : List (Dg × Dg) :=
  match mrkClimb node h (leaves.map fun x => (2 ^ h + x.1, x.2)) sibs with
  | some r => r.2.2
  | none => []

theorem mrk_xor (p : Nat) : p ^^^ 1 = if p % 2 = 0 then p + 1 else p - 1 := by
  have h1 : (p ^^^ 1) / 2 = p / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (p ^^^ 1) % 2 = 1 ↔ p % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [Nat.xor_mod_two_eq_one, h]
  have h3 := Nat.div_add_mod (p ^^^ 1) 2
  have h4 := Nat.div_add_mod p 2
  have h5 := Nat.mod_two_eq_zero_or_one (p ^^^ 1)
  generalize p ^^^ 1 = x at *
  split <;> omega

theorem mrk_step_nil (ss : List Dg) : mrkStep node [] ss = some ([], ss, []) := by simp [mrkStep]

theorem mrk_step_merge (p : Nat) (d : Dg) (p2 : Nat) (d2 : Dg) (rest : List (Nat × Dg)) (ss : List Dg)
    (h : p2 = p ^^^ 1) :
    mrkStep node ((p, d) :: (p2, d2) :: rest) ss = (mrkStep node rest ss).map (mrkCons node (p / 2) (d, d2)) := by
  simp [mrkStep, h]

theorem mrk_step_lone (p : Nat) (d s : Dg) (rest : List (Nat × Dg)) (ss : List Dg)
    (h : rest.head?.map Prod.fst ≠ some (p ^^^ 1)) :
    mrkStep node ((p, d) :: rest) (s :: ss) = (mrkStep node rest ss).map (mrkCons node (p / 2) (mrkLp p d s)) := by
  cases rest with
  | nil => simp [mrkStep]
  | cons x rest =>
    obtain ⟨p2, d2⟩ := x
    have h' : p2 ≠ p ^^^ 1 := fun e => h (by simp [e])
    simp [mrkStep, h']

theorem mrk_step_none (p : Nat) (d : Dg) (rest : List (Nat × Dg))
    (h : rest.head?.map Prod.fst ≠ some (p ^^^ 1)) : mrkStep node ((p, d) :: rest) [] = none := by
  cases rest with
  | nil => simp [mrkStep]
  | cons x rest =>
    obtain ⟨p2, d2⟩ := x
    have h' : p2 ≠ p ^^^ 1 := fun e => h (by simp [e])
    simp [mrkStep, h']

/-- A level's result: each parent is the half of a node's index, a nonempty level has a nonempty
next level, and the siblings left are a suffix of those given. -/
theorem mrk_step_basic : ∀ (n : Nat) (L : List (Nat × Dg)) (ss : List Dg) (L' : List (Nat × Dg)) (ss' : List Dg)
    (P : List (Dg × Dg)), L.length ≤ n → mrkStep node L ss = some (L', ss', P) →
    (∀ y ∈ L', ∃ x ∈ L, y.1 = x.1 / 2) ∧ (L ≠ [] → L' ≠ []) ∧ ∃ k, ss' = ss.drop k
  | n, [], ss, L', ss', P, _, hs => by
    rw [mrk_step_nil] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact ⟨by simp, by simp, 0, rfl⟩
  | 0, _ :: _, _, _, _, _, hn, _ => by simp at hn
  | n + 1, (p, d) :: rest, ss, L', ss', P, hn, hs => by
    by_cases hm : rest.head?.map Prod.fst = some (p ^^^ 1)
    · cases rest with
      | nil => simp at hm
      | cons x rest2 =>
        obtain ⟨p2, d2⟩ := x
        have e : p2 = p ^^^ 1 := by simpa using hm
        rw [mrk_step_merge node _ _ _ _ _ _ e, Option.map_eq_some_iff] at hs
        obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hs
        simp only [mrkCons, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨i1, _, i3⟩ := mrk_step_basic n rest2 ss L'' s2 P'' (by simp at hn; omega) hr
        refine ⟨fun y hy => ?_, fun _ => by simp, i3⟩
        rcases List.mem_cons.1 hy with hy | hy
        · exact ⟨(p, d), by simp, by rw [hy]⟩
        · obtain ⟨x, hx, hxy⟩ := i1 y hy
          exact ⟨x, by simp [hx], hxy⟩
    · cases ss with
      | nil => rw [mrk_step_none node _ _ _ hm] at hs; cases hs
      | cons s ss0 =>
        rw [mrk_step_lone node _ _ _ _ _ hm, Option.map_eq_some_iff] at hs
        obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hs
        simp only [mrkCons, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨i1, _, k, hk⟩ := mrk_step_basic n rest ss0 L'' s2 P'' (by simp at hn; omega) hr
        refine ⟨fun y hy => ?_, fun _ => by simp, k + 1, by rw [hk]; rfl⟩
        rcases List.mem_cons.1 hy with hy | hy
        · exact ⟨(p, d), by simp, by rw [hy]⟩
        · obtain ⟨x, hx, hxy⟩ := i1 y hy
          exact ⟨x, by simp [hx], hxy⟩

/-- **A level of a climb on strictly increasing nodes**: every node is the left child (even index)
or the right child (odd index) of a pair hashed into a parent at half its index, and the next level
increases strictly. -/
theorem mrk_step_props : ∀ (n : Nat) (L : List (Nat × Dg)) (ss : List Dg) (L' : List (Nat × Dg)) (ss' : List Dg)
    (P : List (Dg × Dg)), L.length ≤ n → L.Pairwise (fun a b => a.1 < b.1) →
    mrkStep node L ss = some (L', ss', P) →
    (∀ x ∈ L, ∃ y ∈ L', y.1 = x.1 / 2 ∧ ∃ pr ∈ P, node pr.1 pr.2 = y.2 ∧ (if x.1 % 2 = 0 then pr.1 else pr.2) = x.2)
      ∧ L'.Pairwise (fun a b => a.1 < b.1)
  | n, [], ss, L', ss', P, _, _, hs => by
    rw [mrk_step_nil] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact ⟨by simp, List.Pairwise.nil⟩
  | 0, _ :: _, _, _, _, _, hn, _, _ => by simp at hn
  | n + 1, (p, d) :: rest, ss, L', ss', P, hn, hsort, hs => by
    obtain ⟨hlt, hsr⟩ := List.pairwise_cons.1 hsort
    by_cases hm : rest.head?.map Prod.fst = some (p ^^^ 1)
    · cases rest with
      | nil => simp at hm
      | cons x rest2 =>
        obtain ⟨p2, d2⟩ := x
        have e : p2 = p ^^^ 1 := by simpa using hm
        have hp2 : p < p2 := hlt (p2, d2) (by simp)
        have hev : p % 2 = 0 ∧ p2 = p + 1 := by
          rw [mrk_xor] at e
          split at e <;> omega
        obtain ⟨hlt2, hsr2⟩ := List.pairwise_cons.1 hsr
        rw [mrk_step_merge node _ _ _ _ _ _ e, Option.map_eq_some_iff] at hs
        obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hs
        simp only [mrkCons, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨i1, i2⟩ := mrk_step_props n rest2 ss L'' s2 P'' (by simp at hn; omega) hsr2 hr
        obtain ⟨b1, _, _⟩ := mrk_step_basic node n rest2 ss L'' s2 P'' (by simp at hn; omega) hr
        refine ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, i2⟩⟩
        · rcases List.mem_cons.1 hx with hx | hx
          · subst hx
            exact ⟨(p / 2, node d d2), by simp, rfl, (d, d2), by simp, rfl, by simp [hev.1]⟩
          · rcases List.mem_cons.1 hx with hx | hx
            · subst hx
              have h1 : p2 % 2 ≠ 0 := by omega
              exact ⟨(p / 2, node d d2), by simp, by simp; omega, (d, d2), by simp, rfl, by simp [h1]⟩
            · obtain ⟨y, hy, hyx, pr, hpr, h3, h4⟩ := i1 x hx
              exact ⟨y, by simp [hy], hyx, pr, by simp [hpr], h3, h4⟩
        · obtain ⟨x, hx, hxy⟩ := b1 y hy
          have h5 : p2 < x.1 := hlt2 x hx
          show p / 2 < y.1
          omega
    · cases ss with
      | nil => rw [mrk_step_none node _ _ _ hm] at hs; cases hs
      | cons s ss0 =>
        rw [mrk_step_lone node _ _ _ _ _ hm, Option.map_eq_some_iff] at hs
        obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hs
        simp only [mrkCons, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨i1, i2⟩ := mrk_step_props n rest ss0 L'' s2 P'' (by simp at hn; omega) hsr hr
        obtain ⟨b1, _, _⟩ := mrk_step_basic node n rest ss0 L'' s2 P'' (by simp at hn; omega) hr
        have hfar : ∀ x ∈ rest, p < x.1 ∧ ¬ (p % 2 = 0 ∧ x.1 = p + 1) := by
          intro x hx
          refine ⟨hlt x hx, fun ⟨h1, h2⟩ => ?_⟩
          cases rest with
          | nil => simp at hx
          | cons z rest2 =>
            rcases List.mem_cons.1 hx with hx | hx
            · subst hx
              apply hm
              simp only [List.head?_cons, Option.map_some, Option.some.injEq]
              rw [mrk_xor, if_pos h1, h2]
            · have h5 : z.1 < x.1 := (List.pairwise_cons.1 hsr).1 x hx
              have h6 : p < z.1 := hlt z (by simp)
              omega
        refine ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, i2⟩⟩
        · rcases List.mem_cons.1 hx with hx | hx
          · subst hx
            refine ⟨(p / 2, node (mrkLp p d s).1 (mrkLp p d s).2), by simp, rfl, mrkLp p d s, by simp, rfl, ?_⟩
            unfold mrkLp
            by_cases h1 : p % 2 = 0 <;> simp [h1]
          · obtain ⟨y, hy, hyx, pr, hpr, h3, h4⟩ := i1 x hx
            exact ⟨y, by simp [hy], hyx, pr, by simp [hpr], h3, h4⟩
        · obtain ⟨x, hx, hxy⟩ := b1 y hy
          have := hfar x hx
          show p / 2 < y.1
          omega

theorem mrk_mem_treePairs (tree : Nat → Dg) (h p : Nat) (h1 : 1 ≤ p) (h2 : p < 2 ^ h) :
    (tree (2 * p), tree (2 * p + 1)) ∈ treePairs tree h := by
  unfold treePairs
  refine List.mem_map.2 ⟨p - 1, List.mem_range.2 (by omega), ?_⟩
  rw [Nat.sub_add_cancel h1]

/-- **A climb that ends at a tree's root binds its nodes.** From strictly increasing nodes of
level `l` (indices in `[2^l, 2^(l+1))`, `l ≤ h`), a climb of `l` levels whose last level's first
digest is the root of a tree of height `h` (every inner node the hash of its children): every
node's digest is the tree's at its index, or two different pairs among the tree's child pairs and
the pairs the climb hashed have one hash. -/
theorem mrk_climb_bind (tree : Nat → Dg) (h : Nat)
    (htree : ∀ p, 1 ≤ p → p < 2 ^ h → tree p = node (tree (2 * p)) (tree (2 * p + 1))) :
    ∀ (l : Nat) (L : List (Nat × Dg)) (ss : List Dg) (Lf : List (Nat × Dg)) (ss' : List Dg) (P : List (Dg × Dg)),
      l ≤ h → L.Pairwise (fun a b => a.1 < b.1) → L ≠ [] → (∀ x ∈ L, 2 ^ l ≤ x.1 ∧ x.1 < 2 ^ (l + 1)) →
      mrkClimb node l L ss = some (Lf, ss', P) → Lf.head?.map Prod.snd = some (tree 1) →
      (∀ x ∈ L, x.2 = tree x.1) ∨ Dsig.CollisionIn (fun q : Dg × Dg => node q.1 q.2) (treePairs tree h ++ P)
  | 0, L, ss, Lf, ss', P, _, hsort, hne, hidx, hc, hroot => by
    simp only [mrkClimb, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    left
    cases L with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hx1 : x.1 = 1 := by have := hidx x (by simp); simp at this; omega
      have hx2 : x.2 = tree 1 := by simpa using hroot
      intro z hz
      rcases List.mem_cons.1 hz with hz | hz
      · rw [hz, hx2, hx1]
      · have h1 := (List.pairwise_cons.1 hsort).1 z hz
        have h2 := hidx z (by simp [hz])
        simp at h2; omega
  | l + 1, L, ss, Lf, ss', P, hlh, hsort, hne, hidx, hc, hroot => by
    simp only [mrkClimb, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨⟨L', s1, P1⟩, hs, ⟨Lf', s2, P2⟩, hc2, he⟩ := hc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨a1, a2⟩ := mrk_step_props node L.length L ss L' s1 P1 (Nat.le_refl _) hsort hs
    obtain ⟨b1, b2, _⟩ := mrk_step_basic node L.length L ss L' s1 P1 (Nat.le_refl _) hs
    have hA : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ]; omega
    have hA2 : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
    have hidx' : ∀ y ∈ L', 2 ^ l ≤ y.1 ∧ y.1 < 2 ^ (l + 1) := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := b1 y hy
      have := hidx x hx
      omega
    have ih := mrk_climb_bind tree h htree l L' s1 Lf' s2 P2 (by omega) a2 (b2 hne) hidx' hc2 hroot
    by_cases hC : Dsig.CollisionIn (fun q : Dg × Dg => node q.1 q.2) (treePairs tree h ++ (P1 ++ P2))
    · exact Or.inr hC
    · left
      have hall : ∀ y ∈ L', y.2 = tree y.1 := ih.resolve_right fun c => hC (c.mono fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (List.mem_append_right _ hz))
      intro x hx
      obtain ⟨y, hy, hyx, pr, hpr, hnode, hside⟩ := a1 x hx
      have hy1 := hidx' y hy
      have hpow : 2 ^ (l + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hlh
      have ht := htree y.1 (by have := Nat.two_pow_pos l; omega) (by omega)
      have heq : node pr.1 pr.2 = node (tree (2 * y.1)) (tree (2 * y.1 + 1)) :=
        hnode.trans ((hall y hy).trans ht)
      have m1 : pr ∈ treePairs tree h ++ (P1 ++ P2) := List.mem_append_right _ (List.mem_append_left _ hpr)
      have m2 : (tree (2 * y.1), tree (2 * y.1 + 1)) ∈ treePairs tree h ++ (P1 ++ P2) :=
        List.mem_append_left _ (mrk_mem_treePairs tree h y.1 (by have := Nat.two_pow_pos l; omega) (by omega))
      rcases Dsig.eq_or_collisionIn (H := fun q : Dg × Dg => node q.1 q.2) m1 m2 heq with e | c
      · rw [← hside, e]
        by_cases h0 : x.1 % 2 = 0
        · rw [if_pos h0]; exact congrArg tree (by omega)
        · rw [if_neg h0]; exact congrArg tree (by omega)
      · exact absurd c hC

end climb

/-! ## The code's climb at the model instance -/

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- The `n` nodes (index, digest) of a level that lies at `b` on a token's word list. -/
def mrkLevel (t0 : Tok F Dg S) : Nat → Nat → List (Nat × Dg)
  | _, 0 => []
  | b, n + 1 => ((t0.ws.getD b 0).toNat, t0.ds.getD b W.noDg) :: mrkLevel t0 (b + 1) n

/-- The siblings of round `r`'s opening, as the code reads them (`ns` of them). -/
def mrkSibs (r : UInt64) : List Dg :=
  (List.range (pwordM pf 2 r 7).toNat).map fun j => (pf.rd r).siblings.getD j W.noDg

theorem mrk_ofNat_toNat (x : Nat) (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x :=
  UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem mrk_ofNat_self (x : UInt64) : UInt64.ofNat x.toNat = x :=
  UInt64.toNat_inj.1 (mrk_ofNat_toNat _ x.toNat_lt)

theorem mrk_level_lt (t0 : Tok F Dg S) : ∀ (n b : Nat), ∀ x ∈ mrkLevel W t0 b n, x.1 < 2 ^ 64
  | 0, _, x, hx => by simp [mrkLevel] at hx
  | n + 1, b, x, hx => by
    simp only [mrkLevel, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact UInt64.toNat_lt _
    · exact mrk_level_lt t0 n (b + 1) x hx

theorem mrk_level_eq_map (t0 : Tok F Dg S) : ∀ (n b : Nat),
    mrkLevel W t0 b n = (List.range n).map fun j => ((t0.ws.getD (b + j) 0).toNat, t0.ds.getD (b + j) W.noDg)
  | 0, _ => rfl
  | n + 1, b => by
    rw [mrkLevel, mrk_level_eq_map t0 n (b + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    rw [show b + (j + 1) = b + 1 + j by omega]

/-- A level pushed with its digests beside it reads back as itself. -/
theorem mrk_level_read (t1 : Tok F Dg S) : ∀ (L : List (Nat × Dg)) (pre : List UInt64) (dpre : List Dg)
    (ws' : List UInt64) (ds' : List Dg), (∀ x ∈ L, x.1 < 2 ^ 64) → pre.length = dpre.length →
    t1.ws = pre ++ (L.map (fun x => UInt64.ofNat x.1) ++ ws') → t1.ds = dpre ++ (L.map Prod.snd ++ ds') →
    mrkLevel W t1 pre.length L.length = L
  | [], _, _, _, _, _, _, _, _ => rfl
  | x :: L, pre, dpre, ws', ds', hlt, hpd, hws, hds => by
    have h1 : t1.ws.getD pre.length 0 = UInt64.ofNat x.1 := by
      rw [hws, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp
    have h2 : t1.ds.getD pre.length W.noDg = x.2 := by
      rw [hds, hpd, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp
    have ih := mrk_level_read t1 L (pre ++ [UInt64.ofNat x.1]) (dpre ++ [x.2]) ws' ds'
      (fun y hy => hlt y (by simp [hy])) (by simp [hpd]) (by rw [hws]; simp) (by rw [hds]; simp)
    rw [List.length_cons, mrkLevel, h1, h2, mrk_ofNat_toNat _ (hlt x (by simp))]
    simp only [List.length_append, List.length_singleton] at ih
    rw [ih]

theorem mrk_sibs_len (r : UInt64) : (mrkSibs W pf r).length = (pwordM pf 2 r 7).toNat := by simp [mrkSibs]

theorem mrk_sibs_drop (r : UInt64) (sc : Nat) (h : sc < (pwordM pf 2 r 7).toNat) :
    (mrkSibs W pf r).drop sc = (pf.rd r).siblings.getD sc W.noDg :: (mrkSibs W pf r).drop (sc + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [mrk_sibs_len]; exact h)]
  simp [mrkSibs]

theorem mrk_drop_len {α : Type} (l : List α) (j : Nat) : l.drop (l.length - (l.drop j).length) = l.drop j := by
  rw [List.length_drop]
  by_cases h : j ≤ l.length
  · rw [show l.length - (l.length - j) = j by omega]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

/-- The cursor the code pushes after a level, as a word. -/
theorem mrk_cursor (r : UInt64) (sc : Nat) (hsc : sc ≤ (pwordM pf 2 r 7).toNat) :
    UInt64.ofNat ((pwordM pf 2 r 7).toNat - ((mrkSibs W pf r).drop sc).length) = UInt64.ofNat sc := by
  rw [List.length_drop, mrk_sibs_len]
  congr 1
  omega

theorem PushedWD.congr {t t' : Tok F Dg S} {ys ys' : List UInt64} {zs zs' : List Dg} (h : PushedWD t t' ys zs)
    (e1 : ys = ys') (e2 : zs = zs') : PushedWD t t' ys' zs' := e1 ▸ e2 ▸ h

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
/-- A loop whose steps push one word and its digest, when it ends live, only pushed words and
digests onto a live token. -/
theorem fib_forN_pushD (w : UInt64 → Tok F Dg S → UInt64) (d : UInt64 → Tok F Dg S → Dg)
    (f : UInt64 → Tok F Dg S → Tok F Dg S) (hf : ∀ j t, f j t = pushDM t (w j t) (d j t))
    (i n : UInt64) (t : Tok F Dg S) (hl : (forN f i n t).err = 0) :
    ∃ ys zs, PushedWD t (forN f i n t) ys zs := by
  generalize hk : n.toNat = k
  induction k generalizing i n t with
  | zero =>
    rw [forN_zero f i n t hk] at hl ⊢
    exact ⟨_, _, PushedWD.refl t hl⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [forN] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨ys, zs, h⟩ := ih (i + 1) (n - 1) (f i t) hl (by rw [toNat_pred hn]; omega)
    have h1 := h.live
    rw [hf] at h1
    have h2 := pushDM_pushedWD h1
    rw [← hf] at h2
    exact ⟨_, _, h2.trans h⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
/-- **A loop of word-and-digest pushes.** When the step at index `i + j`, from a token that
extends `t`, pushes the word `a j` with the digest `b j`, and the loop ends live, it pushed them in
order. -/
theorem mrk_forN_pwd (f : UInt64 → Tok F Dg S → Tok F Dg S) (a : Nat → UInt64) (b : Nat → Dg)
    (i n : UInt64) (t : Tok F Dg S)
    (hlv : ∀ j t', (f j t').err = 0 → t'.err = 0)
    (hf : ∀ j t' ys zs, j < n.toNat → PushedWD t t' ys zs → (f (i + UInt64.ofNat j) t').err = 0 →
      PushedWD t' (f (i + UInt64.ofNat j) t') [a j] [b j])
    (hl : (forN f i n t).err = 0) :
    PushedWD t (forN f i n t) ((List.range n.toNat).map a) ((List.range n.toNat).map b) := by
  generalize hk : n.toNat = k at hf
  induction k generalizing n with
  | zero =>
    rw [forN_zero f i n t hk] at hl ⊢
    exact PushedWD.refl t hl
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)
    rw [forN_snoc f i n t k hk] at hl ⊢
    have h1 := ih (UInt64.ofNat k) (hlv _ _ hl) hk2 (fun j t' ys zs hj => hf j t' ys zs (by omega))
    have h2 := hf k _ _ _ (by omega) h1 hl
    rw [List.range_succ, List.map_append, List.map_append]
    exact h1.trans h2

/-! ### Frames -/

theorem mrk_climbGo_frame (t0 : Tok F Dg S) (r lb ns : UInt64) : ∀ (k : Nat) (i n sc : UInt64) (t : Tok F Dg S),
    n.toNat = k → (climbGo (H := V W words claims pf) t0 r lb ns i n sc t).err = 0 →
    ∃ ys zs, PushedWD t (climbGo (H := V W words claims pf) t0 r lb ns i n sc t) ys zs := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i n sc t hk hl
  rw [climbGo] at hl ⊢
  by_cases h0 : 0 < n
  · simp only [h0, ↓reduceDIte] at hl ⊢
    split at hl
    · rename_i h2
      rw [dif_pos h2]
      have h1n : 1 < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
      obtain ⟨ys, zs, p⟩ := ih (n - 2).toNat (by rw [← hk]; exact sub_two_lt h1n) (i + 2) (n - 2) sc _ rfl hl
      exact ⟨_, _, (pushDM_pushedWD p.live).trans p⟩
    · rename_i h2
      rw [dif_neg h2]
      split at hl
      · rename_i h3
        rw [if_pos h3]
        obtain ⟨ys, zs, p⟩ := ih (n - 1).toNat (by rw [← hk]; exact pred_lt h0) (i + 1) (n - 1) (sc + 1) _ rfl hl
        exact ⟨_, _, (pushDM_pushedWD p.live).trans p⟩
      · rename_i h3
        rw [if_neg h3]
        exact ⟨_, _, pushDM_pushedWD hl⟩
  · simp only [h0, ↓reduceDIte] at hl ⊢
    exact ⟨_, _, pushDM_pushedWD hl⟩

theorem mrk_climbAll_frame (r ns : UInt64) : ∀ (l : Nat) (rem lb m sc : UInt64) (t : Tok F Dg S),
    rem.toNat = l → (climbAll (H := V W words claims pf) r ns rem lb m sc t).err = 0 →
    ∃ ys zs, PushedWD t (climbAll (H := V W words claims pf) r ns rem lb m sc t) ys zs := by
  intro l
  induction l with
  | zero =>
    intro rem lb m sc t hk hl
    rw [climbAll] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    have p2 := pushDM_pushedWD hl
    exact ⟨_, _, (pushDM_pushedWD p2.live).trans p2⟩
  | succ l ih =>
    intro rem lb m sc t hk hl
    have h0 := pos_of_toNat_succ hk
    rw [climbAll] at hl ⊢
    simp only [h0, ↓reduceDIte] at hl ⊢
    split at hl
    · rename_i hc
      rw [if_pos hc]
      exact mrk_climbGo_frame W words claims pf _ _ _ _ _ _ _ _ _ rfl hl
    · rename_i hc
      rw [if_neg hc]
      obtain ⟨ys, zs, p⟩ := ih _ _ _ _ _ (by rw [toNat_pred h0]; omega) hl
      obtain ⟨ys1, zs1, p1⟩ := mrk_climbGo_frame W words claims pf _ _ _ _ _ _ _ _ _ rfl p.live
      exact ⟨_, _, p1.trans p⟩

/-! ### A level -/

/-- **`climbGo` computes `mrkStep`.** One level of round `r`'s climb on the `n` nodes from `lb + i`
of `t0`, with the siblings from the cursor `sc`: when it ends live and `mrkStep` gives the next
level, it pushed that level's nodes (index, digest) and then the cursor after the siblings used;
when `mrkStep` stops, it pushed `stopW` last. -/
theorem climbGo_model (t0 : Tok F Dg S) (r lb : UInt64) (hc : t0.ws.length < cap) :
    ∀ (k : Nat) (i n sc : UInt64) (t : Tok F Dg S), n.toNat = k → lb.toNat + i.toNat + k ≤ t0.ws.length →
      sc.toNat ≤ (pwordM pf 2 r 7).toNat →
      (climbGo (H := V W words claims pf) t0 r lb (pwordM pf 2 r 7) i n sc t).err = 0 →
      (∀ L' ss' P, mrkStep W.node (mrkLevel W t0 (lb.toNat + i.toNat) k) ((mrkSibs W pf r).drop sc.toNat)
          = some (L', ss', P) →
        PushedWD t (climbGo (H := V W words claims pf) t0 r lb (pwordM pf 2 r 7) i n sc t)
          (L'.map (fun x => UInt64.ofNat x.1) ++ [UInt64.ofNat ((pwordM pf 2 r 7).toNat - ss'.length)])
          (L'.map Prod.snd ++ [W.noDg]))
      ∧ (mrkStep W.node (mrkLevel W t0 (lb.toNat + i.toNat) k) ((mrkSibs W pf r).drop sc.toNat) = none →
        ∃ ys zs, PushedWD t (climbGo (H := V W words claims pf) t0 r lb (pwordM pf 2 r 7) i n sc t)
          (ys ++ [stopW]) (zs ++ [W.noDg])) := by
  have hcap : cap < 2 ^ 33 := by decide
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i n sc t hk hb hsc hl
  rw [climbGo] at hl ⊢
  by_cases h0 : 0 < n
  · simp only [h0, ↓reduceDIte] at hl ⊢
    have hn := UInt64.lt_iff_toNat_lt.1 h0
    obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by simp at hn; omega⟩
    have hA : (lb + i).toNat = lb.toNat + i.toNat := toNat_add_lt _ _ (by omega)
    have hA1 : (lb + i + 1).toNat = lb.toNat + i.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [hA, toNat_one]; omega), hA, toNat_one]
    have hw : (t0.ws.getD (lb + i).toNat 0 >>> 1)
        = UInt64.ofNat ((t0.ws.getD (lb.toNat + i.toNat) 0).toNat / 2) := by
      rw [hA]
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_shiftRight, mrk_ofNat_toNat _ (by have := (t0.ws.getD (lb.toNat + i.toNat) 0).toNat_lt; omega)]
      simp [Nat.shiftRight_eq_div_pow]
    simp only [mrkLevel]
    split at hl
    · -- the node and its partner
      rename_i h2
      rw [dif_pos h2]
      have h2' : 1 < n.toNat ∧ (t0.ws.getD (lb.toNat + i.toNat + 1) 0).toNat
          = (t0.ws.getD (lb.toNat + i.toNat) 0).toNat ^^^ 1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        obtain ⟨h21, h22⟩ := h2
        refine ⟨UInt64.lt_iff_toNat_lt.1 h21, ?_⟩
        have := congrArg UInt64.toNat h22
        change (t0.ws.getD (lb + i + 1).toNat 0).toNat = (t0.ws.getD (lb + i).toNat 0 ^^^ 1).toNat at this
        rw [UInt64.toNat_xor, hA1, hA] at this
        exact this
      obtain ⟨k2, rfl⟩ : ∃ k2, k1 = k2 + 1 := ⟨k1 - 1, by omega⟩
      simp only [mrkLevel]
      rw [mrk_step_merge W.node _ _ _ _ _ _ h2'.2]
      have h1n : 1 < n := UInt64.lt_iff_toNat_lt.2 (by simpa using h2'.1)
      have hn2 : (n - 2).toNat = k2 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
      have hi2 : (i + 2).toNat = i.toNat + 2 := toNat_add_lt _ _ (by simp; omega)
      have ihm := ih k2 (by omega) (i + 2) (n - 2) sc _ hn2 (by rw [hi2]; omega) hsc hl
      rw [hi2, show lb.toNat + (i.toNat + 2) = lb.toNat + i.toNat + 1 + 1 by omega] at ihm
      refine ⟨fun L' ss' P hst => ?_, fun hst => ?_⟩
      · rw [Option.map_eq_some_iff] at hst
        obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hst
        simp only [mrkCons, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have h1 := ihm.1 L'' s2 P'' hr
        refine PushedWD.congr ((pushDM_pushedWD h1.live).trans h1) ?_ ?_
        · simp only [List.map_cons, List.cons_append]
          congr 1
        · simp only [List.map_cons, List.cons_append]
          congr 1
          show W.node (t0.ds.getD (lb + i).toNat W.noDg) (t0.ds.getD (lb + i + 1).toNat W.noDg) = _
          rw [hA, hA1]
      · rw [Option.map_eq_none_iff] at hst
        obtain ⟨ys, zs, h1⟩ := ihm.2 hst
        exact ⟨_, _, PushedWD.congr ((pushDM_pushedWD h1.live).trans h1)
          (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm⟩
    · rename_i h2
      rw [dif_neg h2]
      have hnm : (mrkLevel W t0 (lb.toNat + i.toNat + 1) k1).head?.map Prod.fst
          ≠ some ((t0.ws.getD (lb.toNat + i.toNat) 0).toNat ^^^ 1) := by
        cases k1 with
        | zero => simp [mrkLevel]
        | succ k2 =>
          simp only [mrkLevel, List.head?_cons, Option.map_some, ne_eq, Option.some.injEq]
          intro heq
          apply h2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          refine ⟨UInt64.lt_iff_toNat_lt.2 (by simp; omega), UInt64.toNat_inj.1 ?_⟩
          change (t0.ws.getD (lb + i + 1).toNat 0).toNat = (t0.ws.getD (lb + i).toNat 0 ^^^ 1).toNat
          rw [UInt64.toNat_xor, hA1, hA]
          exact heq
      split at hl
      · -- the node and the next sibling
        rename_i h3
        rw [if_pos h3]
        have h3' : sc.toNat < (pwordM pf 2 r 7).toNat := UInt64.lt_iff_toNat_lt.1 h3
        rw [mrk_sibs_drop W pf r _ h3', mrk_step_lone W.node _ _ _ _ _ hnm]
        have hn1 : (n - 1).toNat = k1 := by rw [toNat_pred h0]; omega
        have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_add_lt _ _ (by rw [toNat_one]; omega)
        have hns := (pwordM pf 2 r 7).toNat_lt
        have hs1 : (sc + 1).toNat = sc.toNat + 1 := toNat_add_lt _ _ (by rw [toNat_one]; omega)
        have ihm := ih k1 (by omega) (i + 1) (n - 1) (sc + 1) _ hn1 (by rw [hi1]; omega)
          (by rw [hs1]; omega) hl
        rw [hi1, hs1, show lb.toNat + (i.toNat + 1) = lb.toNat + i.toNat + 1 by omega] at ihm
        have hpar : ((t0.ws.getD (lb.toNat + i.toNat) 0 &&& 1) == 0)
            = decide ((t0.ws.getD (lb.toNat + i.toNat) 0).toNat % 2 = 0) := by
          have hand : ((t0.ws.getD (lb.toNat + i.toNat) 0) &&& 1).toNat
              = (t0.ws.getD (lb.toNat + i.toNat) 0).toNat % 2 := by
            rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
          by_cases hp : (t0.ws.getD (lb.toNat + i.toNat) 0).toNat % 2 = 0
          · rw [decide_eq_true hp]
            exact beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [hand, hp]; rfl))
          · rw [decide_eq_false hp]
            cases hb : ((t0.ws.getD (lb.toNat + i.toNat) 0 &&& 1) == 0)
            · rfl
            · have := congrArg UInt64.toNat (beq_iff_eq.1 hb)
              rw [hand] at this
              exact absurd this hp
        have hdig : (if (t0.ws.getD (lb + i).toNat 0 &&& 1 == 0) = true
              then W.node (t0.ds.getD (lb + i).toNat W.noDg) ((pf.rd r).siblings.getD sc.toNat W.noDg)
              else W.node ((pf.rd r).siblings.getD sc.toNat W.noDg) (t0.ds.getD (lb + i).toNat W.noDg))
            = W.node (mrkLp (t0.ws.getD (lb.toNat + i.toNat) 0).toNat (t0.ds.getD (lb.toNat + i.toNat) W.noDg)
                ((pf.rd r).siblings.getD sc.toNat W.noDg)).1
              (mrkLp (t0.ws.getD (lb.toNat + i.toNat) 0).toNat (t0.ds.getD (lb.toNat + i.toNat) W.noDg)
                ((pf.rd r).siblings.getD sc.toNat W.noDg)).2 := by
          rw [hA]
          unfold mrkLp
          by_cases hp : (t0.ws.getD (lb.toNat + i.toNat) 0).toNat % 2 = 0
          · have hb : ((t0.ws.getD (lb.toNat + i.toNat) 0 &&& 1) == 0) = true := by
              rw [hpar]; exact decide_eq_true hp
            rw [if_pos hb, if_pos hp]
          · have hb : ¬ ((t0.ws.getD (lb.toNat + i.toNat) 0 &&& 1) == 0) = true := by
              rw [hpar]; exact fun h => hp (of_decide_eq_true h)
            rw [if_neg hb, if_neg hp]
        refine ⟨fun L' ss' P hst => ?_, fun hst => ?_⟩
        · rw [Option.map_eq_some_iff] at hst
          obtain ⟨⟨L'', s2, P''⟩, hr, he⟩ := hst
          simp only [mrkCons, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          have h1 := ihm.1 L'' s2 P'' hr
          refine PushedWD.congr ((pushDM_pushedWD h1.live).trans h1) ?_ ?_
          · simp only [List.map_cons, List.cons_append]
            congr 1
          · simp only [List.map_cons, List.cons_append]
            congr 1
        · rw [Option.map_eq_none_iff] at hst
          obtain ⟨ys, zs, h1⟩ := ihm.2 hst
          exact ⟨_, _, PushedWD.congr ((pushDM_pushedWD h1.live).trans h1)
            (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm⟩
      · -- a lone node with no sibling left
        rename_i h3
        rw [if_neg h3]
        have h3' : (pwordM pf 2 r 7).toNat ≤ sc.toNat := by
          exact Nat.le_of_not_lt fun h => h3 (UInt64.lt_iff_toNat_lt.2 h)
        rw [List.drop_of_length_le (by rw [mrk_sibs_len]; exact h3'), mrk_step_none W.node _ _ _ hnm]
        exact ⟨fun _ _ _ h => (by cases h), fun _ => ⟨[], [], pushDM_pushedWD hl⟩⟩
  · simp only [h0, ↓reduceDIte] at hl ⊢
    have hk0 : k = 0 := by
      have := fun h => h0 (UInt64.lt_iff_toNat_lt.2 h); simp at this; omega
    subst hk0
    simp only [mrkLevel, mrk_step_nil]
    refine ⟨fun L' ss' P hst => ?_, fun hst => by cases hst⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    rw [mrk_cursor W pf r _ hsc, mrk_ofNat_self]
    exact pushDM_pushedWD hl

/-! ### The climb -/

theorem mrk_len_sub_one (t1 : Tok F Dg S) (h1 : 1 ≤ t1.ws.length) (hc : t1.ws.length < cap) :
    (Ops.lenW (H := V W words claims pf) t1 - 1).toNat = t1.ws.length - 1 := by
  have hcap : cap < 2 ^ 33 := by decide
  show (UInt64.ofNat t1.ws.length - 1).toNat = _
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [mrk_ofNat_toNat _ (by omega), toNat_one]; omega)),
    mrk_ofNat_toNat _ (by omega), toNat_one]

theorem mrk_last (t1 : Tok F Dg S) (pre : List UInt64) (w : UInt64) (hw : t1.ws = pre ++ [w])
    (hc : t1.ws.length < cap) :
    Ops.getW (H := V W words claims pf) t1 (Ops.lenW (H := V W words claims pf) t1 - 1) = w
      ∧ t1.ws.getD (t1.ws.length - 1) 0 = w := by
  have h1 : 1 ≤ t1.ws.length := by rw [hw]; simp
  have hg : t1.ws.getD (t1.ws.length - 1) 0 = w := by
    rw [hw, List.length_append, List.length_singleton, Nat.add_sub_cancel, getD_snoc]
  refine ⟨?_, hg⟩
  show t1.ws.getD (Ops.lenW (H := V W words claims pf) t1 - 1).toNat 0 = w
  rw [mrk_len_sub_one W words claims pf t1 h1 hc]
  exact hg


/-- Last cursor in the words pushed by a climb. -/
def lastCursor (t : Tok F Dg S) : Nat := (t.ws.getD (t.ws.length - 1) 0).toNat

/-- **`climbAll` computes `mrkClimb`.** `rem` levels of round `r`'s climb from the `m` nodes at
`lb` (at least one), the siblings from the cursor `sc`: when it ends live with a last word other
than `stopW`, the climb on lists went through, and the code pushed, last, the last level's first
digest and the cursor after the siblings used. -/
theorem climbAll_model (r : UInt64) : ∀ (l : Nat) (rem lb m sc : UInt64) (t : Tok F Dg S),
    rem.toNat = l → lb.toNat + m.toNat ≤ t.ws.length → t.ws.length < cap → t.ds.length = t.ws.length →
    1 ≤ m.toNat → sc.toNat ≤ (pwordM pf 2 r 7).toNat →
    (climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).err = 0 →
    (climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).ws.getD
        ((climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).ws.length - 1) 0 ≠ stopW →
    ∃ Lf ss' P, mrkClimb W.node l (mrkLevel W t lb.toNat m.toNat) ((mrkSibs W pf r).drop sc.toNat) = some (Lf, ss', P)
      ∧ t.ws.length + 2 ≤ (climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).ws.length
      ∧ Lf.head?.map Prod.snd = some ((climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).ds.getD
          ((climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t).ws.length - 2) W.noDg)
      ∧ let c := lastCursor (climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) rem lb m sc t)
        c = sc.toNat + (((mrkSibs W pf r).drop sc.toNat).length - ss'.length)
          ∧ ss' = (mrkSibs W pf r).drop c := by
  have hcap : cap < 2 ^ 33 := by decide
  intro l
  induction l with
  | zero =>
    intro rem lb m sc t hk hb hc hds hm hsc hl _
    rw [climbAll] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    have p2 := pushDM_pushedWD hl
    have p12 := (pushDM_pushedWD p2.live).trans p2
    have hws : (Ops.pushW (H := V W words claims pf) (Ops.pushD (H := V W words claims pf) t 0
        (Ops.getD (H := V W words claims pf) t lb)) sc).ws = t.ws ++ ([0] ++ [sc]) := p12.ws
    have hdsq : (Ops.pushW (H := V W words claims pf) (Ops.pushD (H := V W words claims pf) t 0
        (Ops.getD (H := V W words claims pf) t lb)) sc).ds
          = t.ds ++ ([Ops.getD (H := V W words claims pf) t lb] ++ [W.noDg]) := p12.ds
    obtain ⟨m1, hm1⟩ : ∃ m1, m.toNat = m1 + 1 := ⟨m.toNat - 1, by omega⟩
    refine ⟨mrkLevel W t lb.toNat m.toNat, (mrkSibs W pf r).drop sc.toNat, [], by rw [mrkClimb], ?_, ?_, ?_⟩
    · rw [hws]; simp
    · have hix : (t.ws ++ ([0] ++ [sc])).length - 2 = t.ds.length := by simp; omega
      have hd : (t.ds ++ ([Ops.getD (H := V W words claims pf) t lb] ++ [W.noDg])).getD t.ds.length W.noDg
          = Ops.getD (H := V W words claims pf) t lb := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      rw [hm1, mrkLevel, hws, hdsq, hix, hd]
      rfl
    · simp only [lastCursor, hws, ← List.append_assoc, List.length_append,
        List.length_singleton, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
      have hw : (t.ws ++ [0] ++ [sc]).getD (t.ws.length + 1) 0 = sc := by
        rw [show t.ws.length + 1 = (t.ws ++ [0]).length by simp]
        exact getD_snoc (t.ws ++ [0]) sc 0
      rw [hw]
      exact ⟨rfl, rfl⟩
  | succ l ih =>
    intro rem lb m sc t hk hb hc hds hm hsc hl hne
    have h0 := pos_of_toNat_succ hk
    rw [climbAll] at hl hne ⊢
    simp only [h0, ↓reduceDIte] at hl hne ⊢
    generalize ht1 : climbGo (H := V W words claims pf) t r lb (pwordM pf 2 r 7) 0 m sc t = t1 at hl hne ⊢
    have ht1l : t1.err = 0 := by
      split at hl
      · exact hl
      · obtain ⟨_, _, p⟩ := mrk_climbAll_frame W words claims pf _ _ _ _ _ _ _ _ rfl hl
        exact p.live
    have hg := climbGo_model W words claims pf t r lb hc m.toNat 0 m sc t rfl (by simp; omega) hsc
      (by rw [ht1]; exact ht1l)
    rw [ht1] at hg
    have e0 : lb.toNat + (0 : UInt64).toNat = lb.toNat := rfl
    rw [e0] at hg
    cases hs : mrkStep W.node (mrkLevel W t lb.toNat m.toNat) ((mrkSibs W pf r).drop sc.toNat) with
    | none =>
      obtain ⟨ys, zs, p⟩ := hg.2 hs
      have hc1 : t1.ws.length < cap := p.cap.resolve_right (by simp)
      obtain ⟨hcv, hcv'⟩ := mrk_last W words claims pf t1 (t.ws ++ ys) stopW (by rw [p.ws, List.append_assoc]) hc1
      rw [hcv, if_pos (beq_self_eq_true _)] at hne
      exact absurd hcv' hne
    | some r1 =>
      obtain ⟨L', s1, P1⟩ := r1
      have p := hg.1 L' s1 P1 hs
      have hc1 : t1.ws.length < cap := p.cap.resolve_right (by simp)
      obtain ⟨hcv, hcv'⟩ := mrk_last W words claims pf t1 (t.ws ++ L'.map (fun x => UInt64.ofNat x.1))
        (UInt64.ofNat ((pwordM pf 2 r 7).toNat - s1.length)) (by rw [p.ws, List.append_assoc]) hc1
      rw [hcv] at hl hne ⊢
      by_cases hst : UInt64.ofNat ((pwordM pf 2 r 7).toNat - s1.length) = stopW
      · rw [if_pos (beq_iff_eq.2 hst)] at hne
        exact absurd (hcv'.trans hst) hne
      have hnst : ¬ (UInt64.ofNat ((pwordM pf 2 r 7).toNat - s1.length) == stopW) = true :=
        fun h => hst (beq_iff_eq.1 h)
      rw [if_neg hnst] at hl hne ⊢
      obtain ⟨b1, b2, k, hk1⟩ := mrk_step_basic W.node _ _ _ _ _ _ (Nat.le_refl _) hs
      obtain ⟨m1, hm1⟩ : ∃ m1, m.toNat = m1 + 1 := ⟨m.toNat - 1, by omega⟩
      have hLne : mrkLevel W t lb.toNat m.toNat ≠ [] := by rw [hm1, mrkLevel]; simp
      have hL'ne := b2 hLne
      have hL'pos : 1 ≤ L'.length := by
        cases L' with
        | nil => exact absurd rfl hL'ne
        | cons _ _ => simp
      have hlen1 : t1.ws.length = t.ws.length + L'.length + 1 := by rw [p.ws]; simp; omega
      have hnbv : (Ops.lenW (H := V W words claims pf) t).toNat = t.ws.length := mrk_ofNat_toNat _ (by omega)
      have he1 := mrk_len_sub_one W words claims pf t1 (by omega) hc1
      have hcnt : (Ops.lenW (H := V W words claims pf) t1 - 1 - Ops.lenW (H := V W words claims pf) t).toNat
          = L'.length := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [he1, hnbv]; omega)), he1, hnbv]
        omega
      have hns := (pwordM pf 2 r 7).toNat_lt
      have hcur : (UInt64.ofNat ((pwordM pf 2 r 7).toNat - s1.length)).toNat = (pwordM pf 2 r 7).toNat - s1.length :=
        mrk_ofNat_toNat _ (by omega)
      have hdrop : (mrkSibs W pf r).drop (UInt64.ofNat ((pwordM pf 2 r 7).toNat - s1.length)).toNat = s1 := by
        rw [hcur, hk1, List.drop_drop, ← mrk_sibs_len W pf r]
        exact mrk_drop_len _ _
      have hL'lt : ∀ x ∈ L', x.1 < 2 ^ 64 := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := b1 y hy
        have := mrk_level_lt W t _ _ x hx
        omega
      have hread : mrkLevel W t1 t.ws.length L'.length = L' :=
        mrk_level_read W t1 L' t.ws t.ds _ _ hL'lt hds.symm p.ws p.ds
      have ihr := ih _ _ _ _ t1 (by rw [toNat_pred h0]; omega) (by rw [hnbv, hcnt]; omega) hc1 (p.dsLen hds)
        (by rw [hcnt]; exact hL'pos) (by rw [hcur]; omega) hl hne
      rw [hnbv, hcnt, hread, hdrop] at ihr
      obtain ⟨Lf, ss', P2, hcl, hlen2, hhead, hcurs, hrest⟩ := ihr
      refine ⟨Lf, ss', P1 ++ P2, ?_, by omega, hhead, ?_, hrest⟩
      · rw [mrkClimb, hs]
        simp [hcl]
      · have hs1 : s1.length ≤ ((mrkSibs W pf r).drop sc.toNat).length := by
          rw [hk1, List.length_drop]
          omega
        have hlen := congrArg List.length hrest
        rw [List.length_drop, mrk_sibs_len] at hlen
        rw [hcur] at hcurs
        rw [List.length_drop, mrk_sibs_len] at hs1 ⊢
        omega

/-! ### The root check -/

/-- The leaves of a root check pushed as the climb's first level (heap index `2^h + q`). -/
def mrkLeaves (h lb m : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  forN (fun j t => Ops.pushD (H := V W words claims pf) t
    (((1 : UInt64) <<< h) + Ops.getW (H := V W words claims pf) t (lb + j))
    (Ops.getD (H := V W words claims pf) t (lb + j))) 0 m t

/-- The last check of a root check: the climb went through, used every sibling, and its root is
the round's. -/
def mrkFin (r : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  if (Ops.getW (H := V W words claims pf) t (Ops.lenW (H := V W words claims pf) t - 1) != stopW
      && Ops.getW (H := V W words claims pf) t (Ops.lenW (H := V W words claims pf) t - 1)
        == Ops.pword (V W words claims pf) 2 r 7
      && Ops.digEq (H := V W words claims pf)
          (Ops.getD (H := V W words claims pf) t (Ops.lenW (H := V W words claims pf) t - 1 - 1))
          (Ops.root (H := V W words claims pf) r) == 1) = true then t
  else Ops.fail (H := V W words claims pf) t (eMerkle r)

theorem mrk_rc_else (r h lb m : UInt64) (t : Tok F Dg S) (hm : ¬ (m == 0) = true) (hh : ¬ (h == 0) = true) :
    rootCheck (H := V W words claims pf) r h lb m t
      = mrkFin W words claims pf r (climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) h
          (UInt64.ofNat t.ws.length) m 0 (mrkLeaves W words claims pf h lb m t)) := by
  unfold rootCheck
  simp only [hm, hh, ↓reduceIte, Bool.false_eq_true]
  rfl

theorem mrk_fin_frame (r : UInt64) (t2 : Tok F Dg S) (hl : (mrkFin W words claims pf r t2).err = 0) :
    mrkFin W words claims pf r t2 = t2 ∧ t2.err = 0 := by
  unfold mrkFin at hl ⊢
  split at hl
  · rename_i hc
    rw [if_pos hc]
    exact ⟨rfl, hl⟩
  · exact absurd hl (failM_dead _ _)

theorem mrk_fin (r : UInt64) (t2 : Tok F Dg S) (h1 : 1 ≤ t2.ws.length) (hc : t2.ws.length < cap)
    (hl : (mrkFin W words claims pf r t2).err = 0) :
    t2.ws.getD (t2.ws.length - 1) 0 ≠ stopW
      ∧ lastCursor t2 = (pwordM pf 2 r 7).toNat
      ∧ (2 ≤ t2.ws.length → t2.ds.getD (t2.ws.length - 2) W.noDg = rootM W pf r) := by
  have he := mrk_len_sub_one W words claims pf t2 h1 hc
  unfold mrkFin at hl
  split at hl
  · rename_i hcond
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcond
    refine ⟨?_, ?_, fun h2 => ?_⟩
    · change ¬ t2.ws.getD (Ops.lenW (H := V W words claims pf) t2 - 1).toNat 0 = stopW at hc1
      rw [he] at hc1
      exact hc1
    · change t2.ws.getD (Ops.lenW (H := V W words claims pf) t2 - 1).toNat 0 = pwordM pf 2 r 7 at hc2
      rw [he] at hc2
      exact congrArg UInt64.toNat hc2
    · change (if t2.ds.getD (Ops.lenW (H := V W words claims pf) t2 - 1 - 1).toNat W.noDg = rootM W pf r
        then (1 : UInt64) else 0) = 1 at hc3
      have he2 : (Ops.lenW (H := V W words claims pf) t2 - 1 - 1).toNat = t2.ws.length - 2 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [he, toNat_one]; omega)), he, toNat_one]
        omega
      rw [he2] at hc3
      split at hc3
      · assumption
      · exact absurd hc3 (by decide)
  · exact absurd hl (failM_dead _ _)

/-- A leftover sibling disqualifies a climb even when its digest agrees. -/
#tooth mrkFin_unused_sibling : ∀ (r : UInt64) (t : Tok F Dg S), 1 ≤ t.ws.length →
    t.ws.length < cap → (mrkSibs W pf r).drop (lastCursor t) ≠ [] →
    (mrkFin W words claims pf r t).err ≠ 0 := by
  intro r t hlen hc left hl
  apply left
  rw [(mrk_fin W words claims pf r t hlen hc hl).2.1, ← mrk_sibs_len W pf r, List.drop_length]

theorem mrk_leaves_frame (h lb m : UInt64) (t : Tok F Dg S) (hl : (mrkLeaves W words claims pf h lb m t).err = 0) :
    ∃ ys zs, PushedWD t (mrkLeaves W words claims pf h lb m t) ys zs :=
  fib_forN_pushD (fun j t' => ((1 : UInt64) <<< h) + Ops.getW (H := V W words claims pf) t' (lb + j))
    (fun j t' => Ops.getD (H := V W words claims pf) t' (lb + j)) _ (fun _ _ => rfl) _ _ _ hl

/-- The leaves pushed: word `2^h + q_j` (as the code adds it) and digest `d_j` for each. -/
theorem mrk_leaves_model (h lb m : UInt64) (t : Tok F Dg S) (hlb : lb.toNat + m.toNat ≤ t.ws.length)
    (hds : t.ds.length = t.ws.length) (hm : 1 ≤ m.toNat) (hl : (mrkLeaves W words claims pf h lb m t).err = 0) :
    PushedWD t (mrkLeaves W words claims pf h lb m t)
      ((List.range m.toNat).map fun j => ((1 : UInt64) <<< h) + t.ws.getD (lb.toNat + j) 0)
      ((List.range m.toNat).map fun j => t.ds.getD (lb.toNat + j) W.noDg) := by
  have hcap : cap < 2 ^ 33 := by decide
  have hc : t.ws.length + 1 < cap := by
    have hl' := hl
    unfold mrkLeaves at hl'
    rw [forN] at hl'
    simp only [pos_of_toNat_succ (show m.toNat = (m.toNat - 1) + 1 by omega), ↓reduceDIte] at hl'
    obtain ⟨_, _, p⟩ := fib_forN_pushD
      (fun j t' => ((1 : UInt64) <<< h) + Ops.getW (H := V W words claims pf) t' (lb + j))
      (fun j t' => Ops.getD (H := V W words claims pf) t' (lb + j)) _ (fun _ _ => rfl) _ _ _ hl'
    exact (pushDM_live p.live).2.1
  unfold mrkLeaves at hl ⊢
  refine mrk_forN_pwd _ _ _ 0 m t (fun j t' h' => (pushDM_live h').1) (fun j t' ys zs hj hp hl' => ?_) hl
  have e : (lb + (0 + UInt64.ofNat j)).toNat = lb.toNat + j := by
    rw [UInt64.zero_add, toNat_add_ofNat lb j (by omega)]
  have hj' : lb.toNat + j < t.ws.length := by omega
  change (pushDM t' (((1 : UInt64) <<< h) + t'.ws.getD (lb + (0 + UInt64.ofNat j)).toNat 0)
    (t'.ds.getD (lb + (0 + UInt64.ofNat j)).toNat W.noDg)).err = 0 at hl'
  change PushedWD t' (pushDM t' (((1 : UInt64) <<< h) + t'.ws.getD (lb + (0 + UInt64.ofNat j)).toNat 0)
    (t'.ds.getD (lb + (0 + UInt64.ofNat j)).toNat W.noDg)) _ _
  rw [e, hp.getW hj', hp.getD _ (by rw [hds]; exact hj')] at hl' ⊢
  exact pushDM_pushedWD hl'

/-- **`rootCheck`, when it ends live, only pushed words and digests onto a live token.** -/
theorem rootCheck_frame (r h lb m : UInt64) (t : Tok F Dg S)
    (hl : (rootCheck (H := V W words claims pf) r h lb m t).err = 0) :
    ∃ ys zs, PushedWD t (rootCheck (H := V W words claims pf) r h lb m t) ys zs := by
  by_cases hm : (m == 0) = true
  · unfold rootCheck at hl
    simp only [hm, ↓reduceIte] at hl
    exact absurd hl (failM_dead _ _)
  by_cases hh : (h == 0) = true
  · unfold rootCheck at hl ⊢
    simp only [hm, hh, ↓reduceIte, Bool.false_eq_true] at hl ⊢
    split at hl
    · rename_i hc
      rw [if_pos hc]
      exact ⟨[], [], PushedWD.refl t hl⟩
    · exact absurd hl (failM_dead _ _)
  rw [mrk_rc_else W words claims pf r h lb m t hm hh] at hl ⊢
  obtain ⟨he, hl2⟩ := mrk_fin_frame W words claims pf r _ hl
  rw [he]
  obtain ⟨y2, z2, p2⟩ := mrk_climbAll_frame W words claims pf _ _ _ _ _ _ _ _ rfl hl2
  obtain ⟨y1, z1, p1⟩ := mrk_leaves_frame W words claims pf h lb m t p2.live
  exact ⟨_, _, p1.trans p2⟩

/-- **The binding of a Merkle opening.** When `rootCheck` ends live on round `r`'s opened leaves
(fiber indices at `lb`, strictly increasing and below `2^h`, their digests beside them), it only
pushed words and digests, it opened at least one leaf, and for any tree of height `h` whose root
is the round's root and whose inner nodes are the hashes of their children: every opened leaf's
digest is the tree's at that leaf, or two different pairs among the tree's child pairs and the
pairs the climb hashed have one hash. -/
theorem rootCheck_bind (r h lb m : UInt64) (t : Tok F Dg S) (tree : Nat → Dg)
    (hl : (rootCheck (H := V W words claims pf) r h lb m t).err = 0)
    (hh : h.toNat ≤ 54) (hlb : lb.toNat + m.toNat ≤ t.ws.length) (hds : t.ds.length = t.ws.length)
    (hinc : ((sl t.ws lb.toNat m.toNat).map (·.toNat)).Pairwise (· < ·))
    (hlt : ∀ w ∈ sl t.ws lb.toNat m.toNat, w.toNat < 2 ^ h.toNat)
    (htree : ∀ p, 1 ≤ p → p < 2 ^ h.toNat → tree p = W.node (tree (2 * p)) (tree (2 * p + 1)))
    (hroot : tree 1 = rootM W pf r) :
    (∃ ys zs, PushedWD t (rootCheck (H := V W words claims pf) r h lb m t) ys zs)
    ∧ 1 ≤ m.toNat
    ∧ ((∀ j, j < m.toNat →
          t.ds.getD (lb.toNat + j) W.noDg = tree (2 ^ h.toNat + (t.ws.getD (lb.toNat + j) 0).toNat))
        ∨ Dsig.CollisionIn (fun p : Dg × Dg => W.node p.1 p.2)
            (treePairs tree h.toNat ++ openedPairs W.node h.toNat
              ((List.range m.toNat).map fun j =>
                ((t.ws.getD (lb.toNat + j) 0).toNat, t.ds.getD (lb.toNat + j) W.noDg))
              ((List.range (pwordM pf 2 r 7).toNat).map fun j => (pf.rd r).siblings.getD j W.noDg))) := by
  have hcap : cap < 2 ^ 33 := by decide
  refine ⟨rootCheck_frame W words claims pf r h lb m t hl, ?_⟩
  by_cases hm : (m == 0) = true
  · unfold rootCheck at hl
    simp only [hm, ↓reduceIte] at hl
    exact absurd hl (failM_dead _ _)
  have hm1 : 1 ≤ m.toNat := by
    have h1 : m ≠ 0 := fun e => hm (by rw [e]; rfl)
    have h2 : m.toNat ≠ 0 := fun e => h1 (UInt64.toNat_inj.1 e)
    omega
  refine ⟨hm1, ?_⟩
  by_cases hh0 : (h == 0) = true
  · have hz : h.toNat = 0 := by rw [beq_iff_eq.1 hh0]; rfl
    unfold rootCheck at hl
    simp only [hm, hh0, ↓reduceIte, Bool.false_eq_true] at hl
    split at hl
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨hc1, hc2⟩, _⟩, hc4⟩ := hc
      have hm1' : m.toNat = 1 := by rw [hc1]; rfl
      change t.ws.getD lb.toNat 0 = 0 at hc2
      change (if t.ds.getD lb.toNat W.noDg = rootM W pf r then (1 : UInt64) else 0) = 1 at hc4
      have hd : t.ds.getD lb.toNat W.noDg = rootM W pf r := by
        split at hc4
        · assumption
        · exact absurd hc4 (by decide)
      left
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hz, Nat.add_zero, hc2, hd, ← hroot]
      rfl
    · exact absurd hl (failM_dead _ _)
  rw [mrk_rc_else W words claims pf r h lb m t hm hh0] at hl
  obtain ⟨_, hl2⟩ := mrk_fin_frame W words claims pf r _ hl
  obtain ⟨y2, z2, p2⟩ := mrk_climbAll_frame W words claims pf _ _ _ _ _ _ _ _ rfl hl2
  have p1 := mrk_leaves_model W words claims pf h lb m t hlb hds hm1 p2.live
  generalize ht1 : mrkLeaves W words claims pf h lb m t = t1 at p1 p2 hl hl2
  have hsl := map_getD_sl t.ws lb.toNat m.toNat hlb
  have hq : ∀ j, j < m.toNat → (t.ws.getD (lb.toNat + j) 0).toNat < 2 ^ h.toNat := fun j hj =>
    hlt _ (by rw [← hsl]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  have hpow : 2 ^ h.toNat ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) hh
  have hshl : ((1 : UInt64) <<< h).toNat = 2 ^ h.toNat := by
    rw [UInt64.toNat_shiftLeft, toNat_one, Nat.mod_eq_of_lt (show h.toNat < 64 by omega), Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨L0, hL0⟩ : ∃ L0 : List (Nat × Dg), L0 = (List.range m.toNat).map fun j =>
      (2 ^ h.toNat + (t.ws.getD (lb.toNat + j) 0).toNat, t.ds.getD (lb.toNat + j) W.noDg) := ⟨_, rfl⟩
  have hwords : ((List.range m.toNat).map fun j => ((1 : UInt64) <<< h) + t.ws.getD (lb.toNat + j) 0)
      = L0.map (fun x => UInt64.ofNat x.1) := by
    rw [hL0, List.map_map]
    apply List.map_congr_left
    intro j hj
    have := hq j (List.mem_range.1 hj)
    simp only [Function.comp_apply]
    apply UInt64.toNat_inj.1
    rw [toNat_add_lt _ _ (by rw [hshl]; omega), hshl, mrk_ofNat_toNat _ (by omega)]
  have hdigs : ((List.range m.toNat).map fun j => t.ds.getD (lb.toNat + j) W.noDg) = L0.map Prod.snd := by
    rw [hL0, List.map_map]; rfl
  rw [hwords, hdigs] at p1
  have hL0len : L0.length = m.toNat := by rw [hL0]; simp
  have hL0lt : ∀ x ∈ L0, x.1 < 2 ^ 64 := by
    rw [hL0]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := hq j (List.mem_range.1 hj)
    show 2 ^ h.toNat + (t.ws.getD (lb.toNat + j) 0).toNat < 2 ^ 64
    omega
  have hread := mrk_level_read W t1 L0 t.ws t.ds [] [] hL0lt hds.symm (by rw [p1.ws]; simp) (by rw [p1.ds]; simp)
  rw [hL0len] at hread
  have hc1 : t1.ws.length < cap := p1.cap.resolve_right (by
    intro e
    have := congrArg List.length e
    simp [hL0len] at this
    omega)
  have hlen1 : t1.ws.length = t.ws.length + m.toNat := by rw [p1.ws]; simp [hL0len]
  have hnb : (UInt64.ofNat t.ws.length).toNat = t.ws.length := mrk_ofNat_toNat _ (by omega)
  generalize ht2 : climbAll (H := V W words claims pf) r (pwordM pf 2 r 7) h (UInt64.ofNat t.ws.length) m 0 t1
    = t2 at p2 hl hl2
  have hc2 : t2.ws.length < cap := p2.cap.elim id (fun e => by rw [p2.ws, e, List.append_nil]; exact hc1)
  have h12 : t1.ws.length ≤ t2.ws.length := by rw [p2.ws]; simp
  obtain ⟨hne, hused, hdig⟩ := mrk_fin W words claims pf r t2 (by omega) hc2 hl
  have hca := climbAll_model W words claims pf r h.toNat h (UInt64.ofNat t.ws.length) m 0 t1 rfl
    (by rw [hnb]; omega) hc1 (p1.dsLen hds) hm1 (by simp) (by rw [ht2]; exact hl2) (by rw [ht2]; exact hne)
  rw [ht2, hnb, hread, show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at hca
  obtain ⟨Lf, ss', P, hcl, hlen2, hhead, _, hrest⟩ := hca
  rw [hused, ← mrk_sibs_len W pf r, List.drop_length] at hrest
  subst ss'
  have hroot' : Lf.head?.map Prod.snd = some (tree 1) := by rw [hhead, hdig (by omega), hroot]
  have hsort : L0.Pairwise (fun a b => a.1 < b.1) := by
    rw [← hsl, List.map_map, List.pairwise_map] at hinc
    rw [hL0, List.pairwise_map]
    exact hinc.imp fun h => by
      simp only [Function.comp_apply] at h ⊢
      omega
  have hne0 : L0 ≠ [] := by
    intro e
    rw [e] at hL0len
    simp at hL0len
    omega
  have hidx : ∀ x ∈ L0, 2 ^ h.toNat ≤ x.1 ∧ x.1 < 2 ^ (h.toNat + 1) := by
    rw [hL0]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := hq j (List.mem_range.1 hj)
    rw [Nat.pow_succ]
    show 2 ^ h.toNat ≤ 2 ^ h.toNat + _ ∧ 2 ^ h.toNat + _ < 2 ^ h.toNat * 2
    omega
  rcases mrk_climb_bind W.node tree h.toNat htree h.toNat L0 _ Lf [] P (Nat.le_refl _) hsort hne0 hidx hcl
    hroot' with hall | hcoll
  · left
    intro j hj
    exact hall _ (by rw [hL0]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  · right
    have hcl' : mrkClimb W.node h.toNat L0
        ((List.range (pwordM pf 2 r 7).toNat).map fun j => (pf.rd r).siblings.getD j W.noDg) = some (Lf, [], P) :=
      hcl
    have hmap : (((List.range m.toNat).map fun j =>
        ((t.ws.getD (lb.toNat + j) 0).toNat, t.ds.getD (lb.toNat + j) W.noDg)).map
          fun x => (2 ^ h.toNat + x.1, x.2)) = L0 := by
      rw [hL0, List.map_map]; rfl
    have hop : openedPairs W.node h.toNat
        ((List.range m.toNat).map fun j => ((t.ws.getD (lb.toNat + j) 0).toNat, t.ds.getD (lb.toNat + j) W.noDg))
        ((List.range (pwordM pf 2 r 7).toNat).map fun j => (pf.rd r).siblings.getD j W.noDg) = P := by
      unfold openedPairs
      rw [hmap, hcl']
    rw [hop]
    exact hcoll

end model

#assert_std_axioms mrkFin_unused_sibling rootCheck_bind rootCheck_frame mrk_climb_bind climbAll_model climbGo_model

end Dsig.Verifier.WhirCModel
