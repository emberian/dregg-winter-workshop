-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.StraightlineIvcReduction

/-!
# Straight-line extraction for trees of folds

`StraightlineIvcReduction` extracts a chain: a proof with one predecessor. A fold has several children, each a batch's proof or a
fold's, so what a root proof commits to is a tree. This module extracts it the same way, from the log of oracle queries and without
rewinding: one lookup a node.

* `extractTree`: from a root statement and proof root, look the root's preimage up in the log, decode the node it commits to (its
  key and its children's statements and roots), check the key and that the statement is what the children's statements fold to
  (`nodeOk`), and go on into each child. A node without children is a leaf, at any depth.
* `extractTree_ok`: a tree it returns is of the statement, and every node of it passes `nodeOk` (`TreeOk`).
* `tree_knowledge_sound`: when the log has no collision and each accepted node proof either commits through a logged query to a
  node whose children are accepted, or hits its bad event (`NodeSound`, what the soundness of one fold's proof gives), an accepted
  root is extracted to a whole tree, or some node's bad event happened.
* `lookups_le`: the extractor makes one lookup a node it reaches, at most `1 + K + .. + K^h` to depth `h` with `K` children a
  node; rewinding would multiply its work by a factor a level.
* `tree_error_bound`: over a finite coin space, with each of `N` nodes' bad events on at most `εnum / εden` of the coins and a
  collision on at most `cnum / cden`, extraction fails on at most `N εnum / εden + cnum / cden`: the error grows with the number of
  nodes folded, not with a power of the depth.

What is assumed, and named so: `NodeSound`. It says that the verifier inside a fold, whose transcript challenges are a hash of the
proof and not a random oracle's answers to an interactive prover, has the soundness of the interactive protocol per node. That is
the Fiat-Shamir step for a hash evaluated in a circuit, the usual heuristic of recursive proofs; nothing here proves it.
-/

namespace PanZk.Zkvm.StraightlineTreeReduction

open PanZk.Zkvm.StraightlineIvcReduction

set_option autoImplicit false

/-- What a node's proof commits to: the key it was verified under, and each child's statement and proof root, in order. -/
structure NodeWit (S D : Type) where
  vk : D
  kids : List (S × D)

/-- A tree of statements. -/
inductive Tree (S : Type) where
  | node (s : S) (kids : List (Tree S))

/-- The statement at a tree's root. -/
def Tree.stmt {S : Type} : Tree S → S
  | .node s _ => s

/-- Every node's statement is what its children's statements fold to. A leaf's is what `nodeOk` takes of no children. -/
inductive TreeOk {S : Type} (nodeOk : S → List S → Bool) : Tree S → Prop where
  | node (s : S) (kids : List (Tree S)) : nodeOk s (kids.map Tree.stmt) = true → (∀ t ∈ kids, TreeOk nodeOk t) →
      TreeOk nodeOk (.node s kids)

/-- The results of `f` on a list, when every one is there. -/
def collect {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l =>
    match f a, collect f l with
    | some b, some bs => some (b :: bs)
    | _, _ => none

theorem collect_map {α β γ : Type} (f : α → Option β) (g : β → γ) (k : α → γ) :
    ∀ (l : List α) (bs : List β), (∀ a ∈ l, ∀ b, f a = some b → g b = k a) → collect f l = some bs → bs.map g = l.map k
  | [], bs, _, h => by
    simp only [collect, Option.some.injEq] at h
    subst h; rfl
  | a :: l, bs, hg, h => by
    simp only [collect] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : collect f l with
      | none => simp [ha, hl] at h
      | some bs' =>
        simp only [ha, hl, Option.some.injEq] at h
        subst h
        simp only [List.map_cons]
        rw [hg a List.mem_cons_self b ha, collect_map f g k l bs' (fun a' m => hg a' (List.mem_cons_of_mem _ m)) hl]

theorem collect_all {α β : Type} (f : α → Option β) (R : β → Prop) :
    ∀ (l : List α) (bs : List β), (∀ a ∈ l, ∀ b, f a = some b → R b) → collect f l = some bs → ∀ b ∈ bs, R b
  | [], bs, _, h => by
    simp only [collect, Option.some.injEq] at h
    subst h; intro b hb; cases hb
  | a :: l, bs, hr, h => by
    simp only [collect] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : collect f l with
      | none => simp [ha, hl] at h
      | some bs' =>
        simp only [ha, hl, Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hr a List.mem_cons_self _ ha
        · exact collect_all f R l bs' (fun a' m => hr a' (List.mem_cons_of_mem _ m)) hl x hx

theorem collect_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, collect f l = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := collect_some f l (fun a' m => h a' (List.mem_cons_of_mem _ m))
    exact ⟨b :: bs, by simp only [collect, hb, hbs]⟩

/-- Every element has the property, or the other thing holds. -/
theorem all_or {α : Type} (A : α → Prop) (B : Prop) : ∀ (l : List α), (∀ a ∈ l, A a ∨ B) → (∀ a ∈ l, A a) ∨ B
  | [], _ => .inl fun _ h => by cases h
  | a :: l, h => by
    rcases h a List.mem_cons_self with ha | hb
    · rcases all_or A B l (fun a' m => h a' (List.mem_cons_of_mem _ m)) with hl | hb
      · exact .inl fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ha
          · exact hl x hx
      · exact .inr hb
    · exact .inr hb

section Tree

variable {S Q D : Type} [DecidableEq Q] [DecidableEq D]

/-- **The straight-line extractor of a tree**, to depth `h`: one lookup of the node's root in the log, then its children. -/
def extractTree (log : List (Q × D)) (decode : Q → NodeWit S D) (vk : D) (nodeOk : S → List S → Bool) :
    Nat → S → D → Option (Tree S)
  | 0, s, root =>
    match lookupRoot root log with
    | .unique q =>
      if decide ((decode q).vk = vk) && (decode q).kids.isEmpty && nodeOk s [] then some (.node s []) else none
    | _ => none
  | h + 1, s, root =>
    match lookupRoot root log with
    | .unique q =>
      if decide ((decode q).vk = vk) && nodeOk s ((decode q).kids.map (·.1)) then
        (collect (fun c => extractTree log decode vk nodeOk h c.1 c.2) (decode q).kids).map (Tree.node s)
      else none
    | _ => none

/-- A tree the extractor returns is of the statement asked for, and every node of it passes `nodeOk`. -/
theorem extractTree_ok (log : List (Q × D)) (decode : Q → NodeWit S D) (vk : D) (nodeOk : S → List S → Bool) :
    ∀ (h : Nat) (s : S) (root : D) (t : Tree S), extractTree log decode vk nodeOk h s root = some t →
      t.stmt = s ∧ TreeOk nodeOk t
  | 0, s, root, t, e => by
    simp only [extractTree] at e
    split at e
    · split at e
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq] at e
        subst e
        exact ⟨rfl, .node s [] hc.2 (fun _ m => by cases m)⟩
      · cases e
    · cases e
  | h + 1, s, root, t, e => by
    simp only [extractTree] at e
    split at e
    · rename_i q _
      split at e
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases hk : collect (fun c => extractTree log decode vk nodeOk h c.1 c.2) (decode q).kids with
        | none => simp [hk] at e
        | some ts =>
          simp only [hk, Option.map_some, Option.some.injEq] at e
          subst e
          have hm : ts.map Tree.stmt = (decode q).kids.map (·.1) :=
            collect_map _ Tree.stmt (·.1) _ ts
              (fun c _ b hb => (extractTree_ok log decode vk nodeOk h c.1 c.2 b hb).1) hk
          refine ⟨rfl, .node s ts (by rw [hm]; exact hc.2) ?_⟩
          exact collect_all _ (TreeOk nodeOk) _ ts
            (fun c _ b hb => (extractTree_ok log decode vk nodeOk h c.1 c.2 b hb).2) hk
      · cases e
    · cases e

/-- What an accepted node proof commits to, to depth `h`: a node under the key whose statement is what its children's fold to,
each child accepted to the depth below. At depth `0` it is a leaf. -/
def NodeSat (nodeOk : S → List S → Bool) (Accepts : S → Nat → D → Prop) (vk : D) (s : S) : Nat → NodeWit S D → Prop
  | 0, w => w.vk = vk ∧ w.kids = [] ∧ nodeOk s [] = true
  | h + 1, w => w.vk = vk ∧ nodeOk s (w.kids.map (·.1)) = true ∧ ∀ c ∈ w.kids, Accepts c.1 h c.2

/-- **Soundness of one node's proof, straight-line.** An accepted proof with root `root` either commits, through a query in the
log, to a node satisfying `NodeSat`, or hits the node's round-by-round bad event (which covers a root nobody queried). -/
def NodeSound (log : List (Q × D)) (decode : Q → NodeWit S D) (nodeOk : S → List S → Bool) (Accepts : S → Nat → D → Prop)
    (RbrBad : Nat → S → D → Prop) (vk : D) : Prop :=
  ∀ s h root, Accepts s h root → (∃ q, (q, root) ∈ log ∧ NodeSat nodeOk Accepts vk s h (decode q)) ∨ RbrBad h s root

/-- In a log without collisions, a logged preimage is the one the lookup finds. -/
theorem lookupRoot_of_mem (log : List (Q × D)) (hcf : CollisionFree log) (root : D) (q : Q) (hm : (q, root) ∈ log) :
    lookupRoot root log = .unique q := by
  cases hl : lookupRoot root log with
  | none => exact absurd hm (lookupRoot_none root log hl q)
  | unique q' =>
    obtain ⟨_, hu⟩ := lookupRoot_unique root log q' hl
    rw [hu q hm]
  | collision a b => exact absurd hl (lookupRoot_ne_collision_of_cf log hcf root a b)

/-- **An accepted root is extracted to a whole tree, or a node's bad event happened**: at any depth, from the log alone, when
the log has no collision. -/
theorem tree_knowledge_sound (log : List (Q × D)) (hcf : CollisionFree log) (decode : Q → NodeWit S D)
    (nodeOk : S → List S → Bool) (Accepts : S → Nat → D → Prop) (RbrBad : Nat → S → D → Prop) (vk : D)
    (hnode : NodeSound log decode nodeOk Accepts RbrBad vk) :
    ∀ (H : Nat) (s : S) (root : D), Accepts s H root →
      (∃ t, extractTree log decode vk nodeOk H s root = some t) ∨ ∃ k c r, k ≤ H ∧ RbrBad k c r
  | 0, s, root, hacc => by
    rcases hnode s 0 root hacc with ⟨q, hq, hv, hk, hn⟩ | hb
    · refine .inl ⟨.node s [], ?_⟩
      simp only [extractTree, lookupRoot_of_mem log hcf root q hq, hv, hk, hn, decide_true, List.isEmpty_nil, Bool.and_self,
        ite_true]
    · exact .inr ⟨0, s, root, Nat.le_refl _, hb⟩
  | H + 1, s, root, hacc => by
    rcases hnode s (H + 1) root hacc with ⟨q, hq, hv, hn, hkids⟩ | hb
    · have each : ∀ c ∈ (decode q).kids, (∃ t, extractTree log decode vk nodeOk H c.1 c.2 = some t) ∨
          ∃ k c' r, k ≤ H ∧ RbrBad k c' r := fun c hc =>
        tree_knowledge_sound log hcf decode nodeOk Accepts RbrBad vk hnode H c.1 c.2 (hkids c hc)
      rcases all_or _ _ _ each with hall | ⟨k, c', r, hk, hbad⟩
      · obtain ⟨ts, hts⟩ := collect_some (fun c => extractTree log decode vk nodeOk H c.1 c.2) (decode q).kids hall
        refine .inl ⟨.node s ts, ?_⟩
        simp only [extractTree, lookupRoot_of_mem log hcf root q hq, hv, hn, decide_true, Bool.and_self, ite_true, hts,
          Option.map_some]
      · exact .inr ⟨k, c', r, Nat.le_succ_of_le hk, hbad⟩
    · exact .inr ⟨H + 1, s, root, Nat.le_refl _, hb⟩

/-- The lookups the extractor makes of the log: one a node it reaches. -/
def lookups (log : List (Q × D)) (decode : Q → NodeWit S D) : Nat → D → Nat
  | 0, _ => 1
  | h + 1, root =>
    match lookupRoot root log with
    | .unique q => 1 + ((decode q).kids.map fun c => lookups log decode h c.2).sum
    | _ => 1

theorem geom (K n : Nat) : ((List.range (n + 1)).map fun d => K ^ d).sum = 1 + K * ((List.range n).map fun d => K ^ d).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.pow_zero]
  have e : List.map ((fun d => K ^ d) ∘ Nat.succ) (List.range n) = List.map (fun d => K ^ d * K) (List.range n) := by
    apply List.map_congr_left
    intro d _
    simp [Nat.pow_succ]
  rw [e, sum_map_mul_right' (List.range n) (fun d => K ^ d) K, Nat.mul_comm]

/-- With at most `K` children a node, the extractor makes at most `1 + K + .. + K^h` lookups to depth `h`: as many as the tree
has nodes, each once. Rewinding would multiply by a factor a level. -/
theorem lookups_le (log : List (Q × D)) (decode : Q → NodeWit S D) (K : Nat) (hK : ∀ q, (decode q).kids.length ≤ K) :
    ∀ (h : Nat) (root : D), lookups log decode h root ≤ ((List.range (h + 1)).map fun d => K ^ d).sum
  | 0, _ => by simp [lookups]
  | h + 1, root => by
    have step := geom K (h + 1)
    simp only [lookups]
    split
    · rename_i q _
      rw [step]
      apply Nat.add_le_add_left
      have each : ∀ c ∈ (decode q).kids, lookups log decode h c.2 ≤ ((List.range (h + 1)).map fun d => K ^ d).sum :=
        fun c _ => lookups_le log decode K hK h c.2
      have : ((decode q).kids.map fun c => lookups log decode h c.2).sum ≤
          (decode q).kids.length * ((List.range (h + 1)).map fun d => K ^ d).sum := by
        have := sum_map_le (decode q).kids (fun c => lookups log decode h c.2)
          (fun _ => ((List.range (h + 1)).map fun d => K ^ d).sum) each
        rwa [sum_map_const] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (hK q))
    · rw [step]; omega

end Tree

/-- **The error of extracting a tree of `N` nodes.** Over a finite coin space, when each node's bad event is on at most
`εnum / εden` of the coins and a collision of the log on at most `cnum / cden`, and extraction fails only on a collision or a
node's bad event (`tree_knowledge_sound`), it fails on at most `N εnum / εden + cnum / cden` of the coins. The collision term is
`Q (Q - 1) / (2 · 2^λ)` for `Q` queries (`StraightlineIvcReduction.birthday_collision_count`). -/
theorem tree_error_bound {Ω : Type} (coins : List Ω) (N : Nat) (fail : Ω → Bool) (badAt : Nat → Ω → Bool) (coll : Ω → Bool)
    (hfail : ∀ ω, fail ω = true → coll ω = true ∨ (List.range N).any (fun k => badAt k ω) = true)
    (εnum εden cnum cden : Nat) (hbad : ∀ k, k < N → (coins.filter (badAt k)).length * εden ≤ εnum * coins.length)
    (hcoll : (coins.filter coll).length * cden ≤ cnum * coins.length) :
    (coins.filter fail).length * (εden * cden) ≤ (N * εnum * cden + cnum * εden) * coins.length := by
  cases N with
  | zero =>
    have none : ∀ ω, fail ω = true → coll ω = true := fun ω h => by
      rcases hfail ω h with h | h
      · exact h
      · simp at h
    have h1 := filter_length_mono coins fail coll (fun ω _ => none ω)
    have h2 := Nat.mul_le_mul_right εden hcoll
    have h3 := Nat.mul_le_mul_right (εden * cden) h1
    grind
  | succ H => exact straightline_ivc_error_bound coins H fail badAt coll hfail εnum εden cnum cden hbad hcoll

#assert_std_axioms collect_map collect_all collect_some all_or extractTree_ok lookupRoot_of_mem tree_knowledge_sound geom lookups_le
  tree_error_bound

end PanZk.Zkvm.StraightlineTreeReduction
