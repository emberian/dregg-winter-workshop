-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.Multiproof` — the rows of one tree, opened together

A round of the last proof's opening reads `t` rows of a Merkle tree at places drawn from the transcript. Opened one by one, each row brings
the siblings of its whole path, and near the top of the tree the paths of `t` rows run through the same few nodes: a sibling is sent that
another row's path computes, and a node is hashed once for each row below it.

Here the rows are opened together (`opened`). They come in the order of their places. Each brings the siblings of the first `b` levels of
its own path, where two rows seldom meet. From there the nodes in hand climb `m` levels as one row of nodes (`level`): a node at an even
place followed by the node at the next place is hashed with it, and any other node reads its sibling from one list for the whole round.
What is left is compared with the commitment, the tree's nodes at depth `cap`.

* `opened_paths`: an accepted opening gives every row a path of `b + m` siblings, as if it were opened alone (`climb`), to the node of the
  commitment above it, and the rows' places are the drawn ones in some order. Nothing is assumed of the hash: the paths are read off the
  opening. So whatever holds of rows opened one by one holds of rows opened together.
* `opened_tree`: the rows and siblings of a tree (`readAll`) are accepted, in any order of places.
* `read_length`, `above_increasing`: at each level the siblings read and the nodes in hand are together twice the nodes above, and when the
  places increase the nodes above are at increasing places. So no sibling is read that is in hand, and no node is hashed twice.

The program is `SolanaLift.LastProof.Verifier`, the prover `dsig-lastproof`. The same climb for the binary proof system's trees, whose
nodes are hashed with their addresses, is `Dsig.Spine.BinPcsVerify.rootFromOpening`.
-/

namespace Dsig.LastProof.Multiproof

set_option autoImplicit false

section Climb

variable {α : Type} (H : α → α → α)

/-- The node above the node `x` at place `i`, whose sibling is `s`. -/
def up (i : Nat) (x s : α) : α := if i % 2 = 0 then H x s else H s x

/-- Where the siblings `ss` lead from the node `x` at place `i`: a row opened alone. -/
def climb (i : Nat) (x : α) : List α → α
  | [] => x
  | s :: ss => climb (i / 2) (up H i x s) ss

theorem climb_append (i : Nat) (x : α) (p q : List α) :
    climb H i x (p ++ q) = climb H (i / 2 ^ p.length) (climb H i x p) q := by
  induction p generalizing i x with
  | nil => simp [climb]
  | cons s p ih =>
    rw [List.cons_append, climb, ih, climb, List.length_cons, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

/-- One level for a row of nodes, each with its place: the nodes above them, and the siblings not yet read. A node at an even place followed
by the node at the next place is hashed with it. Any other node reads its sibling. -/
def level : List (Nat × α) → List α → Option (List (Nat × α) × List α)
  | [], aux => some ([], aux)
  | [(i, x)], aux =>
    match aux with
    | s :: aux => some ([(i / 2, up H i x s)], aux)
    | [] => none
  | (i, x) :: (j, y) :: rest, aux =>
    if i % 2 = 0 ∧ j = i + 1 then
      (level rest aux).map fun (r, a) => ((i / 2, H x y) :: r, a)
    else
      match aux with
      | s :: aux => (level ((j, y) :: rest) aux).map fun (r, a) => ((i / 2, up H i x s) :: r, a)
      | [] => none

/-- `m` levels. -/
def levels : Nat → List (Nat × α) → List α → Option (List (Nat × α) × List α)
  | 0, row, aux => some (row, aux)
  | m + 1, row, aux => (level H row aux).bind fun (r, a) => levels m r a

/-- Every node of a row has a sibling with which it is a node of the row above. -/
theorem level_mem : ∀ (row : List (Nat × α)) (aux : List α) (r : List (Nat × α)) (a : List α), level H row aux = some (r, a) →
    ∀ p ∈ row, ∃ s, (p.1 / 2, up H p.1 p.2 s) ∈ r
  | [], _, _, _, _, p, hp => by simp at hp
  | [(i, x)], aux, r, a, h, p, hp => by
    cases aux with
    | nil => simp [level] at h
    | cons s aux =>
      simp only [level, Option.some.injEq, Prod.mk.injEq] at h
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨s, by rw [← h.1]; exact List.mem_singleton.mpr rfl⟩
  | (i, x) :: (j, y) :: rest, aux, r, a, h, p, hp => by
    simp only [level] at h
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc] at h
      cases hl : level H rest aux with
      | none => rw [hl] at h; simp at h
      | some ra =>
        obtain ⟨r', a'⟩ := ra
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hi, hj⟩ := hc
        rw [← h.1]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨y, by simp [up, hi]⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨x, ?_⟩
          have h1 : (i + 1) % 2 ≠ 0 := by omega
          have h2 : (i + 1) / 2 = i / 2 := by omega
          simp [up, hj, h1, h2]
        · obtain ⟨s, hs⟩ := level_mem rest aux r' a' hl p hp
          exact ⟨s, List.mem_cons_of_mem _ hs⟩
    · rw [ite_eq_right hc] at h
      cases aux with
      | nil => simp at h
      | cons s aux =>
        dsimp only at h
        cases hl : level H ((j, y) :: rest) aux with
        | none => rw [hl] at h; simp at h
        | some ra =>
          obtain ⟨r', a'⟩ := ra
          rw [hl] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨s, List.mem_cons_self⟩
          · obtain ⟨s', hs⟩ := level_mem ((j, y) :: rest) aux r' a' hl p hp
            exact ⟨s', List.mem_cons_of_mem _ hs⟩

/-- Every node of a row has `m` siblings that lead it, as a path, to a node of the row `m` levels above. -/
theorem levels_mem : ∀ (m : Nat) (row : List (Nat × α)) (aux : List α) (top : List (Nat × α)) (rest : List α),
    levels H m row aux = some (top, rest) → ∀ p ∈ row, ∃ q : List α, q.length = m ∧ (p.1 / 2 ^ m, climb H p.1 p.2 q) ∈ top
  | 0, row, aux, top, rest, h, p, hp => by
    simp only [levels, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], rfl, by simpa [climb, h.1] using hp⟩
  | m + 1, row, aux, top, rest, h, p, hp => by
    rw [levels] at h
    cases hl : level H row aux with
    | none => rw [hl] at h; simp at h
    | some ra =>
      obtain ⟨r, a⟩ := ra
      rw [hl] at h
      simp only [Option.bind_some] at h
      obtain ⟨s, hs⟩ := level_mem H row aux r a hl p hp
      obtain ⟨q, hq, hmem⟩ := levels_mem m r a top rest h _ hs
      refine ⟨s :: q, by simp [hq], ?_⟩
      rw [climb, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact hmem

end Climb

/-! ## An opening -/

section Opening

variable {α : Type} [DecidableEq α] (H : α → α → α)

/-- A row as it is opened: its place among the leaves, its digest, and the siblings of the first levels of its own path. -/
abbrev Row (α : Type) := Nat × α × List α

/-- The rows at the drawn places, in the order of their places, opened under the nodes `cap` of the tree: each climbs `b` levels by its own
siblings, then all climb `m` levels together by `aux`. `some rest`: accepted, with the siblings `rest` not read. -/
def opened (cap : List α) (b m : Nat) (drawn : List Nat) (rows : List (Row α)) (aux : List α) : Option (List α) :=
  if rows.map (·.1) = drawn.mergeSort ∧ ∀ r ∈ rows, r.2.2.length = b then
    match levels H m (rows.map fun r => (r.1 / 2 ^ b, climb H r.1 r.2.1 r.2.2)) aux with
    | some (top, rest) => if ∀ p ∈ top, cap[p.1]? = some p.2 then some rest else none
    | none => none
  else none

/-- **Rows opened together are rows opened one by one.** In an accepted opening the rows' places are the drawn ones, and every row has a
path of `b + m` siblings to the node of the commitment above it. -/
theorem opened_paths {cap : List α} {b m : Nat} {drawn : List Nat} {rows : List (Row α)} {aux rest : List α}
    (h : opened H cap b m drawn rows aux = some rest) :
    (rows.map (·.1)).Perm drawn ∧
      ∀ r ∈ rows, ∃ q : List α, q.length = b + m ∧ cap[r.1 / 2 ^ (b + m)]? = some (climb H r.1 r.2.1 q) := by
  unfold opened at h
  split at h
  · rename_i hc
    obtain ⟨hplaces, hown⟩ := hc
    refine ⟨hplaces ▸ List.mergeSort_perm _ _, ?_⟩
    split at h
    · rename_i top rest' hl
      split at h
      · rename_i hcap
        intro r hr
        obtain ⟨q, hq, hmem⟩ := levels_mem H m _ aux top rest' hl (r.1 / 2 ^ b, climb H r.1 r.2.1 r.2.2)
          (List.mem_map.mpr ⟨r, hr, rfl⟩)
        refine ⟨r.2.2 ++ q, by simp [hown r hr, hq], ?_⟩
        have := hcap _ hmem
        rw [climb_append, hown r hr, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        exact this
      · simp at h
    · simp at h
  · simp at h

end Opening

/-! ## A tree's own opening -/

section Tree

variable {α : Type} (H : α → α → α)

/-- The place beside `i`. -/
def beside (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

/-- The places above a row of places, as `level` makes them. -/
def above : List Nat → List Nat
  | [] => []
  | [i] => [i / 2]
  | i :: j :: rest => if i % 2 = 0 ∧ j = i + 1 then i / 2 :: above rest else i / 2 :: above (j :: rest)

/-- The siblings `level` reads for a row of places, of the nodes `f` of a level. -/
def read (f : Nat → α) : List Nat → List α
  | [] => []
  | [i] => [f (beside i)]
  | i :: j :: rest => if i % 2 = 0 ∧ j = i + 1 then read f rest else f (beside i) :: read f (j :: rest)

/-- The places `m` levels above. -/
def aboveN : Nat → List Nat → List Nat
  | 0, ps => ps
  | m + 1, ps => aboveN m (above ps)

/-- The siblings read in `m` levels from level `l` of the tree whose node at place `i` of level `l` is `node l i`. -/
def readAll (node : Nat → Nat → α) : Nat → Nat → List Nat → List α
  | _, 0, _ => []
  | l, m + 1, ps => read (node l) ps ++ readAll node (l + 1) m (above ps)

/-- The siblings read and the nodes in hand are together twice the nodes above. -/
theorem read_length (f : Nat → α) : ∀ ps : List Nat, (read f ps).length + ps.length = 2 * (above ps).length
  | [] => rfl
  | [_] => rfl
  | i :: j :: rest => by
    rw [read, above]
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc, ite_eq_left hc]
      have := read_length f rest
      simp only [List.length_cons]
      omega
    · rw [ite_eq_right hc, ite_eq_right hc]
      have := read_length f (j :: rest)
      simp only [List.length_cons] at this ⊢
      omega

/-- The first of the places above is above the first place. -/
theorem above_head : ∀ (i : Nat) (rest : List Nat), ∃ tail, above (i :: rest) = i / 2 :: tail
  | i, [] => ⟨[], rfl⟩
  | i, j :: rest => by
    rw [above]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Every place above a row is above one of its places. -/
theorem mem_above : ∀ (ps : List Nat) (u : Nat), u ∈ above ps → ∃ i ∈ ps, u = i / 2
  | [], u, h => by simp [above] at h
  | [i], u, h => by
    simp only [above, List.mem_singleton] at h
    exact ⟨i, List.mem_singleton.mpr rfl, h⟩
  | i :: j :: rest, u, h => by
    rw [above] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, List.mem_cons_self, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := mem_above rest u h
        exact ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, List.mem_cons_self, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := mem_above (j :: rest) u h
        exact ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- Increasing places have increasing places above them: no node is made twice. -/
theorem above_increasing : ∀ ps : List Nat, ps.Pairwise (· < ·) → (above ps).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp [above]
  | i :: j :: rest, h => by
    rw [above]
    rw [List.pairwise_cons] at h
    obtain ⟨hi, hrest⟩ := h
    have hij : i < j := hi j List.mem_cons_self
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc, List.pairwise_cons]
      refine ⟨?_, above_increasing rest (List.pairwise_cons.mp hrest).2⟩
      intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_above rest u hu
      have : j < k := (List.pairwise_cons.mp hrest).1 k hk
      omega
    · rw [ite_eq_right hc, List.pairwise_cons]
      refine ⟨?_, above_increasing (j :: rest) hrest⟩
      intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_above (j :: rest) u hu
      have : j ≤ k := by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hrest).1 k hk)
      omega

/-- The nodes above places are at the places above. -/
theorem aboveN_mem : ∀ (m : Nat) (ps : List Nat) (u : Nat), u ∈ aboveN m ps → ∃ i ∈ ps, u = i / 2 ^ m
  | 0, ps, u, h => ⟨u, h, by simp⟩
  | m + 1, ps, u, h => by
    obtain ⟨k, hk, rfl⟩ := aboveN_mem m (above ps) u h
    obtain ⟨i, hi, rfl⟩ := mem_above ps k hk
    exact ⟨i, hi, by rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]⟩

variable (node : Nat → Nat → α) (hnode : ∀ l i, node (l + 1) i = H (node l (2 * i)) (node l (2 * i + 1)))
include hnode

theorem up_node (l i : Nat) : up H i (node l i) (node l (beside i)) = node (l + 1) (i / 2) := by
  rw [hnode, up, beside]
  by_cases h : i % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    have e : 2 * (i / 2) = i := by omega
    rw [e]
  · rw [ite_eq_right h, ite_eq_right h]
    have e : 2 * (i / 2) + 1 = i := by omega
    have e' : 2 * (i / 2) = i - 1 := by omega
    rw [e, e']

/-- A level of a tree's nodes, by the siblings `read` gives, is the tree's level above. -/
theorem level_tree (l : Nat) : ∀ (ps : List Nat) (more : List α),
    level H (ps.map fun i => (i, node l i)) (read (node l) ps ++ more) = some ((above ps).map fun i => (i, node (l + 1) i), more)
  | [], more => rfl
  | [i], more => by
    simp only [List.map_cons, List.map_nil, read, above, List.cons_append, List.nil_append, level]
    rw [up_node H node hnode]
  | i :: j :: rest, more => by
    simp only [List.map_cons, read, above, level]
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, level_tree l rest more]
      obtain ⟨hi, rfl⟩ := hc
      have e : 2 * (i / 2) = i := by omega
      simp only [Option.map_some, List.map_cons, hnode, e]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, List.cons_append]
      have := level_tree l (j :: rest) more
      simp only [List.map_cons] at this
      simp only [this, Option.map_some, List.map_cons, up_node H node hnode]

/-- `m` levels of a tree's nodes are the tree's nodes `m` levels above. -/
theorem levels_tree : ∀ (m l : Nat) (ps : List Nat) (more : List α),
    levels H m (ps.map fun i => (i, node l i)) (readAll node l m ps ++ more) =
      some ((aboveN m ps).map fun i => (i, node (l + m) i), more)
  | 0, l, ps, more => rfl
  | m + 1, l, ps, more => by
    rw [levels, readAll, List.append_assoc, level_tree H node hnode, Option.bind_some]
    dsimp only
    rw [levels_tree m (l + 1), aboveN]
    have e : l + 1 + m = l + (m + 1) := by omega
    rw [e]

end Tree

/-- **A tree's rows are accepted.** For the tree with the nodes `node l i`, each the hash of the two below it, the rows at any drawn places
below `2^(b + m + c)`, with their own first `b` siblings and the siblings `readAll` gives for the `m` levels after, are accepted under the
tree's nodes of level `b + m`, and every sibling is read. -/
theorem opened_tree {α : Type} [DecidableEq α] (H : α → α → α) (node : Nat → Nat → α)
    (hnode : ∀ l i, node (l + 1) i = H (node l (2 * i)) (node l (2 * i + 1))) (b m c : Nat) (drawn : List Nat)
    (hdrawn : ∀ i ∈ drawn, i < 2 ^ (b + m + c)) :
    let own (i : Nat) : List α := (List.range b).map fun l => node l (beside (i / 2 ^ l))
    let places := drawn.mergeSort
    opened H ((List.range (2 ^ c)).map (node (b + m))) b m drawn (places.map fun i => (i, node 0 i, own i))
      (readAll node b m (places.map (· / 2 ^ b))) = some [] := by
  intro own places
  have hclimb : ∀ (n l i : Nat), climb H i (node l i) ((List.range' l n).map fun l' => node l' (beside (i * 2 ^ l / 2 ^ l'))) = node (l + n) (i / 2 ^ n) := by
    intro n
    induction n with
    | zero => intro l i; simp [climb]
    | succ n ih =>
      intro l i
      rw [List.range'_succ, List.map_cons, climb]
      have e0 : i * 2 ^ l / 2 ^ l = i := Nat.mul_div_cancel _ (Nat.two_pow_pos l)
      rw [e0, up_node H node hnode]
      have key : ∀ l', l' ∈ List.range' (l + 1) n → i * 2 ^ l / 2 ^ l' = i / 2 * 2 ^ (l + 1) / 2 ^ l' := by
        intro l' hl'
        have hl : l + 1 ≤ l' := (List.mem_range'_1.mp hl').1
        obtain ⟨d, rfl⟩ : ∃ d, l' = l + 1 + d := ⟨l' - (l + 1), by omega⟩
        rw [Nat.pow_add (m := l + 1), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
          Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      rw [List.map_congr_left (g := fun l' => node l' (beside (i / 2 * 2 ^ (l + 1) / 2 ^ l'))) (fun l' hl' => by rw [key l' hl']),
        ih (l + 1) (i / 2)]
      have e1 : l + 1 + n = l + (n + 1) := by omega
      rw [e1, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hown : ∀ i, climb H i (node 0 i) (own i) = node b (i / 2 ^ b) := by
    intro i
    have := hclimb b 0 i
    simpa [own, List.range_eq_range'] using this
  unfold opened
  have hrows : (places.map fun i => ((i, node 0 i, own i) : Row α)).map (·.1) = drawn.mergeSort := by
    simp [places, List.map_map, Function.comp_def]
  have hlen : ∀ r ∈ places.map (fun i => ((i, node 0 i, own i) : Row α)), r.2.2.length = b := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp [own]
  rw [ite_eq_left ⟨hrows, hlen⟩]
  have hmap : (places.map fun i => ((i, node 0 i, own i) : Row α)).map (fun r => (r.1 / 2 ^ b, climb H r.1 r.2.1 r.2.2)) =
      (places.map (· / 2 ^ b)).map fun i => (i, node b i) := by
    simp only [List.map_map, Function.comp_def, hown]
  have hlev := levels_tree H node hnode m b (places.map (· / 2 ^ b)) []
  rw [List.append_nil] at hlev
  rw [hmap, hlev]
  simp only
  rw [ite_eq_left]
  intro p hp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  obtain ⟨k, hk, rfl⟩ := aboveN_mem m _ u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hlt : i < 2 ^ (b + m + c) := hdrawn i ((List.mergeSort_perm drawn _).mem_iff.mp hi)
  have hplace : i / 2 ^ b / 2 ^ m < 2 ^ c := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hlt)
  simp [hplace]

#assert_std_axioms climb_append level_mem levels_mem opened_paths read_length above_increasing level_tree levels_tree opened_tree

end Dsig.LastProof.Multiproof
