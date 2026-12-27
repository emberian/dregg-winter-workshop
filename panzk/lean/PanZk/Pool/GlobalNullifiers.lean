-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SortedGapNft
import PanZk.Pool.RoutedNullifiers
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Global dynamic-depth sorted-gap nullifier tree

Design and formal model for the single global sorted-gap Merkle tree
(`PanZk.Zkvm.SortedGapNft`) that is to replace the power-of-two epoch ladder in
`shielded_amm`, `claim_run::shielded`, and `note_out` (Landing 2; on `main` after
Landing 1 alone those paths still use the `LEVELS = 8` ladder):

* The validator's state (`VState`) is three fields: `(depth, root, next)`, initialized to
  `(startDepth, genesisRoot startDepth, 1)`.
* Every spend inserts its nullifiers sequentially in deterministic batch order (`stepInsertOne`,
  `stepBatch`): proving a nullifier lies strictly inside a live gap `(lo, hi)` simultaneously
  proves it was never spent and records it via `SortedGapNft.verifyBatchInsert`.
* When `next = 2^depth` and `depth < maxDepth`, the tree doubles in place in `O(1)` via one
  internal hash `root' = HNode root (emptyRoot depth)` and `depth' = depth + 1` (`stepGrow`,
  `growTree_preserves_honest`), without changing the account's verifying key.
* Quiet periods require zero epoch rollovers and zero catchup work.
* Note age never appears: every spend opens and updates the same global root, and `depth` depends
  only on the account's total spend count.
* A frozen-vault exit (`frozenAccepts`, to be wired into `dsig_solana_wire::note_out` in Landing 2)
  checks one interval opening per nullifier against `(depth, root)` — the exact same gap opening
  check, with `depth` siblings at day 1 and at year 100.

Main results:

* `growTree_preserves_honest`: doubling `t : MTree d` into `.node t (emptyTree d)` preserves
  `PartitionsDomain`, `TailEmpty`, and matches `HNode (t.root) (emptyRoot d)`.
* `stepInsertOne_sound_or_collision`, `stepBatch_sound_or_collision`, `trace_sound_or_collision`:
  from genesis, along any sequence of spends (single or batched, across any number of depth
  doublings), computes an honest ghost tree satisfying `Inv` (hence `hist.Nodup`: no nullifier
  is spent twice) or a concrete `MerkleCollision`.
* `stepInsertOne_complete`, `stepBatch_complete`: every fresh `Nodup` list of nullifiers in
  `(0, MAX)` has concrete witnesses accepted by `stepBatch` reaching an honest post-state `G'`
  (including multiple spends landing in the same pre-state gap and crossing depth doublings)
  while `next + nfs.length ≤ 2^maxDepth`, regardless of network age.
* `frozen_accepts_fresh_or_collision`, `frozen_complete`: frozen-vault openings reject spent
  nullifiers (or compute a `MerkleCollision`) and accept every unspent nullifier with `depth`
  siblings.
* `note_tree_capacity_fits_depth24`, `consolidate_capacity_fits_depth28`,
  `mixed_spend_capacity_fits_depth28`: under the note-tree leaf-budget premises (`3a + c ≤ 4^12`
  for `a` standard 2-nullifier/3+-note spends and `c` 8-nullifier/1-note consolidations),
  total nullifier slots stay strictly below `2^28 < 2^40`.
* Teeth (`#tooth`) and positive counterpart: growing with the wrong right subtree breaks
  `TailEmpty` (`tooth_grow_wrong_right_half`), spending the same nullifier twice in one batch is
  refused (`tooth_duplicate_in_same_batch_rejected`), two distinct nullifiers `[10, 11]` in the
  same genesis gap crossing a depth doubling are accepted (`good_two_spends_in_same_gap_accepted`),
  and a frozen opening of a spent nullifier is refused (`tooth_frozen_spent_refused`).
-/

namespace PanZk.Pool.GlobalNullifiers

open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.RoutedNullifiers
  (emptyTree genesisTree emptyTree_get genesisTree_get_zero genesisTree_get_pos
   Opening treeSiblings treeSiblings_length eval_treeSiblings pow_two_pos mtree_get_mem_active
   oneTree honest_oneTree)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Dynamic depth doubling -/

/-- Root of an empty subtree of height `d` (all leaves `GapLeaf.empty`). -/
def emptyRoot {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) :
    Nat → Digest
  | 0 => HLeaf GapLeaf.empty
  | d + 1 => HNode (emptyRoot HLeaf HNode d) (emptyRoot HLeaf HNode d)

theorem emptyTree_root {Digest : Type} (HLeaf : GapLeaf → Digest)
    (HNode : Digest → Digest → Digest) :
    ∀ d : Nat, (emptyTree d).root HLeaf HNode = emptyRoot HLeaf HNode d
  | 0 => rfl
  | d + 1 => by simp [emptyTree, MTree.root, emptyRoot, emptyTree_root HLeaf HNode d]

/-- Double a depth-`d` tree's capacity by placing an empty depth-`d` subtree on its right. -/
def growTree {d : Nat} (t : MTree d) : MTree (d + 1) :=
  .node t (emptyTree d)

theorem growTree_root {Digest : Type} (HLeaf : GapLeaf → Digest)
    (HNode : Digest → Digest → Digest) {d : Nat} (t : MTree d) :
    (growTree t).root HLeaf HNode = HNode (t.root HLeaf HNode) (emptyRoot HLeaf HNode d) := by
  simp [growTree, MTree.root, emptyTree_root]

theorem growTree_get_lt {d : Nat} (t : MTree d) {i : Nat} (hi : i < 2 ^ d) :
    (growTree t).get i = t.get i := by
  have hdiv : i / 2 ^ d = 0 := Nat.div_eq_of_lt hi
  have hmod : i % 2 ^ d = i := Nat.mod_eq_of_lt hi
  simp [growTree, MTree.get, hdiv, hmod]

theorem growTree_get_ge {d : Nat} (t : MTree d) {i : Nat}
    (h1 : 2 ^ d ≤ i) (h2 : i < 2 ^ (d + 1)) :
    (growTree t).get i = GapLeaf.empty := by
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
  have hpos := pow_two_pos d
  have hq1 : 1 ≤ i / 2 ^ d := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
  have hq2 : i / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hq : i / 2 ^ d = 1 := by omega
  simp [growTree, MTree.get, hq, emptyTree_get]

theorem growTree_activeLeaves {d : Nat} (t : MTree d) {n : Nat} (hn : n ≤ 2 ^ d) :
    (growTree t).activeLeaves n = t.activeLeaves n := by
  simp only [MTree.activeLeaves]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact growTree_get_lt t (by omega)

theorem growTree_tailEmpty {d : Nat} (t : MTree d) {n : Nat}
    (_hn : n ≤ 2 ^ d) (htail : TailEmpty t n) :
    TailEmpty (growTree t) n := by
  intro i hi1 hi2
  by_cases hlt : i < 2 ^ d
  · rw [growTree_get_lt t hlt]
    exact htail i hi1 hlt
  · exact growTree_get_ge t (by omega) hi2

/-- Doubling a partial sorted-gap tree preserves `PartitionsDomain` and `TailEmpty`. -/
theorem growTree_preserves_honest {MAX d : Nat} {t : MTree d} {S : List Nat} {next : Nat}
    (hn : next ≤ 2 ^ d)
    (hpart : PartitionsDomain MAX (t.activeLeaves next) S)
    (htail : TailEmpty t next) :
    next ≤ 2 ^ (d + 1) ∧
      PartitionsDomain MAX ((growTree t).activeLeaves next) S ∧
      TailEmpty (growTree t) next := by
  have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  refine ⟨Nat.le_trans hn hle, ?_, growTree_tailEmpty t hn htail⟩
  rwa [growTree_activeLeaves t hn]

/-! ## 2. Validator state, ghost state, and invariant -/

/-- What a validator holds: three words (`depth`, `root`, `next`), constant size forever. -/
structure VState (Digest : Type) where
  depth : Nat
  root : Digest
  next : Nat
  deriving DecidableEq, Repr

/-- Ghost state with the full depth-`depth` Merkle tree behind `root`. -/
structure GState where
  depth : Nat
  tree : MTree depth
  next : Nat

/-- A single-nullifier insertion witness. -/
structure InsertWitness (Digest : Type) where
  nf : Nat
  postRoot : Digest
  postNext : Nat
  runs : List (RunProof Digest)
  deriving Repr

section Validator

variable {Digest : Type} [DecidableEq Digest]
  (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
  (MAX : Nat)

/-- Forget the ghost tree to obtain the validator's state. -/
def GState.toV (G : GState) : VState Digest :=
  ⟨G.depth, G.tree.root HLeaf HNode, G.next⟩

/-- Genesis validator state at `startDepth`. -/
def genesisState (startDepth : Nat) : VState Digest :=
  ⟨startDepth, (genesisTree MAX startDepth).root HLeaf HNode, 1⟩

/-- Genesis ghost state at `startDepth`. -/
def genesisG (startDepth : Nat) : GState :=
  ⟨startDepth, genesisTree MAX startDepth, 1⟩

theorem genesisG_toV (startDepth : Nat) :
    (genesisG MAX startDepth).toV HLeaf HNode = genesisState HLeaf HNode MAX startDepth := rfl

/-- The ghost invariant: `G.tree` is an honest partial sorted-gap tree for `hist`, with
`G.next = 1 + hist.length`, `startDepth ≤ G.depth ≤ maxDepth`, and no duplicate nullifiers. -/
structure Inv (startDepth maxDepth : Nat) (hist : List Nat) (G : GState) : Prop where
  startLe : startDepth ≤ G.depth
  depthLe : G.depth ≤ maxDepth
  nextPos : 1 ≤ G.next
  nextBound : G.next ≤ 2 ^ G.depth
  nextCount : G.next = 1 + hist.length
  fresh : hist.Nodup
  part : PartitionsDomain MAX (G.tree.activeLeaves G.next) hist
  tail : TailEmpty G.tree G.next

theorem inv_genesis {startDepth maxDepth : Nat} (hM : 0 < MAX) (hle : startDepth ≤ maxDepth) :
    Inv MAX startDepth maxDepth [] (genesisG MAX startDepth) := by
  refine ⟨Nat.le_refl _, hle, Nat.le_refl _, Nat.one_le_two_pow, rfl, List.nodup_nil, ?_, ?_⟩
  · simp only [genesisG]
    have : (genesisTree MAX startDepth).activeLeaves 1 = [⟨0, MAX⟩] := by
      simp [MTree.activeLeaves, genesisTree_get_zero]
    rw [this]
    exact genesis_partitions_domain hM
  · intro i h1 h2
    simp only [genesisG] at h1 h2 ⊢
    exact genesisTree_get_pos MAX startDepth i (by omega) h2

/-! ## 3. Transitions: automatic growth, single insert, and sequential batch insert -/

/-- Double capacity in place when `S.next = 2^S.depth` and `S.depth < maxDepth`. -/
def stepGrow (maxDepth : Nat) (S : VState Digest) : Option (VState Digest) :=
  if S.next == 2 ^ S.depth && decide (S.depth < maxDepth) then
    some ⟨S.depth + 1, HNode S.root (emptyRoot HLeaf HNode S.depth), S.next⟩
  else none

/-- Ghost counterpart of `stepGrow`. -/
def growG (G : GState) : GState :=
  ⟨G.depth + 1, growTree G.tree, G.next⟩

theorem growG_toV (G : GState) :
    (growG G).toV HLeaf HNode =
      ⟨G.depth + 1, HNode (G.tree.root HLeaf HNode) (emptyRoot HLeaf HNode G.depth), G.next⟩ := by
  simp [growG, GState.toV, growTree_root]

theorem inv_grow {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G) (hlt : G.depth < maxDepth) :
    Inv MAX startDepth maxDepth hist (growG G) := by
  obtain ⟨hbd, hpart, htail⟩ := growTree_preserves_honest hinv.nextBound hinv.part hinv.tail
  exact ⟨Nat.le_trans hinv.startLe (Nat.le_succ _), by simp only [growG]; omega, hinv.nextPos, hbd,
    hinv.nextCount, hinv.fresh, hpart, htail⟩

/-- Insert one nullifier into the global tree, automatically doubling depth first if full. -/
def stepInsertOne (maxDepth : Nat) (S : VState Digest) (w : InsertWitness Digest) :
    Option (VState Digest) :=
  let S₁? :=
    if S.next == 2 ^ S.depth then stepGrow HLeaf HNode maxDepth S else some S
  match S₁? with
  | none => none
  | some S₁ =>
    if verifyBatchInsert HLeaf HNode MAX S₁.depth S₁.root w.postRoot S₁.next w.postNext
        [w.nf] w.runs then
      some ⟨S₁.depth, w.postRoot, w.postNext⟩
    else none

/-- Insert a batch of nullifiers sequentially in deterministic batch order. Any failed step
refuses the whole batch (`none`). -/
def stepBatch (maxDepth : Nat) :
    VState Digest → List (InsertWitness Digest) → Option (VState Digest)
  | S, [] => some S
  | S, w :: ws =>
    match stepInsertOne HLeaf HNode MAX maxDepth S w with
    | none => none
    | some S' => stepBatch maxDepth S' ws

/-- Frozen-vault non-membership check (`dsig_solana_wire::note_out`): one gap opening against
`(S.depth, S.root)`. -/
def frozenAccepts (S : VState Digest) (nf : Nat) (o : Opening Digest) : Bool :=
  o.check HLeaf HNode S.depth S.root nf

/-! ## 4. Constructive soundness and non-repetition -/

/-- Helper: extract the `ValidFreshBatch` / `MerkleCollision` step once capacity is available. -/
private def insertReady_sound_or_collision {startDepth maxDepth : Nat} {hist : List Nat}
    {G : GState} (hinv : Inv MAX startDepth maxDepth hist G) (w : InsertWitness Digest)
    (hver : verifyBatchInsert HLeaf HNode MAX G.depth (G.tree.root HLeaf HNode) w.postRoot
      G.next w.postNext [w.nf] w.runs = true) :
    PSum {G' : GState // Inv MAX startDepth maxDepth (hist ++ [w.nf]) G' ∧
        G'.toV HLeaf HNode = ⟨G.depth, w.postRoot, w.postNext⟩}
      (MerkleCollision HLeaf HNode) :=
  match batch_insert_sound_or_collision HLeaf HNode MAX G.depth G.tree hist G.next w.postNext
      w.postRoot [w.nf] w.runs hinv.nextBound hinv.part hinv.tail hver with
  | .inr col => .inr col
  | .inl v =>
    have hnextEq : w.postNext = G.next + 1 := by
      unfold verifyBatchInsert at hver
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_singleton] at hver
      exact hver.1.1.2
    have hfreshNf : w.nf ∉ hist := (v.freshAndBounded w.nf List.mem_cons_self).2.2
    have hnodup : (hist ++ [w.nf]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hinv.fresh, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hfreshNf ha
    have hnextPos : 1 ≤ w.postNext := by rw [hnextEq]; omega
    .inl ⟨⟨G.depth, v.postTree, w.postNext⟩,
      ⟨hinv.startLe, hinv.depthLe, hnextPos, v.postBound,
        by simp only [List.length_append, List.length_singleton, hnextEq, hinv.nextCount]; omega,
        hnodup, v.postPartition, v.postTailEmpty⟩,
      by simp [GState.toV, v.postRootEq]⟩

/-- **Single-nullifier soundness.** If `stepInsertOne` accepts `w` at `G.toV`, this computes an
honest ghost state for `hist ++ [w.nf]` (possibly one level deeper if the tree was full) whose
validator projection is `S'`, or a concrete `MerkleCollision`. -/
def stepInsertOne_sound_or_collision {startDepth maxDepth : Nat} {hist : List Nat}
    {G : GState} (hinv : Inv MAX startDepth maxDepth hist G) (w : InsertWitness Digest)
    {S' : VState Digest}
    (hstep : stepInsertOne HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) w = some S') :
    PSum {G' : GState // Inv MAX startDepth maxDepth (hist ++ [w.nf]) G' ∧ G'.toV HLeaf HNode = S'}
      (MerkleCollision HLeaf HNode) := by
  unfold stepInsertOne at hstep
  by_cases hfull : G.next = 2 ^ G.depth
  · have hb : (G.toV HLeaf HNode).next == 2 ^ (G.toV HLeaf HNode).depth := by
      simp [GState.toV, hfull]
    simp only [hb, ↓reduceIte, stepGrow] at hstep
    by_cases hlt : G.depth < maxDepth
    · have hltb : decide ((G.toV HLeaf HNode).depth < maxDepth) = true := by
        simp [GState.toV, hlt]
      simp only [hltb, Bool.and_self, ↓reduceIte] at hstep
      split at hstep
      · next hver =>
        cases hstep
        simp only [GState.toV] at hver
        have hinv1 := inv_grow MAX hinv hlt
        have hroot1 : (growG G).tree.root HLeaf HNode =
            HNode (G.tree.root HLeaf HNode) (emptyRoot HLeaf HNode G.depth) := by
          simp [growG, growTree_root]
        rw [← hroot1] at hver
        exact insertReady_sound_or_collision HLeaf HNode MAX hinv1 w hver
      · cases hstep
    · have hltb : decide ((G.toV HLeaf HNode).depth < maxDepth) = false := by
        simp [GState.toV, hlt]
      simp [hltb] at hstep
  · have hb : ((G.toV HLeaf HNode).next == 2 ^ (G.toV HLeaf HNode).depth) = false := by
      simp [GState.toV, hfull]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
    split at hstep
    · next hver =>
      cases hstep
      exact insertReady_sound_or_collision HLeaf HNode MAX hinv w hver
    · cases hstep

/-- **Double-spend yields a computed collision.** If `stepInsertOne` accepts a nullifier already
in `hist`, this computes a concrete `MerkleCollision`. -/
def stepInsertOne_unique_spend {startDepth maxDepth : Nat} {hist : List Nat}
    {G : GState} (hinv : Inv MAX startDepth maxDepth hist G) (w : InsertWitness Digest)
    {S' : VState Digest}
    (hstep : stepInsertOne HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) w = some S')
    (hprev : w.nf ∈ hist) : MerkleCollision HLeaf HNode :=
  match stepInsertOne_sound_or_collision HLeaf HNode MAX hinv w hstep with
  | .inr col => col
  | .inl ⟨_, hinv', _⟩ => False.elim (by
      have h := hinv'.fresh
      rw [List.nodup_append] at h
      exact h.2.2 w.nf hprev w.nf List.mem_cons_self rfl)

/-- **Sequential batch soundness.** Inserting a list of witnesses `ws` in batch order preserves
`Inv` over `hist ++ ws.map InsertWitness.nf` (rejecting both cross-batch and intra-batch
duplicates, and handling same-gap spends sequentially), or computes a `MerkleCollision`. -/
def stepBatch_sound_or_collision {startDepth maxDepth : Nat} :
    ∀ (ws : List (InsertWitness Digest)) {hist : List Nat} {G : GState},
      Inv MAX startDepth maxDepth hist G → {S' : VState Digest} →
      stepBatch HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) ws = some S' →
      PSum {G' : GState // Inv MAX startDepth maxDepth (hist ++ ws.map InsertWitness.nf) G' ∧
          G'.toV HLeaf HNode = S'}
        (MerkleCollision HLeaf HNode)
  | [], hist, G, hinv, S', hstep => by
    simp only [stepBatch, Option.some.injEq] at hstep
    subst hstep
    exact .inl ⟨G, by simpa using hinv, rfl⟩
  | w :: ws, hist, G, hinv, S', hstep => by
    unfold stepBatch at hstep
    cases h1 : stepInsertOne HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) w with
    | none => simp [h1] at hstep
    | some S1 =>
      simp only [h1] at hstep
      match stepInsertOne_sound_or_collision HLeaf HNode MAX hinv w h1 with
      | .inr col => exact .inr col
      | .inl ⟨G1, hinv1, hG1⟩ =>
        rw [← hG1] at hstep
        match stepBatch_sound_or_collision ws hinv1 hstep with
        | .inr col => exact .inr col
        | .inl ⟨G2, hinv2, hG2⟩ =>
          refine .inl ⟨G2, ?_, hG2⟩
          simpa [List.append_assoc] using hinv2

/-- **Trace of batches from genesis.** A refused batch leaves state and history unchanged; an
accepted batch appends its nullifiers in order. -/
def stepBatchTrace (maxDepth : Nat) (st : VState Digest × List Nat)
    (ws : List (InsertWitness Digest)) : VState Digest × List Nat :=
  match stepBatch HLeaf HNode MAX maxDepth st.1 ws with
  | some S' => (S', st.2 ++ ws.map InsertWitness.nf)
  | none => st

def runTrace (startDepth maxDepth : Nat) (batches : List (List (InsertWitness Digest))) :
    VState Digest × List Nat :=
  batches.foldl (stepBatchTrace HLeaf HNode MAX maxDepth)
    (genesisState HLeaf HNode MAX startDepth, [])

private def traceAux {startDepth maxDepth : Nat} :
    ∀ (batches : List (List (InsertWitness Digest)))
      (st : VState Digest × List Nat) (G : GState),
      Inv MAX startDepth maxDepth st.2 G → G.toV HLeaf HNode = st.1 →
      PSum {G' : GState // Inv MAX startDepth maxDepth
          (batches.foldl (stepBatchTrace HLeaf HNode MAX maxDepth) st).2 G' ∧
          G'.toV HLeaf HNode =
          (batches.foldl (stepBatchTrace HLeaf HNode MAX maxDepth) st).1}
        (MerkleCollision HLeaf HNode)
  | [], _, G, hinv, hG => .inl ⟨G, hinv, hG⟩
  | ws :: rest, st, G, hinv, hG => by
    rw [List.foldl_cons]
    cases hb : stepBatch HLeaf HNode MAX maxDepth st.1 ws with
    | none =>
      have e : stepBatchTrace HLeaf HNode MAX maxDepth st ws = st := by simp [stepBatchTrace, hb]
      rw [e]
      exact traceAux rest st G hinv hG
    | some S' =>
      have e : stepBatchTrace HLeaf HNode MAX maxDepth st ws =
          (S', st.2 ++ ws.map InsertWitness.nf) := by simp [stepBatchTrace, hb]
      rw [e]
      match stepBatch_sound_or_collision HLeaf HNode MAX ws hinv (hG.symm ▸ hb) with
      | .inr col => exact .inr col
      | .inl ⟨G', hinv', hG'⟩ => exact traceAux rest (S', st.2 ++ ws.map InsertWitness.nf) G' hinv' hG'

/-- **Whole-lifetime trace soundness.** From genesis, across any sequence of batches and any
number of automatic depth doublings, the accepted nullifier history has no repeats (or we compute
a `MerkleCollision`). -/
def trace_sound_or_collision {startDepth maxDepth : Nat} (hM : 0 < MAX)
    (hle : startDepth ≤ maxDepth) (batches : List (List (InsertWitness Digest))) :
    PSum {G : GState // Inv MAX startDepth maxDepth
        (runTrace HLeaf HNode MAX startDepth maxDepth batches).2 G ∧
        G.toV HLeaf HNode = (runTrace HLeaf HNode MAX startDepth maxDepth batches).1}
      (MerkleCollision HLeaf HNode) :=
  traceAux HLeaf HNode MAX batches (genesisState HLeaf HNode MAX startDepth, [])
    (genesisG MAX startDepth) (inv_genesis MAX hM hle) (genesisG_toV HLeaf HNode MAX startDepth)

/-- Corollary: no nullifier is spent twice along any trace from genesis without a computed
`MerkleCollision`. -/
def trace_unique_spends {startDepth maxDepth : Nat} (hM : 0 < MAX)
    (hle : startDepth ≤ maxDepth) (batches : List (List (InsertWitness Digest))) :
    PSum (runTrace HLeaf HNode MAX startDepth maxDepth batches).2.Nodup
      (MerkleCollision HLeaf HNode) :=
  match trace_sound_or_collision HLeaf HNode MAX hM hle batches with
  | .inl ⟨_, hinv, _⟩ => .inl hinv.fresh
  | .inr col => .inr col

/-! ## 5. Frozen-vault exit soundness and completeness -/

/-- **Frozen-vault exit soundness.** If `frozenAccepts` accepts an opening of `nf` against a
settled state `G.toV` and `nf` was already spent (`nf ∈ hist`), this computes a concrete
`MerkleCollision`. -/
def frozen_accepts_fresh_or_collision {startDepth maxDepth : Nat} {hist : List Nat}
    {G : GState} (hinv : Inv MAX startDepth maxDepth hist G) {nf : Nat} {o : Opening Digest}
    (hacc : frozenAccepts HLeaf HNode (G.toV HLeaf HNode) nf o = true)
    (hspent : nf ∈ hist) : MerkleCollision HLeaf HNode := by
  simp only [frozenAccepts, Opening.check, GState.toV, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hacc
  obtain ⟨⟨⟨⟨hidx, hlen⟩, hlo⟩, hhi⟩, hpath⟩ := hacc
  have hidxLt : o.idx < 2 ^ G.depth := of_decide_eq_true hidx
  match merkle_path_update_sound_or_collision HLeaf HNode G.tree o.idx o.leaf o.sibs hlen hpath with
  | .inr col => exact col
  | .inl ok =>
    exact False.elim (by
      by_cases hn : o.idx < G.next
      · have hmem : o.leaf ∈ G.tree.activeLeaves G.next :=
          ok.leafEq ▸ mtree_get_mem_active G.tree hn
        exact spent_not_in_any_gap hinv.part hmem hlo hhi hspent
      · have he := hinv.tail o.idx (by omega) hidxLt
        rw [ok.leafEq] at he
        rw [he] at hlo hhi
        simp only [GapLeaf.empty] at hlo hhi
        omega)

/-- **Frozen-vault exit completeness.** Every unspent nullifier `0 < nf < MAX` has an accepted
opening with exactly `G.depth` siblings — regardless of note age or network age. -/
theorem frozen_complete {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G) {nf : Nat}
    (h0 : 0 < nf) (hM : nf < MAX) (hfresh : nf ∉ hist) :
    ∃ o : Opening Digest, o.sibs.length = G.depth ∧
      frozenAccepts HLeaf HNode (G.toV HLeaf HNode) nf o = true := by
  rcases hinv.part.coversDomain nf h0 hM with hs | ⟨g, hg, hlo, hhi⟩
  · exact absurd hs hfresh
  · simp only [MTree.activeLeaves, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    have hbd := hinv.nextBound
    refine ⟨⟨i, G.tree.get i, treeSiblings HLeaf HNode G.tree i⟩,
      treeSiblings_length HLeaf HNode G.tree i, ?_⟩
    simp only [frozenAccepts, Opening.check, GState.toV, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨decide_eq_true (Nat.lt_of_lt_of_le hi hbd), treeSiblings_length HLeaf HNode G.tree i⟩,
      decide_eq_true hlo⟩, decide_eq_true hhi⟩, eval_treeSiblings HLeaf HNode G.tree i⟩

/-! ## 6. Live insertion completeness (single and batched, across depth doublings) -/

/-- A collision-free symbolic hash: leaves and nodes are tagged constructors of a free tree type,
so `MerkleCollision` is uninhabited and roots uniquely determine trees. Used both to lift honest
single-step completeness to post-state `Inv` for arbitrary hashes and for concrete refusal teeth. -/
inductive FreeHash where
  | leaf (g : GapLeaf)
  | node (l r : FreeHash)
  deriving DecidableEq

theorem freeHash_no_collision (col : MerkleCollision FreeHash.leaf FreeHash.node) : False := by
  cases col with
  | leafCollision _ _ hne heq => exact hne (FreeHash.leaf.inj heq)
  | nodeCollision _ _ _ _ hne heq =>
    have ⟨h1, h2⟩ := FreeHash.node.inj heq
    exact hne (by simp [h1, h2])

private theorem freeHash_root_inj : ∀ {d : Nat} {t₁ t₂ : MTree d},
    t₁.root FreeHash.leaf FreeHash.node = t₂.root FreeHash.leaf FreeHash.node → t₁ = t₂
  | 0, .leaf _, .leaf _, h => by cases h; rfl
  | _ + 1, .node _ _, .node _ _, h => by
    simp only [MTree.root] at h
    have ⟨hl, hr⟩ := FreeHash.node.inj h
    rw [freeHash_root_inj hl, freeHash_root_inj hr]

private theorem eval_treeSiblings_set : ∀ {d : Nat} (t : MTree d) (idx : Nat) (g' : GapLeaf),
    merkleEvalPath HNode d idx (HLeaf g') (treeSiblings HLeaf HNode t idx) =
      (t.set idx g').root HLeaf HNode
  | 0, .leaf _, _, _ => rfl
  | d + 1, .node l r, idx, g' => by
    by_cases hb : idx / 2 ^ d % 2 = 1
    · simp [treeSiblings, MTree.set, merkleEvalPath, MTree.root, hb, eval_treeSiblings_set]
    · simp [treeSiblings, MTree.set, merkleEvalPath, MTree.root, hb, eval_treeSiblings_set]

private theorem verifyInsertReady_witness {d : Nat} {t : MTree d} {next nf : Nat}
    {idx : Nat} {g : GapLeaf}
    (hidx : idx < next) (hnext : next < 2 ^ d)
    (hget : t.get idx = g) (hgMax : g.hi ≤ MAX) (hlo : g.lo < nf) (hhi : nf < g.hi)
    (htail : TailEmpty t next) :
    let tPost := (t.set idx ⟨g.lo, nf⟩).set next ⟨nf, g.hi⟩
    let s1 := treeSiblings HLeaf HNode t idx
    let s2 := treeSiblings HLeaf HNode (t.set idx ⟨g.lo, nf⟩) next
    let w : InsertWitness Digest := ⟨nf, tPost.root HLeaf HNode, next + 1, [⟨idx, g, [nf], s1, [s2]⟩]⟩
    verifyBatchInsert HLeaf HNode MAX d (t.root HLeaf HNode) w.postRoot next w.postNext
      [w.nf] w.runs = true := by
  intro tPost s1 s2 w
  let tMid := t.set idx ⟨g.lo, nf⟩
  have h1 : merkleEvalPath HNode d idx (HLeaf g) s1 = t.root HLeaf HNode := by
    rw [← hget]; exact eval_treeSiblings HLeaf HNode t idx
  have hmid : merkleEvalPath HNode d idx (HLeaf ⟨g.lo, nf⟩) s1 = tMid.root HLeaf HNode :=
    eval_treeSiblings_set HLeaf HNode t idx ⟨g.lo, nf⟩
  have hmidEmpty : tMid.get next = GapLeaf.empty := by
    have hne : idx ≠ next := by omega
    have hgetMid := mtree_get_set_ne t (⟨g.lo, nf⟩ : GapLeaf) (by omega) hnext hne
    rw [hgetMid]
    exact htail next (Nat.le_refl _) hnext
  have h2 : merkleEvalPath HNode d next (HLeaf GapLeaf.empty) s2 = tMid.root HLeaf HNode := by
    rw [← hmidEmpty]; exact eval_treeSiblings HLeaf HNode tMid next
  have hpost : merkleEvalPath HNode d next (HLeaf ⟨nf, g.hi⟩) s2 = tPost.root HLeaf HNode :=
    eval_treeSiblings_set HLeaf HNode tMid next ⟨nf, g.hi⟩
  have hlen1 : s1.length = d := treeSiblings_length HLeaf HNode t idx
  have hlen2 : s2.length = d := treeSiblings_length HLeaf HNode tMid next
  simp only [w, verifyBatchInsert, verifyRunsAux, verifyTailAppends, splitGapTail,
    checkChainStrict, List.isEmpty_cons, Bool.not_false, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_singleton, hidx, hgMax, hlo, hhi,
    hlen1, hlen2, h1, hmid, h2, hpost, Nat.zero_le, hnext, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]
  have hbd : next + 1 ≤ 2 ^ d := by omega
  simp [hbd]

private theorem verifyInsertReady_exists {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G)
    (hnext : G.next < 2 ^ G.depth) {nf : Nat}
    (h0 : 0 < nf) (hM : nf < MAX) (hfresh : nf ∉ hist) :
    ∃ (w : InsertWitness Digest) (G' : GState),
      w.nf = nf ∧
      Inv MAX startDepth maxDepth (hist ++ [nf]) G' ∧
      G'.toV HLeaf HNode = ⟨G.depth, w.postRoot, w.postNext⟩ ∧
      verifyBatchInsert HLeaf HNode MAX G.depth (G.tree.root HLeaf HNode) w.postRoot G.next
        w.postNext [w.nf] w.runs = true := by
  rcases hinv.part.coversDomain nf h0 hM with hs | ⟨g, hg, hlo, hhi⟩
  · exact absurd hs hfresh
  · have hgMax : g.hi ≤ MAX := (hinv.part.validBounds g hg).2
    simp only [MTree.activeLeaves, List.mem_map, List.mem_range] at hg
    obtain ⟨idx, hidx, hget⟩ := hg
    let tPost := (G.tree.set idx ⟨g.lo, nf⟩).set G.next ⟨nf, g.hi⟩
    let s1 := treeSiblings HLeaf HNode G.tree idx
    let s2 := treeSiblings HLeaf HNode (G.tree.set idx ⟨g.lo, nf⟩) G.next
    let w : InsertWitness Digest :=
      ⟨nf, tPost.root HLeaf HNode, G.next + 1, [⟨idx, g, [nf], s1, [s2]⟩]⟩
    have hver := verifyInsertReady_witness HLeaf HNode MAX hidx hnext hget hgMax hlo hhi hinv.tail
    -- Extract `PartitionsDomain` and `TailEmpty` for `tPost` via `FreeHash` (collision-free).
    have hverFree := verifyInsertReady_witness FreeHash.leaf FreeHash.node MAX
      hidx hnext hget hgMax hlo hhi hinv.tail
    let wFree : InsertWitness FreeHash :=
      ⟨nf, tPost.root FreeHash.leaf FreeHash.node, G.next + 1,
        [⟨idx, g, [nf], treeSiblings FreeHash.leaf FreeHash.node G.tree idx,
          [treeSiblings FreeHash.leaf FreeHash.node (G.tree.set idx ⟨g.lo, nf⟩) G.next]⟩]⟩
    have hinvPost : Inv MAX startDepth maxDepth (hist ++ [nf]) ⟨G.depth, tPost, G.next + 1⟩ := by
      match insertReady_sound_or_collision FreeHash.leaf FreeHash.node MAX hinv wFree hverFree with
      | .inr col => exact False.elim (freeHash_no_collision col)
      | .inl ⟨G', hinv', htoV⟩ =>
        cases G' with
        | mk d' t' n' =>
          simp only [GState.toV, VState.mk.injEq, wFree] at htoV
          obtain ⟨hd', ht', hn'⟩ := htoV
          subst hd'; subst hn'
          have hteq : t' = tPost := freeHash_root_inj ht'
          subst hteq
          exact hinv'
    exact ⟨w, ⟨G.depth, tPost, G.next + 1⟩, rfl, hinvPost, rfl, hver⟩

/-- **Single-nullifier completeness at every age and across depth doublings.** Against any honest
state `G` with `G.next < 2 ^ maxDepth`, any unspent nullifier `0 < nf < MAX` has a concrete witness
accepted by `stepInsertOne` transitioning to an honest post-state `G'` for `hist ++ [nf]`,
regardless of how many epochs or quiet years have passed. -/
theorem stepInsertOne_complete {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G) {nf : Nat}
    (h0 : 0 < nf) (hM : nf < MAX) (hfresh : nf ∉ hist) (hroom : G.next < 2 ^ maxDepth) :
    ∃ (w : InsertWitness Digest) (G' : GState),
      w.nf = nf ∧
      G'.depth = (if G.next = 2 ^ G.depth then G.depth + 1 else G.depth) ∧
      Inv MAX startDepth maxDepth (hist ++ [nf]) G' ∧
      stepInsertOne HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) w = some (G'.toV HLeaf HNode) := by
  by_cases hfull : G.next = 2 ^ G.depth
  · have hlt : G.depth < maxDepth := by
      have hpow : 2 ^ G.depth < 2 ^ maxDepth := hfull ▸ hroom
      exact Nat.lt_of_not_le fun hge =>
        Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge) hpow
    have hinv1 := inv_grow MAX hinv hlt
    have hnext1 : (growG G).next < 2 ^ (growG G).depth := by
      simp only [growG, hfull, Nat.pow_succ]
      have := pow_two_pos G.depth; omega
    obtain ⟨w, G', hnf, hinv', htoV, hver⟩ :=
      verifyInsertReady_exists HLeaf HNode MAX hinv1 hnext1 h0 hM hfresh
    have hdp : G'.depth = G.depth + 1 := by
      have := congrArg VState.depth htoV
      simpa [GState.toV, growG] using this
    refine ⟨w, G', hnf, by simp [hfull, hdp], hinv', ?_⟩
    have hroot1 : (growG G).tree.root HLeaf HNode =
        HNode (G.tree.root HLeaf HNode) (emptyRoot HLeaf HNode G.depth) := by
      simp [growG, growTree_root]
    rw [hroot1] at hver
    simp only [growG] at hver htoV
    rw [hfull] at hver
    simp only [stepInsertOne, stepGrow, GState.toV, hfull, hlt, beq_self_eq_true, decide_true,
      Bool.and_self, ↓reduceIte, hver]
    exact congrArg some htoV.symm
  · have hnext : G.next < 2 ^ G.depth := by have := hinv.nextBound; omega
    obtain ⟨w, G', hnf, hinv', htoV, hver⟩ :=
      verifyInsertReady_exists HLeaf HNode MAX hinv hnext h0 hM hfresh
    have hdp : G'.depth = G.depth := by
      have := congrArg VState.depth htoV
      simpa [GState.toV] using this
    refine ⟨w, G', hnf, by simp [hfull, hdp], hinv', ?_⟩
    have hne : (G.next == 2 ^ G.depth) = false := beq_false_of_ne hfull
    simp only [stepInsertOne, GState.toV, hne, Bool.false_eq_true, ↓reduceIte, hver]
    exact congrArg some htoV.symm

/-- **Batch completeness (including multiple spends in the same pre-state gap and mid-batch depth
doublings).** Any `Nodup` list `nfs` of fresh bounded nullifiers fitting within `2 ^ maxDepth` has
concrete sequential witnesses accepted by `stepBatch`, reaching an honest post-state `G'`. -/
theorem stepBatch_complete {startDepth maxDepth : Nat} :
    ∀ (nfs : List Nat) {hist : List Nat} {G : GState},
      Inv MAX startDepth maxDepth hist G →
      (∀ x ∈ nfs, 0 < x ∧ x < MAX ∧ x ∉ hist) →
      nfs.Nodup →
      G.next + nfs.length ≤ 2 ^ maxDepth →
      ∃ (ws : List (InsertWitness Digest)) (G' : GState),
        ws.map InsertWitness.nf = nfs ∧
        Inv MAX startDepth maxDepth (hist ++ nfs) G' ∧
        stepBatch HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) ws = some (G'.toV HLeaf HNode)
  | [], hist, G, hinv, _, _, _ =>
    ⟨[], G, rfl, by simpa using hinv, rfl⟩
  | nf :: rest, hist, G, hinv, hall, hnodup, hroom => by
    have ⟨h0, hM, hfresh⟩ := hall nf List.mem_cons_self
    have hroom1 : G.next < 2 ^ maxDepth := by simp only [List.length_cons] at hroom; omega
    obtain ⟨w, G1, hnf, _, hinv1, hstep1⟩ :=
      stepInsertOne_complete HLeaf HNode MAX hinv h0 hM hfresh hroom1
    have hnd := List.nodup_cons.mp hnodup
    have hallRest : ∀ x ∈ rest, 0 < x ∧ x < MAX ∧ x ∉ hist ++ [nf] := by
      intro x hx
      have ⟨hx0, hxM, hxh⟩ := hall x (List.mem_cons_of_mem nf hx)
      refine ⟨hx0, hxM, fun hmem => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hxh h1
      · exact hnd.1 hx
    have hroomRest : G1.next + rest.length ≤ 2 ^ maxDepth := by
      have h1 := hinv.nextCount
      have h2 := hinv1.nextCount
      simp only [List.length_append, List.length_singleton] at h2
      simp only [List.length_cons] at hroom
      omega
    obtain ⟨ws, G', hmap, hinv', hstepRest⟩ :=
      stepBatch_complete rest hinv1 hallRest hnd.2 hroomRest
    refine ⟨w :: ws, G', ?_, ?_, ?_⟩
    · simp [hnf, hmap]
    · simpa [List.append_assoc] using hinv'
    · simp only [stepBatch, hstep1, hstepRest]

end Validator

/-! ## 7. Capacity bounds against the note tree (`QUADS = 12`) -/

/-- Every L1 spend (`Exit`, `Renew`, `Swap`, `Flow`) spends 2 nullifiers and adds at least 3 notes
to the `4^12 = 16,777,216` note tree. Under `3 * spends ≤ 4^12`, the nullifier tree reaches at most
`11,184,811` slots (`depth ≤ 24`), strictly below `2^24 < 2^28 < 2^40`. -/
theorem note_tree_capacity_fits_depth24 (spends : Nat) (hnotes : 3 * spends ≤ 4 ^ 12) :
    1 + 2 * spends < 2 ^ 24 ∧ 2 ^ 24 < 2 ^ 28 ∧ 2 ^ 28 < 2 ^ 40 := by
  omega

/-- Under `consolidations ≤ 4^12` (each 8-to-1 consolidation consuming 8 nullifiers and adding 1
note), total leaves stay strictly below `2^28 < 2^40`. -/
theorem consolidate_capacity_fits_depth28 (consolidations : Nat) (hnotes : consolidations ≤ 4 ^ 12) :
    1 + 8 * consolidations < 2 ^ 28 ∧ 2 ^ 28 < 2 ^ 40 := by
  omega

/-- Any mix of `standard` 2-nullifier/3+-note spends and `consolidations` 8-nullifier/1-note
consolidations fitting within the `4^12` note tree (`3 * standard + consolidations ≤ 4^12`) uses
strictly fewer than `2^28 < 2^40` nullifier leaves. -/
theorem mixed_spend_capacity_fits_depth28 (standard consolidations : Nat)
    (hnotes : 3 * standard + consolidations ≤ 4 ^ 12) :
    1 + 2 * standard + 8 * consolidations < 2 ^ 28 ∧ 2 ^ 28 < 2 ^ 40 := by
  omega

/-! ## 8. Teeth and positive counterpart -/

/-- **Doubling must use an empty right subtree.** Doubling `oneTree` (depth 1, `next = 2`) with
`oneTree` as its own right child violates `TailEmpty` at slot `2`, whereas `growTree oneTree`
preserves `TailEmpty` and `PartitionsDomain`. -/
#tooth tooth_grow_wrong_right_half :
    ¬ TailEmpty (MTree.node oneTree oneTree) 2 ∧
    TailEmpty (growTree oneTree) 2 ∧
    PartitionsDomain 2 ((growTree oneTree).activeLeaves 2) [1] := by
  have h1 : PartitionsDomain 2 (oneTree.activeLeaves 2) [1] ∧ TailEmpty oneTree 2 := by
    refine ⟨?_, fun i h1 h2 => by simp at h2; omega⟩
    have hl : oneTree.activeLeaves 2 = [⟨0, 1⟩, ⟨1, 2⟩] := by decide
    rw [hl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> decide
    · intro i j hi hj hne
      simp only [List.length_cons, List.length_nil] at hi hj
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
    · intro x
      simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
      omega
    · intro x h0 h2
      simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
      omega
  have hgrow := growTree_preserves_honest (Nat.le_refl 2) h1.1 h1.2
  refine ⟨?_, hgrow.2.2, hgrow.2.1⟩
  intro hbad
  have hslot2 := hbad 2 (Nat.le_refl 2) (by decide)
  have hval : (MTree.node oneTree oneTree).get 2 = ⟨0, 1⟩ := by decide
  rw [hval] at hslot2
  exact absurd hslot2 (by decide)

/-- **Two identical nullifiers in one batch are refused.** Under a collision-free hash,
`stepBatch` rejects any batch containing the same nullifier twice (even `[10, 10]` from genesis). -/
#tooth tooth_duplicate_in_same_batch_rejected :
    ∀ (w₁ w₂ : InsertWitness FreeHash), w₁.nf = 10 → w₂.nf = 10 →
      stepBatch FreeHash.leaf FreeHash.node 100 4
        (genesisState FreeHash.leaf FreeHash.node 100 1) [w₁, w₂] = none := by
  intro w₁ w₂ h1 h2
  cases hres : stepBatch FreeHash.leaf FreeHash.node 100 4
      (genesisState FreeHash.leaf FreeHash.node 100 1) [w₁, w₂] with
  | none => rfl
  | some S' =>
    exfalso
    have hinv := inv_genesis 100 (startDepth := 1) (maxDepth := 4) (by decide) (by decide)
    match stepBatch_sound_or_collision FreeHash.leaf FreeHash.node 100 [w₁, w₂] hinv hres with
    | .inr col => exact freeHash_no_collision col
    | .inl ⟨_, hinv', _⟩ =>
      have hnd := hinv'.fresh
      simp [h1, h2] at hnd

/-- **Positive counterpart to `tooth_duplicate_in_same_batch_rejected`:** two distinct nullifiers
`[10, 11]` landing in the same genesis gap `(0, 100)` — and crossing an automatic depth doubling
from `depth = 1` (`next = 2`) to `depth = 2` (`next = 3`) mid-batch — ARE accepted by `stepBatch`,
showing the refusal tooth is non-vacuous. -/
theorem good_two_spends_in_same_gap_accepted :
    ∃ (w₁ w₂ : InsertWitness FreeHash) (S' : VState FreeHash),
      w₁.nf = 10 ∧ w₂.nf = 11 ∧ S'.depth = 2 ∧ S'.next = 3 ∧
      stepBatch FreeHash.leaf FreeHash.node 100 4
        (genesisState FreeHash.leaf FreeHash.node 100 1) [w₁, w₂] = some S' := by
  have hinv0 := inv_genesis 100 (startDepth := 1) (maxDepth := 4) (by decide) (by decide)
  obtain ⟨w₁, G₁, h1, hd1, hinv1, hs1⟩ :=
    stepInsertOne_complete FreeHash.leaf FreeHash.node 100 hinv0 (nf := 10)
      (by decide) (by decide) (by simp) (by decide)
  have hd1' : G₁.depth = 1 := by simpa [genesisG] using hd1
  have hn1' : G₁.next = 2 := by have := hinv1.nextCount; simp at this; exact this
  obtain ⟨w₂, G₂, h2, hd2, hinv2, hs2⟩ :=
    stepInsertOne_complete FreeHash.leaf FreeHash.node 100 hinv1 (nf := 11)
      (by decide) (by decide) (by simp) (by omega)
  have hd2' : G₂.depth = 2 := by simpa [hd1', hn1'] using hd2
  have hn2' : G₂.next = 3 := by have := hinv2.nextCount; simp at this; exact this
  refine ⟨w₁, w₂, G₂.toV FreeHash.leaf FreeHash.node, h1, h2, hd2', hn2', ?_⟩
  simp only [stepBatch, ← genesisG_toV, hs1, hs2]

/-- **A frozen-vault exit cannot open an already-spent nullifier.** Under a collision-free hash,
no opening passes `frozenAccepts` for `nf = 1` against `oneTree` (where `1` is spent). -/
#tooth tooth_frozen_spent_refused :
    ∀ (o : Opening FreeHash),
      frozenAccepts FreeHash.leaf FreeHash.node
        ((⟨1, oneTree, 2⟩ : GState).toV FreeHash.leaf FreeHash.node) 1 o = false := by
  intro o
  cases hacc : frozenAccepts FreeHash.leaf FreeHash.node
      ((⟨1, oneTree, 2⟩ : GState).toV FreeHash.leaf FreeHash.node) 1 o with
  | false => rfl
  | true =>
    exfalso
    have h1 : PartitionsDomain 2 (oneTree.activeLeaves 2) [1] ∧ TailEmpty oneTree 2 := by
      refine ⟨?_, fun i h1 h2 => by simp at h2; omega⟩
      have hl : oneTree.activeLeaves 2 = [⟨0, 1⟩, ⟨1, 2⟩] := by decide
      rw [hl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl <;> decide
      · intro i j hi hj hne
        simp only [List.length_cons, List.length_nil] at hi hj
        have hi' : i = 0 ∨ i = 1 := by omega
        have hj' : j = 0 ∨ j = 1 := by omega
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
      · intro x
        simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
        omega
      · intro x h0 h2
        simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
        omega
    have hinv : Inv 2 1 4 [1] ⟨1, oneTree, 2⟩ :=
      ⟨Nat.le_refl 1, by decide, by decide, Nat.le_refl 2, rfl, by simp, h1.1, h1.2⟩
    exact freeHash_no_collision
      (frozen_accepts_fresh_or_collision FreeHash.leaf FreeHash.node 2 hinv hacc List.mem_cons_self)

#assert_std_axioms
  PanZk.Pool.GlobalNullifiers.emptyTree_root
  PanZk.Pool.GlobalNullifiers.growTree_root
  PanZk.Pool.GlobalNullifiers.growTree_preserves_honest
  PanZk.Pool.GlobalNullifiers.inv_genesis
  PanZk.Pool.GlobalNullifiers.inv_grow
  PanZk.Pool.GlobalNullifiers.stepInsertOne_sound_or_collision
  PanZk.Pool.GlobalNullifiers.stepInsertOne_unique_spend
  PanZk.Pool.GlobalNullifiers.stepBatch_sound_or_collision
  PanZk.Pool.GlobalNullifiers.trace_sound_or_collision
  PanZk.Pool.GlobalNullifiers.trace_unique_spends
  PanZk.Pool.GlobalNullifiers.frozen_accepts_fresh_or_collision
  PanZk.Pool.GlobalNullifiers.frozen_complete
  PanZk.Pool.GlobalNullifiers.stepInsertOne_complete
  PanZk.Pool.GlobalNullifiers.stepBatch_complete
  PanZk.Pool.GlobalNullifiers.note_tree_capacity_fits_depth24
  PanZk.Pool.GlobalNullifiers.consolidate_capacity_fits_depth28
  PanZk.Pool.GlobalNullifiers.mixed_spend_capacity_fits_depth28
  PanZk.Pool.GlobalNullifiers.tooth_grow_wrong_right_half
  PanZk.Pool.GlobalNullifiers.tooth_duplicate_in_same_batch_rejected
  PanZk.Pool.GlobalNullifiers.good_two_spends_in_same_gap_accepted
  PanZk.Pool.GlobalNullifiers.tooth_frozen_spent_refused

end PanZk.Pool.GlobalNullifiers
