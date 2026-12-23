-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.RoutedNullifiers
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# The routed-nullifier validator, step by step

`PanZk.Pool.RoutedNullifiers` proves uniqueness and completeness against `HonestView`, the ideal
validator state of a history. This module gives the state a validator actually keeps and the two
transitions it runs, and proves that they keep it honest.

A validator at epoch `cur` holds (`VState`):

* the level-0 value sets of the two active epochs `cur - 1` and `cur`;
* for each level `ℓ ≤ L`, the root and next free slot of the open block `(ℓ, cur / 2^ℓ)`;
* one root per closed block, in a list.

`stepInsert` takes a spend and one insertion witness per level. It runs `acceptsB` (the executable
form of `accepts`, `acceptsB_iff`), checks that the spend names at most the birth epoch its note
commitment fixes, and that the note exists (`bornOk`), and advances every open run by
`SortedGapNft.verifyBatchInsert` on the spend's routed value. A lower bound is enough: a spend that
names an earlier epoch only opens more blocks. One bound for all notes, such as an account's first
epoch, lets every spend at one horizon open the same blocks. `stepAdvance` ends the
epoch: every open run whose last epoch it was is closed into the list, a fresh run takes its place,
and the current set becomes the previous one.

The proofs follow a ghost of the state (`GState`): the same sets, with the trees behind the roots.
`GState.toV` forgets the trees and is what the validator holds. `Inv bornOf hist G` says the ghost is
the honest one for the history of accepted spends: the sets are the history's level-0 sets, each open
tree is a partial sorted-gap tree of its block's values, there is exactly one honest tree per closed
block, every spend is at or after its note's birth, and no note key repeats.

* `inv_genesis`: the ghost of `genesisState` is honest for the empty history.
* `honestView_insert_preserved`: if `stepInsert` takes a spend at `G.toV`, this computes an honest ghost
  for the history extended by the spend whose roots are the validator's next state, or a Merkle
  collision. The collision is computed from the ghost's trees, the witnesses and the spend's openings
  (`batch_insert_sound_or_collision`, `merkle_path_update_sound_or_collision`), not merely shown to
  exist: for a compressing hash some collision always exists, so an unlocated `∨ collision` would say
  nothing. A second spend of a key of the history is one of these: it meets the earlier spend in the
  active window, which refuses it, or in the closed block of its cover that holds the earlier epoch.
* `honestView_rollover_preserved`, `advanceG_toV`: a rollover keeps the ghost honest and its roots are
  `stepAdvance`'s.
* `honestView_trace_sound`: from genesis, along any sequence of spends (accepted or refused) and
  rollovers, an honest ghost of the state reached, or a computed collision. `inv_consequences`: the
  view is `HonestView` (so `routed_complete` applies), no note key is spent
  twice, and the state holds `L + 1` open runs, two active sets and exactly
  `closedCount L cur = Σ_{ℓ ≤ L} ⌊cur / 2^ℓ⌋ ≤ 2 cur` closed roots (`closedCount_le`).
* `routed_unique_spend`: a spend that `stepInsert` takes although the history has its key is a
  collision, the value this definition computes. `history_unique_spends`: along any events from
  genesis, the accepted spends have no key twice, or the computed collision.
* Teeth: dropping the outgoing epoch's set at rollover (`tooth_premature_drop`) or taking the
  ladder's insertion roots unverified (`tooth_unverified_merge`) accepts a second spend of a note
  that names its true birth epoch. Naming a later one is `late_born_double_spend`.

The Rust validator `panzk_zkvm::solana_squared::routed_nullifiers::RoutedVerifier` holds this state:
sorted level-0 sets, one root and slot per open block of levels `0..=L`, closed roots in a map.
-/

namespace PanZk.Pool.RoutedNullifiers.Step

open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.RoutedNullifiers

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Arithmetic of rollovers -/

/-- A block is closed by epoch `c` exactly when its run is below `c / 2^ℓ`. -/
theorem stop_le_iff (b : Block) (c : Nat) : b.stop ≤ c ↔ b.run < c / 2 ^ b.level := by
  have hp := pow_two_pos b.level
  simp only [Block.stop]
  exact (Nat.le_div_iff_mul_le hp).symm

/-- Ending epoch `c` advances the run of level `ℓ` exactly when `2^ℓ ∣ c + 1`. -/
theorem succ_div_pow (c ℓ : Nat) :
    (c + 1) / 2 ^ ℓ = c / 2 ^ ℓ + if (c + 1) % 2 ^ ℓ = 0 then 1 else 0 := by
  rw [Nat.succ_div]
  by_cases h : (c + 1) % 2 ^ ℓ = 0
  · simp [h, Nat.dvd_iff_mod_eq_zero.mpr h]
  · have : ¬ 2 ^ ℓ ∣ c + 1 := fun hd => h (Nat.dvd_iff_mod_eq_zero.mp hd)
    simp [h, this]

/-- A block closed by `c + 1` was closed by `c`, or is the open block of its level that `c` ends. -/
theorem stop_le_succ_iff (b : Block) (c : Nat) :
    b.stop ≤ c + 1 ↔ b.stop ≤ c ∨ ((c + 1) % 2 ^ b.level = 0 ∧ b.run = c / 2 ^ b.level) := by
  rw [stop_le_iff, stop_le_iff, succ_div_pow]
  split <;> omega

theorem sum_succ_div (c : Nat) : ∀ ls : List Nat,
    (ls.map fun ℓ => (c + 1) / 2 ^ ℓ).sum =
      (ls.map fun ℓ => c / 2 ^ ℓ).sum + (ls.filter fun ℓ => (c + 1) % 2 ^ ℓ = 0).length
  | [] => rfl
  | ℓ :: ls => by
    have ih := sum_succ_div c ls
    have h := succ_div_pow c ℓ
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split <;> simp_all <;> omega

theorem sum_map_zero : ∀ l : List Nat, (l.map fun _ => 0).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_zero l]

/-- The history routes nothing into a block that starts after its last epoch. -/
theorem treeSet_future {nf : Nat → Nat → Nat → Nat} {L : Nat} {hist : History} {c ℓ j : Nat}
    (hep : ∀ p ∈ hist, p.2 ≤ c) (hj : c < j * 2 ^ ℓ) : treeSet nf L hist ℓ j = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨p, hp, -, hpj, -⟩ := mem_treeSet.mp hx
  have h1 := Nat.div_mul_le_self p.2 (2 ^ ℓ)
  rw [hpj] at h1
  have := hep p hp
  omega

/-- One more spend at epoch `e` adds its value to the blocks of `e` on the ladder, and only there. -/
theorem treeSet_snoc (nf : Nat → Nat → Nat → Nat) (L : Nat) (hist : History) (k e ℓ j : Nat) :
    treeSet nf L (hist ++ [(k, e)]) ℓ j =
      treeSet nf L hist ℓ j ++ (if ℓ ≤ L ∧ e / 2 ^ ℓ = j then [nf k ℓ j] else []) := by
  simp only [treeSet, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  by_cases h : ℓ ≤ L ∧ e / 2 ^ ℓ = j <;> simp [h]

/-! ## 2. The validator's state -/

/-- The open block of one level: its tree's root and next free slot. -/
structure OpenRun (Digest : Type) where
  root : Digest
  next : Nat
  deriving Repr

/-- What a validator keeps at epoch `cur`. `opens ℓ` is the open block `(ℓ, cur / 2^ℓ)` of each
level `ℓ ≤ L`; `closed` holds one root per closed block. -/
structure VState (Digest : Type) where
  cur : Nat
  prevSet : List Nat
  curSet : List Nat
  opens : Nat → OpenRun Digest
  closed : List (Block × Digest)

/-- The root stored for a block. -/
def findRoot {Digest : Type} : List (Block × Digest) → Block → Option Digest
  | [], _ => none
  | p :: ps, b => if p.1 = b then some p.2 else findRoot ps b

theorem findRoot_mem {Digest : Type} :
    ∀ {l : List (Block × Digest)} {b : Block} {r : Digest}, findRoot l b = some r → (b, r) ∈ l
  | [], _, _, h => by simp [findRoot] at h
  | p :: ps, b, r, h => by
    simp only [findRoot] at h
    split at h
    · next he => cases h; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (findRoot_mem h)

theorem findRoot_of_mem {Digest : Type} :
    ∀ {l : List (Block × Digest)} {b : Block}, b ∈ l.map Prod.fst → ∃ r, findRoot l b = some r
  | [], _, h => by simp at h
  | p :: ps, b, h => by
    simp only [findRoot]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hne
      · exact findRoot_of_mem h

/-- The validator's state with the trees behind its roots: what a proof follows, never what the
validator stores (`GState.toV` is that). -/
structure GState (d : Nat) where
  cur : Nat
  prevSet : List Nat
  curSet : List Nat
  openT : Nat → MTree d
  openNext : Nat → Nat
  closedT : List (Block × MTree d)

section Validator

variable {Digest : Type} [DecidableEq Digest]
  (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
  (nf : Nat → Nat → Nat → Nat) (L MAX d : Nat)

/-- The root of the empty block tree. -/
def genesisRoot : Digest := (genesisTree MAX d).root HLeaf HNode

/-- The validator's state read as a `View`. Every block a check reaches is in `closed` (`Inv.keys`);
the default root is never read there. -/
def VState.view (S : VState Digest) : View Digest :=
  ⟨S.cur, S.prevSet, S.curSet, fun b => (findRoot S.closed b).getD (genesisRoot HLeaf HNode MAX d)⟩

/-- The validator at epoch 0: no spends, every level's open block empty, nothing closed. -/
def genesisState : VState Digest :=
  ⟨0, [], [], fun _ => ⟨genesisRoot HLeaf HNode MAX d, 1⟩, []⟩

/-! ## 3. The transitions -/

/-- The executable acceptance check. -/
def acceptsB (V : View Digest) (s : Spend Digest) : Bool :=
  decide (s.born ≤ s.horizon) && decide (s.horizon ≤ V.cur) && decide (V.cur ≤ s.horizon + 1) &&
  (List.range (V.cur + 1 - s.horizon)).all
    (fun i => !decide (nf s.key 0 (s.horizon + i) ∈ V.active (s.horizon + i))) &&
  s.openings.length == (cover L s.born s.horizon).length &&
  ((cover L s.born s.horizon).zip s.openings).all
    (fun p => p.2.check HLeaf HNode d (V.root p.1) (nf s.key p.1.level p.1.run))

/-- `acceptsB` decides `accepts`. -/
theorem acceptsB_iff (V : View Digest) (s : Spend Digest) :
    acceptsB HLeaf HNode nf L d V s = true ↔ accepts HLeaf HNode nf L d V s := by
  simp only [acceptsB, accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hwin⟩, hlen⟩, hops⟩
    refine ⟨h1, h2, h3, ?_, hlen, ?_⟩
    · intro a ha1 ha2
      have := hwin (a - s.horizon) (by omega)
      rwa [Nat.add_sub_cancel' ha1] at this
    · intro i hb ho
      have hz : i < ((cover L s.born s.horizon).zip s.openings).length := by
        simp [List.length_zip]; omega
      have := hops _ (List.getElem_mem hz)
      simpa [List.getElem_zip] using this
  · rintro ⟨h1, h2, h3, hwin, hlen, hops⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, hlen⟩, ?_⟩
    · intro i hi
      exact hwin (s.horizon + i) (by omega) (by omega)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip] at hi
      simp only [List.getElem_zip]
      exact hops i (by omega) (by omega)

/-- One level's insertion witness: the claimed post-state and the run proofs. -/
structure LevelInsert (Digest : Type) where
  postRoot : Digest
  postNext : Nat
  runs : List (RunProof Digest)

/-- The witness of level `ℓ` inserts the spend's routed value into that level's open block. -/
def levelOk (S : VState Digest) (key : Nat) (w : Nat → LevelInsert Digest) (ℓ : Nat) : Bool :=
  verifyBatchInsert HLeaf HNode MAX d (S.opens ℓ).root (w ℓ).postRoot (S.opens ℓ).next
    (w ℓ).postNext [nf key ℓ (S.cur / 2 ^ ℓ)] (w ℓ).runs

/-- The state after recording a spend of `key` mined now. -/
def recordSpend (S : VState Digest) (key : Nat) (w : Nat → LevelInsert Digest) : VState Digest :=
  { S with
    curSet := S.curSet ++ [nf key 0 S.cur]
    opens := fun ℓ => if ℓ ≤ L then ⟨(w ℓ).postRoot, (w ℓ).postNext⟩ else S.opens ℓ }

/-- The spend's birth epoch is at most its note's, and the note exists now. `bornOf` is what the note
commitment fixes: the spend's proof shows both (equality is the special case `s.born = bornOf s.key`;
an account may also name one lower bound for all its notes, such as its own first epoch). -/
def bornOk (bornOf : Nat → Nat) (S : VState Digest) (s : Spend Digest) : Bool :=
  decide (s.born ≤ bornOf s.key) && decide (bornOf s.key ≤ S.cur)

/-- **Insertion.** Accept the spend against the view, check its birth epoch (`bornOk`), and advance every level's open block by a verified insertion of its routed value.
A refused spend leaves no state (`none`). -/
def stepInsert (bornOf : Nat → Nat) (S : VState Digest) (s : Spend Digest)
    (w : Nat → LevelInsert Digest) : Option (VState Digest) :=
  if acceptsB HLeaf HNode nf L d (S.view HLeaf HNode MAX d) s && bornOk bornOf S s &&
      (List.range (L + 1)).all (levelOk HLeaf HNode nf MAX d S s.key w) then
    some (recordSpend nf L S s.key w)
  else none

/-- The blocks that ending epoch `c` closes, one per level `ℓ ≤ L` with `2^ℓ ∣ c + 1`. -/
def closing (c : Nat) : List Nat := (List.range (L + 1)).filter fun ℓ => (c + 1) % 2 ^ ℓ = 0

/-- **Rollover.** End epoch `cur`: close every open block whose last epoch it was (its root goes to
`closed`, a fresh run takes its place), and make the current set the previous one. -/
def stepAdvance (S : VState Digest) : VState Digest :=
  { cur := S.cur + 1
    prevSet := S.curSet
    curSet := []
    opens := fun ℓ => if (S.cur + 1) % 2 ^ ℓ = 0 then ⟨genesisRoot HLeaf HNode MAX d, 1⟩ else S.opens ℓ
    closed := S.closed ++ (closing L S.cur).map fun ℓ => (⟨ℓ, S.cur / 2 ^ ℓ⟩, (S.opens ℓ).root) }

/-! ## 4. The ghost state and the invariant -/

/-- The number of closed blocks of levels `≤ L` at epoch `c`. -/
def closedCount (c : Nat) : Nat := ((List.range (L + 1)).map fun ℓ => c / 2 ^ ℓ).sum

/-- `Σ_{ℓ ≤ L} ⌊c / 2^ℓ⌋ ≤ 2 c`: at most two closed roots per elapsed epoch. -/
theorem closedCount_le (c : Nat) : closedCount L c ≤ 2 * c := by
  suffices h : ∀ L, closedCount L c + c / 2 ^ L ≤ 2 * c from
    Nat.le_trans (Nat.le_add_right _ _) (h L)
  intro L
  induction L with
  | zero => simp [closedCount]; omega
  | succ L ih =>
    simp only [closedCount, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    have : c / 2 ^ (L + 1) = c / 2 ^ L / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    omega


/-- The roots of a list of closed trees. -/
def rootsOf (l : List (Block × MTree d)) : List (Block × Digest) := l.map fun p => (p.1, p.2.root HLeaf HNode)

theorem findRoot_rootsOf : ∀ (l : List (Block × MTree d)) (b : Block),
    findRoot (rootsOf HLeaf HNode d l) b = (findRoot l b).map (MTree.root HLeaf HNode)
  | [], _ => rfl
  | p :: ps, b => by
    simp only [rootsOf, List.map_cons, findRoot]
    by_cases h : p.1 = b
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact findRoot_rootsOf ps b

/-- What the validator holds of a ghost state: the roots of its trees. -/
def GState.toV (G : GState d) : VState Digest :=
  ⟨G.cur, G.prevSet, G.curSet, fun ℓ => ⟨(G.openT ℓ).root HLeaf HNode, G.openNext ℓ⟩,
    rootsOf HLeaf HNode d G.closedT⟩

/-- The ghost state is the honest one for `hist`: active sets are the history's level-0 sets, each
open tree is a partial tree of its block's values, `closedT` has exactly one tree per closed block
of the ladder, each an honest tree of the block's values; every spend of the history is at or after
its note's birth, and no note key repeats. -/
structure Inv (bornOf : Nat → Nat) (hist : History) (G : GState d) : Prop where
  epochs : ∀ p ∈ hist, p.2 ≤ G.cur
  born : ∀ p ∈ hist, bornOf p.1 ≤ p.2
  fresh : (hist.map Prod.fst).Nodup
  curSet : G.curSet = treeSet nf L hist 0 G.cur
  prevSet : 1 ≤ G.cur → G.prevSet = treeSet nf L hist 0 (G.cur - 1)
  opens : ∀ ℓ ≤ L, G.openNext ℓ ≤ 2 ^ d ∧
    PartitionsDomain MAX ((G.openT ℓ).activeLeaves (G.openNext ℓ)) (treeSet nf L hist ℓ (G.cur / 2 ^ ℓ)) ∧
    TailEmpty (G.openT ℓ) (G.openNext ℓ)
  keys : ∀ b, b ∈ G.closedT.map Prod.fst ↔ b.level ≤ L ∧ b.stop ≤ G.cur
  keysNodup : (G.closedT.map Prod.fst).Nodup
  closed : ∀ p ∈ G.closedT, HonestTree MAX p.2 (treeSet nf L hist p.1.level p.1.run)
  count : G.closedT.length = closedCount L G.cur

theorem genesis_open (hM : 0 < MAX) :
    PartitionsDomain MAX ((genesisTree MAX d).activeLeaves 1) [] ∧ TailEmpty (genesisTree MAX d) 1 := by
  refine ⟨?_, fun i h1 h2 => genesisTree_get_pos MAX d i (by omega) h2⟩
  have : (genesisTree MAX d).activeLeaves 1 = [⟨0, MAX⟩] := by
    simp [MTree.activeLeaves, genesisTree_get_zero]
  rw [this]
  exact genesis_partitions_domain hM

theorem treeSet_nil (ℓ j : Nat) : treeSet nf L [] ℓ j = [] := by simp [treeSet]

/-- The ghost of `genesisState`. -/
def genesisG : GState d := ⟨0, [], [], fun _ => genesisTree MAX d, fun _ => 1, []⟩

theorem genesisG_toV : (genesisG MAX d).toV HLeaf HNode = genesisState HLeaf HNode MAX d := rfl

/-- **Genesis.** -/
theorem inv_genesis (bornOf : Nat → Nat) (hM : 0 < MAX) : Inv nf L MAX d bornOf [] (genesisG MAX d) := by
  refine ⟨fun p hp => (by cases hp), fun p hp => (by cases hp), List.nodup_nil,
    (by simp [genesisG, treeSet_nil]), ?_, ?_, ?_, (by simp [genesisG]), ?_, ?_⟩
  · intro h; simp [genesisG] at h
  · intro ℓ _
    obtain ⟨hp, ht⟩ := genesis_open MAX d hM
    refine ⟨Nat.one_le_two_pow, ?_, ht⟩
    simpa [genesisG, treeSet_nil] using hp
  · intro b
    simp only [genesisG, List.map_nil, List.not_mem_nil, false_iff, not_and]
    intro _ h
    have := b.start_lt_stop
    omega
  · intro p hp; simp [genesisG] at hp
  · simp only [genesisG, List.length_nil, closedCount, Nat.zero_div]
    exact (sum_map_zero _).symm

/-- **An invariant state's view is the honest view**, so `routed_complete` applies to what a
validator holds. -/
theorem inv_honestView {bornOf : Nat → Nat} {hist : History} {G : GState d}
    (hinv : Inv nf L MAX d bornOf hist G) :
    HonestView HLeaf HNode nf L MAX d hist ((G.toV HLeaf HNode).view HLeaf HNode MAX d) := by
  refine ⟨hinv.curSet, hinv.prevSet, ?_⟩
  intro b hl hs
  obtain ⟨t, ht⟩ := findRoot_of_mem ((hinv.keys b).mpr ⟨hl, hs⟩)
  refine ⟨t, ?_, hinv.closed _ (findRoot_mem ht)⟩
  simp only [VState.view, GState.toV, findRoot_rootsOf, ht, Option.map_some, Option.getD_some]

/-- What an invariant state holds: the honest view, a history without a repeated key, and exactly
`closedCount L cur ≤ 2 cur` closed roots beside `L + 1` open runs and two active sets. -/
theorem inv_consequences {bornOf : Nat → Nat} {hist : History} {G : GState d}
    (hinv : Inv nf L MAX d bornOf hist G) :
    HonestView HLeaf HNode nf L MAX d hist ((G.toV HLeaf HNode).view HLeaf HNode MAX d) ∧
      (hist.map Prod.fst).Nodup ∧
      (G.toV HLeaf HNode).closed.length = closedCount L G.cur ∧
      (G.toV HLeaf HNode).closed.length ≤ 2 * G.cur := by
  have hl : (G.toV HLeaf HNode).closed.length = closedCount L G.cur := by
    simp only [GState.toV, rootsOf, List.length_map]; exact hinv.count
  exact ⟨inv_honestView HLeaf HNode nf L MAX d hinv, hinv.fresh, hl, hl ▸ closedCount_le L G.cur⟩

/-! ## 5. Insertion -/

/-- An accepted opening of a value that an honest tree holds yields a Merkle collision, computed from
the opening's path and the tree. -/
def openingCollision {t : MTree d} {S : List Nat} {x : Nat} {o : Opening Digest}
    (ht : HonestTree MAX t S) (hc : o.check HLeaf HNode d (t.root HLeaf HNode) x = true) (hx : x ∈ S) :
    MerkleCollision HLeaf HNode :=
  match merkle_path_update_sound_or_collision HLeaf HNode t o.idx o.leaf o.sibs
      (by simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; exact hc.1.1.1.2)
      (by simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; exact hc.2) with
  | .inr col => col
  | .inl ok => absurd hx (by
      simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨hidx, _⟩, hlo⟩, hhi⟩, _⟩ := hc
      obtain ⟨next, _, hpart, htail⟩ := ht
      by_cases hn : o.idx < next
      · have hmem : o.leaf ∈ t.activeLeaves next := ok.leafEq ▸ mtree_get_mem_active t hn
        exact spent_not_in_any_gap hpart hmem hlo hhi
      · have he := htail o.idx (by omega) hidx
        rw [ok.leafEq] at he
        rw [he] at hlo hhi
        simp only [GapLeaf.empty] at hlo hhi
        omega)

/-- What a verified insertion leaves at level `ℓ`: a tree with the claimed root and slot, partial for
the block's values and the spend's. -/
def LevelPost (hist : History) (cur key : Nat) (w : Nat → LevelInsert Digest) (ℓ : Nat) (t : MTree d) : Prop :=
  t.root HLeaf HNode = (w ℓ).postRoot ∧ (w ℓ).postNext ≤ 2 ^ d ∧
    PartitionsDomain MAX (t.activeLeaves (w ℓ).postNext)
      (treeSet nf L hist ℓ (cur / 2 ^ ℓ) ++ [nf key ℓ (cur / 2 ^ ℓ)]) ∧
    TailEmpty t (w ℓ).postNext

/-- Each level's verified insertion (`levelOk`), run on the ghost's tree of that level: the trees after
it, or the Merkle collision `batch_insert_sound_or_collision` computes from the tree and the witness. -/
def levelTrees {bornOf : Nat → Nat} {hist : History} {G : GState d} (hinv : Inv nf L MAX d bornOf hist G)
    (key : Nat) (w : Nat → LevelInsert Digest)
    (hlev : ∀ ℓ, ℓ < L + 1 → levelOk HLeaf HNode nf MAX d (G.toV HLeaf HNode) key w ℓ = true) :
    (ls : List Nat) → (∀ ℓ ∈ ls, ℓ ≤ L) →
      PSum {f : Nat → MTree d // ∀ ℓ ∈ ls, LevelPost HLeaf HNode nf L MAX d hist G.cur key w ℓ (f ℓ)}
        (MerkleCollision HLeaf HNode)
  | [], _ => .inl ⟨G.openT, fun _ h => absurd h List.not_mem_nil⟩
  | ℓ :: ls, hls =>
    have hℓ : ℓ ≤ L := hls ℓ List.mem_cons_self
    match batch_insert_sound_or_collision HLeaf HNode MAX d (G.openT ℓ) (treeSet nf L hist ℓ (G.cur / 2 ^ ℓ))
        (G.openNext ℓ) (w ℓ).postNext (w ℓ).postRoot [nf key ℓ (G.cur / 2 ^ ℓ)] (w ℓ).runs
        (hinv.opens ℓ hℓ).1 (hinv.opens ℓ hℓ).2.1 (hinv.opens ℓ hℓ).2.2 (hlev ℓ (by omega)) with
    | .inr col => .inr col
    | .inl v =>
      match levelTrees hinv key w hlev ls (fun l h => hls l (List.mem_cons_of_mem _ h)) with
      | .inr col => .inr col
      | .inl ⟨f, hf⟩ => .inl ⟨fun l => if l = ℓ then v.postTree else f l, by
          intro l hl
          by_cases he : l = ℓ
          · subst he
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
            exact ⟨v.postRootEq, v.postBound, v.postPartition, v.postTailEmpty⟩
          · dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
            exact hf l (by rcases List.mem_cons.mp hl with h | h; exact absurd h he; exact h)⟩

/-- **Insertion preserves the honest view** (`HonestView` through `Inv`). If `stepInsert` takes the
spend at the validator's state `G.toV`, this computes a ghost state for the history extended by the
spend, which is honest and whose roots are exactly the validator's next state; or a Merkle collision
computed from the ghost's trees, the witnesses and the spend's openings. A second spend of a key of
the history is one of the latter: it meets the earlier spend in the active window, which refuses it,
or in the closed block of its cover that holds the earlier spend's epoch. -/
def honestView_insert_preserved {bornOf : Nat → Nat} {hist : History} {G : GState d}
    (hinv : Inv nf L MAX d bornOf hist G) (s : Spend Digest) (w : Nat → LevelInsert Digest)
    {S' : VState Digest} (hstep : stepInsert HLeaf HNode nf L MAX d bornOf (G.toV HLeaf HNode) s w = some S') :
    PSum {G' : GState d // Inv nf L MAX d bornOf (hist ++ [(s.key, G.cur)]) G' ∧ G'.toV HLeaf HNode = S'}
      (MerkleCollision HLeaf HNode) := by
  unfold stepInsert at hstep
  split at hstep
  · next hc =>
    cases hstep
    have hc' := hc
    simp only [Bool.and_eq_true, bornOk, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc'
    have hacc := (acceptsB_iff HLeaf HNode nf L d _ s).mp hc'.1.1
    have hb1 : s.born ≤ bornOf s.key := hc'.1.2.1
    have hb2 : bornOf s.key ≤ G.cur := hc'.1.2.2
    have hlev := hc'.2
    match hfind : hist.find? (fun p => p.1 == s.key) with
    | some p =>
      -- a second spend of `s.key`, whose earlier spend `p` is at epoch `p.2`
      have hp : p ∈ hist := List.mem_of_find?_eq_some hfind
      have hk : p.1 = s.key := by simpa using List.find?_some hfind
      obtain ⟨hbh, hhc, hch, hact, hlen, hopen⟩ := hacc
      have hbp : s.born ≤ p.2 := Nat.le_trans hb1 (hk ▸ hinv.born p hp)
      have hle : p.2 ≤ G.cur := hinv.epochs p hp
      if hwin : s.horizon ≤ p.2 then
        exact absurd (hact p.2 hwin hle) (by
          have hin : nf s.key 0 p.2 ∈ treeSet nf L hist 0 p.2 :=
            mem_treeSet.mpr ⟨p, hp, Nat.zero_le _, by simp, by rw [hk]⟩
          intro hnot
          apply hnot
          show nf s.key 0 p.2 ∈ (if p.2 = G.cur then G.curSet else G.prevSet)
          have hch' : G.cur ≤ s.horizon + 1 := hch
          split
          · next he => rw [hinv.curSet, ← he]; exact hin
          · next he =>
            have h1 : 1 ≤ G.cur := by omega
            rw [hinv.prevSet h1]
            have : p.2 = G.cur - 1 := by omega
            rw [← this]; exact hin)
      else
        have hhorizon : p.2 < s.horizon := by omega
        match hq : ((cover L s.born s.horizon).zip s.openings).find?
            (fun q => decide (q.1.start ≤ p.2 ∧ p.2 < q.1.stop)) with
        | none =>
          exact absurd hq (by
            obtain ⟨b, hb, hce⟩ := (cover_mem_iff L s.born s.horizon p.2 hbh).mpr ⟨hbp, hhorizon⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
            have hz : i < ((cover L s.born s.horizon).zip s.openings).length := by
              simp only [List.length_zip]; omega
            intro hnone
            have := List.find?_eq_none.mp hnone _ (List.getElem_mem hz)
            simp only [List.getElem_zip, decide_eq_true_eq] at this
            exact this hce)
        | some q =>
          have hqm : q ∈ (cover L s.born s.horizon).zip s.openings := List.mem_of_find?_eq_some hq
          have hqc : q.1.start ≤ p.2 ∧ p.2 < q.1.stop := by simpa using List.find?_some hq
          have hqb : q.1 ∈ cover L s.born s.horizon := (List.of_mem_zip hqm).1
          have hstop := (cover_stop_le L s.born s.horizon hbh _ hqb).2
          have hlev' := cover_level_le L s.born s.horizon _ hqb
          match ht : findRoot G.closedT q.1 with
          | none =>
            exact absurd ht (by
              obtain ⟨t, ht'⟩ := findRoot_of_mem ((hinv.keys q.1).mpr ⟨hlev', by have h' : s.horizon ≤ G.cur := hhc; omega⟩)
              rw [ht']; simp)
          | some t =>
            have hcheck : q.2.check HLeaf HNode d (t.root HLeaf HNode) (nf s.key q.1.level q.1.run) = true := by
              obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hqm
              simp only [List.length_zip] at hi
              have h := hopen i (by omega) (by omega)
              simp only [List.getElem_zip] at hqi
              rw [← hqi]
              have hr : ((G.toV HLeaf HNode).view HLeaf HNode MAX d).root q.1 = t.root HLeaf HNode := by
                simp only [VState.view, GState.toV, findRoot_rootsOf, ht, Option.map_some, Option.getD_some]
              rw [← hqi] at hr
              simp only at hr ⊢
              rw [← hr]; exact h
            have hx : nf s.key q.1.level q.1.run ∈ treeSet nf L hist q.1.level q.1.run :=
              mem_treeSet.mpr ⟨p, hp, hlev', (Block.contains_iff _ _).mp hqc, by rw [hk]⟩
            exact .inr (openingCollision HLeaf HNode MAX d (hinv.closed _ (findRoot_mem ht)) hcheck hx)
    | none =>
      have hnew : ∀ p ∈ hist, p.1 ≠ s.key := by
        intro p hp he
        have := List.find?_eq_none.mp hfind p hp
        simp [he] at this
      match levelTrees HLeaf HNode nf L MAX d hinv s.key w (fun ℓ h => hlev ℓ h) (List.range (L + 1))
          (fun ℓ h => by simp at h; omega) with
      | .inr col => exact .inr col
      | .inl ⟨f, hf⟩ =>
        have hf' : ∀ ℓ ≤ L, LevelPost HLeaf HNode nf L MAX d hist G.cur s.key w ℓ (f ℓ) :=
          fun ℓ h => hf ℓ (List.mem_range.mpr (by omega))
        refine .inl ⟨{ G with
            curSet := G.curSet ++ [nf s.key 0 G.cur]
            openT := fun ℓ => if ℓ ≤ L then f ℓ else G.openT ℓ
            openNext := fun ℓ => if ℓ ≤ L then (w ℓ).postNext else G.openNext ℓ }, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv.epochs p hp
          · simp only [List.mem_singleton] at hp; subst hp; exact Nat.le_refl _
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv.born p hp
          · simp only [List.mem_singleton] at hp; subst hp; exact hb2
        · rw [List.map_append, List.nodup_append]
          refine ⟨hinv.fresh, by simp, ?_⟩
          intro a ha b hb hab
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact hnew p hp (hab.trans hb)
        · simp only [treeSet_snoc, hinv.curSet]
          simp
        · intro h1
          simp only at h1 ⊢
          rw [hinv.prevSet h1, treeSet_snoc]
          have : G.cur ≠ G.cur - 1 := by omega
          simp [this]
        · intro ℓ hℓ
          obtain ⟨_, h2, h3, h4⟩ := hf' ℓ hℓ
          simp only [hℓ, ↓reduceIte]
          refine ⟨h2, ?_, h4⟩
          rw [treeSet_snoc]; simpa [hℓ] using h3
        · exact hinv.keys
        · exact hinv.keysNodup
        · intro p hp
          have hh := hinv.closed p hp
          have hk := (hinv.keys p.1).mp (List.mem_map_of_mem hp)
          have hlt := (stop_le_iff p.1 G.cur).mp hk.2
          rw [treeSet_snoc]
          have : ¬ (p.1.level ≤ L ∧ G.cur / 2 ^ p.1.level = p.1.run) := by omega
          simpa [this] using hh
        · exact hinv.count
        · simp only [GState.toV, recordSpend, VState.mk.injEq, true_and]
          refine ⟨?_, trivial⟩
          funext ℓ
          by_cases hℓ : ℓ ≤ L
          · simp only [hℓ, ↓reduceIte, (hf' ℓ hℓ).1]
          · simp only [hℓ, ↓reduceIte]
  · cases hstep

/-! ## 6. Rollover -/

/-- The ghost of `stepAdvance`: the trees of the blocks that end go to `closedT`. -/
def advanceG (G : GState d) : GState d :=
  { cur := G.cur + 1
    prevSet := G.curSet
    curSet := []
    openT := fun ℓ => if (G.cur + 1) % 2 ^ ℓ = 0 then genesisTree MAX d else G.openT ℓ
    openNext := fun ℓ => if (G.cur + 1) % 2 ^ ℓ = 0 then 1 else G.openNext ℓ
    closedT := G.closedT ++ (closing L G.cur).map fun ℓ => (⟨ℓ, G.cur / 2 ^ ℓ⟩, G.openT ℓ) }

theorem advanceG_toV (G : GState d) :
    (advanceG L MAX d G).toV HLeaf HNode = stepAdvance HLeaf HNode L MAX d (G.toV HLeaf HNode) := by
  simp only [advanceG, GState.toV, stepAdvance, rootsOf, List.map_append, List.map_map, VState.mk.injEq,
    true_and]
  refine ⟨?_, ?_⟩
  · funext ℓ
    by_cases hz : (G.cur + 1) % 2 ^ ℓ = 0 <;> simp [hz, genesisRoot]
  · rfl

/-- **Rollover preserves the honest view.** -/
theorem honestView_rollover_preserved {bornOf : Nat → Nat} {hist : History} {G : GState d} (hM : 0 < MAX)
    (hinv : Inv nf L MAX d bornOf hist G) : Inv nf L MAX d bornOf hist (advanceG L MAX d G) := by
  have hep := hinv.epochs
  refine ⟨?_, hinv.born, hinv.fresh, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; have := hep p hp; simp only [advanceG]; omega
  · simp only [advanceG]
    exact (treeSet_future hep (by simp)).symm
  · intro _
    simp only [advanceG, Nat.add_sub_cancel]
    exact hinv.curSet
  · intro ℓ hℓ
    simp only [advanceG]
    have hdiv := succ_div_pow G.cur ℓ
    split
    · next hz =>
      obtain ⟨hp, ht⟩ := genesis_open MAX d hM
      refine ⟨Nat.one_le_two_pow, ?_, ht⟩
      rw [treeSet_future hep (j := (G.cur + 1) / 2 ^ ℓ)]
      · exact hp
      · have := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hz)
        omega
    · next hz =>
      simp only [hz, ↓reduceIte, Nat.add_zero] at hdiv
      rw [hdiv]
      exact hinv.opens ℓ hℓ
  · intro b
    simp only [advanceG, List.map_append, List.mem_append]
    rw [hinv.keys b, stop_le_succ_iff]
    simp only [List.map_map, closing, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Function.comp_def]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨ℓ, ⟨hℓ, hz⟩, rfl⟩)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨by simp only; omega, Or.inr ⟨hz, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨hz, hr⟩⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨b.level, ⟨by omega, hz⟩, by rw [← hr]⟩
  · simp only [advanceG, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨hinv.keysNodup, ?_, ?_⟩
    · apply List.Pairwise.map _ (fun a b (h : a ≠ b) e => h (congrArg Block.level e))
      exact List.Pairwise.filter _ List.nodup_range
    · intro a ha b hb hab
      subst hab
      have hk := ((hinv.keys a).mp ha).2
      simp only [List.mem_map, closing, List.mem_filter, Function.comp_def] at hb
      obtain ⟨ℓ, -, rfl⟩ := hb
      have := (stop_le_iff ⟨ℓ, G.cur / 2 ^ ℓ⟩ G.cur).mp hk
      simp only at this
      omega
  · intro p hp
    simp only [advanceG, List.mem_append, List.mem_map, closing, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at hp
    rcases hp with hp | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩
    · exact hinv.closed p hp
    · obtain ⟨hbd, hpart, htail⟩ := hinv.opens ℓ (by omega)
      exact ⟨_, hbd, hpart, htail⟩
  · simp only [advanceG, List.length_append, List.length_map, hinv.count, closedCount, closing]
    rw [sum_succ_div]

/-! ## 7. Traces from genesis -/

/-- What reaches a validator: a spend with its per-level insertion witnesses, or the end of the
epoch. -/
inductive Event (Digest : Type) where
  | spend (s : Spend Digest) (w : Nat → LevelInsert Digest)
  | advance

/-- One event: a refused spend leaves the state and the history as they were; an accepted one is
appended to the history at the current epoch. -/
def stepEvent (bornOf : Nat → Nat) (st : VState Digest × History) : Event Digest → VState Digest × History
  | .advance => (stepAdvance HLeaf HNode L MAX d st.1, st.2)
  | .spend s w =>
    match stepInsert HLeaf HNode nf L MAX d bornOf st.1 s w with
    | some S' => (S', st.2 ++ [(s.key, st.1.cur)])
    | none => st

/-- The state and the history of accepted spends after a sequence of events from genesis. -/
def runEvents (bornOf : Nat → Nat) (es : List (Event Digest)) : VState Digest × History :=
  es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) (genesisState HLeaf HNode MAX d, [])

/-- Along any events from a state with an honest ghost: an honest ghost of the state reached, or a
Merkle collision computed from the ghosts' trees and the events' witnesses. -/
def traceG (bornOf : Nat → Nat) (hM : 0 < MAX) :
    (es : List (Event Digest)) → (st : VState Digest × History) → (G : GState d) →
    Inv nf L MAX d bornOf st.2 G → G.toV HLeaf HNode = st.1 →
    PSum {G' : GState d // Inv nf L MAX d bornOf (es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) st).2 G' ∧
        G'.toV HLeaf HNode = (es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) st).1}
      (MerkleCollision HLeaf HNode)
  | [], _, G, hinv, hG => .inl ⟨G, hinv, hG⟩
  | .advance :: es, st, G, hinv, hG =>
    traceG bornOf hM es (stepAdvance HLeaf HNode L MAX d st.1, st.2) (advanceG L MAX d G)
      (honestView_rollover_preserved nf L MAX d hM hinv) (by rw [advanceG_toV, hG])
  | .spend s w :: es, st, G, hinv, hG => by
    rw [List.foldl_cons]
    cases h : stepInsert HLeaf HNode nf L MAX d bornOf st.1 s w with
    | none =>
      have e : stepEvent HLeaf HNode nf L MAX d bornOf st (.spend s w) = st := by simp only [stepEvent, h]
      rw [e]
      exact traceG bornOf hM es st G hinv hG
    | some S' =>
      have e : stepEvent HLeaf HNode nf L MAX d bornOf st (.spend s w) = (S', st.2 ++ [(s.key, st.1.cur)]) := by
        simp only [stepEvent, h]
      rw [e]
      have hc : G.cur = st.1.cur := by rw [← hG]; rfl
      match honestView_insert_preserved HLeaf HNode nf L MAX d hinv s w (S' := S') (by rw [hG]; exact h) with
      | .inr col => exact .inr col
      | .inl ⟨G', hinv', hG'⟩ => exact traceG bornOf hM es (S', st.2 ++ [(s.key, st.1.cur)]) G' (hc ▸ hinv') hG'

/-- **Traces are sound.** From genesis, after any sequence of spends (each accepted or refused) and
rollovers, this computes an honest ghost of the validator's state for the history of accepted spends,
or a Merkle collision from the ghosts' trees and the witnesses. With `inv_consequences`: the
validator's view is `HonestView`, no note key is spent twice, and the state holds `L + 1` open runs,
two active sets and exactly `closedCount L cur ≤ 2 cur` closed roots. -/
def honestView_trace_sound (bornOf : Nat → Nat) (hM : 0 < MAX) (es : List (Event Digest)) :
    PSum {G : GState d // Inv nf L MAX d bornOf (runEvents HLeaf HNode nf L MAX d bornOf es).2 G ∧
        G.toV HLeaf HNode = (runEvents HLeaf HNode nf L MAX d bornOf es).1}
      (MerkleCollision HLeaf HNode) :=
  traceG HLeaf HNode nf L MAX d bornOf hM es (genesisState HLeaf HNode MAX d, []) (genesisG MAX d)
    (inv_genesis nf L MAX d bornOf hM) (genesisG_toV HLeaf HNode MAX d)

/-- **A note is spent once.** If `stepInsert` takes a spend whose key the history already has, this
is a Merkle collision, computed from the ghost's trees, the witnesses and the spend's openings: the
earlier spend is in the active window, which refuses the second, or in the closed block of the
cover that holds its epoch, whose tree the opening contradicts. -/
def routed_unique_spend {bornOf : Nat → Nat} {hist : History} {G : GState d}
    (hinv : Inv nf L MAX d bornOf hist G) (s : Spend Digest) (w : Nat → LevelInsert Digest)
    {S' : VState Digest} (hstep : stepInsert HLeaf HNode nf L MAX d bornOf (G.toV HLeaf HNode) s w = some S')
    (hprev : s.key ∈ hist.map Prod.fst) : MerkleCollision HLeaf HNode :=
  match honestView_insert_preserved HLeaf HNode nf L MAX d hinv s w hstep with
  | .inr col => col
  | .inl ⟨_, hinv', _⟩ => False.elim (by
      have h := hinv'.fresh
      rw [List.map_append, List.nodup_append] at h
      exact h.2.2 s.key hprev s.key (by simp) rfl)

/-- **No note key twice along a trace.** From genesis, after any sequence of spends (each accepted
or refused) and rollovers: the history of accepted spends has no note key twice, or a Merkle
collision computed from the ghosts' trees and the events' witnesses. -/
def history_unique_spends (bornOf : Nat → Nat) (hM : 0 < MAX) (es : List (Event Digest)) :
    PSum ((runEvents HLeaf HNode nf L MAX d bornOf es).2.map Prod.fst).Nodup
      (MerkleCollision HLeaf HNode) :=
  match honestView_trace_sound HLeaf HNode nf L MAX d bornOf hM es with
  | .inl ⟨_, hinv, _⟩ => .inl hinv.fresh
  | .inr col => .inr col

/-- An accepted spend with a lower bound of its note's birth epoch, whose witnesses verify is taken. With `inv_honestView` and
`routed_complete`, every unspent note of age below `2^L` has an accepted spend. -/
theorem stepInsert_of {bornOf : Nat → Nat} {S : VState Digest} {s : Spend Digest}
    {w : Nat → LevelInsert Digest}
    (hacc : accepts HLeaf HNode nf L d (S.view HLeaf HNode MAX d) s)
    (hb1 : s.born ≤ bornOf s.key) (hb2 : bornOf s.key ≤ S.cur)
    (hw : ∀ ℓ ≤ L, levelOk HLeaf HNode nf MAX d S s.key w ℓ = true) :
    stepInsert HLeaf HNode nf L MAX d bornOf S s w = some (recordSpend nf L S s.key w) := by
  have h1 := (acceptsB_iff HLeaf HNode nf L d _ s).mpr hacc
  have h2 : (List.range (L + 1)).all (levelOk HLeaf HNode nf MAX d S s.key w) = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact fun ℓ h => hw ℓ (by omega)
  simp [stepInsert, h1, h2, bornOk, hb1, hb2]

/-- A rollover that drops the outgoing epoch's set instead of keeping it as the previous one. -/
def stepAdvanceDrop (S : VState Digest) : VState Digest :=
  { stepAdvance HLeaf HNode L MAX d S with prevSet := [] }

/-- An insertion that takes each level's claimed root without `verifyBatchInsert`. -/
def stepInsertUnverified (bornOf : Nat → Nat) (S : VState Digest) (s : Spend Digest)
    (w : Nat → LevelInsert Digest) : Option (VState Digest) :=
  if acceptsB HLeaf HNode nf L d (S.view HLeaf HNode MAX d) s && bornOk bornOf S s then
    some (recordSpend nf L S s.key w)
  else none

end Validator

/-! ## 8. Teeth -/

/-- The partial tree of the one value `1` below `2`, with both slots in use. -/
theorem oneTree_open : PartitionsDomain 2 (oneTree.activeLeaves 2) [1] ∧ TailEmpty oneTree 2 := by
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

/-- **The previous epoch must stay active.** Key `7`, born at epoch 0, was spent at epoch 0; the
state `S` is the honest one for that history. After a rollover that drops the outgoing epoch's set,
the view accepts a second spend of the note at horizon 0 naming its true birth epoch 0 (empty cover,
active window `[0, 1]`). After `stepAdvance` the same spend is refused. -/
#tooth tooth_premature_drop : ∀ {Dg : Type} [DecidableEq Dg] (hl : GapLeaf → Dg) (hn : Dg → Dg → Dg),
    ∃ G : GState 1, Inv (fun _ _ _ => 1) 3 2 1 (fun _ => 0) [(7, 0)] G ∧
      accepts hl hn (fun _ _ _ => 1) 3 1 ((stepAdvanceDrop hl hn 3 2 1 (G.toV hl hn)).view hl hn 2 1) ⟨7, 0, 0, []⟩ ∧
      ¬ accepts hl hn (fun _ _ _ => 1) 3 1 ((stepAdvance hl hn 3 2 1 (G.toV hl hn)).view hl hn 2 1) ⟨7, 0, 0, []⟩ := by
  intro Dg _ hl hn
  refine ⟨⟨0, [], [1], fun _ => oneTree, fun _ => 2, []⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; exact Nat.le_refl _
  · intro p hp; simp at hp; subst hp; exact Nat.le_refl _
  · simp
  · rfl
  · intro h; simp at h
  · intro ℓ hℓ
    refine ⟨Nat.le_refl _, ?_, oneTree_open.2⟩
    have : treeSet (fun _ _ _ => 1) 3 [(7, 0)] ℓ (0 / 2 ^ ℓ) = [1] := by
      simp only [treeSet, List.filterMap_cons, List.filterMap_nil]
      simp [hℓ]
    exact this ▸ oneTree_open.1
  · intro b
    constructor
    · intro h; simp at h
    · rintro ⟨-, h⟩
      have := b.start_lt_stop
      simp only at h
      omega
  · simp
  · intro p hp; simp at hp
  · show 0 = closedCount 3 0
    decide
  · have hc : cover 3 0 0 = [] := by decide
    refine ⟨by simp, by simp [VState.view, stepAdvanceDrop, stepAdvance, GState.toV], by
      simp [VState.view, stepAdvanceDrop, stepAdvance, GState.toV], ?_, by simp [hc], ?_⟩
    · intro a _ _
      simp [View.active, VState.view, stepAdvanceDrop, stepAdvance, GState.toV]
    · intro i hi; simp [hc] at hi
  · rintro ⟨-, -, -, hwin, -⟩
    apply hwin 0 (Nat.le_refl _) (by simp [VState.view, stepAdvance, GState.toV])
    simp [View.active, VState.view, stepAdvance, GState.toV]

/-- **Ladder insertions must be verified.** From genesis (`L = 1`, one-slot trees), a spend of key
`7` born at epoch 0 is accepted at epoch 0 by an insertion that takes each level's claimed root
unverified: the witnesses claim the empty root and an empty proof. Two rollovers later, the closed
block `(1, 0)` holding epoch 0 has the empty root, and a second spend of the note naming its true
birth epoch 0 is accepted against that view. `stepInsert` refuses the same witnesses. -/
#tooth tooth_unverified_merge : ∀ {Dg : Type} [DecidableEq Dg] (hl : GapLeaf → Dg) (hn : Dg → Dg → Dg),
    stepInsert hl hn (fun _ _ _ => 1) 1 2 1 (fun _ => 0) (genesisState hl hn 2 1) ⟨7, 0, 0, []⟩
        (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩) = none ∧
    ∃ S₁, stepInsertUnverified hl hn (fun _ _ _ => 1) 1 2 1 (fun _ => 0) (genesisState hl hn 2 1)
        ⟨7, 0, 0, []⟩ (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩) = some S₁ ∧
      ∃ o : Opening Dg, accepts hl hn (fun _ _ _ => 1) 1 1
        ((stepAdvance hl hn 1 2 1 (stepAdvance hl hn 1 2 1 S₁)).view hl hn 2 1) ⟨7, 0, 2, [o]⟩ := by
  intro Dg _ hl hn
  have hacc0 : accepts hl hn (fun _ _ _ => 1) 1 1 ((genesisState hl hn 2 1).view hl hn 2 1)
      ⟨7, 0, 0, []⟩ := by
    have hc : cover 1 0 0 = [] := by decide
    refine ⟨by simp, by simp [VState.view, genesisState], by simp [VState.view, genesisState], ?_,
      by simp [hc], ?_⟩
    · intro a _ _; unfold View.active; split <;> simp [VState.view, genesisState]
    · intro i hi; simp [hc] at hi
  have hB := (acceptsB_iff hl hn (fun _ _ _ => 1) 1 1 _ _).mpr hacc0
  refine ⟨?_, ⟨recordSpend (fun _ _ _ => 1) 1 (genesisState hl hn 2 1) 7
    (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩), by
    simp only [stepInsertUnverified, hB, bornOk, Bool.true_and]; simp [genesisState], ?_⟩⟩
  · have hv : levelOk hl hn (fun _ _ _ => 1) 2 1 (genesisState hl hn 2 1) 7
        (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩) 0 = false := by
      simp [levelOk, verifyBatchInsert]
    have : (List.range (1 + 1)).all (levelOk hl hn (fun _ _ _ => 1) 2 1 (genesisState hl hn 2 1) 7
        (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩)) = false := by
      simp only [List.all_eq_false, List.mem_range]
      exact ⟨0, by omega, by simp [hv]⟩
    simp [stepInsert, this]
  · obtain ⟨o, ho⟩ := Opening.exists hl hn (honest_genesis (MAX := 2) (by decide) 1)
      (x := 1) (by decide) (by decide) (by simp)
    refine ⟨o, ?_⟩
    have hc : cover 1 0 2 = [⟨1, 0⟩] := by decide
    have hroot : ((stepAdvance hl hn 1 2 1 (stepAdvance hl hn 1 2 1
        (recordSpend (fun _ _ _ => 1) 1 (genesisState hl hn 2 1) 7
          (fun _ => ⟨genesisRoot hl hn 2 1, 1, []⟩)))).view hl hn 2 1).root ⟨1, 0⟩ =
        (genesisTree 2 1).root hl hn := by
      simp [VState.view, stepAdvance, closing, findRoot, recordSpend, genesisState, List.range_succ,
        genesisRoot]
    refine ⟨by simp, by simp [VState.view, stepAdvance, recordSpend, genesisState], by
      simp [VState.view, stepAdvance, recordSpend, genesisState], ?_, by simp [hc], ?_⟩
    · intro a _ _
      simp [View.active, VState.view, stepAdvance, recordSpend, genesisState]
    · intro i hi _
      simp only [hc, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      simp only [hc, List.getElem_cons_zero]
      rw [hroot]
      exact ho

#assert_std_axioms stop_le_iff succ_div_pow stop_le_succ_iff treeSet_future treeSet_snoc
  sum_succ_div findRoot_mem findRoot_of_mem findRoot_rootsOf acceptsB_iff genesis_open inv_genesis
  inv_honestView inv_consequences openingCollision levelTrees honestView_insert_preserved advanceG_toV
  honestView_rollover_preserved closedCount_le traceG honestView_trace_sound routed_unique_spend
  history_unique_spends stepInsert_of
  oneTree_open tooth_premature_drop tooth_unverified_merge

end PanZk.Pool.RoutedNullifiers.Step
