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

* `inv_genesis`, `inv_insert`, `inv_advance`: `Inv` (the state is the honest one for the history of
  accepted spends) holds at genesis, after an accepted spend unless the witnesses exhibit a Merkle
  collision, and after every rollover.
* `inv_honestView`: an invariant state's view is `HonestView`, so `routed_unique_spend` and
  `routed_complete` apply to what a validator holds.
* `honestView_trace_sound`: from genesis, any sequence of spends (accepted or refused) and rollovers
  leaves an invariant state whose accepted spends form a `RunLB` (`Run` with a lower bound of the
  birth epoch; `Run.toLB`), with no note key spent twice (`history_unique_spends_lb`), or a Merkle
  collision. The state has `L + 1` open runs, two active sets and exactly
  `Σ_{ℓ ≤ L} ⌊cur / 2^ℓ⌋ ≤ 2 cur` closed roots (`closed_length`, `closedCount_le`).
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

/-! ## 4. The invariant -/

/-- The number of closed blocks of levels `≤ L` at epoch `c`. -/
def closedCount (c : Nat) : Nat := ((List.range (L + 1)).map fun ℓ => c / 2 ^ ℓ).sum

/-- The state is the honest one for `hist`: active sets are the history's level-0 sets, each open
block's root and slot belong to an honest partial tree of its values, `closed` has exactly one entry
per closed block of the ladder, and each closed root is the root of an honest tree. -/
structure Inv (hist : History) (S : VState Digest) : Prop where
  epochs : ∀ p ∈ hist, p.2 ≤ S.cur
  curSet : S.curSet = treeSet nf L hist 0 S.cur
  prevSet : 1 ≤ S.cur → S.prevSet = treeSet nf L hist 0 (S.cur - 1)
  opens : ∀ ℓ ≤ L, ∃ t : MTree d, t.root HLeaf HNode = (S.opens ℓ).root ∧ (S.opens ℓ).next ≤ 2 ^ d ∧
    PartitionsDomain MAX (t.activeLeaves (S.opens ℓ).next) (treeSet nf L hist ℓ (S.cur / 2 ^ ℓ)) ∧
    TailEmpty t (S.opens ℓ).next
  keys : ∀ b, b ∈ S.closed.map Prod.fst ↔ b.level ≤ L ∧ b.stop ≤ S.cur
  keysNodup : (S.closed.map Prod.fst).Nodup
  closed : ∀ p ∈ S.closed, ∃ t : MTree d, t.root HLeaf HNode = p.2 ∧
    HonestTree MAX t (treeSet nf L hist p.1.level p.1.run)
  count : S.closed.length = closedCount L S.cur

theorem genesis_open (hM : 0 < MAX) :
    PartitionsDomain MAX ((genesisTree MAX d).activeLeaves 1) [] ∧ TailEmpty (genesisTree MAX d) 1 := by
  refine ⟨?_, fun i h1 h2 => genesisTree_get_pos MAX d i (by omega) h2⟩
  have : (genesisTree MAX d).activeLeaves 1 = [⟨0, MAX⟩] := by
    simp [MTree.activeLeaves, genesisTree_get_zero]
  rw [this]
  exact genesis_partitions_domain hM

theorem treeSet_nil (ℓ j : Nat) : treeSet nf L [] ℓ j = [] := by simp [treeSet]

/-- **Genesis.** -/
theorem inv_genesis (hM : 0 < MAX) :
    Inv HLeaf HNode nf L MAX d [] (genesisState HLeaf HNode MAX d) := by
  refine ⟨fun p hp => (by cases hp), (by simp [genesisState, treeSet_nil]), ?_, ?_, ?_,
    (by simp [genesisState]), ?_, ?_⟩
  · intro h; simp [genesisState] at h
  · intro ℓ _
    obtain ⟨hp, ht⟩ := genesis_open MAX d hM
    refine ⟨genesisTree MAX d, rfl, Nat.one_le_two_pow, ?_, ht⟩
    simpa [genesisState, treeSet_nil] using hp
  · intro b
    simp only [genesisState, List.map_nil, List.not_mem_nil, false_iff, not_and]
    intro _ h
    have := b.start_lt_stop
    omega
  · intro p hp; simp [genesisState] at hp
  · simp only [genesisState, List.length_nil, closedCount, Nat.zero_div]
    exact (sum_map_zero _).symm

/-- **An invariant state's view is the honest view.** -/
theorem inv_honestView {hist : History} {S : VState Digest}
    (hinv : Inv HLeaf HNode nf L MAX d hist S) :
    HonestView HLeaf HNode nf L MAX d hist (S.view HLeaf HNode MAX d) := by
  refine ⟨hinv.curSet, hinv.prevSet, ?_⟩
  intro b hl hs
  obtain ⟨r, hr⟩ := findRoot_of_mem ((hinv.keys b).mpr ⟨hl, hs⟩)
  obtain ⟨t, ht, hh⟩ := hinv.closed _ (findRoot_mem hr)
  refine ⟨t, ?_, hh⟩
  simp only [VState.view, hr, Option.getD_some]
  exact ht

/-! ## 5. Preservation -/

/-- **Insertion preserves the invariant.** If `stepInsert` takes the spend, the new state is the
honest one for the history extended by it, the spend was accepted against the honest view and named
a lower bound of its note's birth epoch, at or before which the note exists; or the witnesses
exhibit a Merkle collision. -/
theorem inv_insert {bornOf : Nat → Nat} {hist : History} {S S' : VState Digest} {s : Spend Digest}
    {w : Nat → LevelInsert Digest} (hinv : Inv HLeaf HNode nf L MAX d hist S)
    (hstep : stepInsert HLeaf HNode nf L MAX d bornOf S s w = some S') :
    (Inv HLeaf HNode nf L MAX d (hist ++ [(s.key, S.cur)]) S' ∧ S'.cur = S.cur ∧
      s.born ≤ bornOf s.key ∧ bornOf s.key ≤ S.cur ∧
      accepts HLeaf HNode nf L d (S.view HLeaf HNode MAX d) s) ∨
    Nonempty (MerkleCollision HLeaf HNode) := by
  unfold stepInsert at hstep
  split at hstep
  · next hc =>
    cases hstep
    simp only [Bool.and_eq_true, bornOk, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨hacc, hb1, hb2⟩, hlev⟩ := hc
    by_cases hcol : Nonempty (MerkleCollision HLeaf HNode)
    · exact Or.inr hcol
    left
    -- every level's verified insertion lands on an honest tree
    have hopen : ∀ ℓ ≤ L, ∃ t : MTree d, t.root HLeaf HNode = (w ℓ).postRoot ∧ (w ℓ).postNext ≤ 2 ^ d ∧
        PartitionsDomain MAX (t.activeLeaves (w ℓ).postNext)
          (treeSet nf L hist ℓ (S.cur / 2 ^ ℓ) ++ [nf s.key ℓ (S.cur / 2 ^ ℓ)]) ∧
        TailEmpty t (w ℓ).postNext := by
      intro ℓ hℓ
      obtain ⟨t, hroot, hbd, hpart, htail⟩ := hinv.opens ℓ hℓ
      have hv := hlev ℓ (by omega)
      simp only [levelOk, ← hroot] at hv
      match batch_insert_sound_or_collision HLeaf HNode MAX d t _ _ _ _ _ _ hbd hpart htail hv with
      | .inr col => exact absurd ⟨col⟩ hcol
      | .inl v => exact ⟨v.postTree, v.postRootEq, v.postBound, v.postPartition, v.postTailEmpty⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.count⟩, rfl, hb1, hb2,
      (acceptsB_iff HLeaf HNode nf L d _ s).mp hacc⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hinv.epochs p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact Nat.le_refl _
    · simp only [recordSpend, treeSet_snoc, hinv.curSet]
      simp
    · intro h1
      simp only [recordSpend] at h1 ⊢
      rw [hinv.prevSet h1, treeSet_snoc]
      have : S.cur ≠ S.cur - 1 := by omega
      simp [this]
    · intro ℓ hℓ
      obtain ⟨t, h1, h2, h3, h4⟩ := hopen ℓ hℓ
      refine ⟨t, ?_, ?_, ?_, ?_⟩ <;> simp only [recordSpend, hℓ, ↓reduceIte]
      · exact h1
      · exact h2
      · rw [treeSet_snoc]; simpa [hℓ] using h3
      · exact h4
    · exact hinv.keys
    · exact hinv.keysNodup
    · intro p hp
      obtain ⟨t, ht, hh⟩ := hinv.closed p hp
      refine ⟨t, ht, ?_⟩
      have hk := (hinv.keys p.1).mp (List.mem_map_of_mem hp)
      have hlt := (stop_le_iff p.1 S.cur).mp hk.2
      rw [treeSet_snoc]
      have : ¬ (p.1.level ≤ L ∧ S.cur / 2 ^ p.1.level = p.1.run) := by omega
      simpa [this] using hh
  · cases hstep

/-- **Rollover preserves the invariant.** -/
theorem inv_advance {hist : History} {S : VState Digest} (hM : 0 < MAX)
    (hinv : Inv HLeaf HNode nf L MAX d hist S) :
    Inv HLeaf HNode nf L MAX d hist (stepAdvance HLeaf HNode L MAX d S) := by
  have hep := hinv.epochs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; have := hep p hp; simp only [stepAdvance]; omega
  · simp only [stepAdvance]
    exact (treeSet_future hep (by simp)).symm
  · intro _
    simp only [stepAdvance, Nat.add_sub_cancel]
    exact hinv.curSet
  · intro ℓ hℓ
    simp only [stepAdvance]
    have hdiv := succ_div_pow S.cur ℓ
    split
    · next hz =>
      obtain ⟨hp, ht⟩ := genesis_open MAX d hM
      refine ⟨genesisTree MAX d, rfl, Nat.one_le_two_pow, ?_, ht⟩
      rw [treeSet_future hep (j := (S.cur + 1) / 2 ^ ℓ)]
      · exact hp
      · have := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hz)
        omega
    · next hz =>
      simp only [hz, ↓reduceIte, Nat.add_zero] at hdiv
      rw [hdiv]
      exact hinv.opens ℓ hℓ
  · intro b
    simp only [stepAdvance, List.map_append, List.mem_append]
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
  · simp only [stepAdvance, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨hinv.keysNodup, ?_, ?_⟩
    · apply List.Pairwise.map _ (fun a b (h : a ≠ b) e => h (congrArg Block.level e))
      exact List.Pairwise.filter _ List.nodup_range
    · intro a ha b hb hab
      subst hab
      have hk := ((hinv.keys a).mp ha).2
      simp only [List.mem_map, closing, List.mem_filter, Function.comp_def] at hb
      obtain ⟨ℓ, -, rfl⟩ := hb
      have := (stop_le_iff ⟨ℓ, S.cur / 2 ^ ℓ⟩ S.cur).mp hk
      simp only at this
      omega
  · intro p hp
    simp only [stepAdvance, List.mem_append, List.mem_map, closing, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at hp
    rcases hp with hp | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩
    · exact hinv.closed p hp
    · obtain ⟨t, hroot, hbd, hpart, htail⟩ := hinv.opens ℓ (by omega)
      exact ⟨t, hroot, _, hbd, hpart, htail⟩
  · simp only [stepAdvance, List.length_append, List.length_map, hinv.count, closedCount, closing]
    rw [sum_succ_div]

/-! ## 6. Memory -/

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

/-! ## 7. Runs whose spends name a lower bound of the birth epoch -/

/-- `Run` with `s.born ≤ bornOf s.key ≤ cur` in place of `s.born = bornOf s.key`. -/
inductive RunLB (bornOf : Nat → Nat) : History → Prop
  | nil : RunLB bornOf []
  | snoc {hist : History} (V : View Digest) (s : Spend Digest) :
      RunLB bornOf hist →
      (∀ p ∈ hist, p.2 ≤ V.cur) →
      HonestView HLeaf HNode nf L MAX d hist V →
      s.born ≤ bornOf s.key → bornOf s.key ≤ V.cur →
      accepts HLeaf HNode nf L d V s →
      RunLB bornOf (hist ++ [(s.key, V.cur)])

theorem RunLB.born_le {bornOf : Nat → Nat} {hist : History}
    (hr : RunLB HLeaf HNode nf L MAX d bornOf hist) : ∀ p ∈ hist, bornOf p.1 ≤ p.2 := by
  induction hr with
  | nil => intro p hp; cases hp
  | snoc V s _ _ _ _ hb2 _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hb2

/-- A run that names an equal birth epoch names a lower bound. -/
theorem Run.toLB {bornOf : Nat → Nat} {hist : History}
    (hr : Run HLeaf HNode nf bornOf L MAX d hist) : RunLB HLeaf HNode nf L MAX d bornOf hist := by
  induction hr with
  | nil => exact RunLB.nil
  | snoc V s _ hmono hv hb hacc ih =>
    exact RunLB.snoc V s ih hmono hv (Nat.le_of_eq hb) (hb ▸ Nat.le_trans hacc.1 hacc.2.1) hacc

/-- **No double spend along such a run** (`history_unique_spends` for lower bounds). -/
theorem history_unique_spends_lb {bornOf : Nat → Nat} {hist : History}
    (hr : RunLB HLeaf HNode nf L MAX d bornOf hist) :
    (∀ (i j : Nat) (hi : i < hist.length) (hj : j < hist.length),
      i < j → hist[i].1 ≠ hist[j].1) ∨ Nonempty (MerkleCollision HLeaf HNode) := by
  induction hr with
  | nil => left; intro i j hi; simp at hi
  | snoc V s hrun hmono hv hb1 hb2 hacc ih =>
    rename_i hist0
    rcases ih with ih | col
    · by_cases hdup : ∃ p ∈ hist0, p.1 = s.key
      · obtain ⟨p, hp, hk⟩ := hdup
        right
        have hpm : (s.key, p.2) ∈ hist0 := by rw [← hk]; exact hp
        have hbp : s.born ≤ p.2 := Nat.le_trans hb1 (by rw [← hk]; exact RunLB.born_le HLeaf HNode nf L MAX d hrun p hp)
        exact routed_unique_spend hv hpm hbp (hmono p hp) hacc
      · left
        intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        rw [List.getElem_append_left (by omega)]
        by_cases hjl : j < hist0.length
        · rw [List.getElem_append_left hjl]; exact ih i j (by omega) hjl hij
        · rw [List.getElem_append_right (by omega)]
          have hj' : j - hist0.length = 0 := by omega
          simp only [hj', List.getElem_singleton]
          intro heq
          exact hdup ⟨hist0[i], List.getElem_mem _, heq⟩
    · right; exact col

/-! ## 8. Traces from genesis -/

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

theorem good_step {bornOf : Nat → Nat} (hM : 0 < MAX) {st : VState Digest × History}
    (hinv : Inv HLeaf HNode nf L MAX d st.2 st.1) (hrun : RunLB HLeaf HNode nf L MAX d bornOf st.2)
    (e : Event Digest) :
    (Inv HLeaf HNode nf L MAX d (stepEvent HLeaf HNode nf L MAX d bornOf st e).2
        (stepEvent HLeaf HNode nf L MAX d bornOf st e).1 ∧
      RunLB HLeaf HNode nf L MAX d bornOf (stepEvent HLeaf HNode nf L MAX d bornOf st e).2) ∨
    Nonempty (MerkleCollision HLeaf HNode) := by
  cases e with
  | advance => exact Or.inl ⟨inv_advance HLeaf HNode nf L MAX d hM hinv, hrun⟩
  | spend s w =>
    cases h : stepInsert HLeaf HNode nf L MAX d bornOf st.1 s w with
    | none => simp only [stepEvent, h]; exact Or.inl ⟨hinv, hrun⟩
    | some S' =>
      simp only [stepEvent, h]
      rcases inv_insert HLeaf HNode nf L MAX d hinv h with ⟨hinv', -, hb1, hb2, hacc⟩ | col
      · exact Or.inl ⟨hinv', RunLB.snoc (st.1.view HLeaf HNode MAX d) s hrun hinv.epochs
          (inv_honestView HLeaf HNode nf L MAX d hinv) hb1 hb2 hacc⟩
      · exact Or.inr col

theorem good_fold {bornOf : Nat → Nat} (hM : 0 < MAX) :
    ∀ (es : List (Event Digest)) (st : VState Digest × History),
    Inv HLeaf HNode nf L MAX d st.2 st.1 → RunLB HLeaf HNode nf L MAX d bornOf st.2 →
    (Inv HLeaf HNode nf L MAX d (es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) st).2
        (es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) st).1 ∧
      RunLB HLeaf HNode nf L MAX d bornOf (es.foldl (stepEvent HLeaf HNode nf L MAX d bornOf) st).2) ∨
    Nonempty (MerkleCollision HLeaf HNode)
  | [], _, hinv, hrun => Or.inl ⟨hinv, hrun⟩
  | e :: es, st, hinv, hrun => by
    rcases good_step HLeaf HNode nf L MAX d hM hinv hrun e with ⟨hinv', hrun'⟩ | col
    · exact good_fold hM es _ hinv' hrun'
    · exact Or.inr col

/-- **Traces are sound.** From genesis, after any sequence of spends (each accepted or refused) and
rollovers, the validator's state is the honest one for the history of accepted spends, so its view
is `HonestView` (and `routed_unique_spend`, `routed_complete` apply to it); the accepted spends form a
`RunLB`, no note key among them repeats; and the state holds `L + 1` open runs, the level-0 sets of two
epochs and exactly `closedCount L cur ≤ 2 cur` closed roots. Or some witness exhibited a Merkle
collision. -/
theorem honestView_trace_sound (hM : 0 < MAX) (bornOf : Nat → Nat) (es : List (Event Digest)) :
    (Inv HLeaf HNode nf L MAX d (runEvents HLeaf HNode nf L MAX d bornOf es).2
        (runEvents HLeaf HNode nf L MAX d bornOf es).1 ∧
      HonestView HLeaf HNode nf L MAX d (runEvents HLeaf HNode nf L MAX d bornOf es).2
        ((runEvents HLeaf HNode nf L MAX d bornOf es).1.view HLeaf HNode MAX d) ∧
      RunLB HLeaf HNode nf L MAX d bornOf (runEvents HLeaf HNode nf L MAX d bornOf es).2 ∧
      (∀ (i j : Nat) (hi : i < (runEvents HLeaf HNode nf L MAX d bornOf es).2.length)
        (hj : j < (runEvents HLeaf HNode nf L MAX d bornOf es).2.length),
        i < j → (runEvents HLeaf HNode nf L MAX d bornOf es).2[i].1 ≠
          (runEvents HLeaf HNode nf L MAX d bornOf es).2[j].1) ∧
      (runEvents HLeaf HNode nf L MAX d bornOf es).1.closed.length =
        closedCount L (runEvents HLeaf HNode nf L MAX d bornOf es).1.cur ∧
      (runEvents HLeaf HNode nf L MAX d bornOf es).1.closed.length ≤
        2 * (runEvents HLeaf HNode nf L MAX d bornOf es).1.cur) ∨
    Nonempty (MerkleCollision HLeaf HNode) := by
  rcases good_fold HLeaf HNode nf L MAX d (bornOf := bornOf) hM es (genesisState HLeaf HNode MAX d, [])
      (inv_genesis HLeaf HNode nf L MAX d hM) RunLB.nil with ⟨hinv, hrun⟩ | col
  · rcases history_unique_spends_lb HLeaf HNode nf L MAX d hrun with huniq | col
    · refine Or.inl ⟨hinv, inv_honestView HLeaf HNode nf L MAX d hinv, hrun, huniq, hinv.count, ?_⟩
      exact Nat.le_trans (Nat.le_of_eq hinv.count) (closedCount_le L _)
    · exact Or.inr col
  · exact Or.inr col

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

/-! ## 9. Teeth -/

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
    ∃ S : VState Dg, Inv hl hn (fun _ _ _ => 1) 3 2 1 [(7, 0)] S ∧
      accepts hl hn (fun _ _ _ => 1) 3 1 ((stepAdvanceDrop hl hn 3 2 1 S).view hl hn 2 1) ⟨7, 0, 0, []⟩ ∧
      ¬ accepts hl hn (fun _ _ _ => 1) 3 1 ((stepAdvance hl hn 3 2 1 S).view hl hn 2 1) ⟨7, 0, 0, []⟩ := by
  intro Dg _ hl hn
  refine ⟨⟨0, [], [1], fun _ => ⟨oneTree.root hl hn, 2⟩, []⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; exact Nat.le_refl _
  · rfl
  · intro h; simp at h
  · intro ℓ hℓ
    refine ⟨oneTree, rfl, Nat.le_refl _, ?_, oneTree_open.2⟩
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
    refine ⟨by simp, by simp [VState.view, stepAdvanceDrop, stepAdvance], by
      simp [VState.view, stepAdvanceDrop, stepAdvance], ?_, by simp [hc], ?_⟩
    · intro a _ _
      simp [View.active, VState.view, stepAdvanceDrop, stepAdvance]
    · intro i hi; simp [hc] at hi
  · rintro ⟨-, -, -, hwin, -⟩
    apply hwin 0 (Nat.le_refl _) (by simp [VState.view, stepAdvance])
    simp [View.active, VState.view, stepAdvance]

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
  sum_succ_div findRoot_mem findRoot_of_mem acceptsB_iff genesis_open inv_genesis inv_honestView
  inv_insert inv_advance closedCount_le RunLB.born_le Run.toLB history_unique_spends_lb good_step
  good_fold honestView_trace_sound stepInsert_of
  oneTree_open tooth_premature_drop tooth_unverified_merge

end PanZk.Pool.RoutedNullifiers.Step
