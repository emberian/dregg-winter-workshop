-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SortedGapNft
import Dsig.Tactics.StdAxioms

/-!
# Horizon-routed nullifiers on a power-of-two epoch ladder

A note has one nullifier per *block* of a ladder of epoch runs. The block `(ℓ, j)` of level
`ℓ ≤ L` covers the epochs `[j·2^ℓ, (j+1)·2^ℓ)`, and the note's value there is `nf k ℓ j` for its
nullifier key `k`. A spend mined in epoch `e` is routed into one block per level, `(ℓ, e / 2^ℓ)`,
and publishes the value of each. When a block's last epoch ends, its values are sorted into a
sorted-gap tree (`PanZk.Zkvm.SortedGapNft`) and the block is summarized by the tree's root.

A spend built at horizon `h` proves that its note was not spent in `[born, h)` by one interval
non-membership opening `lo < nf < hi` per block of `cover L born h`, a partition of `[born, h)` into
aligned ladder blocks (`cover_chain`). Validators check the epochs `[h, c]` (`c ≤ h + 1`) against
the level-0 trees of the two active epochs, which are the only trees they hold in full; every
older block is a root (`View`).

* `cover_length_le`: a note of age `h - born < 2^m` (`m ≤ L`) needs at most `2 m` openings.
* `cover_level_le`, `cover_stop_le`: every block of the cover is on the ladder and closed by `h`.
* `meeting_block_unique`: an epoch of `[born, h)` lies in exactly one block of the cover.
* `routed_unique_spend`: a spend of a note already spent at `e₁ ≤ c` is accepted against the
  honest view only with a Merkle collision. Either `e₁` is in the active window `[h, c]`, where the
  level-0 tree of `e₁` holds the earlier value, or the cover has the block `(ℓ*, e₁ / 2^ℓ*)`, whose
  closed tree holds `nf k ℓ* (e₁ / 2^ℓ*)`, contradicting the opening `lo < nf < hi`.
* `history_unique_spends`: along a run of accepted spends, each naming the birth epoch its note
  commitment fixes, no note key is spent twice without a Merkle collision.
* `honestView_spend`, `honestView_rollover`: the honest view is maintained. A spend appends its
  level-0 value to the current set and leaves every closed root alone; at the end of an epoch the
  current set becomes the previous one and the blocks that end there get the roots of their trees.
* `late_born_double_spend`: a spend allowed to name a later birth epoch than its note's is a
  double spend the honest view accepts, which is why `Run` binds `born` to the note.
* `routed_complete`: an unspent note of any age below `2^L` has an accepted spend with at most
  `2 m` openings for age `< 2^m`, unless a spend of the history has a nullifier equal to one of
  the note's; `genesis_spend_accepted` instantiates every hypothesis.
-/

namespace PanZk.Pool.RoutedNullifiers

open PanZk.Zkvm.SortedGapNft

set_option autoImplicit false

/-! ## 1. The ladder -/

/-- The block of level `level` and run `run`: epochs `[run·2^level, (run+1)·2^level)`. -/
structure Block where
  level : Nat
  run : Nat
  deriving DecidableEq, Repr

def Block.start (b : Block) : Nat := b.run * 2 ^ b.level
def Block.stop (b : Block) : Nat := (b.run + 1) * 2 ^ b.level
def Block.Contains (b : Block) (e : Nat) : Prop := b.start ≤ e ∧ e < b.stop

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

theorem Block.start_lt_stop (b : Block) : b.start < b.stop := by
  have h := pow_two_pos b.level
  simp only [Block.start, Block.stop, Nat.succ_mul]
  omega

/-- A block holds epoch `e` exactly when `e` is routed into it: `e / 2^ℓ = j`. -/
theorem Block.contains_iff (b : Block) (e : Nat) : b.Contains e ↔ e / 2 ^ b.level = b.run := by
  have hp := pow_two_pos b.level
  constructor
  · rintro ⟨h1, h2⟩
    have a : b.run ≤ e / 2 ^ b.level := (Nat.le_div_iff_mul_le hp).mpr h1
    have c : e / 2 ^ b.level < b.run + 1 := (Nat.div_lt_iff_lt_mul hp).mpr h2
    omega
  · intro h
    refine ⟨?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_eq h.symm)
    · exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)

/-! ## 2. Chains of blocks -/

/-- `Chain a h bs`: the blocks `bs` tile `[a, h)` from left to right. -/
inductive Chain : Nat → Nat → List Block → Prop
  | nil (a : Nat) : Chain a a []
  | cons {a h : Nat} (b : Block) (bs : List Block) :
      b.start = a → Chain b.stop h bs → Chain a h (b :: bs)

theorem Chain.le {a h : Nat} {bs : List Block} (hc : Chain a h bs) : a ≤ h := by
  induction hc with
  | nil => exact Nat.le_refl _
  | cons b _ hs _ ih => have := b.start_lt_stop; omega

theorem Chain.start_ge {a h : Nat} {bs : List Block} (hc : Chain a h bs) :
    ∀ b ∈ bs, a ≤ b.start ∧ b.stop ≤ h := by
  induction hc with
  | nil => intro b hb; cases hb
  | cons b' _ hs htail ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨Nat.le_of_eq hs.symm, htail.le⟩
    · have hb2 := ih b hmem
      have := b'.start_lt_stop
      exact ⟨by omega, hb2.2⟩

theorem Chain.mem_iff {a h : Nat} {bs : List Block} (hc : Chain a h bs) (e : Nat) :
    (∃ b ∈ bs, b.Contains e) ↔ a ≤ e ∧ e < h := by
  induction hc with
  | nil => simp
  | cons b bs hs htail ih =>
    constructor
    · rintro ⟨b', hb', hce⟩
      rcases List.mem_cons.mp hb' with rfl | hmem
      · exact ⟨by have := hce.1; omega, by have := hce.2; have := htail.le; omega⟩
      · have := (ih.mp ⟨b', hmem, hce⟩)
        have := b.start_lt_stop
        omega
    · rintro ⟨h1, h2⟩
      by_cases hlt : e < b.stop
      · exact ⟨b, List.mem_cons_self, by omega, hlt⟩
      · rcases ih.mpr ⟨by omega, h2⟩ with ⟨b', hb', hce⟩
        exact ⟨b', List.mem_cons_of_mem _ hb', hce⟩

/-- Distinct blocks of a chain are disjoint: at most one of them holds a given epoch. -/
theorem Chain.unique {a h : Nat} {bs : List Block} (hc : Chain a h bs) {e : Nat} :
    ∀ b₁ ∈ bs, ∀ b₂ ∈ bs, b₁.Contains e → b₂.Contains e → b₁ = b₂ := by
  induction hc with
  | nil => intro b₁ hb; cases hb
  | cons b bs hs htail ih =>
    intro b₁ hb₁ b₂ hb₂ hc₁ hc₂
    have hfar : ∀ b' ∈ bs, b'.Contains e → ¬ b.Contains e := by
      intro b' hb' hce hcb
      have := (htail.start_ge b' hb').1
      have := hce.1
      have := hcb.2
      omega
    rcases List.mem_cons.mp hb₁ with rfl | hm₁ <;> rcases List.mem_cons.mp hb₂ with rfl | hm₂
    · rfl
    · exact absurd hc₁ (hfar b₂ hm₂ hc₂)
    · exact absurd hc₂ (hfar b₁ hm₁ hc₁)
    · exact ih b₁ hm₁ b₂ hm₂ hc₁ hc₂

theorem Chain.congr_right {a h h' : Nat} {bs : List Block} (hc : Chain a h bs) (e : h = h') :
    Chain a h' bs := e ▸ hc

/-! ## 3. The cover of `[born, h)` -/

/-- Descending phase: tile `[q·2^i, q·2^i + r)`, `r < 2^i`, by blocks of levels `i - 1, …, 0`. -/
def down : Nat → Nat → Nat → List Block
  | 0, _, _ => []
  | i + 1, q, r =>
    if 2 ^ i ≤ r then ⟨i, 2 * q⟩ :: down i (2 * q + 1) (r - 2 ^ i) else down i (2 * q) r

/-- `m` consecutive blocks of level `ℓ` from run `q`. -/
def runOf (ℓ : Nat) : Nat → Nat → List Block
  | _, 0 => []
  | q, m + 1 => ⟨ℓ, q⟩ :: runOf ℓ (q + 1) m

/-- Ascending phase from run `q` of level `ℓ` towards `h`, with `n` levels left below the top
`L = ℓ + n`. A run of odd index is taken whole; an even one is merged into its parent. At the top
level the remainder is whole top blocks and a descent. -/
def up : Nat → Nat → Nat → Nat → List Block
  | 0, ℓ, q, h =>
    let m := (h - q * 2 ^ ℓ) / 2 ^ ℓ
    runOf ℓ q m ++ down ℓ (q + m) (h - (q + m) * 2 ^ ℓ)
  | n + 1, ℓ, q, h =>
    if h < q * 2 ^ ℓ + 2 ^ ℓ then down ℓ q (h - q * 2 ^ ℓ)
    else if q % 2 = 1 then ⟨ℓ, q⟩ :: up n (ℓ + 1) ((q + 1) / 2) h
    else up n (ℓ + 1) (q / 2) h

/-- The blocks whose openings show that a note born at `born` was unspent in `[born, h)`. -/
def cover (L born h : Nat) : List Block := up L 0 born h

theorem two_mul_pow (q i : Nat) : (2 * q) * 2 ^ i = 2 * (q * 2 ^ i) := Nat.mul_assoc 2 q _

theorem two_mul_add_one_pow (q i : Nat) : (2 * q + 1) * 2 ^ i = 2 * (q * 2 ^ i) + 2 ^ i := by
  rw [Nat.add_mul, Nat.one_mul, two_mul_pow]

theorem mul_pow_succ' (q i : Nat) : q * 2 ^ (i + 1) = 2 * (q * 2 ^ i) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ i) 2]

theorem half_mul_pow (c ℓ : Nat) (hc : c % 2 = 0) : (c / 2) * 2 ^ (ℓ + 1) = c * 2 ^ ℓ := by
  have e : c = 2 * (c / 2) := by omega
  rw [mul_pow_succ', ← Nat.mul_assoc]
  exact congrArg (· * 2 ^ ℓ) e.symm

theorem down_chain : ∀ (i q r : Nat), r < 2 ^ i → Chain (q * 2 ^ i) (q * 2 ^ i + r) (down i q r)
  | 0, q, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this
    exact Chain.nil _
  | i + 1, q, r, hr => by
    have hP : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have hs := mul_pow_succ' q i
    unfold down
    by_cases hb : 2 ^ i ≤ r
    · simp only [hb, ↓reduceIte]
      have ih := down_chain i (2 * q + 1) (r - 2 ^ i) (by omega)
      refine Chain.cons ⟨i, 2 * q⟩ _ ?_ ?_
      · show (2 * q) * 2 ^ i = q * 2 ^ (i + 1)
        rw [two_mul_pow, hs]
      · show Chain ((2 * q + 1) * 2 ^ i) _ _
        refine ih.congr_right ?_
        rw [two_mul_add_one_pow, hs]; omega
    · simp only [hb, ↓reduceIte]
      have ih := down_chain i (2 * q) r (by omega)
      rw [two_mul_pow, ← hs] at ih
      exact ih

theorem runOf_chain (ℓ : Nat) : ∀ (q m : Nat), Chain (q * 2 ^ ℓ) ((q + m) * 2 ^ ℓ) (runOf ℓ q m)
  | q, 0 => by simp only [Nat.add_zero, runOf]; exact Chain.nil _
  | q, m + 1 => by
    refine Chain.cons ⟨ℓ, q⟩ _ rfl ?_
    have ih := runOf_chain ℓ (q + 1) m
    have e : q + 1 + m = q + (m + 1) := by omega
    rw [e] at ih
    exact ih

theorem up_chain : ∀ (n ℓ q h : Nat), q * 2 ^ ℓ ≤ h → Chain (q * 2 ^ ℓ) h (up n ℓ q h)
  | 0, ℓ, q, h, hle => by
    have hP := pow_two_pos ℓ
    simp only [up]
    generalize hD : h - q * 2 ^ ℓ = D
    have hdm := Nat.div_add_mod D (2 ^ ℓ)
    have hml := Nat.mod_lt D hP
    have e1 : (q + D / 2 ^ ℓ) * 2 ^ ℓ = q * 2 ^ ℓ + 2 ^ ℓ * (D / 2 ^ ℓ) := by
      rw [Nat.add_mul, Nat.mul_comm (D / 2 ^ ℓ)]
    have hr : h - (q + D / 2 ^ ℓ) * 2 ^ ℓ < 2 ^ ℓ := by rw [e1]; omega
    have hd := down_chain ℓ (q + D / 2 ^ ℓ) _ hr
    have hdc : Chain ((q + D / 2 ^ ℓ) * 2 ^ ℓ) h _ := hd.congr_right (by rw [e1]; omega)
    exact chain_append (runOf_chain ℓ q _) hdc
  | n + 1, ℓ, q, h, hle => by
    have hP := pow_two_pos ℓ
    unfold up
    by_cases hlt : h < q * 2 ^ ℓ + 2 ^ ℓ
    · simp only [hlt, ↓reduceIte]
      exact (down_chain ℓ q (h - q * 2 ^ ℓ) (by omega)).congr_right (by omega)
    · simp only [hlt, ↓reduceIte]
      by_cases hodd : q % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have e : ((q + 1) / 2) * 2 ^ (ℓ + 1) = (q + 1) * 2 ^ ℓ :=
          half_mul_pow (q + 1) ℓ (by omega)
        have ih := up_chain n (ℓ + 1) ((q + 1) / 2) h (by rw [e, Nat.succ_mul]; omega)
        rw [e] at ih
        exact Chain.cons ⟨ℓ, q⟩ _ rfl ih
      · simp only [hodd, ↓reduceIte]
        have e : (q / 2) * 2 ^ (ℓ + 1) = q * 2 ^ ℓ := half_mul_pow q ℓ (by omega)
        have ih := up_chain n (ℓ + 1) (q / 2) h (by rw [e]; exact hle)
        rw [e] at ih
        exact ih
where
  chain_append {a m h : Nat} {xs ys : List Block} (hx : Chain a m xs) (hy : Chain m h ys) :
      Chain a h (xs ++ ys) := by
    induction hx with
    | nil => exact hy
    | cons b bs hs _ ih => exact Chain.cons b _ hs (ih hy)

/-- The cover tiles `[born, h)`. -/
theorem cover_chain (L born h : Nat) (hle : born ≤ h) : Chain born h (cover L born h) := by
  have := up_chain L 0 born h (by simpa using hle)
  simpa [cover] using this

theorem cover_mem_iff (L born h e : Nat) (hle : born ≤ h) :
    (∃ b ∈ cover L born h, b.Contains e) ↔ born ≤ e ∧ e < h :=
  (cover_chain L born h hle).mem_iff e

/-- Every block of the cover ends by the horizon, so it is closed when the spend is built. -/
theorem cover_stop_le (L born h : Nat) (hle : born ≤ h) :
    ∀ b ∈ cover L born h, born ≤ b.start ∧ b.stop ≤ h :=
  (cover_chain L born h hle).start_ge

/-- The epoch of an earlier spend lies in exactly one block of the cover. -/
theorem meeting_block_unique (L born h e : Nat) (hle : born ≤ h) (h1 : born ≤ e) (h2 : e < h) :
    ∃ b ∈ cover L born h, b.Contains e ∧ ∀ b' ∈ cover L born h, b'.Contains e → b' = b := by
  rcases (cover_mem_iff L born h e hle).mpr ⟨h1, h2⟩ with ⟨b, hb, hce⟩
  exact ⟨b, hb, hce, fun b' hb' hce' => (cover_chain L born h hle).unique b' hb' b hb hce' hce⟩

/-! ### Levels and sizes -/

theorem down_level : ∀ (i q r : Nat), ∀ b ∈ down i q r, b.level < i
  | 0, _, _, b, hb => by simp [down] at hb
  | i + 1, q, r, b, hb => by
    unfold down at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hm
      · show i < i + 1; omega
      · have := down_level i _ _ b hm; omega
    · have := down_level i _ _ b hb; omega

theorem runOf_level (ℓ : Nat) : ∀ (q m : Nat), ∀ b ∈ runOf ℓ q m, b.level = ℓ
  | _, 0, b, hb => by simp [runOf] at hb
  | q, m + 1, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hm
    · rfl
    · exact runOf_level ℓ (q + 1) m b hm

theorem up_level : ∀ (n ℓ q h : Nat), ∀ b ∈ up n ℓ q h, b.level ≤ ℓ + n
  | 0, ℓ, q, h, b, hb => by
    simp only [up, List.mem_append] at hb
    rcases hb with hm | hm
    · exact Nat.le_of_eq (runOf_level ℓ _ _ b hm)
    · have := down_level ℓ _ _ b hm; omega
  | n + 1, ℓ, q, h, b, hb => by
    unfold up at hb
    split at hb
    · have := down_level ℓ _ _ b hb; omega
    · split at hb
      · rcases List.mem_cons.mp hb with rfl | hm
        · show ℓ ≤ ℓ + (n + 1); omega
        · have := up_level n (ℓ + 1) _ h b hm; omega
      · have := up_level n (ℓ + 1) _ h b hb; omega

/-- Every block of the cover is on the ladder `0 … L`, so a spend's routed values reach it. -/
theorem cover_level_le (L born h : Nat) : ∀ b ∈ cover L born h, b.level ≤ L := by
  intro b hb
  have := up_level L 0 born h b hb
  omega

theorem down_length : ∀ (i q r : Nat), (down i q r).length ≤ i
  | 0, _, _ => by simp [down]
  | i + 1, q, r => by
    unfold down
    split
    · have := down_length i (2 * q + 1) (r - 2 ^ i); simp only [List.length_cons]; omega
    · have := down_length i (2 * q) r; omega

theorem runOf_length (ℓ : Nat) : ∀ (q m : Nat), (runOf ℓ q m).length = m
  | _, 0 => rfl
  | q, m + 1 => by simp only [runOf, List.length_cons, runOf_length ℓ (q + 1) m]

theorem pow_lt_pow_of_lt' {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  omega

theorem up_length : ∀ (n ℓ q h m : Nat), h - q * 2 ^ ℓ < 2 ^ m → ℓ ≤ m → m ≤ ℓ + n →
    (up n ℓ q h).length ≤ (m - ℓ) + m
  | 0, ℓ, q, h, m, hlt, h1, h2 => by
    have hP := pow_two_pos ℓ
    have hm : m = ℓ := by omega
    subst hm
    have h0 : (h - q * 2 ^ m) / 2 ^ m = 0 := Nat.div_eq_of_lt hlt
    simp only [up, List.length_append, runOf_length, h0]
    have := down_length m (q + 0) (h - (q + 0) * 2 ^ m)
    omega
  | n + 1, ℓ, q, h, m, hlt, h1, h2 => by
    have hP := pow_two_pos ℓ
    unfold up
    by_cases hb : h < q * 2 ^ ℓ + 2 ^ ℓ
    · simp only [hb, ↓reduceIte]
      have := down_length ℓ q (h - q * 2 ^ ℓ)
      omega
    · simp only [hb, ↓reduceIte]
      have hlm : ℓ < m := pow_lt_pow_of_lt' (by omega)
      by_cases hodd : q % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have e : ((q + 1) / 2) * 2 ^ (ℓ + 1) = (q + 1) * 2 ^ ℓ :=
          half_mul_pow (q + 1) ℓ (by omega)
        have ih := up_length n (ℓ + 1) ((q + 1) / 2) h m
          (by rw [e, Nat.succ_mul]; omega) (by omega) (by omega)
        simp only [List.length_cons]
        omega
      · simp only [hodd, ↓reduceIte]
        have e : (q / 2) * 2 ^ (ℓ + 1) = q * 2 ^ ℓ := half_mul_pow q ℓ (by omega)
        have ih := up_length n (ℓ + 1) (q / 2) h m (by rw [e]; exact hlt) (by omega) (by omega)
        omega

/-- **`O(log Δ)` openings.** A note of age `h - born < 2^m`, `m ≤ L`, needs at most `2 m`. -/
theorem cover_length_le (L born h m : Nat) (hage : h - born < 2 ^ m) (hm : m ≤ L) :
    (cover L born h).length ≤ 2 * m := by
  have := up_length L 0 born h m (by simpa using hage) (Nat.zero_le _) (by omega)
  simp only [cover]
  omega

/-! ## 4. Trees, openings and the validator's view -/

/-- An honestly built sorted-gap tree of the value set `S`: its first `next` slots partition
`(0, MAX)` around `S`, the rest are empty. -/
def HonestTree (MAX : Nat) {d : Nat} (t : MTree d) (S : List Nat) : Prop :=
  ∃ next, next ≤ 2 ^ d ∧ PartitionsDomain MAX (t.activeLeaves next) S ∧ TailEmpty t next

/-- One interval non-membership opening: a gap leaf, its slot and its sibling path. -/
structure Opening (Digest : Type) where
  idx : Nat
  leaf : GapLeaf
  sibs : List Digest
  deriving Repr

/-- What a verifier checks of an opening of value `x` against a root. -/
def Opening.check {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) (d : Nat)
    (root : Digest) (x : Nat) (o : Opening Digest) : Bool :=
  decide (o.idx < 2 ^ d) && o.sibs.length == d && decide (o.leaf.lo < x) &&
    decide (x < o.leaf.hi) && merkleEvalPath HNode d o.idx (HLeaf o.leaf) o.sibs == root

theorem mtree_get_mem_active {d : Nat} (t : MTree d) {n i : Nat} (hi : i < n) :
    t.get i ∈ t.activeLeaves n := by
  simp only [MTree.activeLeaves, List.mem_map, List.mem_range]
  exact ⟨i, hi, rfl⟩

/-- **Opening soundness.** An accepted opening of `x` against an honest tree of `S` shows
`x ∉ S`, or yields a Merkle collision. -/
theorem Opening.sound {Digest : Type} [DecidableEq Digest]
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest} {MAX d : Nat}
    {t : MTree d} {S : List Nat} {x : Nat} {o : Opening Digest}
    (ht : HonestTree MAX t S) (hc : o.check HLeaf HNode d (t.root HLeaf HNode) x = true) :
    x ∉ S ∨ Nonempty (MerkleCollision HLeaf HNode) := by
  simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hidx, hlen⟩, hlo⟩, hhi⟩, hroot⟩ := hc
  match merkle_path_update_sound_or_collision HLeaf HNode t o.idx o.leaf o.sibs hlen hroot with
  | Sum.inr col => exact Or.inr ⟨col⟩
  | Sum.inl ok =>
    left
    obtain ⟨next, _, hpart, htail⟩ := ht
    by_cases hn : o.idx < next
    · have hmem : o.leaf ∈ t.activeLeaves next := ok.leafEq ▸ mtree_get_mem_active t hn
      exact spent_not_in_any_gap hpart hmem hlo hhi
    · have he := htail o.idx (by omega) hidx
      rw [ok.leafEq] at he
      rw [he] at hlo hhi
      simp only [GapLeaf.empty] at hlo hhi
      omega

/-! ### Routing and the honest view of a history -/

/-- A history: the accepted spends in order, each as (nullifier key, epoch mined). -/
abbrev History := List (Nat × Nat)

/-- The values routed into block `(ℓ, j)` by the history: `nf k ℓ j` for each spend of key `k`
mined in an epoch of the block, for `ℓ ≤ L`. -/
def treeSet (nf : Nat → Nat → Nat → Nat) (L : Nat) (hist : History) (ℓ j : Nat) : List Nat :=
  hist.filterMap fun s => if ℓ ≤ L ∧ s.2 / 2 ^ ℓ = j then some (nf s.1 ℓ j) else none

theorem mem_treeSet {nf : Nat → Nat → Nat → Nat} {L : Nat} {hist : History} {ℓ j x : Nat} :
    x ∈ treeSet nf L hist ℓ j ↔ ∃ s ∈ hist, ℓ ≤ L ∧ s.2 / 2 ^ ℓ = j ∧ nf s.1 ℓ j = x := by
  simp only [treeSet, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hx⟩
    split at hx
    · next hc => cases hx; exact ⟨s, hs, hc.1, hc.2, rfl⟩
    · cases hx
  · rintro ⟨s, hs, hl, hj, rfl⟩
    exact ⟨s, hs, by simp [hl, hj]⟩

/-- What a validator holds at epoch `cur`: the level-0 value sets of the two active epochs
`cur - 1` and `cur`, and a root for every closed block. -/
structure View (Digest : Type) where
  cur : Nat
  prevSet : List Nat
  curSet : List Nat
  root : Block → Digest

/-- The active set of epoch `a` (meaningful for `a ∈ {cur - 1, cur}`). -/
def View.active {Digest : Type} (V : View Digest) (a : Nat) : List Nat :=
  if a = V.cur then V.curSet else V.prevSet

/-- A spend: the note's key and birth epoch (bound by the note commitment in the proof), its
horizon, and one opening per block of the cover. -/
structure Spend (Digest : Type) where
  key : Nat
  born : Nat
  horizon : Nat
  openings : List (Opening Digest)

/-- The acceptance rule. The epochs `[h, cur]` are checked against the active sets, which the
validator holds; `[born, h)` by the openings, against roots. -/
def accepts {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (nf : Nat → Nat → Nat → Nat) (L d : Nat) (V : View Digest) (s : Spend Digest) : Prop :=
  s.born ≤ s.horizon ∧ s.horizon ≤ V.cur ∧ V.cur ≤ s.horizon + 1 ∧
  (∀ a, s.horizon ≤ a → a ≤ V.cur → nf s.key 0 a ∉ V.active a) ∧
  s.openings.length = (cover L s.born s.horizon).length ∧
  ∀ (i : Nat) (hb : i < (cover L s.born s.horizon).length) (ho : i < s.openings.length),
    (s.openings[i]).check HLeaf HNode d (V.root (cover L s.born s.horizon)[i])
      (nf s.key (cover L s.born s.horizon)[i].level (cover L s.born s.horizon)[i].run) = true

/-- The view is the honest one for `hist` at epoch `cur`: the active sets are the history's
level-0 sets, and every block closed by `cur` has the root of an honest tree of its values. -/
def HonestView {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (nf : Nat → Nat → Nat → Nat) (L MAX d : Nat) (hist : History) (V : View Digest) : Prop :=
  V.curSet = treeSet nf L hist 0 V.cur ∧
  (1 ≤ V.cur → V.prevSet = treeSet nf L hist 0 (V.cur - 1)) ∧
  ∀ b : Block, b.level ≤ L → b.stop ≤ V.cur →
    ∃ t : MTree d, t.root HLeaf HNode = V.root b ∧ HonestTree MAX t (treeSet nf L hist b.level b.run)

/-! ### The view evolves honestly -/

theorem treeSet_append_single (nf : Nat → Nat → Nat → Nat) (L : Nat) (hist : History) (k e ℓ j : Nat) :
    treeSet nf L (hist ++ [(k, e)]) ℓ j =
      treeSet nf L hist ℓ j ++ (if ℓ ≤ L ∧ e / 2 ^ ℓ = j then [nf k ℓ j] else []) := by
  simp only [treeSet, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split <;> simp_all

/-- **A spend within an epoch.** Accepting a spend at `cur` appends its level-0 value to the current
active set; the previous set and every closed root stay as they were, and the view stays honest. -/
theorem honestView_spend {Digest : Type} {HLeaf : GapLeaf → Digest}
    {HNode : Digest → Digest → Digest} {nf : Nat → Nat → Nat → Nat} {L MAX d : Nat}
    {hist : History} {V : View Digest} (hv : HonestView HLeaf HNode nf L MAX d hist V) (k : Nat) :
    HonestView HLeaf HNode nf L MAX d (hist ++ [(k, V.cur)])
      { V with curSet := V.curSet ++ [nf k 0 V.cur] } := by
  obtain ⟨hcur, hprev, hroots⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · simp [treeSet_append_single, hcur]
  · intro h1
    change 1 ≤ V.cur at h1
    change V.prevSet = _
    rw [treeSet_append_single, hprev h1]
    have hne : ¬ (0 ≤ L ∧ V.cur / 2 ^ 0 = V.cur - 1) := by
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_le, true_and]; omega
    simp only [hne, ↓reduceIte, List.append_nil]
  · intro b hl hs
    change b.stop ≤ V.cur at hs
    obtain ⟨t, hroot, ht⟩ := hroots b hl hs
    refine ⟨t, hroot, ?_⟩
    rw [treeSet_append_single]
    have hp := pow_two_pos b.level
    have hne : ¬ (b.level ≤ L ∧ V.cur / 2 ^ b.level = b.run) := by
      rintro ⟨-, h⟩
      have := (Block.contains_iff b V.cur).mpr h
      exact absurd this.2 (by omega)
    simp only [hne, ↓reduceIte, List.append_nil]
    exact ht

/-- **The end of an epoch.** Given honest trees for the blocks that end with epoch `cur` (the ones a
validator builds then), the view of epoch `cur + 1` takes the current set as its previous set,
starts an empty current set, keeps every older root, adds the new ones, and is honest. -/
theorem honestView_rollover {Digest : Type} {HLeaf : GapLeaf → Digest}
    {HNode : Digest → Digest → Digest} {nf : Nat → Nat → Nat → Nat} {L MAX d : Nat}
    {hist : History} {V : View Digest} (hv : HonestView HLeaf HNode nf L MAX d hist V)
    (hlate : ∀ p ∈ hist, p.2 ≤ V.cur)
    (hbuild : ∀ b : Block, b.level ≤ L → b.stop = V.cur + 1 →
      ∃ t : MTree d, HonestTree MAX t (treeSet nf L hist b.level b.run)) :
    ∃ V' : View Digest, V'.cur = V.cur + 1 ∧ V'.prevSet = V.curSet ∧ V'.curSet = [] ∧
      (∀ b, b.stop ≤ V.cur → V'.root b = V.root b) ∧
      HonestView HLeaf HNode nf L MAX d hist V' := by
  classical
  obtain ⟨hcur, hprev, hroots⟩ := hv
  let newRoot : Block → Digest := fun b =>
    if h : b.level ≤ L ∧ b.stop = V.cur + 1 then (Classical.choose (hbuild b h.1 h.2)).root HLeaf HNode
    else V.root b
  refine ⟨⟨V.cur + 1, V.curSet, [], newRoot⟩, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro b hs
    simp only [newRoot]
    split
    · next h => omega
    · rfl
  · -- nothing of the history is routed to epoch `cur + 1`
    show [] = treeSet nf L hist 0 (V.cur + 1)
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨p, hp, -, hj, -⟩ := mem_treeSet.mp hx
    have := hlate p hp
    simp at hj
    omega
  · intro _
    simpa using hcur
  · intro b hl hs
    by_cases heq : b.stop = V.cur + 1
    · refine ⟨Classical.choose (hbuild b hl heq), ?_, Classical.choose_spec (hbuild b hl heq)⟩
      simp only [newRoot]
      split
      · rfl
      · next h => exact absurd ⟨hl, heq⟩ h
    · have hs' : b.stop ≤ V.cur := by simp only at hs; omega
      obtain ⟨t, hroot, ht⟩ := hroots b hl hs'
      refine ⟨t, ?_, ht⟩
      simp only [newRoot]
      split
      · next h => omega
      · exact hroot

/-! ## 5. Uniqueness -/

/-- **Routed uniqueness.** A note of key `k` spent at `e₁` (`born ≤ e₁ ≤ cur`) cannot be spent
again at `cur` against the honest view without a Merkle collision. The two spends meet either in
the active window or in the unique block of the cover that holds `e₁`. -/
theorem routed_unique_spend {Digest : Type} [DecidableEq Digest]
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {nf : Nat → Nat → Nat → Nat} {L MAX d : Nat} {hist : History} {V : View Digest}
    (hv : HonestView HLeaf HNode nf L MAX d hist V) {s : Spend Digest} {e₁ : Nat}
    (hprev : (s.key, e₁) ∈ hist) (hborn : s.born ≤ e₁) (hle : e₁ ≤ V.cur)
    (hacc : accepts HLeaf HNode nf L d V s) :
    Nonempty (MerkleCollision HLeaf HNode) := by
  obtain ⟨hbh, hhc, hch, hact, hlen, hopen⟩ := hacc
  obtain ⟨hcur, hprevSet, hroots⟩ := hv
  by_cases hwin : s.horizon ≤ e₁
  · -- the active window
    exfalso
    apply hact e₁ hwin hle
    have hin : nf s.key 0 e₁ ∈ treeSet nf L hist 0 e₁ :=
      mem_treeSet.mpr ⟨(s.key, e₁), hprev, Nat.zero_le _, by simp, rfl⟩
    unfold View.active
    split
    · next he => rw [hcur, ← he]; exact hin
    · next he =>
      rw [hprevSet (by omega)]
      have : e₁ = V.cur - 1 := by omega
      rw [← this]; exact hin
  · -- the closed past: the block of the cover that holds `e₁`
    obtain ⟨b, hb, hce, -⟩ :=
      meeting_block_unique L s.born s.horizon e₁ hbh hborn (by omega)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hcheck := hopen i hi (hlen ▸ hi)
    have hstop := (cover_stop_le L s.born s.horizon hbh _ hb).2
    have hlev := cover_level_le L s.born s.horizon _ hb
    obtain ⟨t, hroot, ht⟩ := hroots _ hlev (by omega)
    rw [← hroot] at hcheck
    rcases Opening.sound ht hcheck with hnot | hcol
    · exfalso
      apply hnot
      exact mem_treeSet.mpr ⟨(s.key, e₁), hprev, hlev, (Block.contains_iff _ _).mp hce, rfl⟩
    · exact hcol

/-! ### Runs of accepted spends -/

/-- A run of accepted spends: each is accepted against the honest view of the history before it,
at its own epoch, epochs do not decrease, and a spend names its note's birth epoch, which the note
commitment fixes (`bornOf`). -/
inductive Run {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (nf : Nat → Nat → Nat → Nat) (bornOf : Nat → Nat) (L MAX d : Nat) : History → Prop
  | nil : Run HLeaf HNode nf bornOf L MAX d []
  | snoc {hist : History} (V : View Digest) (s : Spend Digest) :
      Run HLeaf HNode nf bornOf L MAX d hist →
      (∀ p ∈ hist, p.2 ≤ V.cur) →
      HonestView HLeaf HNode nf L MAX d hist V →
      s.born = bornOf s.key →
      accepts HLeaf HNode nf L d V s →
      Run HLeaf HNode nf bornOf L MAX d (hist ++ [(s.key, V.cur)])

/-- Every spend of a run is at or after its note's birth. -/
theorem Run.born_le {Digest : Type} [DecidableEq Digest]
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {nf : Nat → Nat → Nat → Nat} {bornOf : Nat → Nat} {L MAX d : Nat} {hist : History}
    (hr : Run HLeaf HNode nf bornOf L MAX d hist) : ∀ p ∈ hist, bornOf p.1 ≤ p.2 := by
  induction hr with
  | nil => intro p hp; cases hp
  | snoc V s _ _ _ hb hacc ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      obtain ⟨h1, h2, -⟩ := hacc
      show bornOf s.key ≤ V.cur
      omega

/-- **No double spend along a run.** Two entries of an accepted run with one note key exist only
with a Merkle collision. -/
theorem history_unique_spends {Digest : Type} [DecidableEq Digest]
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {nf : Nat → Nat → Nat → Nat} {bornOf : Nat → Nat} {L MAX d : Nat} {hist : History}
    (hr : Run HLeaf HNode nf bornOf L MAX d hist) :
    (∀ (i j : Nat) (hi : i < hist.length) (hj : j < hist.length),
      i < j → hist[i].1 ≠ hist[j].1) ∨ Nonempty (MerkleCollision HLeaf HNode) := by
  induction hr with
  | nil => left; intro i j hi; simp at hi
  | snoc V s hrun hmono hv hb hacc ih =>
    rename_i hist0
    rcases ih with ih | col
    · by_cases hdup : ∃ p ∈ hist0, p.1 = s.key
      · obtain ⟨p, hp, hk⟩ := hdup
        right
        have hpm : (s.key, p.2) ∈ hist0 := by rw [← hk]; exact hp
        have hbp : s.born ≤ p.2 := by rw [hb, ← hk]; exact hrun.born_le p hp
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

/-! ## 6. Completeness -/

/-- The sibling path of slot `idx`, top to bottom, as `merkleEvalPath` reads it. -/
def treeSiblings {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) :
    {d : Nat} → MTree d → Nat → List Digest
  | 0, .leaf _, _ => []
  | d + 1, .node l r, idx =>
    if idx / 2 ^ d % 2 = 1 then l.root HLeaf HNode :: treeSiblings HLeaf HNode r (idx % 2 ^ d)
    else r.root HLeaf HNode :: treeSiblings HLeaf HNode l (idx % 2 ^ d)

theorem treeSiblings_length {Digest : Type} (HLeaf : GapLeaf → Digest)
    (HNode : Digest → Digest → Digest) : ∀ {d : Nat} (t : MTree d) (idx : Nat),
    (treeSiblings HLeaf HNode t idx).length = d
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, idx => by
    have hl := treeSiblings_length HLeaf HNode l (idx % 2 ^ d)
    have hr := treeSiblings_length HLeaf HNode r (idx % 2 ^ d)
    by_cases hb : idx / 2 ^ d % 2 = 1 <;> simp [treeSiblings, hb, hl, hr]

theorem eval_treeSiblings {Digest : Type} (HLeaf : GapLeaf → Digest)
    (HNode : Digest → Digest → Digest) : ∀ {d : Nat} (t : MTree d) (idx : Nat),
    merkleEvalPath HNode d idx (HLeaf (t.get idx)) (treeSiblings HLeaf HNode t idx) =
      t.root HLeaf HNode
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, idx => by
    by_cases hb : idx / 2 ^ d % 2 = 1
    · simp [treeSiblings, MTree.get, merkleEvalPath, MTree.root, hb, eval_treeSiblings]
    · simp [treeSiblings, MTree.get, merkleEvalPath, MTree.root, hb, eval_treeSiblings]

/-- An honest tree has an accepted opening for every value of `(0, MAX)` outside its set. -/
theorem Opening.exists {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) {MAX d : Nat}
    {t : MTree d} {S : List Nat} {x : Nat} (ht : HonestTree MAX t S)
    (h0 : 0 < x) (hM : x < MAX) (hx : x ∉ S) :
    ∃ o : Opening Digest, o.check HLeaf HNode d (t.root HLeaf HNode) x = true := by
  obtain ⟨next, hnext, hpart, _⟩ := ht
  rcases hpart.coversDomain x h0 hM with hs | ⟨g, hg, hlo, hhi⟩
  · exact absurd hs hx
  · simp only [MTree.activeLeaves, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    refine ⟨⟨i, t.get i, treeSiblings HLeaf HNode t i⟩, ?_⟩
    simp only [Opening.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨by omega, treeSiblings_length HLeaf HNode t i⟩, hlo⟩, hhi⟩,
      eval_treeSiblings HLeaf HNode t i⟩

/-- **Completeness for notes of every age below `2^L`.** If the note's key was never spent and its
nullifiers lie in `(0, MAX)`, then against the honest view a spend at horizon `h ∈ {cur - 1, cur}`
is accepted and carries at most `2 m` openings for age `h - born < 2^m`, or some spend of the
history, of another key, has a nullifier equal to one of this note's (a collision of the
nullifier function). -/
theorem routed_complete {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {nf : Nat → Nat → Nat → Nat} {L MAX d : Nat} {hist : History} {V : View Digest}
    (hv : HonestView HLeaf HNode nf L MAX d hist V)
    (k born h m : Nat) (hrange : ∀ ℓ j, 0 < nf k ℓ j ∧ nf k ℓ j < MAX)
    (hfresh : ∀ p ∈ hist, p.1 ≠ k)
    (hbh : born ≤ h) (hhc : h ≤ V.cur) (hch : V.cur ≤ h + 1)
    (hage : h - born < 2 ^ m) (hm : m ≤ L) :
    (∃ s : Spend Digest, s.key = k ∧ s.born = born ∧ s.horizon = h ∧
      accepts HLeaf HNode nf L d V s ∧ s.openings.length ≤ 2 * m) ∨
    (∃ p ∈ hist, p.1 ≠ k ∧ ∃ ℓ j, nf p.1 ℓ j = nf k ℓ j) := by
  by_cases hcol : ∃ p ∈ hist, ∃ ℓ j, nf p.1 ℓ j = nf k ℓ j
  · obtain ⟨p, hp, hc⟩ := hcol
    exact Or.inr ⟨p, hp, hfresh p hp, hc⟩
  left
  obtain ⟨hcur, hprevSet, hroots⟩ := hv
  have absent : ∀ ℓ j, nf k ℓ j ∉ treeSet nf L hist ℓ j := by
    intro ℓ j hx
    obtain ⟨p, hp, -, -, heq⟩ := mem_treeSet.mp hx
    exact hcol ⟨p, hp, ℓ, j, heq⟩
  have hop : ∀ b ∈ cover L born h, ∃ o : Opening Digest,
      o.check HLeaf HNode d (V.root b) (nf k b.level b.run) = true := by
    intro b hb
    obtain ⟨t, hroot, ht⟩ :=
      hroots b (cover_level_le L born h b hb) (by have := (cover_stop_le L born h hbh b hb).2; omega)
    rw [← hroot]
    exact Opening.exists HLeaf HNode ht (hrange _ _).1 (hrange _ _).2 (absent _ _)
  have choose : ∀ bs : List Block, (∀ b ∈ bs, ∃ o : Opening Digest,
      o.check HLeaf HNode d (V.root b) (nf k b.level b.run) = true) →
      ∃ os : List (Opening Digest), os.length = bs.length ∧
        ∀ (i : Nat) (hb : i < bs.length) (ho : i < os.length),
          (os[i]).check HLeaf HNode d (V.root bs[i]) (nf k bs[i].level bs[i].run) = true := by
    intro bs
    induction bs with
    | nil => intro _; exact ⟨[], rfl, fun i hb => by simp at hb⟩
    | cons b bs ih =>
      intro hall
      obtain ⟨o, ho⟩ := hall b List.mem_cons_self
      obtain ⟨os, hlen, hos⟩ := ih (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb'))
      refine ⟨o :: os, by simp [hlen], ?_⟩
      intro i hb hi
      cases i with
      | zero => exact ho
      | succ i => exact hos i (by simpa using hb) (by simpa using hi)
  obtain ⟨os, hlen, hos⟩ := choose _ hop
  refine ⟨⟨k, born, h, os⟩, rfl, rfl, rfl, ⟨hbh, hhc, hch, ?_, hlen, hos⟩, ?_⟩
  · intro a ha1 ha2
    change h ≤ a at ha1
    unfold View.active
    split
    · next he => rw [hcur, ← he]; exact absent 0 a |> fun h' => by simpa using h'
    · next he =>
      rw [hprevSet (by omega)]
      have : a = V.cur - 1 := by omega
      rw [← this]; simpa using absent 0 a
  · show os.length ≤ 2 * m
    rw [hlen]; exact cover_length_le L born h m hage hm

/-! ### The hypotheses are met: the genesis ledger -/

/-- A tree of empty slots. -/
def emptyTree : (d : Nat) → MTree d
  | 0 => .leaf GapLeaf.empty
  | d + 1 => .node (emptyTree d) (emptyTree d)

/-- The tree of no values: slot 0 is the gap `(0, MAX)`, every other slot empty. -/
def genesisTree (MAX : Nat) : (d : Nat) → MTree d
  | 0 => .leaf ⟨0, MAX⟩
  | d + 1 => .node (genesisTree MAX d) (emptyTree d)

theorem emptyTree_get : ∀ (d i : Nat), (emptyTree d).get i = GapLeaf.empty
  | 0, _ => rfl
  | d + 1, i => by
    simp only [emptyTree, MTree.get]
    split <;> exact emptyTree_get d _

theorem genesisTree_get_zero (MAX : Nat) : ∀ d : Nat, (genesisTree MAX d).get 0 = ⟨0, MAX⟩
  | 0 => rfl
  | d + 1 => by simp [genesisTree, MTree.get, genesisTree_get_zero MAX d]

theorem genesisTree_get_pos (MAX : Nat) : ∀ (d i : Nat), 0 < i → i < 2 ^ d →
    (genesisTree MAX d).get i = GapLeaf.empty
  | 0, i, h1, h2 => by simp at h2; omega
  | d + 1, i, h1, h2 => by
    have hp := pow_two_pos d
    simp only [genesisTree, MTree.get]
    split
    · exact emptyTree_get d _
    · next hb =>
      have hq : i / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at h2; omega)
      have h0 : i / 2 ^ d < 1 := by omega
      have hi : i < 2 ^ d := by simpa using (Nat.div_lt_iff_lt_mul hp).mp h0
      rw [Nat.mod_eq_of_lt hi]
      exact genesisTree_get_pos MAX d i h1 hi

theorem honest_genesis {MAX : Nat} (hM : 0 < MAX) (d : Nat) : HonestTree MAX (genesisTree MAX d) [] := by
  refine ⟨1, Nat.one_le_two_pow, ?_, fun i h1 h2 => genesisTree_get_pos MAX d i (by omega) h2⟩
  have : (genesisTree MAX d).activeLeaves 1 = [⟨0, MAX⟩] := by
    simp [MTree.activeLeaves, genesisTree_get_zero]
  rw [this]
  exact genesis_partitions_domain hM

/-- The empty ledger has an honest view at every epoch: two empty active sets and the genesis root
for every block. With `routed_complete`, every note's first spend is accepted there. -/
theorem honestView_genesis {Digest : Type} (HLeaf : GapLeaf → Digest)
    (HNode : Digest → Digest → Digest) (nf : Nat → Nat → Nat → Nat) (L MAX d cur : Nat)
    (hM : 0 < MAX) :
    HonestView HLeaf HNode nf L MAX d [] ⟨cur, [], [], fun _ => (genesisTree MAX d).root HLeaf HNode⟩ := by
  refine ⟨rfl, fun _ => rfl, fun b _ _ => ⟨genesisTree MAX d, rfl, ?_⟩⟩
  exact honest_genesis hM d

/-- The completeness hypotheses are met: on the genesis ledger, with nullifiers `nf k ℓ j = k + 1`
below `MAX = 2^64`, a note born at epoch 3 is spent at horizon 40 on a ladder of 6 levels with at
most `2 · 6` openings (age `37 < 2^6`). -/
theorem genesis_spend_accepted {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) (d : Nat) :
    ∃ s : Spend Digest, s.key = 7 ∧ s.born = 3 ∧ s.horizon = 40 ∧
      accepts HLeaf HNode (fun k _ _ => k + 1) 6 d
        ⟨40, [], [], fun _ => (genesisTree (2 ^ 64) d).root HLeaf HNode⟩ s ∧
      s.openings.length ≤ 2 * 6 := by
  rcases routed_complete HLeaf HNode
      (honestView_genesis HLeaf HNode (fun k _ _ => k + 1) 6 (2 ^ 64) d 40 (by decide))
      7 3 40 6 (fun _ _ => ⟨by decide, by decide⟩) (fun p hp => by cases hp)
      (by decide) (by simp) (by simp) (by decide) (by decide) with h | ⟨p, hp, _⟩
  · exact h
  · cases hp

/-! ### Why a spend must name its note's birth epoch -/

/-- The tree of the one value `1` below `MAX = 2`: gaps `(0, 1)` and `(1, 2)`. -/
def oneTree : MTree 1 := .node (.leaf ⟨0, 1⟩) (.leaf ⟨1, 2⟩)

theorem honest_oneTree : HonestTree 2 oneTree [1] := by
  refine ⟨2, by decide, ?_, fun i h1 h2 => by simp at h2; omega⟩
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

/-- **A spend that may name a later birth epoch double-spends.** Key `7` was spent at epoch 0
(nullifiers all `1`). At epoch 1 a spend of key 7 that names birth epoch 1 has an empty cover, and
the active window `[1, 1]` does not hold the epoch-0 spend, so the honest view accepts it, with no
collision. `Run.snoc` refuses it: it requires `s.born = bornOf s.key`, the epoch the note
commitment fixes, here `0`, and for `born = 0` the cover is the block of epoch 0, whose tree holds
the value (`routed_unique_spend`). -/
theorem late_born_double_spend {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) :
    ∃ V : View Digest, HonestView HLeaf HNode (fun _ _ _ => 1) 3 2 1 [(7, 0)] V ∧
      accepts HLeaf HNode (fun _ _ _ => 1) 3 1 V ⟨7, 1, 1, []⟩ := by
  refine ⟨⟨1, [1], [], fun _ => oneTree.root HLeaf HNode⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [treeSet]
  · intro _; simp [treeSet]
  · intro b hl hs
    have hb : b.level = 0 ∧ b.run = 0 := by
      have hp := pow_two_pos b.level
      simp only [Block.stop] at hs
      have hr : b.run = 0 := by
        rcases Nat.eq_zero_or_pos b.run with h | h
        · exact h
        · have : 2 * 2 ^ b.level ≤ (b.run + 1) * 2 ^ b.level := Nat.mul_le_mul_right _ (by omega)
          omega
      refine ⟨?_, hr⟩
      rw [hr, Nat.zero_add, Nat.one_mul] at hs
      rcases Nat.eq_zero_or_pos b.level with h | h
      · exact h
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) h; simp at this; omega
    obtain ⟨b1, b2⟩ := hb
    refine ⟨oneTree, rfl, ?_⟩
    rw [b1, b2]
    exact honest_oneTree
  · have hc : cover 3 1 1 = [] := by decide
    refine ⟨by simp, by simp, by simp, ?_, by simp [hc], ?_⟩
    · intro a h1 h2
      have : a = 1 := by simp at h1 h2; omega
      subst this; simp [View.active]
    · intro i hi; simp [hc] at hi

#assert_std_axioms cover_chain cover_length_le meeting_block_unique routed_unique_spend
  history_unique_spends routed_complete genesis_spend_accepted late_born_double_spend

end PanZk.Pool.RoutedNullifiers
