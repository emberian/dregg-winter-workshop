import Dsig.Verifier.WiringSpec

/-! # `Dsig.Verifier.WiringCover`: the blocks the wiring verifier checks one by one

`dsig_slab::wiring` does not run one sum-check over the table. It cuts the table into the
layout's *cover* (`cover`, wiring.rs): every segment of the layout, and the largest aligned
blocks filling the gaps between them; it marks the blocks that hold a constrained position
(`touched_blocks`, through `mark_range` and `mark_progression`, read off the compact lists);
the prover sends one share per touched block, and each share gets its own sum-check.

* `Layout`: the layout facts that verifier reads (`bitVars`, segments as `(offset, vars)`), and
  `Layout.ok`: the segments are aligned, inside the table, and disjoint.
* `Layout.cover`: `cover` as the Rust computes it (sorted segments, gaps filled greedily by the
  largest block aligned at the cursor that fits before the next segment).
* `meetsRange`, `meetsProgression`, `Wiring.touches`, `Wiring.blocks`: `mark_range`,
  `mark_progression`, `touched_blocks`, block by block. `mark_range` walks the cover from the
  block holding `start`; on a partition that marks exactly the blocks meeting
  `[start, start + len)`, which is `meetsRange`.

Theorems:

* `cover_tiles`, `cover_aligned`: under `L.ok`, the cover's blocks are aligned and tile
  `[0, 2^bitVars)` in order (so they are pairwise disjoint and every position lies in one).
* `meetsProgression_of_mem`: a block that meets one of a progression's runs is marked. This is the
  direction soundness needs: no block holding a constrained position is skipped. (The other
  direction, that a marked block meets a run, is not proved here.)
* `weight_support`: under `W.ok` and `L.ok`, a position with nonzero weight lies in a touched
  block.
* `slab_wiring_blocks_sound`: `Dsig.Spine.Wiring.wiring_blocks_sound` at `W.constraints` and the
  touched blocks, every structural hypothesis discharged from the two `ok`s. -/

namespace Dsig.Verifier.WiringCover

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.Wiring (Constraint constraintWeight wiringWeight wiringTarget defects blockSum
  blockTab wiring_blocks_sound)
open Dsig.Verifier.WiringSpec

set_option autoImplicit false

/-! ## The layout and its cover -/

/-- The layout facts the wiring verifier reads: the table has `2 ^ bitVars` bits
(`Layout::bit_vars`), and each segment is `(offset, vars)` (`Layout::segments`). -/
structure Layout where
  bitVars : Nat
  segs : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The segments in offset order (`segs.sort_unstable()`; offsets of an `ok` layout are
distinct, so the order is determined). -/
def Layout.sorted (L : Layout) : List (Nat × Nat) := L.segs.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- Every segment is aligned and inside the table, and in offset order each ends before the next
begins. -/
def Layout.ok (L : Layout) : Prop :=
  (∀ s ∈ L.segs, s.1 % 2 ^ s.2 = 0 ∧ s.1 + 2 ^ s.2 ≤ 2 ^ L.bitVars) ∧
    L.sorted.Pairwise (fun a b => a.1 + 2 ^ a.2 ≤ b.1)

instance (L : Layout) : Decidable L.ok := by unfold Layout.ok; infer_instance

/-- `n.trailing_zeros()` for `n > 0`. -/
def tz (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 1 then 0 else tz (n / 2) + 1
termination_by n
decreasing_by omega

theorem pow_tz_dvd (n : Nat) : 2 ^ tz n ∣ n := by
  rw [tz]
  split
  · simp_all
  · split
    · simp
    · obtain ⟨c, hc⟩ := pow_tz_dvd (n / 2)
      exact ⟨c, by rw [Nat.pow_succ, Nat.mul_right_comm]; omega⟩
termination_by n
decreasing_by omega

/-- The variables of the gap block at `pos` with `room` positions before the next segment or
the end: `min(align, room)` of `cover`, in exponents (`align = size` at `0`, else
`2^trailing_zeros(pos)`; `room` rounded down to a power of two). -/
def gapVars (lg pos room : Nat) : Nat := min (if pos = 0 then lg else tz pos) (Nat.log2 room)

theorem lt_sub_add_pow {pos size : Nat} (h : pos < size) (j : Nat) :
    size - (pos + 2 ^ j) < size - pos := by
  have := Nat.one_le_two_pow (n := j)
  omega

/-- `cover` from the cursor `pos` with the segments not yet placed. -/
def coverFrom (size lg : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | pos, [] =>
    if h : pos < size then
      (pos, gapVars lg pos (size - pos)) :: coverFrom size lg (pos + 2 ^ gapVars lg pos (size - pos)) []
    else []
  | pos, (off, v) :: rest =>
    if h : pos < size then
      if off = pos then (off, v) :: coverFrom size lg (pos + 2 ^ v) rest
      else (pos, gapVars lg pos (off - pos)) ::
        coverFrom size lg (pos + 2 ^ gapVars lg pos (off - pos)) ((off, v) :: rest)
    else []
termination_by pos _ => size - pos
decreasing_by all_goals exact lt_sub_add_pow h _

/-- `wiring::cover`. -/
def Layout.cover (L : Layout) : List (Nat × Nat) := coverFrom (2 ^ L.bitVars) L.bitVars 0 L.sorted

/-- `l` lists blocks `(offset, vars)` that follow one another from `a` to `b`. -/
inductive Tiles : List (Nat × Nat) → Nat → Nat → Prop
  | nil (a : Nat) : Tiles [] a a
  | cons (a v : Nat) (rest : List (Nat × Nat)) (b : Nat) :
      Tiles rest (a + 2 ^ v) b → Tiles ((a, v) :: rest) a b

theorem gap_le {lg pos room : Nat} (h : 0 < room) : 2 ^ gapVars lg pos room ≤ room :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))
    (Nat.log2_self_le (by omega))

theorem coverFrom_tiles (size lg : Nat) : ∀ (pos : Nat) (segs : List (Nat × Nat)), pos ≤ size →
    (∀ s ∈ segs, pos ≤ s.1 ∧ s.1 + 2 ^ s.2 ≤ size) →
    segs.Pairwise (fun a b => a.1 + 2 ^ a.2 ≤ b.1) →
    Tiles (coverFrom size lg pos segs) pos size
  | pos, [], hpos, _, _ => by
    rw [coverFrom]
    split
    · rename_i h
      have hg := gap_le (lg := lg) (pos := pos) (room := size - pos) (by omega)
      have hg1 := Nat.one_le_two_pow (n := gapVars lg pos (size - pos))
      exact Tiles.cons _ _ _ _ (coverFrom_tiles size lg _ [] (by omega) (by simp) List.Pairwise.nil)
    · have : pos = size := by omega
      subst this
      exact Tiles.nil _
  | pos, (off, v) :: rest, hpos, hs, hp => by
    rw [coverFrom]
    obtain ⟨hh1, hh2⟩ := hs (off, v) (List.mem_cons.mpr (Or.inl rfl))
    change pos ≤ off at hh1
    change off + 2 ^ v ≤ size at hh2
    have hv := Nat.one_le_two_pow (n := v)
    rw [List.pairwise_cons] at hp
    split
    · rename_i h
      split
      · rename_i heq
        rw [heq]
        refine Tiles.cons _ _ _ _ (coverFrom_tiles size lg _ rest (by omega) ?_ hp.2)
        intro s hsr
        have := hp.1 s hsr
        exact ⟨by change off + 2 ^ v ≤ s.1 at this; omega, (hs s (List.mem_cons.mpr (Or.inr hsr))).2⟩
      · rename_i hne
        have hg := gap_le (lg := lg) (pos := pos) (room := off - pos) (by omega)
        have hg1 := Nat.one_le_two_pow (n := gapVars lg pos (off - pos))
        refine Tiles.cons _ _ _ _ (coverFrom_tiles size lg _ ((off, v) :: rest) (by omega) ?_
          (List.pairwise_cons.mpr hp))
        intro s hsr
        rcases List.mem_cons.mp hsr with rfl | hsr
        · exact ⟨by change _ ≤ off; omega, hh2⟩
        · have := hp.1 s hsr
          change off + 2 ^ v ≤ s.1 at this
          exact ⟨by omega, (hs s (List.mem_cons.mpr (Or.inr hsr))).2⟩
    · have : pos = size := by omega
      subst this
      exact Tiles.nil _
termination_by pos _ => size - pos
decreasing_by all_goals (apply lt_sub_add_pow; omega)

theorem coverFrom_aligned (size lg : Nat) : ∀ (pos : Nat) (segs : List (Nat × Nat)),
    (∀ s ∈ segs, 2 ^ s.2 ∣ s.1) → ∀ blk ∈ coverFrom size lg pos segs, 2 ^ blk.2 ∣ blk.1
  | pos, [], hs, blk, hb => by
    rw [coverFrom] at hb
    split at hb
    · rename_i h
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only [gapVars]
        by_cases h0 : pos = 0
        · subst h0; exact Nat.dvd_zero _
        · simp only [h0, ↓reduceIte]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) (pow_tz_dvd pos)
      · exact coverFrom_aligned size lg _ [] hs blk hb
    · simp at hb
  | pos, (off, v) :: rest, hs, blk, hb => by
    rw [coverFrom] at hb
    split at hb
    · rename_i h
      split at hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hs _ (List.mem_cons.mpr (Or.inl rfl))
        · exact coverFrom_aligned size lg _ rest
            (fun s hsr => hs s (List.mem_cons.mpr (Or.inr hsr))) blk hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp only [gapVars]
          by_cases h0 : pos = 0
          · subst h0; exact Nat.dvd_zero _
          · simp only [h0, ↓reduceIte]
            exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) (pow_tz_dvd pos)
        · exact coverFrom_aligned size lg _ _ hs blk hb
    · simp at hb
termination_by pos _ => size - pos
decreasing_by all_goals (apply lt_sub_add_pow; omega)

theorem tiles_mem {l : List (Nat × Nat)} {a b : Nat} (h : Tiles l a b) :
    ∀ blk ∈ l, a ≤ blk.1 ∧ blk.1 + 2 ^ blk.2 ≤ b := by
  induction h with
  | nil => intro blk hb; simp at hb
  | cons a v rest b _ ih =>
    intro blk hb
    rcases List.mem_cons.mp hb with rfl | hb
    · have := ih
      -- the rest starts at `a + 2^v` and ends at `b`, so `a + 2^v ≤ b`
      exact ⟨Nat.le_refl _, tiles_le ‹Tiles rest (a + 2 ^ v) b›⟩
    · have := ih blk hb
      have := Nat.one_le_two_pow (n := v)
      exact ⟨by omega, (ih blk hb).2⟩
where
  tiles_le {l : List (Nat × Nat)} {a b : Nat} (h : Tiles l a b) : a ≤ b := by
    induction h with
    | nil => exact Nat.le_refl _
    | cons a v _ _ _ ih => have := Nat.one_le_two_pow (n := v); omega

theorem tiles_pairwise {l : List (Nat × Nat)} {a b : Nat} (h : Tiles l a b) :
    l.Pairwise (fun x y => x.1 + 2 ^ x.2 ≤ y.1) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons a v rest b ht ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy => (tiles_mem ht y hy).1, ih⟩

theorem tiles_covers {l : List (Nat × Nat)} {a b : Nat} (h : Tiles l a b) :
    ∀ x, a ≤ x → x < b → ∃ blk ∈ l, blk.1 ≤ x ∧ x < blk.1 + 2 ^ blk.2 := by
  induction h with
  | nil => intro x h1 h2; omega
  | cons a v rest b _ ih =>
    intro x h1 h2
    by_cases hx : x < a + 2 ^ v
    · exact ⟨(a, v), List.mem_cons.mpr (Or.inl rfl), h1, hx⟩
    · have := Nat.one_le_two_pow (n := v)
      obtain ⟨blk, hb, hb'⟩ := ih x (by omega) h2
      exact ⟨blk, List.mem_cons.mpr (Or.inr hb), hb'⟩

/-- **The cover tiles the table**: its blocks follow one another from `0` to `2 ^ bitVars`. -/
theorem cover_tiles (L : Layout) (hL : L.ok) : Tiles L.cover 0 (2 ^ L.bitVars) := by
  obtain ⟨hseg, hpw⟩ := hL
  exact coverFrom_tiles _ _ 0 L.sorted (Nat.zero_le _)
    (fun s hs => ⟨Nat.zero_le _, (hseg s (List.mem_mergeSort.mp hs)).2⟩) hpw

/-- **The cover's blocks are aligned.** -/
theorem cover_aligned (L : Layout) (hL : L.ok) : ∀ blk ∈ L.cover, 2 ^ blk.2 ∣ blk.1 :=
  coverFrom_aligned _ _ 0 L.sorted (fun s hs =>
    Nat.dvd_of_mod_eq_zero (hL.1 s (List.mem_mergeSort.mp hs)).1)

/-! ## The touched blocks -/

/-- `mark_range` for one block: the block meets `[start, start + len)`. -/
def meetsRange (blk : Nat × Nat) (start len : Nat) : Bool :=
  len != 0 && blk.1 < start + len && start < blk.1 + 2 ^ blk.2

/-- `mark_progression` for one block: whether it meets one of the runs
`[start + k stride, start + k stride + width)`, `k < count`. -/
def meetsProgression (blk : Nat × Nat) (start stride count width : Nat) : Bool :=
  if count = 0 ∨ width = 0 then false
  else if count = 1 ∨ stride = 0 then meetsRange blk start width
  else if blk.1 + 2 ^ blk.2 ≤ start then false
  else decide ((if blk.1 < start + width then 0 else (blk.1 - start - width) / stride + 1) ≤
    min ((blk.1 + 2 ^ blk.2 - 1 - start) / stride) (count - 1))

/-- `Wiring::touched_blocks` for one block: a constraint of the lists names a position in it. -/
def _root_.Dsig.Verifier.WiringSpec.Wiring.touches (W : Wiring) (blk : Nat × Nat) : Bool :=
  W.equal.any (fun e => meetsRange blk e.1 1 || meetsRange blk e.2 1) ||
  (W.fixed.any (fun e => meetsRange blk e.1 1) ||
  (W.wordCopies.any (fun e => meetsRange blk (e.1 * 64) 64 || meetsRange blk (e.2 * 64) 64) ||
  (W.fixedWords.any (fun e => meetsRange blk (e.1 * 64) 64) ||
  (W.subwordCopies.any (fun e => meetsRange blk e.1 e.2.2 || meetsRange blk e.2.1 e.2.2) ||
  (W.subwordFixed.any (fun e => meetsRange blk e.1 e.2.2) ||
  (W.stridedCopies.any (fun s => meetsProgression blk s.src s.srcStride s.count s.width ||
      meetsProgression blk s.dst s.dstStride s.count s.width) ||
  (W.stridedZeros.any (fun s => meetsProgression blk s.start s.stride s.count s.width) ||
  (W.slices.any (fun s => meetsProgression blk s.start (s.strideWords * 64) s.values.length 64) ||
  W.families.any (fun f => (List.range f.ports.length).any fun p =>
    meetsProgression blk (f.src 0 p) (f.stride p * 2 ^ f.gs) f.n f.w ||
      meetsProgression blk (f.dst 0 p) (2 ^ (f.pq + f.gd)) f.n f.w)))))))))

/-- The touched blocks of the cover, in cover order. -/
def _root_.Dsig.Verifier.WiringSpec.Wiring.blocks (W : Wiring) (L : Layout) : List (Nat × Nat) :=
  L.cover.filter W.touches

theorem meetsRange_of_mem {blk : Nat × Nat} {start len x : Nat} (h1 : start ≤ x)
    (h2 : x < start + len) (h3 : blk.1 ≤ x) (h4 : x < blk.1 + 2 ^ blk.2) :
    meetsRange blk start len = true := by
  simp only [meetsRange, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  omega

/-- **A block meeting one of a progression's runs is marked.** -/
theorem meetsProgression_of_mem {blk : Nat × Nat} {start stride count width k b : Nat}
    (hk : k < count) (hb : b < width) (h3 : blk.1 ≤ start + k * stride + b)
    (h4 : start + k * stride + b < blk.1 + 2 ^ blk.2) :
    meetsProgression blk start stride count width = true := by
  unfold meetsProgression
  rw [ite_eq_right (by omega)]
  by_cases hc : count = 1 ∨ stride = 0
  · rw [ite_eq_left hc]
    have hks : k * stride = 0 := by
      rcases hc with hc | hc
      · have : k = 0 := by omega
        subst this; exact Nat.zero_mul _
      · subst hc; exact Nat.mul_zero _
    exact meetsRange_of_mem (x := start + k * stride + b) (by omega) (by omega) h3 h4
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    have hs : 0 < stride := by omega
    apply decide_eq_true
    have hhi : k ≤ (blk.1 + 2 ^ blk.2 - 1 - start) / stride :=
      (Nat.le_div_iff_mul_le hs).mpr (by omega)
    have hlo : (if blk.1 < start + width then 0 else (blk.1 - start - width) / stride + 1) ≤ k := by
      split
      · exact Nat.zero_le _
      · have : (blk.1 - start - width) / stride < k := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
        omega
    exact Nat.le_trans hlo (Nat.le_min.mpr ⟨hhi, by omega⟩)

/-- A position of a run of any kind lies in a touched block. -/
theorem touches_of_run (W : Wiring) (hsl : ∀ s ∈ W.slices, s.start % 64 = 0) (blk : Nat × Nat)
    (K : Kind) (u : Run) (hu : u ∈ W.runs K)
    (b : Nat) (hb : b < u.width) (x : Nat) (hx : x = u.pos + b ∨ ∃ d, u.dst = some d ∧ x = d + b)
    (h3 : blk.1 ≤ x) (h4 : x < blk.1 + 2 ^ blk.2) : W.touches blk = true := by
  simp only [Wiring.touches, Bool.or_eq_true, List.any_eq_true]
  have mr := fun {s l : Nat} (h1 : s ≤ x) (h2 : x < s + l) => meetsRange_of_mem (blk := blk) h1 h2 h3 h4
  cases K with
  | flat =>
    simp only [Wiring.runs, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [copyRun] at hb hx
      refine Or.inl ⟨e, he, ?_⟩
      rcases hx with hx | ⟨d, hd, hx⟩
      · simp [mr (s := e.1) (l := 1) (by omega) (by omega)]
      · cases hd; simp [mr (s := e.2) (l := 1) (by omega) (by omega)]
    · simp only [constRun] at hb hx
      refine Or.inr (Or.inl ⟨e, he, ?_⟩)
      rcases hx with hx | ⟨d, hd, _⟩
      · exact mr (by omega) (by omega)
      · cases hd
  | legacyEqual =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [copyRun] at hb hx
    refine Or.inl ⟨e, he, ?_⟩
    rcases hx with hx | ⟨d, hd, hx⟩
    · simp [mr (s := e.1) (l := 1) (by omega) (by omega)]
    · cases hd; simp [mr (s := e.2) (l := 1) (by omega) (by omega)]
  | legacyFixed =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [constRun] at hb hx
    refine Or.inr (Or.inl ⟨e, he, ?_⟩)
    rcases hx with hx | ⟨d, hd, _⟩
    · exact mr (by omega) (by omega)
    · cases hd
  | wordCopies =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [copyRun] at hb hx
    refine Or.inr (Or.inr (Or.inl ⟨e, he, ?_⟩))
    rcases hx with hx | ⟨d, hd, hx⟩
    · simp [mr (s := e.1 * 64) (l := 64) (by omega) (by omega)]
    · cases hd; simp [mr (s := e.2 * 64) (l := 64) (by omega) (by omega)]
  | fixedWords =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [constRun] at hb hx
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ?_⟩)))
    rcases hx with hx | ⟨d, hd, _⟩
    · exact mr (by omega) (by omega)
    · cases hd
  | subwordCopies =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [copyRun] at hb hx
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ?_⟩))))
    rcases hx with hx | ⟨d, hd, hx⟩
    · simp [mr (s := e.1) (l := e.2.2) (by omega) (by omega)]
    · cases hd; simp [mr (s := e.2.1) (l := e.2.2) (by omega) (by omega)]
  | subwordFixed =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    simp only [constRun] at hb hx
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ?_⟩)))))
    rcases hx with hx | ⟨d, hd, _⟩
    · exact mr (by omega) (by omega)
    · cases hd
  | stridedCopy i =>
    simp only [Wiring.runs] at hu
    cases hs : W.stridedCopies[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      simp only [copyRun] at hb hx
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, List.mem_of_getElem? hs, ?_⟩))))))
      rcases hx with hx | ⟨d, hd, hx⟩
      · simp [meetsProgression_of_mem (blk := blk) (start := s.src) (stride := s.srcStride) hk hb
          (by omega) (by omega)]
      · cases hd
        simp [meetsProgression_of_mem (blk := blk) (start := s.dst) (stride := s.dstStride) hk hb
          (by omega) (by omega)]
  | stridedZero i =>
    simp only [Wiring.runs] at hu
    cases hs : W.stridedZeros[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      simp only [constRun] at hb hx
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, List.mem_of_getElem? hs, ?_⟩)))))))
      rcases hx with hx | ⟨d, hd, _⟩
      · exact meetsProgression_of_mem hk hb (by omega) (by omega)
      · cases hd
  | slice i =>
    simp only [Wiring.runs] at hu
    cases hs : W.slices[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      simp only [constRun] at hb hx
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, List.mem_of_getElem? hs, ?_⟩))))))))
      have h64 : s.start / 64 * 64 = s.start := by
        have := hsl s (List.mem_of_getElem? hs); omega
      rw [h64] at hx
      rcases hx with hx | ⟨d, hd, _⟩
      · exact meetsProgression_of_mem hk hb (by omega) (by omega)
      · cases hd
  | family i =>
    simp only [Wiring.runs] at hu
    cases hs : W.families[i]? with
    | none => rw [hs] at hu; simp at hu
    | some f =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      unfold Fam.recRun at hb hx
      by_cases hp : k % 2 ^ f.pv < f.ports.length
      · rw [ite_eq_left_of' hp] at hb hx
        simp only [copyRun] at hb hx
        have hpos : 0 < 2 ^ f.pv := Nat.two_pow_pos _
        have hi : k / 2 ^ f.pv < f.n := by rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact hk
        generalize k / 2 ^ f.pv = i' at hi hx
        generalize k % 2 ^ f.pv = p at hp hx
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨f, List.mem_of_getElem? hs, ?_⟩))))))))
        refine ⟨p, List.mem_range.mpr hp, ?_⟩
        have es : f.src 0 p + i' * (f.stride p * 2 ^ f.gs) = f.src i' p := by
          simp only [Fam.src, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
        have ed : f.dst 0 p + i' * 2 ^ (f.pq + f.gd) = f.dst i' p := by
          simp only [Fam.dst, Nat.pow_add, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]; omega
        rcases hx with hx | ⟨d, hd, hx⟩
        · simp [meetsProgression_of_mem (blk := blk) (start := f.src 0 p) (stride := f.stride p * 2 ^ f.gs) hi hb
            (by omega) (by omega)]
        · cases hd
          simp [meetsProgression_of_mem (blk := blk) (start := f.dst 0 p) (stride := 2 ^ (f.pq + f.gd)) hi hb
            (by omega) (by omega)]
      · rw [ite_eq_right_of_not' hp] at hb
        simp only [noRun] at hb; omega

/-! ## Where the weight lives -/

section Support

variable {F : Type} [LawfulCommRing F]

/-- `x` is a position at which constraint `c` can weigh something: a position of a copy
between two distinct positions, or the position of a constant. -/
def Names (x : Nat) : Constraint F → Prop
  | .equal p q => (x = p ∨ x = q) ∧ p ≠ q
  | .fixed p _ => x = p

theorem names_of_weight_ne_zero (w : F) (x : Nat) (c : Constraint F)
    (h : constraintWeight w x c ≠ zero) : Names x c := by
  cases c with
  | equal p q =>
    refine ⟨Classical.byContradiction fun hn => h ?_, fun hpq => h ?_⟩
    · simp only [constraintWeight]
      rw [ite_eq_right (fun e => hn (Or.inl e)), ite_eq_right (fun e => hn (Or.inr e)), sub_self]
    · subst hpq
      simp only [constraintWeight]
      exact sub_self _
  | fixed p v =>
    exact Classical.byContradiction fun hn => h (by simp only [constraintWeight]; exact ite_eq_right hn)

theorem names_of_wiringWeight (cs : List (Constraint F)) (r : List F) (x : Nat)
    (h : wiringWeight cs r x ≠ zero) : ∃ c ∈ cs, Names x c := by
  apply Classical.byContradiction
  intro hno
  apply h
  unfold wiringWeight
  apply sumTo_eq_zero
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  exact Classical.byContradiction fun hw =>
    hno ⟨cs[i], List.getElem_mem hi, names_of_weight_ne_zero _ x _ hw⟩

/-- A position an expanded constraint can weigh is a position of a run. -/
theorem names_run (W : Wiring) (x : Nat) (c : Constraint F) (hc : c ∈ W.constraints)
    (hn : Names x c) :
    ∃ K, ∃ u ∈ W.runs K, ∃ b, b < u.width ∧ (x = u.pos + b ∨ ∃ d, u.dst = some d ∧ x = d + b) := by
  unfold Wiring.constraints at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨P, _, hc⟩ := List.mem_flatMap.mp hc
    simp only [Wiring.blockList, List.mem_map] at hc
    obtain ⟨y, _, rfl⟩ := hc
    unfold Wiring.localAt at hn
    cases hu : (W.runs P.kind)[y / 2 ^ P.bVars]? with
    | none => rw [hu] at hn; exact absurd rfl hn.2
    | some u =>
      rw [hu] at hn
      by_cases hb : y % 2 ^ P.bVars < u.width
      · refine ⟨P.kind, u, List.mem_of_getElem? hu, _, hb, ?_⟩
        simp only [Run.at, hb, ↓reduceIte] at hn
        cases hd : u.dst with
        | none => simp only [hd] at hn; exact Or.inl hn
        | some d =>
          simp only [hd] at hn
          rcases hn.1 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨d, rfl, h⟩
      · simp only [Run.at, hb, ↓reduceIte] at hn
        exact absurd rfl hn.2
  · rw [(List.mem_replicate.mp hc).2] at hn
    exact absurd rfl hn.2

/-- **A block the verifier skips carries no weight.** Under `W.ok` and `L.ok` (with the layout's
table the wiring's), a position of the table with nonzero weight lies in a touched block of the
cover. -/
theorem weight_support (W : Wiring) (hok : W.ok) (L : Layout) (hL : L.ok)
    (hbits : L.bitVars = W.bitVars) (r : List F) (x : Nat) (hx : x < 2 ^ W.bitVars)
    (hw : wiringWeight W.constraints r x ≠ zero) :
    ∃ blk ∈ W.blocks L, blk.1 ≤ x ∧ x < blk.1 + 2 ^ blk.2 := by
  obtain ⟨c, hc, hn⟩ := names_of_wiringWeight _ r x hw
  obtain ⟨K, u, hu, b, hb, hpos⟩ := names_run W x c hc hn
  obtain ⟨blk, hblk, h3, h4⟩ :=
    tiles_covers (cover_tiles L hL) x (Nat.zero_le _) (by rw [hbits]; exact hx)
  refine ⟨blk, List.mem_filter.mpr ⟨hblk, ?_⟩, h3, h4⟩
  exact touches_of_run W (fun s hs => (hok.2.2.2.2.2.2.2.2.2.1 s hs).1) blk K u hu b hb x hpos h3 h4

end Support

/-! ## The per-block statement for a slab key -/

section Sound

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **Block-split wiring soundness for a slab key's lists.** `Dsig.Spine.Wiring.wiring_blocks_sound`
at the expanded list `W.constraints` and the touched blocks `W.blocks L` (block `i` at offset
`off i` with `v i` variables), with its structural hypotheses discharged: the blocks lie in the
table, are disjoint and hold every position of nonzero weight (`cover_tiles`, `weight_support`),
the list has `2 ^ μ` entries and names positions of the table (`length_constraints`,
`constraints_inBounds`), and the verifier's target is the list's (`target_eq`).

Hypotheses: `h2` (characteristic two), `hS` (the challenge set has no repeats), `hok`, `hL` (the
receiver's checks; `hbits`: the layout is the wiring's), `hr` (the protocol draws `μ`
challenges), `hnonzero` (the weighted defects do not vanish at the drawn `r`: if the lists fail on
the table, `wiring_zero_test` and `sum_eq_target_count` bound the draws where it does), and
`htotal` (the shares `s` pass the verifier's total check). The prover strategy `P` is quantified.
Conclusion: some share is false, and its block's sum-check ends at the block's
`W~_i(ρ) m~_i(ρ)` (`blockTab`: the weight and the table read from the block's offset) on at most
`2 v_i · |S|^(v_i - 1)` challenge tuples.

What this leaves to others: the table values the block sum-checks end at (the opening of the
returned block claims `m~(ρ_B ‖ sel_B)`), and the challenges being the transcript's
(Fiat-Shamir). -/
theorem slab_wiring_blocks_sound (h2 : Char2 F) (S : List F) (hS : S.Nodup) (W : Wiring)
    (hok : W.ok) (L : Layout) (hL : L.ok) (hbits : L.bitVars = W.bitVars) (m : Nat → F)
    (r : List F) (hr : r.length = W.place.2) (hnonzero : mle (defects m W.constraints) r ≠ zero)
    (s : Nat → F) (htotal : sumTo s (W.blocks L).length = W.target r) :
    ∃ i, i < (W.blocks L).length ∧
      s i ≠ blockSum m W.constraints r (fun j => ((W.blocks L).getD j (0, 0)).1)
        (fun j => ((W.blocks L).getD j (0, 0)).2) i ∧
      ∀ P : List F → UniPoly F,
        ((tuples S ((W.blocks L).getD i (0, 0)).2).filter
            (fun ρ => decide (scRun P (fun _ => 2) [] (s i) ρ
              = some (mul (mle (blockTab (wiringWeight W.constraints r)
                    (fun j => ((W.blocks L).getD j (0, 0)).1) i) ρ)
                  (mle (blockTab m (fun j => ((W.blocks L).getD j (0, 0)).1) i) ρ))))).length * S.length
          ≤ (2 * ((W.blocks L).getD i (0, 0)).2) * S.length ^ ((W.blocks L).getD i (0, 0)).2 := by
  have hget : ∀ i (hi : i < (W.blocks L).length), (W.blocks L).getD i (0, 0) = (W.blocks L)[i] := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have htiles := cover_tiles L hL
  have hpw : (W.blocks L).Pairwise (fun x y => x.1 + 2 ^ x.2 ≤ y.1) :=
    (tiles_pairwise htiles).sublist List.filter_sublist
  have hinblk : ∀ blk ∈ W.blocks L, blk.1 + 2 ^ blk.2 ≤ 2 ^ W.bitVars := fun blk hb => by
    rw [← hbits]; exact (tiles_mem htiles blk (List.mem_filter.mp hb).1).2
  refine wiring_blocks_sound S hS m W.constraints r W.bitVars (W.blocks L).length _ _ s
    (by rw [length_constraints W hok, hr]; exact Nat.le_refl _) (constraints_inBounds W hok)
    hnonzero ?_ ?_ ?_ (by rw [htotal, target_eq h2 W hok r hr])
  · intro i hi
    rw [hget i hi]
    exact hinblk _ (List.getElem_mem hi)
  · intro i j x hi hj h1 h2' h3 h4
    rw [hget i hi] at h1 h2'
    rw [hget j hj] at h3 h4
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · have := List.pairwise_iff_getElem.mp hpw i j hi hj hij
      omega
    · exact hij
    · have := List.pairwise_iff_getElem.mp hpw j i hj hi hij
      omega
  · intro x hx hw
    obtain ⟨blk, hblk, h3, h4⟩ := weight_support W hok L hL hbits r x hx hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hblk
    exact ⟨i, hi, by rw [hget i hi]; exact h3, by rw [hget i hi]; exact h4⟩


/-- Admit the block list only for the matching bit width, aligned,
non-overlapping segments and validated wiring. -/
def admitBlocks (W : Wiring) (L : Layout) : Option (List (Nat × Nat)) :=
  if W.ok ∧ L.ok ∧ L.bitVars = W.bitVars then some (W.blocks L) else none

theorem admitted_layout {W : Wiring} {L : Layout} {blocks : List (Nat × Nat)}
    (h : admitBlocks W L = some blocks) :
    W.ok ∧ L.ok ∧ L.bitVars = W.bitVars ∧ W.blocks L = blocks := by
  unfold admitBlocks at h
  split at h
  · rename_i ht
    exact ⟨ht.1, ht.2.1, ht.2.2, Option.some.inj h⟩
  · contradiction

theorem admitted_blocks_sound (h2 : Char2 F) (S : List F) (hS : S.Nodup) (W : Wiring)
    (L : Layout) (blocks : List (Nat × Nat)) (ha : admitBlocks W L = some blocks) (m : Nat → F)
    (r : List F) (hr : r.length = W.place.2) (hnonzero : mle (defects m W.constraints) r ≠ zero)
    (s : Nat → F) (htotal : sumTo s blocks.length = W.target r) :
    ∃ i, i < blocks.length ∧
      s i ≠ blockSum m W.constraints r (fun j => (blocks.getD j (0, 0)).1)
        (fun j => (blocks.getD j (0, 0)).2) i ∧
      ∀ P : List F → UniPoly F,
        ((tuples S (blocks.getD i (0, 0)).2).filter
            (fun ρ => decide (scRun P (fun _ => 2) [] (s i) ρ
              = some (mul (mle (blockTab (wiringWeight W.constraints r)
                    (fun j => (blocks.getD j (0, 0)).1) i) ρ)
                  (mle (blockTab m (fun j => (blocks.getD j (0, 0)).1) i) ρ))))).length * S.length
          ≤ (2 * (blocks.getD i (0, 0)).2) * S.length ^ (blocks.getD i (0, 0)).2 := by
  obtain ⟨hw, hl, he, rfl⟩ := admitted_layout ha
  exact slab_wiring_blocks_sound h2 S hS W hw L hl he m r hr hnonzero s htotal

end Sound

/-! ## Examples -/

-- A 2^8-bit table with one segment of 2^6 bits at 64: the segment and the aligned blocks
-- around it (the same cover as panzk's `TransparentWiring` guard).
#guard ({ bitVars := 8, segs := [(64, 6)] : Layout }.cover) == [(0, 6), (64, 6), (128, 7)]
#guard ({ bitVars := 8, segs := [(64, 6)] : Layout }.ok)
-- Unsorted segments and a gap that is not a power of two.
#guard ({ bitVars := 8, segs := [(192, 5), (32, 5)] : Layout }.cover)
  == [(0, 5), (32, 5), (64, 6), (128, 6), (192, 5), (224, 5)]
-- Only blocks holding a constrained position are touched.
#guard ({ bitVars := 8, equal := [(3, 70)] : Wiring }.blocks { bitVars := 8, segs := [(64, 6)] })
  == [(0, 6), (64, 6)]

end Dsig.Verifier.WiringCover
