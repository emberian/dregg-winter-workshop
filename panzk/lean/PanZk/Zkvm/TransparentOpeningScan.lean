import PanZk.Zkvm.TransparentOpeningLeaf
import PanZk.Zkvm.TransparentOpeningStage0

/-! # A later stage's scan is `fill`

A later stage's leaf lane (`TransparentOpeningLeaf.scanW`) scans the `N = 2^k` positions
`Q + t` of its fiber, `Q = q 2^k`: a position the previous stage queried next (its query list's
cell `pPrev + pp`, `pp` below the count `K'`) takes that query's fold (the table cell `pF + 3 pp`)
and consumes the query, any other the next sent symbol. `BinPcsVerify.fill` rebuilds the fibers of
all queries of the stage the same way over the joined positions.

`scan_fill`: from a block boundary (every previous query from `pp0` on is at or after `Q`, the
previous list strictly increasing), after the `N` positions the scan has consumed exactly the
previous queries below `Q + N`, read one sent symbol per position it did not find, and its symbols
are `fill`'s over the block, `fill` continuing over the later positions from the queries and sent
symbols left. `dedup_block`: the deduplicated shifts of the queries from a boundary are the block's
shift followed by those from the next boundary. -/

namespace PanZk.Zkvm.TransparentOpeningScan

open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentOpeningSound (advVal extW tabVal)
open PanZk.Zkvm.TransparentOpeningLeaf (scanW scanStep scanW_length)
open Dsig.Spine.BinPcsVerify (E fill dedupSorted)
open Dsig.Piop.CommRingOps (zero)

set_option autoImplicit false

/-! ## `fill`, one position at a time -/

/-- A known value whose position is below every position left is never read again. -/
theorem fill_skip (p : Nat) (v : E) (kn : List (Nat × E)) (sent : List E) :
    ∀ ps : List Nat, (∀ y ∈ ps, p < y) → fill ps ((p, v) :: kn) sent = fill ps kn sent
  | [], _ => rfl
  | y :: ps, h => by
    have hy := h y List.mem_cons_self
    simp only [fill]
    rw [List.dropWhile_cons_of_pos (by simpa using hy)]

/-- A position the known values hold takes the known value. -/
theorem fill_hit (p : Nat) (v : E) (kn : List (Nat × E)) (sent : List E) (ps : List Nat)
    (h : ∀ y ∈ ps, p < y) : fill (p :: ps) ((p, v) :: kn) sent = v :: fill ps kn sent := by
  simp only [fill]
  rw [List.dropWhile_cons_of_neg (by simp)]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [fill_skip p v kn sent ps h]

/-- A position below every known value's takes the next sent symbol. -/
theorem fill_miss (p : Nat) (kn : List (Nat × E)) (sent : List E) (ps : List Nat)
    (h : ∀ x ∈ kn.head?, p < x.1) : fill (p :: ps) kn sent = sent.headD zero :: fill ps kn sent.tail := by
  cases kn with
  | nil => rfl
  | cons x kn =>
    have hx : p < x.1 := h x rfl
    simp only [fill]
    rw [List.dropWhile_cons_of_neg (by simp; omega)]
    simp only [show (x.1 == p) = false by simpa using Nat.ne_of_gt hx]
    rfl

/-- The deduplicated shifts from a boundary: a block of equal shifts `q`, then larger ones. -/
theorem dedup_block (q : Nat) : ∀ (l1 l2 : List Nat), l1 ≠ [] → (∀ x ∈ l1, x = q) → (∀ x ∈ l2.head?, q < x) →
    dedupSorted (l1 ++ l2) = q :: dedupSorted l2
  | [], _, h, _, _ => absurd rfl h
  | [a], l2, _, h1, h2 => by
    have ha : a = q := h1 a List.mem_cons_self
    subst ha
    cases l2 with
    | nil => simp [dedupSorted]
    | cons b l2 =>
      have hb : a < b := h2 b rfl
      show dedupSorted (a :: b :: l2) = _
      rw [dedupSorted, ite_eq_right (by simpa using Nat.ne_of_lt hb)]
  | a :: a' :: l1, l2, _, h1, h2 => by
    have ha : a = q := h1 a List.mem_cons_self
    have ha' : a' = q := h1 a' (by simp)
    subst ha ha'
    show dedupSorted (a' :: a' :: (l1 ++ l2)) = _
    rw [dedupSorted, ite_eq_left (by simp)]
    exact dedup_block a' (a' :: l1) l2 (by simp) (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2

#assert_std_axioms fill_skip fill_hit fill_miss dedup_block

/-! ## The scan from a block boundary -/

/-- The previous stage's query `i`: the first word of the cell `pPrev + i`. -/
def Pn (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (i : Nat) : Nat :=
  (H (pPrev + BitVec.ofNat 64 i)).1.toNat

/-- The previous stage's queries from `pp` to `K` with their folds (the table at `pF`), as `fill`
takes them. -/
def knownFrom (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF : BitVec 64) (K pp : Nat) : List (Nat × E) :=
  (List.range' pp (K - pp)).map fun i => (Pn H pPrev i, tabVal H pF i)

/-- A fiber's positions `Q + t`, `t < N`. -/
def block (Q N : Nat) : List Nat := (List.range N).map (Q + ·)

/-- The field values of `n` five-word symbols. -/
def symsOf (ws : List (BitVec 64)) (n : Nat) : List E := (List.range n).map fun u => extW (fun m => ws.getD m 0#64) (5 * u)

theorem knownFrom_head (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF : BitVec 64) (K pp : Nat) (h : pp < K) :
    knownFrom H pPrev pF K pp = (Pn H pPrev pp, tabVal H pF pp) :: knownFrom H pPrev pF K (pp + 1) := by
  unfold knownFrom
  rw [show K - pp = (K - (pp + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem knownFrom_end (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF : BitVec 64) (K pp : Nat) (h : K ≤ pp) :
    knownFrom H pPrev pF K pp = [] := by
  simp [knownFrom, show K - pp = 0 by omega]

theorem symsOf_snoc (ws ws' : List (BitVec 64)) (t : Nat) (hl : ws.length = 5 * t) (_hl' : ws'.length = 5) :
    symsOf (ws ++ ws') (t + 1) = symsOf ws t ++ [extW (fun m => ws'.getD m 0#64) 0] := by
  unfold symsOf
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro u hu
    have hu' := List.mem_range.mp hu
    exact TransparentOpeningSound.extW_congr _ _ _ _ fun i hi => by
      rw [SpTri.getD_append_lt _ _ _ _ (by omega)]
  · congr 1
    exact TransparentOpeningSound.extW_congr _ _ _ _ fun i hi => by
      rw [SpTri.getD_append_ge _ _ _ _ (by omega), hl, show 5 * t + i - 5 * t = 0 + i by omega]

#assert_std_axioms knownFrom_head knownFrom_end symsOf_snoc

/-- What the scan has established after `t` positions, its state `S`: the previous queries
consumed are those from `pp0` below `Q + t`, the ones left are at or after `Q + t`, one sent symbol
is read per position not found, and when the sent symbols read are among `ext`, `fill` over the
block and `rest` is the symbols so far followed by `fill` over the positions left. -/
def ScanAt (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF kp qk pp0 ep0 : BitVec 64) (ext : List E)
    (rest : List Nat) (N t : Nat) (S : BitVec 64 × BitVec 64 × List (BitVec 64)) : Prop :=
  pp0.toNat ≤ S.1.toNat ∧ S.1.toNat ≤ kp.toNat ∧ S.1.toNat + S.2.1.toNat = pp0.toNat + ep0.toNat + t ∧ ep0.toNat ≤ S.2.1.toNat ∧
    (∀ i, pp0.toNat ≤ i → i < S.1.toNat → Pn H pPrev i < qk.toNat + t) ∧
    (∀ i, S.1.toNat ≤ i → i < kp.toNat → qk.toNat + t ≤ Pn H pPrev i) ∧
    (S.2.1.toNat ≤ ext.length →
      fill (block qk.toNat N ++ rest) (knownFrom H pPrev pF kp.toNat pp0.toNat) (ext.drop ep0.toNat) =
        symsOf S.2.2 t ++ fill ((block qk.toNat N).drop t ++ rest) (knownFrom H pPrev pF kp.toNat S.1.toNat)
          (ext.drop S.2.1.toNat))

theorem block_drop (Q N t : Nat) (ht : t < N) : (block Q N).drop t = (Q + t) :: (block Q N).drop (t + 1) := by
  unfold block
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The scan from a block boundary.** With the previous queries from `pp0` strictly increasing
and at or after `Q` (`hinc`, `hlo`), the positions after the block's at or after `Q + N` (`hrest`)
and the sent symbols `ext` the five words from word `ext2 + 5 e` (`hext`), the scan after `t ≤ N`
positions meets `ScanAt`. -/
theorem scan_fill (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF ext2 kp qk pp0 ep0 : BitVec 64) (ext : List E)
    (rest : List Nat) (N : Nat) (hQ : qk.toNat + N ≤ 2 ^ 64) (hep : ep0.toNat + N < 2 ^ 64)
    (hpp0 : pp0.toNat ≤ kp.toNat)
    (hinc : ∀ i i', pp0.toNat ≤ i → i < i' → i' < kp.toNat → Pn H pPrev i < Pn H pPrev i')
    (hlo : ∀ i, pp0.toNat ≤ i → i < kp.toNat → qk.toNat ≤ Pn H pPrev i)
    (hrest : ∀ y ∈ rest, qk.toNat + N ≤ y)
    (hext : ∀ e < ext.length, ext.getD e zero = extW (heapStream H 0#64) ((ext2.toNat + 5 * e) % 2 ^ 64)) :
    ∀ t, t ≤ N → ScanAt H pPrev pF kp qk pp0 ep0 ext rest N t (scanW H pPrev pF ext2 kp qk pp0 ep0 t)
  | 0, _ => by
    unfold ScanAt
    simp only [scanW]
    exact ⟨Nat.le_refl _, hpp0, rfl, Nat.le_refl _, fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => by simpa using hlo i h1 h2,
      fun _ => by simp [symsOf]⟩
  | t + 1, ht => by
    obtain ⟨h1, h2, h3, h3', h4, h5, h6⟩ := scan_fill H pPrev pF ext2 kp qk pp0 ep0 ext rest N hQ hep hpp0 hinc hlo hrest hext t
      (by omega)
    generalize hS : scanW H pPrev pF ext2 kp qk pp0 ep0 t = S at h1 h2 h3 h3' h4 h5 h6
    have hsl : S.2.2.length = 5 * t := by rw [← hS, scanW_length]
    have hstep : scanW H pPrev pF ext2 kp qk pp0 ep0 (t + 1) =
        let r := scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) S.1 S.2.1
        (if r.1 then S.1 + 1#64 else S.1, if r.1 then S.2.1 else S.2.1 + 1#64, S.2.2 ++ r.2) := by
      rw [← hS]; rfl
    rw [hstep]
    unfold ScanAt
    dsimp only
    have hpos : (qk + BitVec.ofNat 64 t).toNat = qk.toNat + t := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hPn : (H (pPrev + S.1)).1.toNat = Pn H pPrev S.1.toNat := by
      unfold Pn; rw [ofNat_toNat64]
    have hr1 : (scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) S.1 S.2.1).1 =
        decide (S.1.toNat < kp.toNat ∧ Pn H pPrev S.1.toNat = qk.toNat + t) := by
      unfold scanStep
      dsimp only
      rw [← hPn, ← hpos]
      by_cases hlt : S.1.toNat < kp.toNat
      · by_cases he : (H (pPrev + S.1)).1 = qk + BitVec.ofNat 64 t
        · simp [hlt, he]
        · have : ¬ (H (pPrev + S.1)).1.toNat = (qk + BitVec.ofNat 64 t).toNat := fun h => he (BitVec.eq_of_toNat_eq h)
          have hb : ((H (pPrev + S.1)).1 == qk + BitVec.ofNat 64 t) = false := by simpa using he
          rw [hb, Bool.and_false]
          exact (decide_eq_false fun h => this h.2).symm
      · simp [hlt]
    have hr2 : (scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) S.1 S.2.1).2 =
        if (scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) S.1 S.2.1).1 then
          (List.range 5).map (cellWord H (pF + ((S.1 <<< 1) + S.1)))
        else (List.range 5).map fun i => heapStream H 0#64 ((ext2 + ((S.2.1 <<< 2) + S.2.1)).toNat + i) := rfl
    generalize scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) S.1 S.2.1 = r at hr1 hr2
    have hbd := block_drop qk.toNat N t (by omega)
    have hgt : ∀ y ∈ (block qk.toNat N).drop (t + 1) ++ rest, qk.toNat + t < y := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
        simp [block]
        omega
      · have := hrest y hy; omega
    by_cases hh : S.1.toNat < kp.toNat ∧ Pn H pPrev S.1.toNat = qk.toNat + t
    · -- a previous query: its fold, consumed
      have hrt : r.1 = true := by rw [hr1]; simpa using hh
      rw [hrt] at hr2 ⊢
      simp only [↓reduceIte] at hr2 ⊢
      have hpp1 : (S.1 + 1#64).toNat = S.1.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      refine ⟨by omega, by omega, by omega, h3', fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_, fun hle => ?_⟩
      · rw [hpp1] at hi2
        by_cases hi : i < S.1.toNat
        · have := h4 i hi1 hi; omega
        · rw [show i = S.1.toNat by omega, hh.2]; omega
      · rw [hpp1] at hi1
        have := hinc S.1.toNat i h1 (by omega) hi2
        omega
      · rw [h6 hle, hbd, knownFrom_head H pPrev pF _ _ hh.1, hh.2, List.cons_append, fill_hit _ _ _ _ _ hgt,
          symsOf_snoc _ _ t hsl (by rw [hr2]; simp), hpp1, List.append_assoc]
        congr 2
        rw [hr2]
        unfold tabVal advVal
        rw [TransparentOpeningStage0.shl1_add]
        simp [extW, List.getD_eq_getElem?_getD]
    · -- a sent symbol
      have hrf : r.1 = false := by rw [hr1]; simpa using hh
      rw [hrf] at hr2 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hr2 ⊢
      have hep1 : (S.2.1 + 1#64).toNat = S.2.1.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      refine ⟨h1, h2, by omega, by omega, fun i hi1 hi2 => by have := h4 i hi1 hi2; omega, fun i hi1 hi2 => ?_, fun hle => ?_⟩
      · by_cases hi : i = S.1.toNat
        · subst hi
          have := h5 _ hi1 hi2
          have hne : Pn H pPrev S.1.toNat ≠ qk.toNat + t := fun he => hh ⟨hi2, he⟩
          omega
        · have := hinc S.1.toNat i h1 (by omega) hi2
          have := h5 _ (Nat.le_refl _) (by omega)
          omega
      · rw [hep1] at hle
        have hlt : S.2.1.toNat < ext.length := by omega
        rw [h6 (by omega), hbd, List.cons_append]
        rw [fill_miss _ _ _ _ fun x hx => ?_]
        · rw [symsOf_snoc _ _ t hsl (by rw [hr2]; simp), hep1, List.append_assoc, List.tail_drop]
          congr 2
          rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD, hext _ hlt, hr2]
          refine TransparentOpeningSound.extW_congr _ _ _ _ fun i hi => ?_
          have hw : (ext2 + ((S.2.1 <<< 2) + S.2.1)).toNat = (ext2.toNat + 5 * S.2.1.toNat) % 2 ^ 64 := by
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            omega
          simp [List.getD_eq_getElem?_getD, hi, hw]
        · by_cases hk : S.1.toNat < kp.toNat
          · rw [knownFrom_head H pPrev pF _ _ hk] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            have := h5 _ (Nat.le_refl _) hk
            have hne : Pn H pPrev S.1.toNat ≠ qk.toNat + t := fun he => hh ⟨hk, he⟩
            simp only
            omega
          · rw [knownFrom_end H pPrev pF _ _ (by omega)] at hx
            simp at hx

#assert_std_axioms block_drop ofNat_toNat64 scan_fill

/-! ## Pieces of `n`, and a later stage's leaf digest on words -/

open Dsig.Spine.BinPcsVerify (chunks hashLeafExt extsBytes extBytes gfBytes leafAddr le64)
open PanZk.Zkvm.TransparentOpeningClimb (digW le64_wordBytes wordsBytes_flatMap)
open PanZk.Zkvm.TransparentOpeningSponge (stAfter sponge_words)

theorem chunks_go_fuel {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ (fuel fuel' : Nat) (xs : List α), xs.length ≤ fuel → xs.length ≤ fuel' →
      chunks.go n fuel xs = chunks.go n fuel' xs
  | 0, fuel', xs, h, _ => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    cases fuel' <;> rfl
  | f + 1, 0, xs, _, h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rfl
  | f + 1, f' + 1, [], _, _ => rfl
  | f + 1, f' + 1, x :: xs, h, h' => by
    show _ :: _ = _ :: _
    rw [chunks_go_fuel n hn f f' _ (by simp at h ⊢; omega) (by simp at h' ⊢; omega)]

/-- A first piece of exactly `n` values. -/
theorem chunks_append {α : Type} (n : Nat) (hn : 0 < n) (l r : List α) (hl : l.length = n) :
    chunks n (l ++ r) = l :: chunks n r := by
  unfold chunks
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < l.length))
  rw [List.cons_append, List.length_cons]
  show (x :: (xs ++ r)).take n :: chunks.go n (xs ++ r).length ((x :: (xs ++ r)).drop n) = _
  rw [← List.cons_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  congr 1
  exact chunks_go_fuel n hn _ _ r (by simp) (Nat.le_refl _)

theorem chunks_nil {α : Type} (n : Nat) : chunks n ([] : List α) = [] := rfl

theorem extBytes_extW (g : Nat → BitVec 64) (o : Nat) :
    extBytes (extW g o) = (List.range 5).flatMap fun i => le64 (g (o + i)).toNat := by
  simp [extBytes, extW, Dsig.BinField.BinExt320.ofWords, gfBytes, Dsig.BinField.GF2_64.ofNat,
    Nat.mod_eq_of_lt (BitVec.isLt _), List.range_succ]

theorem extsBytes_symsOf (g : Nat → BitVec 64) : ∀ n,
    extsBytes ((List.range n).map fun u => extW g (5 * u)) = (List.range (5 * n)).flatMap fun m => le64 (g m).toNat
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, extsBytes, List.flatMap_append, ← extsBytes,
      extsBytes_symsOf g n, show 5 * (n + 1) = 5 * n + 5 by omega, List.range_add, List.flatMap_append,
      List.flatMap_singleton, extBytes_extW, List.flatMap_map]

theorem shl56_xor (c q : Nat) (hq : q < 2 ^ 56) : (c <<< 56) ||| q = (c <<< 56) ^^^ q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hi : i < 56
  · have : ¬ 56 ≤ i := by omega
    simp [Nat.testBit_shiftLeft, this]
  · have : q.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- **A later stage's leaf digest on words**, at every digest width of `dw ≤ 17` words.
`hashLeafExt (.turboShake (8 dw)) tree q` of the symbols whose words are `ws` (five each) is the first
`dw` lanes of the program's sponge over `ws` and the leaf address word `((tree mod 256) << 56) xor q`
under `0x1A`. -/
theorem hashLeafExt_words (dw : Nat) (hdw : dw ≤ 17) (tree n : Nat) (ws : List (BitVec 64)) (q : BitVec 64)
    (hl : ws.length = 5 * n) (hq : q.toNat < 2 ^ 56) :
    hashLeafExt (.turboShake (8 * dw)) tree q.toNat (symsOf ws n) =
      digW dw (stAfter (ws ++ [BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ q]) 0x1A
        ((ws ++ [BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ q]).length / 17 + 1)
        ((ws ++ [BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ q]).length / 17 + 1)) := by
  rw [← sponge_words dw hdw]
  simp only [hashLeafExt, Dsig.Spine.BinPcsVerify.hashLeaf]
  have hsp : (Dsig.Emit.Duplex.Permutation.keccak).sponge = Dsig.Emit.turboShake256List := rfl
  rw [hsp]
  congr 1
  rw [wordsBytes_flatMap, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
  congr 1
  · unfold symsOf
    rw [extsBytes_symsOf, List.flatMap_map]
    have hws : ws = (List.range (5 * n)).map fun m => ws.getD m 0#64 := by
      apply List.ext_getElem (by simp [hl])
      intro m h1 h2
      simp [List.getD_eq_getElem?_getD, h1]
    conv => rhs; rw [hws]
    rw [List.flatMap_map]
    apply TransparentOpeningSound.flatMap_congr
    intro m _
    rw [← le64_wordBytes]
    simp
  · rw [← le64_wordBytes]
    have hc : (tree % 256) <<< 56 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; have : tree % 256 < 256 := Nat.mod_lt _ (by decide); omega
    simp only [leafAddr, UInt64.toNat_ofBitVec, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      shl56_xor _ _ hq]

#assert_std_axioms chunks_go_fuel chunks_append chunks_nil extBytes_extW extsBytes_symsOf shl56_xor hashLeafExt_words

end PanZk.Zkvm.TransparentOpeningScan
