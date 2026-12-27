import Dsig.Verifier.WiringCWords
import Dsig.Tactics.StdAxioms

/-! # A `Wiring`'s statement words

`encode W` is the words the compiled receiver reads (`WiringC`'s module documentation fixes the
layout), the reference for `dsig_slab::wiring_lean::words`: `bitVars`, the nine counts, the records
list after list, the family count and the family tables' pairs, the family records, then every
slice's values and every family's ports. A slice's or a family's `at` word points into those values.

* `decode_encode`: for a wiring whose numbers are words (`EncOk`), `decode` reads `W` back from
  `encode W`.
* `famPairs`: the family tables the words ask for, per family and per port whose stride is a power
  of two `2^e`, the pair `(6 + pv, gs + e)`, without repeats, in order of first appearance. A pair is
  a hint the evaluator checks before it reads the table (`WiringC.famPort`), so no value depends on
  it; `decode` does not read it.

`#guard`s at the end pin the words of two keys, one with families; `dsig-slab`'s
`wiring_lean::tests` compares its `words` with them. -/

namespace Dsig.Verifier.WiringCEncode

open Dsig.Verifier.WiringSpec Dsig.Verifier.WiringCWords Dsig.Verifier.WiringCSound

set_option autoImplicit false

/-- A stride that is a power of two. -/
def isPow2 (s : Nat) : Bool := s != 0 && s == 2 ^ Nat.log2 s

/-- The family tables' pairs. -/
def famPairs (fs : List Fam) : List (Nat × Nat) :=
  (fs.flatMap fun f => f.ports.filterMap fun p =>
    if isPow2 p.2 then some (6 + f.pv, f.gs + Nat.log2 p.2) else none).eraseDups

/-- Running offsets from `a` of a list of lengths. -/
def offsets (a : Nat) : List Nat → List Nat
  | [] => []
  | l :: ls => a :: offsets (a + l) ls

/-- The words of the nine lists' records. -/
def recsLen (W : Wiring) : Nat :=
  2 * (W.equal.length + W.fixed.length + W.wordCopies.length + W.fixedWords.length) +
  3 * (W.subwordCopies.length + W.subwordFixed.length) + 6 * W.stridedCopies.length +
  4 * (W.stridedZeros.length + W.slices.length)

/-- Where the values start: after the family records. -/
def valStart (W : Wiring) : Nat :=
  10 + recsLen W + 2 + 2 * (famPairs W.families).length + 8 * W.families.length

/-- The slices' `at` words. -/
def sliceAt (W : Wiring) : List Nat := offsets (valStart W) (W.slices.map (·.values.length))

/-- The families' `at` words. -/
def famAtW (W : Wiring) : List Nat :=
  offsets (valStart W + (W.slices.map (·.values.length)).sum) (W.families.map (2 * ·.ports.length))

/-- The segments of the words, in order. -/
def segs (W : Wiring) : List (List Nat) :=
  [[W.bitVars, W.equal.length, W.fixed.length, W.wordCopies.length, W.fixedWords.length,
      W.subwordCopies.length, W.subwordFixed.length, W.stridedCopies.length, W.stridedZeros.length,
      W.slices.length],
    W.equal.flatMap (fun e => [e.1, e.2]),
    W.fixed.flatMap (fun e => [e.1, if e.2 then 1 else 0]),
    W.wordCopies.flatMap (fun e => [e.1, e.2]),
    W.fixedWords.flatMap (fun e => [e.1, e.2]),
    W.subwordCopies.flatMap (fun e => [e.1, e.2.1, e.2.2]),
    W.subwordFixed.flatMap (fun e => [e.1, e.2.1, e.2.2]),
    W.stridedCopies.flatMap (fun s => [s.src, s.srcStride, s.dst, s.dstStride, s.count, s.width]),
    W.stridedZeros.flatMap (fun s => [s.start, s.stride, s.count, s.width]),
    (W.slices.zip (sliceAt W)).flatMap (fun x => [x.1.start, x.1.strideWords, x.1.values.length, x.2]),
    [W.families.length, (famPairs W.families).length],
    (famPairs W.families).flatMap (fun p => [p.1, p.2]),
    (W.families.zip (famAtW W)).flatMap
      (fun x => [x.1.n, x.1.w, x.1.gs, x.1.gd, x.1.d0, x.1.pq, x.1.ports.length, x.2]),
    W.slices.flatMap (·.values),
    W.families.flatMap (fun f => f.ports.flatMap fun p => [p.1, p.2])]

/-- **The statement's words of a wiring.** -/
def encode (W : Wiring) : List Nat := (segs W).flatten

/-- The words as the receiver reads them: word `i` is entry `i`, zero past the end. -/
def wordsOf (l : List Nat) : UInt64 → UInt64 := fun i => UInt64.ofNat (l.getD i.toNat 0)

/-! ## Reading the words back -/

/-- The words fit `u64`s and there are fewer than `2 ^ 64` of them. -/
def EncOk (W : Wiring) : Prop := (encode W).length < 2 ^ 64 ∧ ∀ x ∈ encode W, x < 2 ^ 64

instance (W : Wiring) : Decidable (EncOk W) := by unfold EncOk; infer_instance

theorem gd_app_left (a b : List Nat) (i : Nat) (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_app_right (a b : List Nat) (i : Nat) : (a ++ b).getD (a.length + i) 0 = b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Entry `i` of item `k` of a flattened list of items. -/
theorem getD_flatMap {α : Type} (g : α → List Nat) : ∀ (L : List α) (k i : Nat) (hk : k < L.length),
    i < (g L[k]).length →
    (L.flatMap g).getD (((L.take k).map fun x => (g x).length).sum + i) 0 = (g L[k]).getD i 0
  | [], _, _, hk, _ => absurd hk (by simp)
  | a :: L, 0, i, _, hi => by
    simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      List.getElem_cons_zero] at hi ⊢
    exact gd_app_left _ _ _ hi
  | a :: L, k + 1, i, hk, hi => by
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_succ] at hi ⊢
    rw [Nat.add_assoc, gd_app_right]
    exact getD_flatMap g L k i (by simpa using hk) hi

theorem sum_take_const {α : Type} (g : α → List Nat) (r : Nat) (hg : ∀ x, (g x).length = r) :
    ∀ (L : List α) (k : Nat), k ≤ L.length → ((L.take k).map fun x => (g x).length).sum = r * k
  | [], k, h => by simp at h; subst h; simp
  | a :: L, 0, _ => by simp
  | a :: L, k + 1, h => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [hg, sum_take_const g r hg L k (by simpa using h), Nat.mul_succ]; omega

theorem length_flatMap_const {α : Type} (g : α → List Nat) (r : Nat) (hg : ∀ x, (g x).length = r)
    (L : List α) : (L.flatMap g).length = r * L.length := by
  rw [List.length_flatMap]
  have := sum_take_const g r hg L L.length (Nat.le_refl _)
  rwa [List.take_length] at this

theorem length_offsets (a : Nat) : ∀ ls : List Nat, (offsets a ls).length = ls.length
  | [] => rfl
  | _ :: ls => by simp [offsets, length_offsets _ ls]

theorem getElem_offsets : ∀ (a : Nat) (ls : List Nat) (k : Nat) (hk : k < (offsets a ls).length),
    (offsets a ls)[k] = a + (ls.take k).sum
  | a, [], k, hk => absurd hk (by simp [offsets])
  | a, l :: ls, 0, _ => by simp [offsets]
  | a, l :: ls, k + 1, hk => by
    simp only [offsets, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [getElem_offsets (a + l) ls k (by simpa [offsets] using hk)]; omega

section read

variable (W : Wiring) (hE : EncOk W)
include hE

/-- A word of the encoding as the receiver reads it. -/
theorem wd_enc (i : Nat) (hi : i < 2 ^ 64) : wd (wordsOf (encode W)) i = (encode W).getD i 0 := by
  unfold wd wordsOf
  have hv : (encode W).getD (UInt64.ofNat i).toNat 0 < 2 ^ 64 := by
    rw [List.getD_eq_getElem?_getD]
    by_cases h : (UInt64.ofNat i).toNat < (encode W).length
    · rw [List.getElem?_eq_getElem h]; exact hE.2 _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]; decide
  rw [u_ofNat hv, u_ofNat hi]

/-- A word of segment `j` at its offset. -/
theorem wd_seg (j i : Nat) (hj : j < (segs W).length) (hi : i < ((segs W)[j]).length) :
    wd (wordsOf (encode W)) ((((segs W).take j).map List.length).sum + i) = ((segs W)[j]).getD i 0 := by
  have h := getD_flatMap id (segs W) j i hj hi
  have hl : (((segs W).take j).map List.length).sum + i < (encode W).length := by
    unfold encode
    rw [List.length_flatten]
    have hsplit := List.take_append_drop j (segs W)
    have hs : ((segs W).map List.length).sum = (((segs W).take j).map List.length).sum + ((segs W)[j]).length +
        (((segs W).drop (j + 1)).map List.length).sum := by
      conv => lhs; rw [← hsplit]
      rw [List.map_append, List.sum_append, List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]; omega
    omega
  rw [wd_enc W hE _ (by have := hE.1; omega)]
  unfold encode
  rw [List.flatten_eq_flatMap]
  exact h

/-- Field `e` of record `k` of a segment of fixed-width records. -/
theorem wd_rec {α : Type} (j : Nat) (hj : j < (segs W).length) (X : List α) (g : α → List Nat) (r : Nat)
    (hseg : (segs W)[j] = X.flatMap g) (hg : ∀ x, (g x).length = r) (k e : Nat) (hk : k < X.length)
    (he : e < r) :
    wd (wordsOf (encode W)) ((((segs W).take j).map List.length).sum + (r * k + e)) = (g X[k]).getD e 0 := by
  have hlt : r * k + e < r * X.length := by
    have := Nat.mul_le_mul_left r (show k + 1 ≤ X.length by omega); rw [Nat.mul_succ] at this; omega
  rw [wd_seg W hE j _ hj (by rw [hseg, length_flatMap_const g r hg]; exact hlt), hseg]
  rw [← sum_take_const g r hg X k (by omega)]
  exact getD_flatMap g X k e hk (by rw [hg]; exact he)

end read

/-- The segments' lengths. -/
def segLens (W : Wiring) : List Nat :=
  [10, 2 * W.equal.length, 2 * W.fixed.length, 2 * W.wordCopies.length, 2 * W.fixedWords.length,
    3 * W.subwordCopies.length, 3 * W.subwordFixed.length, 6 * W.stridedCopies.length,
    4 * W.stridedZeros.length, 4 * W.slices.length, 2, 2 * (famPairs W.families).length,
    8 * W.families.length, (W.slices.map (·.values.length)).sum,
    (W.families.map (2 * ·.ports.length)).sum]

theorem segs_lens (W : Wiring) : (segs W).map List.length = segLens W := by
  have hz : (W.slices.zip (sliceAt W)).length = W.slices.length := by
    rw [List.length_zip, sliceAt, length_offsets, List.length_map, Nat.min_self]
  have hzf : (W.families.zip (famAtW W)).length = W.families.length := by
    rw [List.length_zip, famAtW, length_offsets, List.length_map, Nat.min_self]
  have hf2 : ∀ f : Fam, (f.ports.flatMap fun p => [p.1, p.2]).length = 2 * f.ports.length :=
    fun f => length_flatMap_const _ 2 (fun _ => rfl) _
  simp only [segs, segLens, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
  rw [length_flatMap_const _ 2 (fun _ => rfl), length_flatMap_const _ 2 (fun _ => rfl),
    length_flatMap_const _ 2 (fun _ => rfl), length_flatMap_const _ 2 (fun _ => rfl),
    length_flatMap_const _ 3 (fun _ => rfl), length_flatMap_const _ 3 (fun _ => rfl),
    length_flatMap_const _ 6 (fun _ => rfl), length_flatMap_const _ 4 (fun _ => rfl),
    length_flatMap_const _ 4 (fun _ => rfl), hz, length_flatMap_const _ 2 (fun _ => rfl),
    length_flatMap_const _ 8 (fun _ => rfl), hzf, List.length_flatMap, List.length_flatMap]
  simp only [hf2]

theorem offset_eq (W : Wiring) (j : Nat) :
    (((segs W).take j).map List.length).sum = ((segLens W).take j).sum := by
  rw [List.map_take, segs_lens]

section decode

variable (W : Wiring) (hE : EncOk W)
include hE

/-- Word `o_j + i` where `o_j` is segment `j`'s offset written out. -/
theorem wd_at (j i o : Nat) (ho : ((segLens W).take j).sum = o) (hj : j < (segs W).length)
    (hi : i < ((segs W)[j]).length) :
    wd (wordsOf (encode W)) (o + i) = ((segs W)[j]).getD i 0 := by
  rw [← ho, ← offset_eq]; exact wd_seg W hE j i hj hi

theorem dec_counts :
    wd (wordsOf (encode W)) 0 = W.bitVars ∧ cntN (wordsOf (encode W)) 0 = W.equal.length ∧
    cntN (wordsOf (encode W)) 1 = W.fixed.length ∧ cntN (wordsOf (encode W)) 2 = W.wordCopies.length ∧
    cntN (wordsOf (encode W)) 3 = W.fixedWords.length ∧ cntN (wordsOf (encode W)) 4 = W.subwordCopies.length ∧
    cntN (wordsOf (encode W)) 5 = W.subwordFixed.length ∧ cntN (wordsOf (encode W)) 6 = W.stridedCopies.length ∧
    cntN (wordsOf (encode W)) 7 = W.stridedZeros.length ∧ cntN (wordsOf (encode W)) 8 = W.slices.length := by
  have h := fun i (hi : i < 10) => wd_at W hE 0 i 0 rfl (by simp [segs]) (by simp [segs]; omega)
  unfold cntN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (have := h 0 (by decide); simpa [segs] using this)
  | (have := h 1 (by decide); simpa [segs] using this)
  | (have := h 2 (by decide); simpa [segs] using this)
  | (have := h 3 (by decide); simpa [segs] using this)
  | (have := h 4 (by decide); simpa [segs] using this)
  | (have := h 5 (by decide); simpa [segs] using this)
  | (have := h 6 (by decide); simpa [segs] using this)
  | (have := h 7 (by decide); simpa [segs] using this)
  | (have := h 8 (by decide); simpa [segs] using this)
  | (have := h 9 (by decide); simpa [segs] using this)

theorem dec_equal : (decode (wordsOf (encode W))).equal = W.equal := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 1 (by simp [segs]) W.equal _ 2 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 1 (by simp [segs]) W.equal _ 2 rfl (fun _ => rfl) k 1 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1
  rw [show 10 + 2 * k + 1 = 10 + (2 * k + 1) by omega, r0, r1]
theorem dec_fixed : (decode (wordsOf (encode W))).fixed = W.fixed := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 2 (by simp [segs]) W.fixed _ 2 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 2 (by simp [segs]) W.fixed _ 2 rfl (fun _ => rfl) k 1 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1
  rw [show 10 + 2 * W.equal.length + 2 * k = 10 + 2 * W.equal.length + 2 * k by omega,
    show 10 + 2 * W.equal.length + 2 * k + 1 = 10 + 2 * W.equal.length + (2 * k + 1) by omega,
    show 10 + 2 * W.equal.length + 2 * k = 10 + 2 * W.equal.length + (2 * k) by omega, r0, r1]
  generalize W.fixed[k] = e
  obtain ⟨a, b⟩ := e
  cases b <;> rfl
theorem dec_wordCopies : (decode (wordsOf (encode W))).wordCopies = W.wordCopies := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 3 (by simp [segs]) W.wordCopies _ 2 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 3 (by simp [segs]) W.wordCopies _ 2 rfl (fun _ => rfl) k 1 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1
  simp only [Nat.add_assoc] at r0 r1 ⊢
  rw [r0, r1]
theorem dec_fixedWords : (decode (wordsOf (encode W))).fixedWords = W.fixedWords := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 4 (by simp [segs]) W.fixedWords _ 2 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 4 (by simp [segs]) W.fixedWords _ 2 rfl (fun _ => rfl) k 1 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1
  simp only [Nat.add_assoc] at r0 r1 ⊢
  rw [r0, r1]
theorem dec_subwordCopies : (decode (wordsOf (encode W))).subwordCopies = W.subwordCopies := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 5 (by simp [segs]) W.subwordCopies _ 3 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 5 (by simp [segs]) W.subwordCopies _ 3 rfl (fun _ => rfl) k 1 h2 (by decide)
  have r2 := wd_rec W hE 5 (by simp [segs]) W.subwordCopies _ 3 rfl (fun _ => rfl) k 2 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1 r2
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2
  simp only [Nat.add_assoc] at r0 r1 r2 ⊢
  rw [r0, r1, r2]
theorem dec_subwordFixed : (decode (wordsOf (encode W))).subwordFixed = W.subwordFixed := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 6 (by simp [segs]) W.subwordFixed _ 3 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 6 (by simp [segs]) W.subwordFixed _ 3 rfl (fun _ => rfl) k 1 h2 (by decide)
  have r2 := wd_rec W hE 6 (by simp [segs]) W.subwordFixed _ 3 rfl (fun _ => rfl) k 2 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1 r2
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2
  simp only [Nat.add_assoc] at r0 r1 r2 ⊢
  rw [r0, r1, r2]
theorem dec_stridedCopies : (decode (wordsOf (encode W))).stridedCopies = W.stridedCopies := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 1 h2 (by decide)
  have r2 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 2 h2 (by decide)
  have r3 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 3 h2 (by decide)
  have r4 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 4 h2 (by decide)
  have r5 := wd_rec W hE 7 (by simp [segs]) W.stridedCopies _ 6 rfl (fun _ => rfl) k 5 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1 r2 r3 r4 r5
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3 r4 r5
  simp only [Nat.add_assoc] at r0 r1 r2 r3 r4 r5 ⊢
  rw [r0, r1, r2, r3, r4, r5]
theorem dec_stridedZeros : (decode (wordsOf (encode W))).stridedZeros = W.stridedZeros := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have r0 := wd_rec W hE 8 (by simp [segs]) W.stridedZeros _ 4 rfl (fun _ => rfl) k 0 h2 (by decide)
  have r1 := wd_rec W hE 8 (by simp [segs]) W.stridedZeros _ 4 rfl (fun _ => rfl) k 1 h2 (by decide)
  have r2 := wd_rec W hE 8 (by simp [segs]) W.stridedZeros _ 4 rfl (fun _ => rfl) k 2 h2 (by decide)
  have r3 := wd_rec W hE 8 (by simp [segs]) W.stridedZeros _ 4 rfl (fun _ => rfl) k 3 h2 (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at r0 r1 r2 r3
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
  simp only [Nat.add_assoc] at r0 r1 r2 r3 ⊢
  rw [r0, r1, r2, r3]
theorem dec_slices : (decode (wordsOf (encode W))).slices = W.slices := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  simp only [decode, oFxN, oWcN, oFwN, oScN, oSfN, oStN, oSzN, oSlN, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hz : k < (W.slices.zip (sliceAt W)).length := by
    rw [List.length_zip, sliceAt, length_offsets, List.length_map, Nat.min_self]; exact h2
  have r0 := wd_rec W hE 9 (by simp [segs]) (W.slices.zip (sliceAt W)) _ 4 rfl (fun _ => rfl) k 0 hz (by decide)
  have r1 := wd_rec W hE 9 (by simp [segs]) (W.slices.zip (sliceAt W)) _ 4 rfl (fun _ => rfl) k 1 hz (by decide)
  have r2 := wd_rec W hE 9 (by simp [segs]) (W.slices.zip (sliceAt W)) _ 4 rfl (fun _ => rfl) k 2 hz (by decide)
  have r3 := wd_rec W hE 9 (by simp [segs]) (W.slices.zip (sliceAt W)) _ 4 rfl (fun _ => rfl) k 3 hz (by decide)
  simp only [offset_eq, segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getElem_zip, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
  simp only [Nat.add_assoc] at r0 r1 r2 r3 ⊢
  rw [r0, r1, r2, r3]
  -- the values, from the values area
  have hat : (sliceAt W)[k]'(by rw [sliceAt, length_offsets, List.length_map]; exact h2) =
      valStart W + ((W.slices.take k).map fun s => s.values.length).sum := by
    unfold sliceAt; rw [getElem_offsets, List.map_take]
  have hv : (List.range W.slices[k].values.length).map (fun i => wd (wordsOf (encode W))
      ((sliceAt W)[k]'(by rw [sliceAt, length_offsets, List.length_map]; exact h2) + i)) = W.slices[k].values := by
    apply List.ext_getElem (by simp)
    intro i g1 g2
    simp only [List.getElem_map, List.getElem_range]
    have hsl : (segs W)[13]'(by simp [segs]) = W.slices.flatMap (·.values) := rfl
    have hseg : i < ((segs W)[13]'(by simp [segs])).length := by
      rw [hsl, List.length_flatMap]
      have hsplit := List.take_append_drop k W.slices
      have : (W.slices.map fun a => a.values.length).sum = ((W.slices.take k).map fun a => a.values.length).sum +
          W.slices[k].values.length + ((W.slices.drop (k + 1)).map fun a => a.values.length).sum := by
        conv => lhs; rw [← hsplit]
        rw [List.map_append, List.sum_append, List.drop_eq_getElem_cons h2, List.map_cons, List.sum_cons]; omega
      omega
    rw [hat, Nat.add_assoc]
    have hw := wd_at W hE 13 (((W.slices.take k).map fun a => a.values.length).sum + i) (valStart W)
      (by simp only [segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, valStart, recsLen]
          omega)
      (by simp [segs])
      (by
        rw [hsl, List.length_flatMap]
        have hsplit := List.take_append_drop k W.slices
        have : (W.slices.map fun a => a.values.length).sum = ((W.slices.take k).map fun a => a.values.length).sum +
            W.slices[k].values.length + ((W.slices.drop (k + 1)).map fun a => a.values.length).sum := by
          conv => lhs; rw [← hsplit]
          rw [List.map_append, List.sum_append, List.drop_eq_getElem_cons h2, List.map_cons, List.sum_cons]; omega
        omega)
    rw [hw, hsl, getD_flatMap (·.values) W.slices k i h2 g2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g2]
    rfl
  rw [hv]

theorem dec_families : (decode (wordsOf (encode W))).families = W.families := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := dec_counts W hE
  have hrec : recsLen W + 10 = 10 + recsLen W := Nat.add_comm _ _
  have off10 : ((segLens W).take 10).sum = 10 + recsLen W := by
    simp only [segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, recsLen]; omega
  have off12 : ((segLens W).take 12).sum = 10 + recsLen W + 2 + 2 * (famPairs W.families).length := by
    simp only [segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, recsLen]; omega
  have hm : oFmN (wordsOf (encode W)) = 10 + recsLen W := by
    simp only [oFmN, oSlN, oSzN, oStN, oSfN, oScN, oFwN, oWcN, oFxN, c0, c1, c2, c3, c4, c5, c6, c7, c8, recsLen]; omega
  have hfn : famN (wordsOf (encode W)) = W.families.length := by
    have := wd_at W hE 10 0 _ off10 (by simp [segs]) (by simp [segs])
    unfold famN; rw [hm]; simpa [segs] using this
  have hnt : nTabN (wordsOf (encode W)) = (famPairs W.families).length := by
    have := wd_at W hE 10 1 _ off10 (by simp [segs]) (by simp [segs])
    unfold nTabN; rw [hm]; simpa [segs] using this
  have hfr : oFrN (wordsOf (encode W)) = 10 + recsLen W + 2 + 2 * (famPairs W.families).length := by
    unfold oFrN; rw [hm, hnt]
  show (List.range (famN (wordsOf (encode W)))).map (famAtN (wordsOf (encode W))) = W.families
  rw [hfn]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hz : k < (W.families.zip (famAtW W)).length := by
    rw [List.length_zip, famAtW, length_offsets, List.length_map, Nat.min_self]; exact h2
  have r : ∀ e, e < 8 → wd (wordsOf (encode W)) (oFrN (wordsOf (encode W)) + 8 * k + e) =
      ((fun x : Fam × Nat => [x.1.n, x.1.w, x.1.gs, x.1.gd, x.1.d0, x.1.pq, x.1.ports.length, x.2])
        (W.families.zip (famAtW W))[k]).getD e 0 := by
    intro e he
    have := wd_rec W hE 12 (by simp [segs]) (W.families.zip (famAtW W)) _ 8 rfl (fun _ => rfl) k e hz he
    rw [offset_eq, off12] at this
    rw [hfr, Nat.add_assoc]; exact this
  have r0 := r 0 (by decide); have r1 := r 1 (by decide); have r2 := r 2 (by decide)
  have r3 := r 3 (by decide); have r4 := r 4 (by decide); have r5 := r 5 (by decide)
  have r6 := r 6 (by decide); have r7 := r 7 (by decide)
  simp only [List.getElem_zip, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3 r4 r5 r6 r7
  unfold famAtN
  dsimp only
  rw [r0, r1, r2, r3, r4, r5, r6, r7]
  -- the ports, from the values area
  have hat : (famAtW W)[k]'(by rw [famAtW, length_offsets, List.length_map]; exact h2) =
      valStart W + (W.slices.map (·.values.length)).sum +
        ((W.families.take k).map fun f => 2 * f.ports.length).sum := by
    unfold famAtW; rw [getElem_offsets, List.map_take]
  let g : Fam → List Nat := fun f => f.ports.flatMap fun p => [p.1, p.2]
  have hg : ∀ f, (g f).length = 2 * f.ports.length := fun f => length_flatMap_const _ 2 (fun _ => rfl) _
  have hsum : ((W.families.take k).map fun f => 2 * f.ports.length).sum = ((W.families.take k).map fun f => (g f).length).sum := by
    simp only [hg]
  have hfs : (segs W)[14]'(by simp [segs]) = W.families.flatMap g := rfl
  have hp : (List.range W.families[k].ports.length).map (fun p =>
      (wd (wordsOf (encode W)) ((famAtW W)[k]'(by rw [famAtW, length_offsets, List.length_map]; exact h2) + 2 * p),
       wd (wordsOf (encode W)) ((famAtW W)[k]'(by rw [famAtW, length_offsets, List.length_map]; exact h2) + 2 * p + 1))) =
      W.families[k].ports := by
    apply List.ext_getElem (by simp)
    intro q g1 g2
    simp only [List.getElem_map, List.getElem_range]
    have hlen : ∀ e, e < 2 → ((W.families.take k).map fun f => (g f).length).sum + (2 * q + e) < ((segs W)[14]'(by simp [segs])).length := by
      intro e he
      rw [hfs, List.length_flatMap]
      have hsplit := List.take_append_drop k W.families
      have : (W.families.map fun a => (g a).length).sum = ((W.families.take k).map fun a => (g a).length).sum +
          (g W.families[k]).length + ((W.families.drop (k + 1)).map fun a => (g a).length).sum := by
        conv => lhs; rw [← hsplit]
        rw [List.map_append, List.sum_append, List.drop_eq_getElem_cons h2, List.map_cons, List.sum_cons]; omega
      have := hg W.families[k]; omega
    have off14 : ((segLens W).take 14).sum = valStart W + (W.slices.map (·.values.length)).sum := by
      simp only [segLens, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, valStart, recsLen]; omega
    have rd : ∀ e, e < 2 → wd (wordsOf (encode W))
        ((famAtW W)[k]'(by rw [famAtW, length_offsets, List.length_map]; exact h2) + (2 * q + e)) =
        [(W.families[k].ports[q]).1, (W.families[k].ports[q]).2].getD e 0 := by
      intro e he
      rw [hat, hsum, Nat.add_assoc, wd_at W hE 14 _ _ off14 (by simp [segs]) (hlen e he), hfs,
        getD_flatMap g W.families k (2 * q + e) h2 (by rw [hg]; omega)]
      have := getD_flatMap (fun p : Nat × Nat => [p.1, p.2]) W.families[k].ports q e g2 (by simp; omega)
      rw [sum_take_const _ 2 (fun _ => rfl) _ q (by omega)] at this
      exact this
    have e0 := rd 0 (by decide); have e1 := rd 1 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at e0 e1
    rw [e0, Nat.add_assoc, e1]
  rw [hp]

theorem dec_bitVars : (decode (wordsOf (encode W))).bitVars = W.bitVars := (dec_counts W hE).1

/-- **The words decode to the wiring.** For a wiring whose words fit `u64`s (`EncOk`), the compiled
receiver's `decode` of `encode W` is `W`: every list, every family with its ports, every slice
with its values. -/
theorem decode_encode : decode (wordsOf (encode W)) = W := by
  have e1 := dec_bitVars W hE; have e2 := dec_equal W hE; have e3 := dec_fixed W hE
  have e4 := dec_wordCopies W hE; have e5 := dec_fixedWords W hE; have e6 := dec_subwordCopies W hE
  have e7 := dec_subwordFixed W hE; have e8 := dec_stridedCopies W hE; have e9 := dec_stridedZeros W hE
  have e10 := dec_slices W hE; have e11 := dec_families W hE
  generalize decode (wordsOf (encode W)) = D at *
  cases D; cases W
  simp_all

end decode

/-- A lossless frame has a machine-word count and machine-word entries. In contrast,
the receiver's check on words already truncated by `wordsOf` cannot recover the
original natural numbers. -/
theorem encOk_of_frame {W : Wiring} {ws : List UInt64} {n : UInt64}
    (count : ws.length = n.toNat) (frame : encode W = ws.map UInt64.toNat) : EncOk W := by
  unfold EncOk
  rw [frame, List.length_map, count]
  refine ⟨n.toNat_lt, ?_⟩
  intro x hx
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  exact u.toNat_lt

/-- Read the transmitted words directly, including the zero extension at the end. -/
theorem decode_frame {W : Wiring} {ws : List UInt64} {n : UInt64}
    (count : ws.length = n.toNat) (frame : encode W = ws.map UInt64.toNat) :
    decode (fun i => ws.getD i.toNat 0) = W := by
  have e : wordsOf (encode W) = fun i => ws.getD i.toNat 0 := by
    funext i
    rw [wordsOf, frame, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[i.toNat]? <;> simp
  rw [← e]
  exact decode_encode W (encOk_of_frame count frame)

#assert_std_axioms decode_encode decode_frame

/-! ## The words of two keys

`WiringSpec.exampleKey` (no families) and `famKey`: one word copy, one slice of two values, and two
families (three ports of 32 bits at strides 0, 2 and 4 units of 32 bits; two ports of 64 bits at
strides 1 and 0). `dsig-slab`'s `wiring_lean::tests::words_are_lean_encode` checks its `words`
against these lists. -/

def famKey : Wiring :=
  { bitVars := 12, wordCopies := [(1, 2)], slices := [⟨640, 1, [5, 7]⟩],
    families := [⟨3, 32, 5, 6, [(4, 0), (8, 2), (12, 4)], 40, 2⟩, ⟨2, 64, 6, 6, [(20, 1), (30, 0)], 50, 1⟩] }

/-- The family vector read by the receiver, with its actual word width. -/
def famFrame : List UInt64 := (encode famKey).map UInt64.ofNat

theorem decode_famFrame : decode (fun i => famFrame.getD i.toNat 0) = famKey :=
  decode_frame (n := 52) (ws := famFrame) (by decide) (by decide)

#guard famKey.ok
#guard decide (EncOk famKey)
#guard decode (wordsOf (encode famKey)) = famKey
#guard decide (WordsOk (wordsOf (encode famKey)))
#guard decide ((decode (wordsOf (encode famKey))).ok)
#guard famN (wordsOf (encode famKey)) == 2 && nTabN (wordsOf (encode famKey)) == 3
#guard decide (EncOk exampleKey) && decide (WordsOk (wordsOf (encode exampleKey)))
#guard famPairs famKey.families = [(8, 6), (8, 7), (7, 6)]
#guard encode famKey = [12, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 640, 1, 2, 40, 2, 3, 8, 6, 8, 7, 7, 6, 3, 32, 5,
  6, 40, 2, 3, 42, 2, 64, 6, 6, 50, 1, 2, 48, 5, 7, 4, 0, 8, 2, 12, 4, 20, 1, 30, 0]
#guard encode exampleKey = [12, 3, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 3, 4, 5, 6, 1, 2, 0, 64, 1024, 64, 4, 64, 0, 0]

end Dsig.Verifier.WiringCEncode
