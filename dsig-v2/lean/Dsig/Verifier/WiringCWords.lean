import Dsig.Verifier.WiringCSound
import Dsig.Verifier.WiringSpec

/-! # The statement's words as a `Wiring`

`Dsig.Verifier.WiringC` reads a slab key's wiring from the words of the encoded statement
(`Ops.word`): word 0 `bitVars`, words 1 .. 9 the nine counts, then the records list after list.
`decode` is the `WiringSpec.Wiring` those words hold, and `WordsOk` is what makes the code's
`UInt64` index arithmetic over them exact (counts below `2 ^ 32`, at most `2 ^ 16` strided
descriptors and slices, each slice's values inside the words, `bitVars ≤ 64`); a receiver checks
it on the words before calling the compiled code. `itemAt` numbers the placement items as the code
does (the six lists, then one per strided copy, strided zero and slice), `items_eq` says
`Wiring.items` is that numbering with the absent items left out, and the `item*_eq` lemmas say the
code's `itemOn`, `itemB`, `itemK`, `itemVars` are those of `itemAt (decode w)`. -/

namespace Dsig.Verifier.WiringCWords

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Piop CommRingOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The words read as numbers -/

/-- Word `i` as a number. -/
def wd (w : UInt64 → UInt64) (i : Nat) : Nat := (w (UInt64.ofNat i)).toNat

/-- Count `k` of the nine. -/
def cntN (w : UInt64 → UInt64) (k : Nat) : Nat := wd w (1 + k)

def oFxN (w : UInt64 → UInt64) : Nat := 10 + 2 * cntN w 0
def oWcN (w : UInt64 → UInt64) : Nat := oFxN w + 2 * cntN w 1
def oFwN (w : UInt64 → UInt64) : Nat := oWcN w + 2 * cntN w 2
def oScN (w : UInt64 → UInt64) : Nat := oFwN w + 2 * cntN w 3
def oSfN (w : UInt64 → UInt64) : Nat := oScN w + 3 * cntN w 4
def oStN (w : UInt64 → UInt64) : Nat := oSfN w + 3 * cntN w 5
def oSzN (w : UInt64 → UInt64) : Nat := oStN w + 6 * cntN w 6
def oSlN (w : UInt64 → UInt64) : Nat := oSzN w + 4 * cntN w 7

/-- The `Wiring` the statement's words hold. -/
def decode (w : UInt64 → UInt64) : Wiring where
  bitVars := wd w 0
  equal := (List.range (cntN w 0)).map fun k => (wd w (10 + 2 * k), wd w (10 + 2 * k + 1))
  fixed := (List.range (cntN w 1)).map fun k =>
    (wd w (oFxN w + 2 * k), decide (wd w (oFxN w + 2 * k + 1) ≠ 0))
  wordCopies := (List.range (cntN w 2)).map fun k => (wd w (oWcN w + 2 * k), wd w (oWcN w + 2 * k + 1))
  fixedWords := (List.range (cntN w 3)).map fun k => (wd w (oFwN w + 2 * k), wd w (oFwN w + 2 * k + 1))
  subwordCopies := (List.range (cntN w 4)).map fun k =>
    (wd w (oScN w + 3 * k), wd w (oScN w + 3 * k + 1), wd w (oScN w + 3 * k + 2))
  subwordFixed := (List.range (cntN w 5)).map fun k =>
    (wd w (oSfN w + 3 * k), wd w (oSfN w + 3 * k + 1), wd w (oSfN w + 3 * k + 2))
  stridedCopies := (List.range (cntN w 6)).map fun k =>
    ⟨wd w (oStN w + 6 * k), wd w (oStN w + 6 * k + 1), wd w (oStN w + 6 * k + 2),
      wd w (oStN w + 6 * k + 3), wd w (oStN w + 6 * k + 4), wd w (oStN w + 6 * k + 5)⟩
  stridedZeros := (List.range (cntN w 7)).map fun k =>
    ⟨wd w (oSzN w + 4 * k), wd w (oSzN w + 4 * k + 1), wd w (oSzN w + 4 * k + 2),
      wd w (oSzN w + 4 * k + 3)⟩
  slices := (List.range (cntN w 8)).map fun k =>
    ⟨wd w (oSlN w + 4 * k), wd w (oSlN w + 4 * k + 1),
      (List.range (wd w (oSlN w + 4 * k + 2))).map fun i => wd w (wd w (oSlN w + 4 * k + 3) + i)⟩

/-- What makes the code's index arithmetic over the words exact: `bitVars ≤ 64` (the table
point has at most 64 coordinates), the six list counts below `2 ^ 32`, at most `2 ^ 16` strided
descriptors and slices together, and each slice's values `at .. at + count` inside the first
`2 ^ 63` words. A receiver checks this on the words. -/
def WordsOk (w : UInt64 → UInt64) : Prop :=
  wd w 0 ≤ 64 ∧ (∀ k, k < 6 → cntN w k < 2 ^ 32) ∧ cntN w 6 + cntN w 7 + cntN w 8 < 2 ^ 16 ∧
    ∀ k, k < cntN w 8 → wd w (oSlN w + 4 * k + 3) + wd w (oSlN w + 4 * k + 2) < 2 ^ 63

instance (w : UInt64 → UInt64) : Decidable (WordsOk w) := by unfold WordsOk; infer_instance

/-! ## `UInt64` expressions as numbers -/

theorem eq_ofNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  subst h; exact (UInt64.ofNat_toNat).symm

theorem wd_lt (w : UInt64 → UInt64) (i : Nat) : wd w i < 2 ^ 64 := (w _).toNat_lt

section words

variable {F : Type} [LawfulCommRing F] {env : Env F}

theorem rd_eq (i : UInt64) : rd (Model env) i = env.w i := rfl

theorem rd_toNat (i : UInt64) (n : Nat) (h : i.toNat = n) : (rd (Model env) i).toNat = wd env.w n := by
  rw [rd_eq, eq_ofNat h]; rfl

theorem cnt_toNat (k : UInt64) (hk : k.toNat < 9) : (cnt (Model env) k).toNat = cntN env.w k.toNat :=
  rd_toNat _ _ (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl)

omit [LawfulCommRing F] in
theorem cnt_lt (hw : WordsOk env.w) (k : Nat) (hk : k < 9) : cntN env.w k < 2 ^ 32 := by
  obtain ⟨-, h6, h3, -⟩ := hw
  by_cases h : k < 6
  · exact h6 k h
  · have : k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl <;> omega

theorem off_step {o : UInt64} {oN : Nat} (ho : o.toNat = oN) (c : UInt64) (k : UInt64) (hk : k.toNat < 9)
    (hb : oN + c.toNat * 2 ^ 32 < 2 ^ 64) (hc : cntN env.w k.toNat < 2 ^ 32) :
    (o + c * cnt (Model env) k).toNat = oN + c.toNat * cntN env.w k.toNat := by
  have hm : (c * cnt (Model env) k).toNat = c.toNat * cntN env.w k.toNat := by
    rw [u_mul, cnt_toNat k hk]
    rw [cnt_toNat k hk]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hc)) (by omega)
  rw [u_add, ho, hm]
  rw [ho, hm]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt hc)) _) hb

section offsets

variable (hw : WordsOk env.w)
include hw

theorem oFx_toNat : (oFx (Model env)).toNat = oFxN env.w :=
  off_step (o := 10) rfl 2 0 (by decide) (by decide) (cnt_lt hw 0 (by decide))
theorem oWc_toNat : (oWc (Model env)).toNat = oWcN env.w :=
  off_step (oFx_toNat hw) 2 1 (by decide) (by simp only [UInt64.reduceToNat]; unfold oFxN; have := cnt_lt hw 0 (by decide); omega)
    (cnt_lt hw 1 (by decide))
theorem oFw_toNat : (oFw (Model env)).toNat = oFwN env.w :=
  off_step (oWc_toNat hw) 2 2 (by decide)
    (by simp only [UInt64.reduceToNat]; unfold oWcN oFxN; have := cnt_lt hw 0 (by decide); have := cnt_lt hw 1 (by decide); omega)
    (cnt_lt hw 2 (by decide))
theorem oSc_toNat : (oSc (Model env)).toNat = oScN env.w :=
  off_step (oFw_toNat hw) 2 3 (by decide)
    (by simp only [UInt64.reduceToNat]; unfold oFwN oWcN oFxN; have := cnt_lt hw 0 (by decide); have := cnt_lt hw 1 (by decide)
        have := cnt_lt hw 2 (by decide); omega)
    (cnt_lt hw 3 (by decide))
theorem oSf_toNat : (oSf (Model env)).toNat = oSfN env.w :=
  off_step (oSc_toNat hw) 3 4 (by decide)
    (by simp only [UInt64.reduceToNat]; unfold oScN oFwN oWcN oFxN; have := cnt_lt hw 0 (by decide); have := cnt_lt hw 1 (by decide)
        have := cnt_lt hw 2 (by decide); have := cnt_lt hw 3 (by decide); omega)
    (cnt_lt hw 4 (by decide))
theorem oSt_toNat : (oSt (Model env)).toNat = oStN env.w :=
  off_step (oSf_toNat hw) 3 5 (by decide)
    (by simp only [UInt64.reduceToNat]; unfold oSfN oScN oFwN oWcN oFxN; have := cnt_lt hw 0 (by decide)
        have := cnt_lt hw 1 (by decide); have := cnt_lt hw 2 (by decide)
        have := cnt_lt hw 3 (by decide); have := cnt_lt hw 4 (by decide); omega)
    (cnt_lt hw 5 (by decide))

omit [LawfulCommRing F] in
/-- Every offset is below `2 ^ 40`. -/
theorem oSt_lt : oStN env.w + 6 * cntN env.w 6 + 4 * cntN env.w 7 + 4 * cntN env.w 8 < 2 ^ 40 := by
  have := cnt_lt hw 0 (by decide); have := cnt_lt hw 1 (by decide); have := cnt_lt hw 2 (by decide)
  have := cnt_lt hw 3 (by decide); have := cnt_lt hw 4 (by decide); have := cnt_lt hw 5 (by decide)
  have := hw.2.2.1
  unfold oStN oSfN oScN oFwN oWcN oFxN; omega

theorem oSz_toNat : (oSz (Model env)).toNat = oSzN env.w :=
  off_step (oSt_toNat hw) 6 6 (by decide) (by simp only [UInt64.reduceToNat]; have := oSt_lt hw; omega) (cnt_lt hw 6 (by decide))
theorem oSl_toNat : (oSl (Model env)).toNat = oSlN env.w :=
  off_step (oSz_toNat hw) 4 7 (by decide) (by simp only [UInt64.reduceToNat]; have := oSt_lt hw; unfold oSzN; omega)
    (cnt_lt hw 7 (by decide))

end offsets

end words

/-! ## The items in the code's numbering -/

/-- The length of list `j < 6`. -/
def listLen (W : Wiring) : Nat → Nat
  | 0 => W.equal.length
  | 1 => W.fixed.length
  | 2 => W.wordCopies.length
  | 3 => W.fixedWords.length
  | 4 => W.subwordCopies.length
  | _ => W.subwordFixed.length

/-- The kind of list `j < 6`. -/
def listKind : Nat → Kind
  | 0 => .legacyEqual
  | 1 => .legacyFixed
  | 2 => .wordCopies
  | 3 => .fixedWords
  | 4 => .subwordCopies
  | _ => .subwordFixed

/-- Item `j` in the code's numbering (`WiringC.itemCount` and its siblings): the six lists, then
one per strided copy, strided zero and slice; `none` when it is not a block. -/
def itemAt (W : Wiring) (j : Nat) : Option Item :=
  if j < 6 then
    if listLen W j = 0 then none else some ⟨listKind j, if j < 2 then 0 else 6, ceilLog2 (listLen W j)⟩
  else if j - 6 < W.stridedCopies.length then
    match W.stridedCopies[j - 6]? with
    | some s => if 0 < s.count ∧ 0 < s.width then
        some ⟨.stridedCopy (j - 6), ceilLog2 s.width, ceilLog2 s.count⟩ else none
    | none => none
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    match W.stridedZeros[j - 6 - W.stridedCopies.length]? with
    | some s => if 0 < s.count ∧ 0 < s.width then
        some ⟨.stridedZero (j - 6 - W.stridedCopies.length), ceilLog2 s.width, ceilLog2 s.count⟩
      else none
    | none => none
  else
    match W.slices[j - 6 - W.stridedCopies.length - W.stridedZeros.length]? with
    | some s => if s.values ≠ [] then
        some ⟨.slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length), 6,
          ceilLog2 s.values.length⟩ else none
    | none => none

/-- The number of items in the code's numbering. -/
def nItemsW (W : Wiring) : Nat :=
  6 + W.stridedCopies.length + W.stridedZeros.length + W.slices.length

theorem ite_eq_right_of_not {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

theorem ite_eq_left_of {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr' l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem pick_shift {α : Type} (l : List α) (g : Nat → α → Option Item) (f : Nat → Option Item)
    (o : Nat) (h : ∀ i, i < l.length → f (o + i) = match l[i]? with | some s => g i s | none => none) :
    ((List.range l.length).map (o + ·)).filterMap f = pick l g := by
  unfold pick
  rw [List.filterMap_map]
  apply filterMap_congr'
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem items_six (W : Wiring) : (List.range 6).filterMap (itemAt W) =
    opt W.equal.isEmpty ⟨.legacyEqual, 0, ceilLog2 W.equal.length⟩ ++
    (opt W.fixed.isEmpty ⟨.legacyFixed, 0, ceilLog2 W.fixed.length⟩ ++
    (opt W.wordCopies.isEmpty ⟨.wordCopies, 6, ceilLog2 W.wordCopies.length⟩ ++
    (opt W.fixedWords.isEmpty ⟨.fixedWords, 6, ceilLog2 W.fixedWords.length⟩ ++
    (opt W.subwordCopies.isEmpty ⟨.subwordCopies, 6, ceilLog2 W.subwordCopies.length⟩ ++
    opt W.subwordFixed.isEmpty ⟨.subwordFixed, 6, ceilLog2 W.subwordFixed.length⟩)))) := by
  have hl : ∀ {α : Type} (l : List α), (l.length = 0) = (l.isEmpty = true) := by
    intro α l; cases l <;> simp
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.filterMap_cons, List.filterMap_nil, itemAt, listLen, listKind, hl,
    show (0 : Nat) < 6 from by decide, show (1 : Nat) < 6 from by decide, show (2 : Nat) < 6 from by decide,
    show (3 : Nat) < 6 from by decide, show (4 : Nat) < 6 from by decide, show (5 : Nat) < 6 from by decide,
    show (0 : Nat) < 2 from by decide, show (1 : Nat) < 2 from by decide,
    show ¬ (2 : Nat) < 2 from by decide, show ¬ (3 : Nat) < 2 from by decide,
    show ¬ (4 : Nat) < 2 from by decide, show ¬ (5 : Nat) < 2 from by decide, ite_true, ite_false,
    ]
  cases W.equal.isEmpty <;> cases W.fixed.isEmpty <;> cases W.wordCopies.isEmpty <;>
    cases W.fixedWords.isEmpty <;> cases W.subwordCopies.isEmpty <;> cases W.subwordFixed.isEmpty <;> rfl

/-- `Wiring.items` is the code's numbering with the absent items left out. -/
theorem items_eq (W : Wiring) : W.items = (List.range (nItemsW W)).filterMap (itemAt W) := by
  unfold nItemsW
  rw [List.range_add, List.range_add, List.range_add, List.filterMap_append, List.filterMap_append,
    List.filterMap_append]
  rw [pick_shift W.slices (fun i s => if s.values ≠ [] then
        some ⟨.slice i, 6, ceilLog2 s.values.length⟩ else none) (itemAt W) _ (fun i hi => by
        simp only [itemAt]
        rw [ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega),
          show 6 + W.stridedCopies.length + W.stridedZeros.length + i - 6 - W.stridedCopies.length - W.stridedZeros.length = i by omega]; cases W.slices[i]? <;> rfl),
    pick_shift W.stridedZeros (fun i s => if 0 < s.count ∧ 0 < s.width then
        some ⟨.stridedZero i, ceilLog2 s.width, ceilLog2 s.count⟩ else none) (itemAt W) _ (fun i hi => by
        simp only [itemAt]
        rw [ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega), ite_eq_left_of (by omega),
          show 6 + W.stridedCopies.length + i - 6 - W.stridedCopies.length = i by omega]; cases W.stridedZeros[i]? <;> rfl),
    pick_shift W.stridedCopies (fun i s => if 0 < s.count ∧ 0 < s.width then
        some ⟨.stridedCopy i, ceilLog2 s.width, ceilLog2 s.count⟩ else none) (itemAt W) _ (fun i hi => by
        simp only [itemAt]
        rw [ite_eq_right_of_not (by omega), ite_eq_left_of (by omega), show 6 + i - 6 = i by omega]; cases W.stridedCopies[i]? <;> rfl),
    items_six]
  unfold Wiring.items
  simp only [List.append_assoc]

/-! ## The kinds are in the code's order -/

theorem itemAt_kind (W : Wiring) (j : Nat) (it : Item) (h : itemAt W j = some it) :
    (j < 6 ∧ it.kind = listKind j) ∨
    (6 ≤ j ∧ j - 6 < W.stridedCopies.length ∧ it.kind = .stridedCopy (j - 6)) ∨
    (6 + W.stridedCopies.length ≤ j ∧ j - 6 - W.stridedCopies.length < W.stridedZeros.length ∧
      it.kind = .stridedZero (j - 6 - W.stridedCopies.length)) ∨
    (6 + W.stridedCopies.length + W.stridedZeros.length ≤ j ∧
      it.kind = .slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length)) := by
  unfold itemAt at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; left; exact ⟨by omega, rfl⟩
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; right; left; exact ⟨by omega, by omega, rfl⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; right; right; left
            exact ⟨by omega, by omega, rfl⟩
          · exact absurd h (by simp)
        · exact absurd h (by simp)
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; right; right; right; exact ⟨by omega, rfl⟩
          · exact absurd h (by simp)
        · exact absurd h (by simp)

theorem listKind_tag (j : Nat) (hj : j < 6) : (listKind j).tag = j + 1 ∧ (listKind j).idx = 0 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with h | h | h | h | h | h <;>
    subst h <;> exact ⟨rfl, rfl⟩

/-- Items of the code's numbering come in `BlockKind` order. -/
theorem itemAt_lt (W : Wiring) (j j' : Nat) (a b : Item) (ha : itemAt W j = some a)
    (hb : itemAt W j' = some b) (hjj : j < j') : Kind.Lt a.kind b.kind := by
  unfold Kind.Lt
  rcases itemAt_kind W j a ha with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
  rcases itemAt_kind W j' b hb with ⟨g1, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, f1⟩ <;>
  rw [e1, f1] <;>
  first
  | (rw [(listKind_tag j h1).1, (listKind_tag j h1).2, (listKind_tag j' g1).1,
      (listKind_tag j' g1).2]; omega)
  | (rw [(listKind_tag j h1).1, (listKind_tag j h1).2]; simp only [Kind.tag, Kind.idx, true_and]; omega)
  | (rw [(listKind_tag j' g1).1, (listKind_tag j' g1).2]; simp only [Kind.tag, Kind.idx, true_and]; omega)
  | (simp only [Kind.tag, Kind.idx, true_and]; omega)

/-! ## Counts and widths -/

/-- The instance count of item `j` (`WiringC.itemCount`). -/
def cntOf (W : Wiring) (j : Nat) : Nat :=
  if j < 6 then listLen W j
  else if j - 6 < W.stridedCopies.length then
    (match W.stridedCopies[j - 6]? with | some s => s.count | none => 0)
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    (match W.stridedZeros[j - 6 - W.stridedCopies.length]? with | some s => s.count | none => 0)
  else
    (match W.slices[j - 6 - W.stridedCopies.length - W.stridedZeros.length]? with
      | some s => s.values.length | none => 0)

/-- The run width of item `j` (`WiringC.itemWidth`). -/
def widthOf (W : Wiring) (j : Nat) : Nat :=
  if j < 2 then 1
  else if j < 6 then 64
  else if j - 6 < W.stridedCopies.length then
    (match W.stridedCopies[j - 6]? with | some s => s.width | none => 0)
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    (match W.stridedZeros[j - 6 - W.stridedCopies.length]? with | some s => s.width | none => 0)
  else 64

/-- The kind of item `j`. -/
def kindOf (W : Wiring) (j : Nat) : Kind :=
  if j < 6 then listKind j
  else if j - 6 < W.stridedCopies.length then .stridedCopy (j - 6)
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    .stridedZero (j - 6 - W.stridedCopies.length)
  else .slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length)

theorem itemAt_eq (W : Wiring) (j : Nat) (hj : j < nItemsW W) :
    itemAt W j = if cntOf W j ≠ 0 ∧ widthOf W j ≠ 0 then
      some ⟨kindOf W j, ceilLog2 (widthOf W j), ceilLog2 (cntOf W j)⟩ else none := by
  unfold nItemsW at hj
  unfold itemAt cntOf widthOf kindOf
  by_cases h1 : j < 6
  · simp only [h1, ite_true]
    by_cases h2 : j < 2
    · simp only [h2, ite_true]
      by_cases h : listLen W j = 0 <;> simp [h, show ceilLog2 1 = 0 from rfl]
    · simp only [h2, ite_false]
      by_cases h : listLen W j = 0 <;> simp [h, show ceilLog2 64 = 6 from by decide]
  · simp only [h1, ite_false, show ¬ j < 2 from by omega]
    by_cases h2 : j - 6 < W.stridedCopies.length
    · simp only [h2, ite_true, List.getElem?_eq_getElem h2]
      simp only [Nat.pos_iff_ne_zero]
    · simp only [h2, ite_false]
      by_cases h3 : j - 6 - W.stridedCopies.length < W.stridedZeros.length
      · simp only [h3, ite_true, List.getElem?_eq_getElem h3, Nat.pos_iff_ne_zero]
      · simp only [h3, ite_false, show (64 : Nat) ≠ 0 from by decide, and_true]
        have h4 : j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length := by omega
        simp [List.getElem?_eq_getElem h4, show ceilLog2 64 = 6 from by decide]

/-! ## The decoded lists -/

theorem decode_len (w : UInt64 → UInt64) :
    (decode w).equal.length = cntN w 0 ∧ (decode w).fixed.length = cntN w 1 ∧
    (decode w).wordCopies.length = cntN w 2 ∧ (decode w).fixedWords.length = cntN w 3 ∧
    (decode w).subwordCopies.length = cntN w 4 ∧ (decode w).subwordFixed.length = cntN w 5 ∧
    (decode w).stridedCopies.length = cntN w 6 ∧ (decode w).stridedZeros.length = cntN w 7 ∧
    (decode w).slices.length = cntN w 8 := by
  simp [decode]

theorem listLen_decode (w : UInt64 → UInt64) (j : Nat) (hj : j < 6) : listLen (decode w) j = cntN w j := by
  obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := decode_len w
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with h | h | h | h | h | h <;>
    subst h <;> assumption

theorem nItems_decode (w : UInt64 → UInt64) : nItemsW (decode w) = 6 + cntN w 6 + cntN w 7 + cntN w 8 := by
  obtain ⟨-, -, -, -, -, -, e6, e7, e8⟩ := decode_len w
  unfold nItemsW; rw [e6, e7, e8]

theorem decode_sc (w : UInt64 → UInt64) (k : Nat) (hk : k < cntN w 6) :
    (decode w).stridedCopies[k]? = some ⟨wd w (oStN w + 6 * k), wd w (oStN w + 6 * k + 1),
      wd w (oStN w + 6 * k + 2), wd w (oStN w + 6 * k + 3), wd w (oStN w + 6 * k + 4),
      wd w (oStN w + 6 * k + 5)⟩ := by
  simp [decode, List.getElem?_range hk]

theorem decode_sz (w : UInt64 → UInt64) (k : Nat) (hk : k < cntN w 7) :
    (decode w).stridedZeros[k]? = some ⟨wd w (oSzN w + 4 * k), wd w (oSzN w + 4 * k + 1),
      wd w (oSzN w + 4 * k + 2), wd w (oSzN w + 4 * k + 3)⟩ := by
  simp [decode, List.getElem?_range hk]

theorem decode_sl (w : UInt64 → UInt64) (k : Nat) (hk : k < cntN w 8) :
    (decode w).slices[k]? = some ⟨wd w (oSlN w + 4 * k), wd w (oSlN w + 4 * k + 1),
      (List.range (wd w (oSlN w + 4 * k + 2))).map fun i => wd w (wd w (oSlN w + 4 * k + 3) + i)⟩ := by
  simp [decode, List.getElem?_range hk]

/-! ## The code's items are `itemAt (decode w)` -/

theorem lin (o i c e : UInt64) (oN iN : Nat) (ho : o.toNat = oN) (hi : i.toNat = iN)
    (hb : oN + c.toNat * iN + e.toNat < 2 ^ 64) : (o + c * i + e).toNat = oN + c.toNat * iN + e.toNat := by
  have hm : (c * i).toNat = c.toNat * iN := by
    rw [u_mul (by rw [hi]; omega), hi]
  have h1 : (o + c * i).toNat = oN + c.toNat * iN := by rw [u_add (by rw [ho, hm]; omega), ho, hm]
  rw [u_add (by rw [h1]; omega), h1]

theorem ult (j x : UInt64) (n : Nat) (hx : x.toNat = n) : j < x ↔ j.toNat < n := by
  rw [UInt64.lt_iff_toNat_lt, hx]

section items

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
include hw

theorem e6_toNat : (6 + cnt (Model env) 6).toNat = 6 + cntN env.w 6 := by
  have := cnt_lt hw 6 (by decide)
  have c6 := cnt_toNat (env := env) 6 (by decide); simp only [UInt64.reduceToNat] at c6
  rw [u_add (by rw [c6]; simp only [UInt64.reduceToNat]; omega), c6]; rfl

theorem e7_toNat : (6 + cnt (Model env) 6 + cnt (Model env) 7).toNat = 6 + cntN env.w 6 + cntN env.w 7 := by
  have := cnt_lt hw 6 (by decide); have := cnt_lt hw 7 (by decide)
  have c7 := cnt_toNat (env := env) 7 (by decide); simp only [UInt64.reduceToNat] at c7
  rw [u_add (by rw [c7, e6_toNat hw]; omega), c7, e6_toNat hw]

theorem item_toNat (j : UInt64) (hj : j.toNat < 6 + cntN env.w 6 + cntN env.w 7 + cntN env.w 8) :
    (itemCount (Model env) j).toNat = cntOf (decode env.w) j.toNat ∧
    (itemWidth (Model env) j).toNat = widthOf (decode env.w) j.toNat := by
  obtain ⟨-, -, -, -, -, -, l6, l7, l8⟩ := decode_len env.w
  have hst := oSt_lt hw
  unfold itemCount itemWidth cntOf widthOf
  rw [l6, l7]
  by_cases h1 : j.toNat < 6
  · have p1 : j < 6 := (ult j 6 6 rfl).2 h1
    simp only [p1, h1, ite_true, cnt_toNat j (by omega), listLen_decode _ _ h1, true_and]
    by_cases h2 : j.toNat < 2
    · have p2 : j < 2 := (ult j 2 2 rfl).2 h2
      simp only [p2, h2, ite_true]; rfl
    · have p2 : ¬ j < 2 := fun h => h2 ((ult j 2 2 rfl).1 h)
      simp only [p2, h2, ite_false]; rfl
  · have n1 : ¬ j < 6 := fun h => h1 ((ult j 6 6 rfl).1 h)
    have n2 : ¬ j < 2 := fun h => h1 (by have := (ult j 2 2 rfl).1 h; omega)
    rw [ite_eq_right_of_not n1, ite_eq_right_of_not h1, ite_eq_right_of_not n2, ite_eq_right_of_not n1,
      ite_eq_right_of_not (show ¬ j.toNat < 2 by omega), ite_eq_right_of_not h1]
    have hj6 : (j - 6).toNat = j.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    by_cases h2 : j.toNat - 6 < cntN env.w 6
    · have p2 : j < 6 + cnt (Model env) 6 := (ult _ _ _ (e6_toNat hw)).2 (by omega)
      rw [ite_eq_left_of p2, ite_eq_left_of h2, ite_eq_left_of p2, ite_eq_left_of h2,
        decode_sc env.w _ h2]
      constructor
      · rw [rd_toNat _ _ (lin _ _ 6 4 _ _ (oSt_toNat hw) hj6 (by simp only [UInt64.reduceToNat]; omega))]
        simp only [UInt64.reduceToNat]
      · rw [rd_toNat _ _ (lin _ _ 6 5 _ _ (oSt_toNat hw) hj6 (by simp only [UInt64.reduceToNat]; omega))]
        simp only [UInt64.reduceToNat]
    · have p2 : ¬ j < 6 + cnt (Model env) 6 := fun h => h2 (by have := (ult _ _ _ (e6_toNat hw)).1 h; omega)
      rw [ite_eq_right_of_not p2, ite_eq_right_of_not h2, ite_eq_right_of_not p2, ite_eq_right_of_not h2]
      have hj7 : (j - 6 - cnt (Model env) 6).toNat = j.toNat - 6 - cntN env.w 6 := by
        have c6 := cnt_toNat (env := env) 6 (by decide); simp only [UInt64.reduceToNat] at c6
        rw [u_sub (by rw [hj6, c6]; omega), hj6, c6]
      by_cases h3 : j.toNat - 6 - cntN env.w 6 < cntN env.w 7
      · have p3 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 := (ult _ _ _ (e7_toNat hw)).2 (by omega)
        rw [ite_eq_left_of p3, ite_eq_left_of h3, ite_eq_left_of p3, ite_eq_left_of h3,
          decode_sz env.w _ h3]
        constructor
        · rw [rd_toNat _ _ (lin _ _ 4 2 _ _ (oSz_toNat hw) hj7 (by simp only [UInt64.reduceToNat]; unfold oSzN; omega))]
          simp only [UInt64.reduceToNat]
        · rw [rd_toNat _ _ (lin _ _ 4 3 _ _ (oSz_toNat hw) hj7 (by simp only [UInt64.reduceToNat]; unfold oSzN; omega))]
          simp only [UInt64.reduceToNat]
      · have p3 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 :=
          fun h => h3 (by have := (ult _ _ _ (e7_toNat hw)).1 h; omega)
        rw [ite_eq_right_of_not p3, ite_eq_right_of_not h3, ite_eq_right_of_not p3, ite_eq_right_of_not h3]
        have h4 : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 < cntN env.w 8 := by omega
        have hj8 : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat =
            j.toNat - 6 - cntN env.w 6 - cntN env.w 7 := by
          have c7 := cnt_toNat (env := env) 7 (by decide); simp only [UInt64.reduceToNat] at c7
          rw [u_sub (by rw [hj7, c7]; omega), hj7, c7]
        rw [decode_sl env.w _ h4]
        refine ⟨?_, rfl⟩
        rw [rd_toNat _ _ (lin _ _ 4 2 _ _ (oSl_toNat hw) hj8 (by simp only [UInt64.reduceToNat]; unfold oSlN oSzN; omega))]
        simp

end items

theorem clog_toNat (x : UInt64) : (clog x).toNat = ceilLog2 x.toNat := by
  unfold clog ceilLog2
  by_cases h : x.toNat ≤ 1
  · rw [ite_eq_left_of (UInt64.le_iff_toNat_le.2 (by simpa using h)), ite_eq_left_of h]; rfl
  · rw [ite_eq_right_of_not (fun h' => h (by simpa using UInt64.le_iff_toNat_le.1 h')),
      ite_eq_right_of_not h]
    have hl : (UInt64.log2 (x - 1)).toNat = Nat.log2 (x.toNat - 1) := by
      show Nat.log2 (x - 1).toNat = _
      rw [u_sub (by simp only [UInt64.reduceToNat]; omega)]; rfl
    have hb : Nat.log2 (x.toNat - 1) < 64 :=
      (Nat.log2_lt (by omega)).2 (by have := x.toNat_lt; omega)
    rw [u_add (by rw [hl]; simp only [UInt64.reduceToNat]; omega), hl]; rfl

theorem ceilLog2_le_64 (n : Nat) (h : n < 2 ^ 64) : ceilLog2 n ≤ 64 := by
  unfold ceilLog2
  split
  · omega
  · have := (Nat.log2_lt (n := n - 1) (k := 64) (by omega)).2 (by omega); omega

section items2

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
include hw

theorem nItems_toNat : (nItems (Model env)).toNat = nItemsW (decode env.w) := by
  rw [nItems_decode]
  have := cnt_lt hw 8 (by decide); have := hw.2.2.1
  have c8 := cnt_toNat (env := env) 8 (by decide); simp only [UInt64.reduceToNat] at c8
  unfold nItems
  rw [u_add (by rw [c8, e7_toNat hw]; omega), c8, e7_toNat hw]

/-- The code's `itemVars` is the variables of `itemAt (decode w)`, `255` for no block. -/
theorem itemVars_toNat (j : UInt64) (hj : j.toNat < nItemsW (decode env.w)) :
    (itemVars (Model env) j).toNat =
      match itemAt (decode env.w) j.toNat with | some it => it.vars | none => 255 := by
  rw [nItems_decode] at hj
  obtain ⟨hc, hwd⟩ := item_toNat hw j hj
  rw [itemAt_eq _ _ (by rw [nItems_decode]; exact hj)]
  unfold itemVars itemOn itemB itemK
  have hon : (itemCount (Model env) j != 0 && itemWidth (Model env) j != 0) =
      decide (cntOf (decode env.w) j.toNat ≠ 0 ∧ widthOf (decode env.w) j.toNat ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, hc, hwd]; rfl
  rw [hon]
  by_cases h : cntOf (decode env.w) j.toNat ≠ 0 ∧ widthOf (decode env.w) j.toNat ≠ 0
  · rw [decide_eq_true h, ite_eq_left_of rfl, ite_eq_left_of h]
    have b1 := ceilLog2_le_64 (widthOf (decode env.w) j.toNat) (by rw [← hwd]; exact UInt64.toNat_lt _)
    have b2 := ceilLog2_le_64 (cntOf (decode env.w) j.toNat) (by rw [← hc]; exact UInt64.toNat_lt _)
    rw [u_add (by rw [clog_toNat, clog_toNat, hc, hwd]; omega), clog_toNat, clog_toNat, hc, hwd]
    rfl
  · rw [decide_eq_false h, ite_eq_right_of_not (by simp), ite_eq_right_of_not h]; rfl

theorem itemBK_toNat (j : UInt64) (hj : j.toNat < nItemsW (decode env.w)) (it : Item)
    (hit : itemAt (decode env.w) j.toNat = some it) :
    (itemB (Model env) j).toNat = it.bVars ∧ (itemK (Model env) j).toNat = it.kVars := by
  have hj' := hj
  rw [nItems_decode] at hj'
  obtain ⟨hc, hwd⟩ := item_toNat hw j hj'
  rw [itemAt_eq _ _ hj] at hit
  split at hit
  · simp only [Option.some.injEq] at hit; subst hit
    unfold itemB itemK
    rw [clog_toNat, clog_toNat, hc, hwd]; exact ⟨rfl, rfl⟩
  · exact absurd hit (by simp)

end items2

theorem beq_zero_toNat (x : UInt64) : (x == 0) = (x.toNat == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]; rfl

theorem isEmpty_len {α : Type} (l : List α) : l.isEmpty = (l.length == 0) := by cases l <;> rfl

theorem legacyFlat_eq {F : Type} [LawfulCommRing F] {env : Env F} :
    legacyFlat (Model env) = (decode env.w).legacyFlat := by
  obtain ⟨-, -, e2, e3, e4, e5, e6, e7, e8⟩ := decode_len env.w
  unfold legacyFlat Wiring.legacyFlat
  simp only [beq_zero_toNat, isEmpty_len, e2, e3, e4, e5, e6, e7, e8,
    cnt_toNat (env := env) 2 (by decide), cnt_toNat (env := env) 3 (by decide),
    cnt_toNat (env := env) 4 (by decide), cnt_toNat (env := env) 5 (by decide),
    cnt_toNat (env := env) 6 (by decide), cnt_toNat (env := env) 7 (by decide),
    cnt_toNat (env := env) 8 (by decide), UInt64.reduceToNat]

end Dsig.Verifier.WiringCWords
