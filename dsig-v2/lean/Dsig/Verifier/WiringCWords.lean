import Dsig.Verifier.WiringCSound
import Dsig.Verifier.WiringSpec

/-! # The statement's words as a `Wiring`

`Dsig.Verifier.WiringC` reads a slab key's wiring from the words of the encoded statement
(`Ops.word`): word 0 `bitVars`, words 1 .. 9 the nine counts, then the records list after list,
the family count (`famN`, at `oFmN`), the family tables' pairs and the family records (`famAtN`, from
`oFrN`). `decode` is the `WiringSpec.Wiring` those words hold, and `WordsOk` is what makes the code's
`UInt64` index arithmetic over them exact (counts below `2 ^ 32`, at most `2 ^ 16` strided
descriptors, slices and families, each slice's values and each family's ports inside the words,
fewer than `2 ^ 10` family tables, `bitVars ≤ 64`); a receiver checks it on the words before calling
the compiled code. `itemAt` numbers the placement items as the code does (the six lists, then one
per strided copy, strided zero, slice and family), `items_eq` says
`Wiring.items` is that numbering with the absent items left out, and the `item*_eq` lemmas say the
code's `itemCount`, `itemWidth`, `itemVars` (and the bit and instance variables `blockAt` takes) are
those of `itemAt (decode w)`. -/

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
def oFmN (w : UInt64 → UInt64) : Nat := oSlN w + 4 * cntN w 8

/-- The number of families. -/
def famN (w : UInt64 → UInt64) : Nat := wd w (oFmN w)

/-- The number of family tables. -/
def nTabN (w : UInt64 → UInt64) : Nat := wd w (oFmN w + 1)

def oFrN (w : UInt64 → UInt64) : Nat := oFmN w + 2 + 2 * nTabN w

/-- Family `k`'s record. -/
def famAtN (w : UInt64 → UInt64) (k : Nat) : Fam :=
  let o := oFrN w + 8 * k
  ⟨wd w o, wd w (o + 1), wd w (o + 2), wd w (o + 3),
    (List.range (wd w (o + 6))).map fun p => (wd w (wd w (o + 7) + 2 * p), wd w (wd w (o + 7) + 2 * p + 1)),
    wd w (o + 4), wd w (o + 5)⟩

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
  families := (List.range (famN w)).map (famAtN w)

/-- What makes the code's index arithmetic over the words exact: `bitVars ≤ 64` (the table
point has at most 64 coordinates), the six list counts below `2 ^ 32`, at most `2 ^ 16` strided
descriptors, slices and families together, each slice's values `at .. at + count` inside the first
`2 ^ 63` words, fewer than `2 ^ 10` family tables, and each family's instances and ports below
`2 ^ 32` with its ports' words `at .. at + 2 P` inside the first `2 ^ 63`. A receiver checks this on
the words. -/
def WordsOk (w : UInt64 → UInt64) : Prop :=
  wd w 0 ≤ 64 ∧ (∀ k, k < 6 → cntN w k < 2 ^ 32) ∧
    cntN w 6 + cntN w 7 + cntN w 8 + famN w < 2 ^ 16 ∧
    (∀ k, k < cntN w 8 → wd w (oSlN w + 4 * k + 3) + wd w (oSlN w + 4 * k + 2) < 2 ^ 63) ∧
    nTabN w < 2 ^ 10 ∧
    ∀ k, k < famN w → wd w (oFrN w + 8 * k) < 2 ^ 32 ∧ wd w (oFrN w + 8 * k + 6) < 2 ^ 32 ∧
      wd w (oFrN w + 8 * k + 7) + 2 * wd w (oFrN w + 8 * k + 6) < 2 ^ 63

instance (w : UInt64 → UInt64) : Decidable (WordsOk w) := by unfold WordsOk; infer_instance

/-! ## `UInt64` expressions as numbers -/

theorem eq_ofNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  subst h; exact (UInt64.ofNat_toNat).symm

theorem wd_lt (w : UInt64 → UInt64) (i : Nat) : wd w i < 2 ^ 64 := (w _).toNat_lt

theorem beq_zero_toNat (x : UInt64) : (x == 0) = (x.toNat == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]; rfl

section words

variable {F : Type} [LawfulCommRing F] {env : Env F}

theorem rd_eq (i : UInt64) : rd (Model env) i = env.w i := rfl

theorem rd_toNat (i : UInt64) (n : Nat) (h : i.toNat = n) : (rd (Model env) i).toNat = wd env.w n := by
  rw [rd_eq, eq_ofNat h]; rfl

theorem cnt_toNat (k : UInt64) (hk : k.toNat < 9) : (cnt (Model env) k).toNat = cntN env.w k.toNat :=
  rd_toNat _ _ (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl)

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

/-- Every offset is below `2 ^ 40`. -/
theorem oSt_lt : oStN env.w + 6 * cntN env.w 6 + 4 * cntN env.w 7 + 4 * cntN env.w 8 < 2 ^ 40 := by
  have := cnt_lt hw 0 (by decide); have := cnt_lt hw 1 (by decide); have := cnt_lt hw 2 (by decide)
  have := cnt_lt hw 3 (by decide); have := cnt_lt hw 4 (by decide); have := cnt_lt hw 5 (by decide)
  have := hw.2.2.1
  unfold oStN oSfN oScN oFwN oWcN oFxN; omega

/-- The family records end below `2 ^ 41`. -/
theorem oFr_lt : oFrN env.w + 8 * famN env.w < 2 ^ 41 := by
  have := oSt_lt hw; have := hw.2.2.1; have := hw.2.2.2.2.1
  unfold oFrN oFmN oSlN oSzN; omega

theorem oSz_toNat : (oSz (Model env)).toNat = oSzN env.w :=
  off_step (oSt_toNat hw) 6 6 (by decide) (by simp only [UInt64.reduceToNat]; have := oSt_lt hw; omega) (cnt_lt hw 6 (by decide))
theorem oSl_toNat : (oSl (Model env)).toNat = oSlN env.w :=
  off_step (oSz_toNat hw) 4 7 (by decide) (by simp only [UInt64.reduceToNat]; have := oSt_lt hw; unfold oSzN; omega)
    (cnt_lt hw 7 (by decide))
theorem oFm_toNat : (oFm (Model env)).toNat = oFmN env.w :=
  off_step (oSl_toNat hw) 4 8 (by decide) (by simp only [UInt64.reduceToNat]; have := oSt_lt hw; unfold oSlN oSzN; omega)
    (cnt_lt hw 8 (by decide))
theorem famCount_toNat : (famCount (Model env)).toNat = famN env.w := rd_toNat _ _ (oFm_toNat hw)
theorem nTab_toNat : (nTab (Model env)).toNat = nTabN env.w :=
  rd_toNat _ _ (by rw [u_add (by rw [oFm_toNat hw]; have := oSt_lt hw; unfold oFmN oSlN oSzN; simp only [UInt64.reduceToNat]; omega),
    oFm_toNat hw]; rfl)
theorem oFr_toNat : (oFr (Model env)).toNat = oFrN env.w := by
  have h1 := oFr_lt hw
  have hn := nTab_toNat hw
  unfold oFr oFrN at *
  have h2 : (2 * nTab (Model env)).toNat = 2 * nTabN env.w := by
    rw [u_mul (by rw [hn]; simp only [UInt64.reduceToNat]; omega), hn]; rfl
  have h3 : (oFm (Model env) + 2).toNat = oFmN env.w + 2 := by
    rw [u_add (by rw [oFm_toNat hw]; simp only [UInt64.reduceToNat]; omega), oFm_toNat hw]; rfl
  rw [u_add (by rw [h3, h2]; omega), h3, h2]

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
  else if j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length then
    match W.slices[j - 6 - W.stridedCopies.length - W.stridedZeros.length]? with
    | some s => if s.values ≠ [] then
        some ⟨.slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length), 6,
          ceilLog2 s.values.length⟩ else none
    | none => none
  else
    match W.families[j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length]? with
    | some f => if 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w then
        some ⟨.family (j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length), 6,
          f.pv + f.iv⟩ else none
    | none => none

/-- The number of items in the code's numbering. -/
def nItemsW (W : Wiring) : Nat :=
  6 + W.stridedCopies.length + W.stridedZeros.length + W.slices.length + W.families.length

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
  rw [List.range_add, List.range_add, List.range_add, List.range_add, List.filterMap_append,
    List.filterMap_append, List.filterMap_append, List.filterMap_append]
  rw [pick_shift W.families (fun i f => if 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w then
        some ⟨.family i, 6, f.pv + f.iv⟩ else none) (itemAt W) _ (fun i hi => by
        simp only [itemAt]
        rw [ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega),
          ite_eq_right_of_not (by omega),
          show 6 + W.stridedCopies.length + W.stridedZeros.length + W.slices.length + i - 6 -
            W.stridedCopies.length - W.stridedZeros.length - W.slices.length = i by omega]
        cases W.families[i]? <;> rfl),
    pick_shift W.slices (fun i s => if s.values ≠ [] then
        some ⟨.slice i, 6, ceilLog2 s.values.length⟩ else none) (itemAt W) _ (fun i hi => by
        simp only [itemAt]
        rw [ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega), ite_eq_right_of_not (by omega),
          ite_eq_left_of (by omega),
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
      j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length ∧
      it.kind = .slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length)) ∨
    (6 + W.stridedCopies.length + W.stridedZeros.length + W.slices.length ≤ j ∧
      it.kind = .family (j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length)) := by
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
          · split at h
            · simp only [Option.some.injEq] at h; subst h; right; right; right; left
              exact ⟨by omega, by omega, rfl⟩
            · exact absurd h (by simp)
          · exact absurd h (by simp)
        · split at h
          · split at h
            · simp only [Option.some.injEq] at h; subst h; right; right; right; right; exact ⟨by omega, rfl⟩
            · exact absurd h (by simp)
          · exact absurd h (by simp)

theorem listKind_tag (j : Nat) (hj : j < 6) : (listKind j).tag = j + 1 ∧ (listKind j).idx = 0 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with h | h | h | h | h | h <;>
    subst h <;> exact ⟨rfl, rfl⟩

/-- Items of the code's numbering come in `BlockKind` order. -/
theorem itemAt_lt (W : Wiring) (j j' : Nat) (a b : Item) (ha : itemAt W j = some a)
    (hb : itemAt W j' = some b) (hjj : j < j') : Kind.Lt a.kind b.kind := by
  unfold Kind.Lt
  rcases itemAt_kind W j a ha with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
  rcases itemAt_kind W j' b hb with ⟨g1, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, g2, f1⟩ | ⟨g1, f1⟩ <;>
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
  else if j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length then
    (match W.slices[j - 6 - W.stridedCopies.length - W.stridedZeros.length]? with
      | some s => s.values.length | none => 0)
  else
    (match W.families[j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length]? with
      | some f => if f.ports = [] then 0 else 2 ^ f.pv * f.n | none => 0)

/-- The run width of item `j` (`WiringC.itemWidth`). -/
def widthOf (W : Wiring) (j : Nat) : Nat :=
  if j < 2 then 1
  else if j < 6 then 64
  else if j - 6 < W.stridedCopies.length then
    (match W.stridedCopies[j - 6]? with | some s => s.width | none => 0)
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    (match W.stridedZeros[j - 6 - W.stridedCopies.length]? with | some s => s.width | none => 0)
  else if j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length then 64
  else
    (match W.families[j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length]? with
      | some f => if f.w = 0 then 0 else 64 | none => 0)

/-- The kind of item `j`. -/
def kindOf (W : Wiring) (j : Nat) : Kind :=
  if j < 6 then listKind j
  else if j - 6 < W.stridedCopies.length then .stridedCopy (j - 6)
  else if j - 6 - W.stridedCopies.length < W.stridedZeros.length then
    .stridedZero (j - 6 - W.stridedCopies.length)
  else if j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length then
    .slice (j - 6 - W.stridedCopies.length - W.stridedZeros.length)
  else .family (j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length)

theorem lt_pow_ceilLog2_pred (n : Nat) (h : 2 ≤ n) : 2 ^ (ceilLog2 n - 1) < n := by
  unfold ceilLog2
  rw [ite_eq_right_of_not (by omega), Nat.add_sub_cancel]
  have := Nat.log2_self_le (n := n - 1) (by omega)
  omega

theorem ceilLog2_le' (n k : Nat) (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split
  · omega
  · have := (Nat.log2_lt (n := n - 1) (k := k) (by omega)).2 (by omega); omega

/-- `ceil_log2 (2^a n) = a + ceil_log2 n` for `n ≥ 1`. -/
theorem ceilLog2_pow_mul (a n : Nat) (hn : 1 ≤ n) : ceilLog2 (2 ^ a * n) = a + ceilLog2 n := by
  apply Nat.le_antisymm
  · apply ceilLog2_le'
    rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ (le_pow_ceilLog2 n)
  · have hup := le_pow_ceilLog2 (2 ^ a * n)
    by_cases h2 : 2 ≤ n
    · have hlo := lt_pow_ceilLog2_pred n h2
      have hc : 1 ≤ ceilLog2 n := by
        unfold ceilLog2; rw [ite_eq_right_of_not (by omega)]; omega
      have h3 : 2 ^ (a + (ceilLog2 n - 1)) < 2 ^ ceilLog2 (2 ^ a * n) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlo (Nat.two_pow_pos a)) hup
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h3
      omega
    · have h1 : n = 1 := by omega
      subst h1
      have : ceilLog2 1 = 0 := rfl
      rw [this, Nat.add_zero, Nat.mul_one] at *
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hup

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
      · simp only [h3, ite_false]
        by_cases h4 : j - 6 - W.stridedCopies.length - W.stridedZeros.length < W.slices.length
        · simp only [h4, ite_true, show (64 : Nat) ≠ 0 from by decide, and_true]
          simp [List.getElem?_eq_getElem h4, show ceilLog2 64 = 6 from by decide]
        · simp only [h4, ite_false]
          have h5 : j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length <
              W.families.length := by omega
          rw [List.getElem?_eq_getElem h5]
          dsimp only
          generalize W.families[j - 6 - W.stridedCopies.length - W.stridedZeros.length - W.slices.length] = f
          by_cases hc : 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w
          · obtain ⟨hn, hp, hw⟩ := hc
            have e1 : (if f.ports = [] then 0 else 2 ^ f.pv * f.n) = 2 ^ f.pv * f.n := ite_eq_right_of_not hp
            have e2 : (if f.w = 0 then 0 else 64) = 64 := ite_eq_right_of_not (by omega)
            simp only [e1, e2]
            rw [ite_eq_left_of ⟨hn, hp, hw⟩, ite_eq_left_of ⟨Nat.mul_ne_zero (by have := Nat.two_pow_pos f.pv; omega)
                (by omega), show (64 : Nat) ≠ 0 by decide⟩, ceilLog2_pow_mul _ _ hn]
            rfl
          · rw [ite_eq_right_of_not hc]
            symm
            apply ite_eq_right_of_not
            intro ⟨h1, h2⟩
            apply hc
            by_cases hp : f.ports = []
            · rw [ite_eq_left_of hp] at h1; exact absurd rfl h1
            · rw [ite_eq_right_of_not hp] at h1
              by_cases hw : f.w = 0
              · rw [ite_eq_left_of hw] at h2; exact absurd rfl h2
              · exact ⟨by rcases Nat.eq_zero_or_pos f.n with h | h
                          · rw [h, Nat.mul_zero] at h1; exact absurd rfl h1
                          · exact h, hp, by omega⟩

/-! ## The decoded lists -/

theorem decode_len (w : UInt64 → UInt64) :
    (decode w).equal.length = cntN w 0 ∧ (decode w).fixed.length = cntN w 1 ∧
    (decode w).wordCopies.length = cntN w 2 ∧ (decode w).fixedWords.length = cntN w 3 ∧
    (decode w).subwordCopies.length = cntN w 4 ∧ (decode w).subwordFixed.length = cntN w 5 ∧
    (decode w).stridedCopies.length = cntN w 6 ∧ (decode w).stridedZeros.length = cntN w 7 ∧
    (decode w).slices.length = cntN w 8 ∧ (decode w).families.length = famN w := by
  simp [decode]

theorem listLen_decode (w : UInt64 → UInt64) (j : Nat) (hj : j < 6) : listLen (decode w) j = cntN w j := by
  obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := decode_len w
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with h | h | h | h | h | h <;>
    subst h <;> assumption

theorem nItems_decode (w : UInt64 → UInt64) :
    nItemsW (decode w) = 6 + cntN w 6 + cntN w 7 + cntN w 8 + famN w := by
  obtain ⟨-, -, -, -, -, -, e6, e7, e8, e9⟩ := decode_len w
  unfold nItemsW; rw [e6, e7, e8, e9]

theorem decode_sc (w : UInt64 → UInt64) (k : Nat) (hk : k < cntN w 6) :
    (decode w).stridedCopies[k]? = some ⟨wd w (oStN w + 6 * k), wd w (oStN w + 6 * k + 1),
      wd w (oStN w + 6 * k + 2), wd w (oStN w + 6 * k + 3), wd w (oStN w + 6 * k + 4),
      wd w (oStN w + 6 * k + 5)⟩ := by
  simp [decode, List.getElem?_range hk]

theorem decode_sz (w : UInt64 → UInt64) (k : Nat) (hk : k < cntN w 7) :
    (decode w).stridedZeros[k]? = some ⟨wd w (oSzN w + 4 * k), wd w (oSzN w + 4 * k + 1),
      wd w (oSzN w + 4 * k + 2), wd w (oSzN w + 4 * k + 3)⟩ := by
  simp [decode, List.getElem?_range hk]

theorem decode_fam (w : UInt64 → UInt64) (k : Nat) (hk : k < famN w) :
    (decode w).families[k]? = some (famAtN w k) := by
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

theorem e8_toNat : (6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8).toNat =
    6 + cntN env.w 6 + cntN env.w 7 + cntN env.w 8 := by
  have := cnt_lt hw 6 (by decide); have := cnt_lt hw 7 (by decide); have := cnt_lt hw 8 (by decide)
  have c8 := cnt_toNat (env := env) 8 (by decide); simp only [UInt64.reduceToNat] at c8
  rw [u_add (by rw [c8, e7_toNat hw]; omega), c8, e7_toNat hw]

/-- A family record's word `e < 8`. -/
theorem famWord_toNat (x : UInt64) (i : Nat) (hx : x.toNat = i) (hi : i < famN env.w) (e : UInt64)
    (he : e.toNat < 8) :
    (rd (Model env) (oFr (Model env) + 8 * x + e)).toNat = wd env.w (oFrN env.w + 8 * i + e.toNat) := by
  have hb := oFr_lt hw
  exact rd_toNat _ _ (lin _ _ 8 e _ i (oFr_toNat hw) hx (by simp only [UInt64.reduceToNat]; omega))

theorem item_toNat (j : UInt64) (hj : j.toNat < 6 + cntN env.w 6 + cntN env.w 7 + cntN env.w 8 + famN env.w) :
    (itemCount (Model env) j).toNat = cntOf (decode env.w) j.toNat ∧
    (itemWidth (Model env) j).toNat = widthOf (decode env.w) j.toNat := by
  obtain ⟨-, -, -, -, -, -, l6, l7, l8, -⟩ := decode_len env.w
  have hst := oSt_lt hw
  unfold itemCount itemWidth itemCountAt itemWidthAt cntOf widthOf
  rw [l6, l7, l8]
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
        have hj8 : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7).toNat =
            j.toNat - 6 - cntN env.w 6 - cntN env.w 7 := by
          have c7 := cnt_toNat (env := env) 7 (by decide); simp only [UInt64.reduceToNat] at c7
          rw [u_sub (by rw [hj7, c7]; omega), hj7, c7]
        by_cases h4 : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 < cntN env.w 8
        · have p4 : j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 :=
            (ult _ _ _ (e8_toNat hw)).2 (by omega)
          rw [ite_eq_left_of p4, ite_eq_left_of h4, ite_eq_left_of p4, ite_eq_left_of h4, decode_sl env.w _ h4]
          refine ⟨?_, rfl⟩
          rw [rd_toNat _ _ (lin _ _ 4 2 _ _ (oSl_toNat hw) hj8 (by simp only [UInt64.reduceToNat]; unfold oSlN oSzN; omega))]
          simp
        · have p4 : ¬ j < 6 + cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 :=
            fun h => h4 (by have := (ult _ _ _ (e8_toNat hw)).1 h; omega)
          rw [ite_eq_right_of_not p4, ite_eq_right_of_not h4, ite_eq_right_of_not p4, ite_eq_right_of_not h4]
          have h5 : j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 < famN env.w := by omega
          have hj9 : (j - 6 - cnt (Model env) 6 - cnt (Model env) 7 - cnt (Model env) 8).toNat =
              j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 := by
            have c8 := cnt_toNat (env := env) 8 (by decide); simp only [UInt64.reduceToNat] at c8
            rw [u_sub (by rw [hj8, c8]; omega), hj8, c8]
          rw [decode_fam env.w _ h5]
          generalize j.toNat - 6 - cntN env.w 6 - cntN env.w 7 - cntN env.w 8 = i at hj9 h5
          generalize j - 6 - cnt (Model env) 6 - cnt (Model env) 7 - cnt (Model env) 8 = x at hj9
          obtain ⟨hn32, hP32, -⟩ := hw.2.2.2.2.2 i h5
          have r0 := famWord_toNat hw x i hj9 h5 0 (by decide)
          have r1 := famWord_toNat hw x i hj9 h5 1 (by decide)
          have r6 := famWord_toNat hw x i hj9 h5 6 (by decide)
          simp only [UInt64.add_zero, UInt64.reduceToNat, Nat.add_zero] at r0 r1 r6
          have hfn : (famAtN env.w i).n = wd env.w (oFrN env.w + 8 * i) := rfl
          have hfw : (famAtN env.w i).w = wd env.w (oFrN env.w + 8 * i + 1) := rfl
          have hfp : (famAtN env.w i).ports.length = wd env.w (oFrN env.w + 8 * i + 6) := by
            simp [famAtN]
          have hpv : (famAtN env.w i).pv = ceilLog2 (wd env.w (oFrN env.w + 8 * i + 6)) := by
            unfold Fam.pv; rw [hfp]
          dsimp only
          constructor
          · unfold famRecs
            rw [beq_zero_toNat, r6]
            by_cases hP : wd env.w (oFrN env.w + 8 * i + 6) = 0
            · have hpe : (famAtN env.w i).ports = [] := List.eq_nil_of_length_eq_zero (by rw [hfp, hP])
              rw [hP, ite_eq_left_of hpe]; rfl
            · have hpe : (famAtN env.w i).ports ≠ [] := fun h => hP (by rw [← hfp, h]; rfl)
              have hb : (wd env.w (oFrN env.w + 8 * i + 6) == 0) = false := by simpa using hP
              rw [hb, ite_eq_right_of_not hpe, hpv, hfn]
              have hcl := clog_toNat (rd (Model env) (oFr (Model env) + 8 * x + 6))
              rw [r6] at hcl
              have hc32 : ceilLog2 (wd env.w (oFrN env.w + 8 * i + 6)) ≤ 32 :=
                ceilLog2_le' _ _ (by omega)
              simp only [Bool.false_eq_true, ite_false]
              rw [UInt64.toNat_shiftLeft, hcl, Nat.mod_eq_of_lt (show ceilLog2 _ < 64 by omega), r0,
                Nat.shiftLeft_eq, Nat.mul_comm]
              have h2 : 2 ^ ceilLog2 (wd env.w (oFrN env.w + 8 * i + 6)) ≤ 2 ^ 32 :=
                Nat.pow_le_pow_right (by decide) hc32
              exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn32 (Nat.two_pow_pos _))
                (by rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add]]; exact Nat.mul_le_mul_right _ h2))
          · rw [beq_zero_toNat, r1, hfw]
            by_cases hw0 : wd env.w (oFrN env.w + 8 * i + 1) = 0
            · rw [hw0]; rfl
            · rw [ite_eq_right_of_not hw0]
              have hb : (wd env.w (oFrN env.w + 8 * i + 1) == 0) = false := by simpa using hw0
              rw [hb]; rfl

end items

/-- The bit variables `WiringC.blockAt` computes for item `j`. -/
def itemB (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 := clog (itemWidth H j)

/-- The instance variables `WiringC.blockAt` computes for item `j`. -/
def itemK (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 := clog (itemCount H j)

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
  have c9 := famCount_toNat hw
  unfold nItems
  rw [u_add (by rw [c9, e8_toNat hw]; omega), c9, e8_toNat hw]

/-- The code's `itemVars` is the variables of `itemAt (decode w)`, `255` for no block. -/
theorem itemVars_toNat (j : UInt64) (hj : j.toNat < nItemsW (decode env.w)) :
    (itemVars (Model env) j).toNat =
      match itemAt (decode env.w) j.toNat with | some it => it.vars | none => 255 := by
  rw [nItems_decode] at hj
  obtain ⟨hc, hwd⟩ := item_toNat hw j hj
  rw [itemAt_eq _ _ (by rw [nItems_decode]; exact hj)]
  rw [show itemVars (Model env) j = (if itemCount (Model env) j != 0 && itemWidth (Model env) j != 0 then
      clog (itemWidth (Model env) j) + clog (itemCount (Model env) j) else 255) from rfl]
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

omit hw in
/-- `blockAt`'s bit variables at the words' header. -/
theorem itemB_def (j : UInt64) : clog (itemWidthAt (Model env) (cnt (Model env) 6) (cnt (Model env) 7)
    (cnt (Model env) 8) (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) j) =
      itemB (Model env) j := rfl

omit hw in
/-- `blockAt`'s instance variables at the words' header. -/
theorem itemK_def (j : UInt64) : clog (itemCountAt (Model env) (cnt (Model env) 6) (cnt (Model env) 7)
    (cnt (Model env) 8) (oSt (Model env)) (oSz (Model env)) (oSl (Model env)) (oFr (Model env)) j) =
      itemK (Model env) j := rfl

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


theorem isEmpty_len {α : Type} (l : List α) : l.isEmpty = (l.length == 0) := by cases l <;> rfl

theorem legacyFlat_eq {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w) :
    legacyFlat (Model env) = (decode env.w).legacyFlat := by
  obtain ⟨-, -, e2, e3, e4, e5, e6, e7, e8, e9⟩ := decode_len env.w
  unfold legacyFlat Wiring.legacyFlat
  simp only [beq_zero_toNat, isEmpty_len, e2, e3, e4, e5, e6, e7, e8, e9, famCount_toNat hw,
    cnt_toNat (env := env) 2 (by decide), cnt_toNat (env := env) 3 (by decide),
    cnt_toNat (env := env) 4 (by decide), cnt_toNat (env := env) 5 (by decide),
    cnt_toNat (env := env) 6 (by decide), cnt_toNat (env := env) 7 (by decide),
    cnt_toNat (env := env) 8 (by decide), UInt64.reduceToNat]

theorem unot {a b : UInt64} (h : ¬ a < b) : b.toNat ≤ a.toNat := by
  have := mt UInt64.lt_iff_toNat_lt.2 h; omega

/-! ## The order `walk` visits the items in -/

/-- The items `WiringC.walk` visits from level `v`, item `j` and next level `nxt` on: those of
variables `v` from `j`, then the levels below `v` that have an item, each in item order. -/
def visits (vars : UInt64 → UInt64) (nI : UInt64) (v j nxt : UInt64) : List UInt64 :=
  if h : j < nI then
    if vars j == v then j :: visits vars nI v (j + 1) nxt
    else visits vars nI v (j + 1) (nextLevel v (vars j) nxt)
  else if _hv : nxt < v then visits vars nI nxt 0 nxt else []
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 _hv)

theorem succ_toNat {j nI : UInt64} (h : j < nI) : (j + 1).toNat = j.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := nI.toNat_lt
  rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl

/-- What the pass over the items before `j` at level `v` has found: `nxt` is `v` or a level below
it, at least the variables of every earlier item below `v`. -/
def LevelInv (vars : UInt64 → UInt64) (v j nxt : UInt64) : Prop :=
  nxt.toNat ≤ v.toNat ∧ ∀ i : UInt64, i.toNat < j.toNat → (vars i).toNat < v.toNat →
    (vars i).toNat ≤ nxt.toNat ∧ nxt.toNat < v.toNat

theorem nextLevel_le (v x nxt : UInt64) (h : nxt.toNat ≤ v.toNat) :
    (nextLevel v x nxt).toNat ≤ v.toNat ∧ (nxt.toNat < v.toNat → nxt.toNat ≤ (nextLevel v x nxt).toNat ∧
      (nextLevel v x nxt).toNat < v.toNat) ∧
    (x.toNat < v.toNat → x.toNat ≤ (nextLevel v x nxt).toNat ∧ (nextLevel v x nxt).toNat < v.toNat) := by
  unfold nextLevel
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have h1 := UInt64.lt_iff_toNat_lt.1 hc.1
    rcases hc.2 with e | e
    · subst e; omega
    · have := UInt64.lt_iff_toNat_lt.1 e; omega
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_and, not_or] at hc
    refine ⟨h, fun h' => ⟨Nat.le_refl _, h'⟩, fun hx => ?_⟩
    obtain ⟨h1, h2⟩ := hc (UInt64.lt_iff_toNat_lt.2 hx)
    have h1' : nxt.toNat ≠ v.toNat := fun e => h1 (UInt64.toNat_inj.mp e)
    have := unot h2; omega

theorem levelInv_step (vars : UInt64 → UInt64) (v j nxt : UInt64) (hI : LevelInv vars v j nxt)
    (hj : (j + 1).toNat = j.toNat + 1) :
    LevelInv vars v (j + 1) (if vars j == v then nxt else nextLevel v (vars j) nxt) := by
  obtain ⟨h0, h1⟩ := hI
  have hn := nextLevel_le v (vars j) nxt h0
  split
  · rename_i hv
    have hvv : (vars j).toNat = v.toNat := by rw [beq_iff_eq] at hv; rw [hv]
    refine ⟨h0, fun i hi hiv => ?_⟩
    by_cases hij : i = j
    · subst hij; omega
    · have : i.toNat ≠ j.toNat := fun e => hij (UInt64.toNat_inj.mp e)
      exact h1 i (by omega) hiv
  · refine ⟨hn.1, fun i hi hiv => ?_⟩
    by_cases hij : i = j
    · subst hij; exact hn.2.2 hiv
    · have : i.toNat ≠ j.toNat := fun e => hij (UInt64.toNat_inj.mp e)
      obtain ⟨a, b⟩ := h1 i (by omega) hiv
      obtain ⟨c, d⟩ := hn.2.1 b
      exact ⟨by omega, d⟩

/-- Under the pass's invariant, `visits` holds the items of level `v` from `j` on and every item
below `v`. -/
theorem mem_visits (vars : UInt64 → UInt64) (nI v j nxt x : UInt64) (hI : LevelInv vars v j nxt) :
    x ∈ visits vars nI v j nxt ↔ x.toNat < nI.toNat ∧
      (((vars x).toNat = v.toNat ∧ j.toNat ≤ x.toNat) ∨ (vars x).toNat < v.toNat) := by
  induction v, j, nxt using visits.induct vars nI with
  | case1 v j nxt h hv ih =>
    have hs := succ_toNat h
    have hI' := levelInv_step vars v j nxt hI hs
    rw [ite_eq_left_of hv] at hI'
    rw [visits, dite_eq_left h, ite_eq_left_of hv, List.mem_cons, ih hI', hs]
    have hj := UInt64.lt_iff_toNat_lt.1 h
    have hvv : (vars j).toNat = v.toNat := by rw [beq_iff_eq] at hv; rw [hv]
    constructor
    · rintro (rfl | h2)
      · exact ⟨hj, Or.inl ⟨hvv, Nat.le_refl _⟩⟩
      · exact ⟨h2.1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = j
      · exact Or.inl hx
      · have : x.toNat ≠ j.toNat := fun e => hx (UInt64.toNat_inj.mp e)
        exact Or.inr ⟨h1, by omega⟩
  | case2 v j nxt h hv ih =>
    have hs := succ_toNat h
    have hI' := levelInv_step vars v j nxt hI hs
    rw [ite_eq_right_of_not hv] at hI'
    rw [visits, dite_eq_left h, ite_eq_right_of_not hv, ih hI', hs]
    have hvv : (vars j).toNat ≠ v.toNat := fun e => hv (by rw [beq_iff_eq]; exact UInt64.toNat_inj.mp e)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = j
      · subst hx; exact ⟨h1, by omega⟩
      · have : x.toNat ≠ j.toNat := fun e => hx (UInt64.toNat_inj.mp e)
        exact ⟨h1, by omega⟩
  | case3 v j nxt h hv ih =>
    have hI' : LevelInv vars nxt 0 nxt := ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
    rw [visits, dite_eq_right h, dite_eq_left hv, ih hI']
    have hj : nI.toNat ≤ j.toNat := unot h
    have hl := UInt64.lt_iff_toNat_lt.1 hv
    simp only [UInt64.toNat_zero, Nat.zero_le, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2 | h2⟩
      · omega
      · have := hI.2 x (by omega) h2; exact ⟨h1, by omega⟩
  | case4 v j nxt h hv =>
    rw [visits, dite_eq_right h, dite_eq_right hv]
    have hj : nI.toNat ≤ j.toNat := unot h
    have hl : v.toNat ≤ nxt.toNat := unot hv
    simp only [List.not_mem_nil, false_iff, not_and]
    intro h1 h2
    rcases h2 with h2 | h2
    · omega
    · have := hI.2 x (by omega) h2; omega

/-- Variables descending, index ascending within a level. -/
def VisitLt (vars : UInt64 → UInt64) (a b : UInt64) : Prop :=
  (vars b).toNat < (vars a).toNat ∨ ((vars b).toNat = (vars a).toNat ∧ a.toNat < b.toNat)

theorem visits_pairwise (vars : UInt64 → UInt64) (nI v j nxt : UInt64) (hI : LevelInv vars v j nxt) :
    (visits vars nI v j nxt).Pairwise (VisitLt vars) := by
  induction v, j, nxt using visits.induct vars nI with
  | case1 v j nxt h hv ih =>
    have hs := succ_toNat h
    have hI' := levelInv_step vars v j nxt hI hs
    rw [ite_eq_left_of hv] at hI'
    rw [visits, dite_eq_left h, ite_eq_left_of hv, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih hI'⟩
    rw [mem_visits vars nI v (j + 1) nxt x hI', hs] at hx
    have hvv : (vars j).toNat = v.toNat := by rw [beq_iff_eq] at hv; rw [hv]
    unfold VisitLt; omega
  | case2 v j nxt h hv ih =>
    have hI' := levelInv_step vars v j nxt hI (succ_toNat h)
    rw [ite_eq_right_of_not hv] at hI'
    rw [visits, dite_eq_left h, ite_eq_right_of_not hv]; exact ih hI'
  | case3 v j nxt h hv ih =>
    rw [visits, dite_eq_right h, dite_eq_left hv]; exact ih ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  | case4 v j nxt h hv => rw [visits, dite_eq_right h, dite_eq_right hv]; exact List.Pairwise.nil

theorem visits_length (vars : UInt64 → UInt64) (nI v j nxt : UInt64) (hI : LevelInv vars v j nxt) :
    (visits vars nI v j nxt).length ≤ nI.toNat := by
  have hnd : ((visits vars nI v j nxt).map UInt64.toNat).Nodup := by
    refine (visits_pairwise vars nI v j nxt hI).map _ (fun a b hab e => ?_)
    have := UInt64.toNat_inj.mp e; subst this; unfold VisitLt at hab; omega
  have hsub : (visits vars nI v j nxt).map UInt64.toNat ⊆ List.range nI.toNat := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr ((mem_visits vars nI v j nxt x hI).mp hx).1
  have := hnd.length_le_of_subset hsub
  simpa using this

/-! ## The largest level, and the index space's size -/

section levels

variable {H T : Type} [Ops H T]

theorem maxStep (v acc : UInt64) :
    acc.toNat ≤ (if (v != 255 && decide (v > acc)) = true then v else acc).toNat ∧
      (v ≠ 255 → v.toNat ≤ (if (v != 255 && decide (v > acc)) = true then v else acc).toNat) := by
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    have := UInt64.lt_iff_toNat_lt.1 hc.2; exact ⟨by omega, fun _ => Nat.le_refl _⟩
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
    exact ⟨Nat.le_refl _, fun hv => unot (hc hv)⟩

variable (c6 c7 c8 o6 o7 o8 o9 : UInt64)

theorem maxFrom_ge (nI j acc : UInt64) :
    acc.toNat ≤ (maxFrom H c6 c7 c8 o6 o7 o8 o9 nI j acc).toNat ∧
      ∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVarsAt H c6 c7 c8 o6 o7 o8 o9 k ≠ 255 →
        (itemVarsAt H c6 c7 c8 o6 o7 o8 o9 k).toNat ≤ (maxFrom H c6 c7 c8 o6 o7 o8 o9 nI j acc).toNat := by
  by_cases h : j < nI
  · rw [maxFrom, dite_eq_left h]; dsimp only
    obtain ⟨a1, a2⟩ := maxStep (itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j) acc
    generalize (if (itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j != 255 && decide (itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j > acc)) = true
      then itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j else acc) = A at a1 a2 ⊢
    obtain ⟨ih1, ih2⟩ := maxFrom_ge nI (j + 1) A
    have hs := succ_toNat h
    refine ⟨by omega, fun k hk1 hk2 hk3 => ?_⟩
    by_cases hkj : k = j
    · subst hkj; have := a2 hk3; omega
    · have : k.toNat ≠ j.toNat := fun e => hkj (UInt64.toNat_inj.mp e)
      exact ih2 k (by omega) hk2 hk3
  · rw [maxFrom, dite_eq_right h]
    refine ⟨Nat.le_refl _, fun k hk1 hk2 _ => ?_⟩
    have := unot h; omega
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

theorem maxFrom_le (nI j acc : UInt64) (B : Nat) (hacc : acc.toNat ≤ B)
    (hB : ∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVarsAt H c6 c7 c8 o6 o7 o8 o9 k ≠ 255 →
      (itemVarsAt H c6 c7 c8 o6 o7 o8 o9 k).toNat ≤ B) : (maxFrom H c6 c7 c8 o6 o7 o8 o9 nI j acc).toNat ≤ B := by
  by_cases h : j < nI
  · rw [maxFrom, dite_eq_left h]; dsimp only
    have hs := succ_toNat h
    apply maxFrom_le nI (j + 1) _ B
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        exact hB j (Nat.le_refl _) (UInt64.lt_iff_toNat_lt.1 h) hc.1
      · exact hacc
    · intro k hk1 hk2 hk3; exact hB k (by omega) hk2 hk3
  · rw [maxFrom, dite_eq_right h]; exact hacc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- The size the items from `j` on take: `2 ^ vars` per block. -/
def sizeRest (nI j : UInt64) : Nat :=
  ((List.range' j.toNat (nI.toNat - j.toNat)).map fun k =>
    if itemVars H (UInt64.ofNat k) = 255 then 0 else 2 ^ (itemVars H (UInt64.ofNat k)).toNat).sum

theorem sizeFrom_eq (nI j acc : UInt64)
    (h62 : ∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVars H k ≠ 255 →
      (itemVars H k).toNat ≤ 62)
    (hs : acc.toNat + sizeRest (H := H) nI j ≤ 2 ^ 63) :
    (sizeFrom H nI j acc).toNat = acc.toNat + sizeRest (H := H) nI j := by
  by_cases h : j < nI
  · rw [sizeFrom, dite_eq_left h]; dsimp only
    have hj := UInt64.lt_iff_toNat_lt.1 h
    have hsu := succ_toNat h
    have hrest : sizeRest (H := H) nI j =
        (if itemVars H j = 255 then 0 else 2 ^ (itemVars H j).toNat) + sizeRest (H := H) nI (j + 1) := by
      unfold sizeRest
      rw [hsu, show nI.toNat - j.toNat = (nI.toNat - (j.toNat + 1)) + 1 by omega, List.range'_succ,
        List.map_cons, List.sum_cons, UInt64.ofNat_toNat]
    rw [hrest] at hs
    have h62' : ∀ k : UInt64, (j + 1).toNat ≤ k.toNat → k.toNat < nI.toNat → itemVars H k ≠ 255 →
        (itemVars H k).toNat ≤ 62 := fun k hk1 hk2 hk3 => h62 k (by omega) hk2 hk3
    by_cases hv : itemVars H j = 255
    · rw [ite_eq_left_of (by simp [hv]), sizeFrom_eq nI (j + 1) acc h62' (by simp only [hv, ite_true] at hs; omega),
        hrest]
      simp [hv]
    · have hv62 := h62 j (Nat.le_refl _) hj hv
      have hp : (pow2 (itemVars H j)).toNat = 2 ^ (itemVars H j).toNat := pow2_toNat _ (by omega)
      simp only [hv, ite_false] at hs
      have hacc : acc ≠ 0xFFFFFFFFFFFFFFFF := fun e => by
        rw [e] at hs; simp only [UInt64.reduceToNat] at hs; omega
      have hpos : 0 < 2 ^ (itemVars H j).toNat := Nat.two_pow_pos _
      have hsum : (acc + pow2 (itemVars H j)).toNat = acc.toNat + 2 ^ (itemVars H j).toNat := by
        rw [u_add (by rw [hp]; omega), hp]
      have hp63 : (pow2 63).toNat = 2 ^ 63 := pow2_toNat 63 (by decide)
      have hnot : ¬ ((acc == 0xFFFFFFFFFFFFFFFF || decide (itemVars H j > 62) ||
          decide (acc + pow2 (itemVars H j) > pow2 63)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
        refine ⟨⟨hacc, ?_⟩, ?_⟩
        · intro h'; have := UInt64.lt_iff_toNat_lt.1 h'; simp only [UInt64.reduceToNat] at this; omega
        · intro h'; have := UInt64.lt_iff_toNat_lt.1 h'; rw [hsum, hp63] at this; omega
      rw [ite_eq_right_of_not (by simp [hv]), ite_eq_right_of_not hnot,
        sizeFrom_eq nI (j + 1) _ h62' (by rw [hsum]; omega), hsum, hrest]
      simp only [hv, ite_false]; omega
  · rw [sizeFrom, dite_eq_right h]
    have : sizeRest (H := H) nI j = 0 := by
      unfold sizeRest
      rw [show nI.toNat - j.toNat = 0 by have := mt UInt64.lt_iff_toNat_lt.2 h; omega]; rfl
    omega
termination_by (nI - j).toNat
decreasing_by all_goals exact sub_succ_lt h

end levels

/-! ## `walk` visits the plan -/

theorem filterMap_filter_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filter fun a => (f a).isSome).filterMap f = l.filterMap f
  | [] => rfl
  | a :: l => by
    cases h : f a <;> simp [List.filter_cons, h, filterMap_filter_isSome f l]

theorem plan_mergeSort (W : Wiring) (hnl : W.legacyFlat = false) :
    W.plan = W.items.mergeSort fun a b => decide (b.vars ≤ a.vars) := by
  unfold Wiring.plan; rw [hnl]; rfl

theorem items_vars_le (W : Wiring) (hok : W.ok) (hnl : W.legacyFlat = false) :
    ∀ it ∈ W.items, it.vars ≤ 62 := by
  rcases hok.2.2.2.2.2.2.2.2.2.2.2 with h | ⟨h1, -⟩
  · rw [hnl] at h; exact absurd h (by decide)
  intro it hit
  exact h1 it (by rw [plan_mergeSort W hnl]; exact (List.mergeSort_perm _ _).mem_iff.mpr hit)

theorem kindLt_asymm (a b : Kind) (h1 : Kind.Lt a b) (h2 : Kind.Lt b a) : False := by
  unfold Kind.Lt at h1 h2; omega

/-- The level `WiringC.evalAt` starts its walk at: the largest block variables. -/
def maxLevel (H : Type) {T : Type} [Ops H T] : UInt64 :=
  maxFrom H (cnt H 6) (cnt H 7) (cnt H 8) (oSt H) (oSz H) (oSl H) (oFr H) (nItems H) 0 0

section plan

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
  (hok : (decode env.w).ok) (hnl : (decode env.w).legacyFlat = false)
include hw hok hnl

theorem vars_of_some (k : UInt64) (hk : k.toNat < nItemsW (decode env.w)) (it : Item)
    (h : itemAt (decode env.w) k.toNat = some it) :
    (itemVars (Model env) k).toNat = it.vars ∧ it.vars ≤ 62 := by
  refine ⟨by rw [itemVars_toNat hw k hk, h], items_vars_le _ hok hnl it ?_⟩
  rw [items_eq, List.mem_filterMap]; exact ⟨k.toNat, List.mem_range.mpr hk, h⟩

omit hok hnl in
theorem vars_of_none (k : UInt64) (hk : k.toNat < nItemsW (decode env.w))
    (h : itemAt (decode env.w) k.toNat = none) : itemVars (Model env) k = 255 := by
  apply UInt64.toNat_inj.mp; rw [itemVars_toNat hw k hk, h]; rfl

/-- The items `walk` visits, in its order, are the plan. -/
theorem visits_plan :
    (visits (itemVars (Model env)) (nItems (Model env)) (maxLevel (Model env)) 0 (maxLevel (Model env))).filterMap
      (fun x => itemAt (decode env.w) x.toNat) = (decode env.w).plan := by
  have hN := nItems_toNat hw
  have hv1 := vars_of_some hw hok hnl
  have hv0 := vars_of_none (env := env) hw
  have hmax : ∀ k : UInt64, k.toNat < (nItems (Model env)).toNat → itemVars (Model env) k ≠ 255 →
      (itemVars (Model env) k).toNat ≤ (maxLevel (Model env)).toNat :=
    fun k hk hv => (maxFrom_ge (H := Model env) _ _ _ _ _ _ _ (nItems (Model env)) 0 0).2 k (Nat.zero_le _) hk hv
  have hmle : (maxLevel (Model env)).toNat ≤ 62 := maxFrom_le _ _ _ _ _ _ _ _ 0 0 62 (by decide) (by
    intro k _ hk hv
    show (itemVars (Model env) k).toNat ≤ 62
    rw [hN] at hk
    cases h : itemAt (decode env.w) k.toNat with
    | none => exact absurd (hv0 k hk h) hv
    | some it => have := hv1 k hk it h; omega)
  generalize decode env.w = W at hok hnl hN hv1 hv0 ⊢
  generalize maxLevel (Model env) = maxv at hmax hmle ⊢
  generalize nItems (Model env) = nI at hN hmax ⊢
  generalize itemVars (Model env) = vars at hv1 hv0 hmax ⊢
  have hI : LevelInv vars maxv 0 maxv := ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  -- membership of the visited indices
  have hmem : ∀ a : Nat, a ∈ (visits vars nI maxv 0 maxv).map UInt64.toNat ↔
      a ∈ (List.range (nItemsW W)).filter fun a => (itemAt W a).isSome := by
    intro a
    simp only [List.mem_map, List.mem_filter, List.mem_range, mem_visits vars nI maxv 0 maxv _ hI,
      UInt64.toNat_zero, Nat.zero_le, and_true]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      cases h : itemAt W x.toNat with
      | none =>
        have := hv0 x (by omega) h; rw [this] at hx2
        simp only [UInt64.reduceToNat] at hx2
        omega
      | some it => rfl
    · rintro ⟨ha, hs⟩
      have hx : (UInt64.ofNat a).toNat = a := u_ofNat (by have := nI.toNat_lt; omega)
      refine ⟨UInt64.ofNat a, ⟨by omega, ?_⟩, hx⟩
      obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hs
      rw [← hx] at hit
      obtain ⟨e1, e2⟩ := hv1 _ (by omega) it hit
      have hne : vars (UInt64.ofNat a) ≠ 255 := fun e => by rw [e] at e1; simp only [UInt64.reduceToNat] at e1; omega
      have := hmax (UInt64.ofNat a) (by omega) hne
      omega
  have hnd1 : ((visits vars nI maxv 0 maxv).map UInt64.toNat).Nodup := by
    refine (visits_pairwise vars nI maxv 0 maxv hI).map _ (fun a b hab e => ?_)
    have := UInt64.toNat_inj.mp e; subst this; unfold VisitLt at hab; omega
  have hnd2 : ((List.range (nItemsW W)).filter fun a => (itemAt W a).isSome).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
  have hperm2 : ((visits vars nI maxv 0 maxv).filterMap fun x => itemAt W x.toNat).Perm W.plan := by
    rw [plan_mergeSort W hnl]
    refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
    rw [items_eq, ← filterMap_filter_isSome (itemAt W) (List.range (nItemsW W)), show ((visits vars nI maxv 0 maxv).filterMap
      fun x => itemAt W x.toNat) = ((visits vars nI maxv 0 maxv).map UInt64.toNat).filterMap (itemAt W) by
        rw [List.filterMap_map]; rfl]
    exact hperm.filterMap _
  have hpw : ((visits vars nI maxv 0 maxv).filterMap fun x => itemAt W x.toNat).Pairwise
      (fun a b => b.vars < a.vars ∨ (b.vars = a.vars ∧ Kind.Lt a.kind b.kind)) := by
    rw [List.pairwise_filterMap]
    refine (visits_pairwise vars nI maxv 0 maxv hI).imp_of_mem (fun {a b} ha hb hab => ?_)
    intro A hA B hB
    rw [mem_visits vars nI maxv 0 maxv _ hI] at ha hb
    obtain ⟨ea, -⟩ := hv1 a (by omega) A (Option.mem_def.mp hA)
    obtain ⟨eb, -⟩ := hv1 b (by omega) B (Option.mem_def.mp hB)
    unfold VisitLt at hab
    rcases hab with h | ⟨h1, h2⟩
    · left; omega
    · right; exact ⟨by omega, itemAt_lt W _ _ A B (Option.mem_def.mp hA) (Option.mem_def.mp hB) h2⟩
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => ?_) hpw (plan_order W) hperm2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact (kindLt_asymm _ _ h1' h2').elim

end plan

/-! ## `muOf` is `Wiring.mu` -/

theorem sizeSum_eq_sum (l : List Item) : sizeSum l = (l.map fun it => 2 ^ it.vars).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp only [sizeSum, List.map_cons, List.sum_cons, ih]

theorem sizeSum_filterMap {α : Type} (f : α → Option Item) (l : List α) :
    sizeSum (l.filterMap f) = (l.map fun a => match f a with | some it => 2 ^ it.vars | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp only [List.filterMap_cons, h, sizeSum, List.map_cons, List.sum_cons, ih] <;> omega

theorem ceilLog2_le (n k : Nat) (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split
  · omega
  · have := (Nat.log2_lt (n := n - 1) (k := k) (by omega)).2 (by omega); omega

section mu

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w) (hok : (decode env.w).ok)
include hw hok

theorem sizeRest_eq (hnl : (decode env.w).legacyFlat = false) :
    sizeRest (H := Model env) (nItems (Model env)) 0 = sizeSum (decode env.w).plan := by
  have hperm : sizeSum (decode env.w).plan = sizeSum (decode env.w).items := by
    rw [sizeSum_eq_sum, sizeSum_eq_sum, plan_mergeSort _ hnl]
    exact ((List.mergeSort_perm _ _).map _).sum_nat
  rw [hperm, items_eq, sizeSum_filterMap]
  unfold sizeRest
  rw [nItems_toNat hw, UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range']
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have hx : (UInt64.ofNat k).toNat = k := u_ofNat (by rw [nItems_decode] at hk'; have := hw.2.2.1; omega)
  cases h : itemAt (decode env.w) k with
  | none =>
    rw [vars_of_none hw _ (by rw [hx]; exact hk') (by rw [hx]; exact h)]; rfl
  | some it =>
    obtain ⟨e1, e2⟩ := vars_of_some hw hok hnl _ (by rw [hx]; exact hk') it (by rw [hx]; exact h)
    have hne : itemVars (Model env) (UInt64.ofNat k) ≠ 255 := fun e => by
      rw [e] at e1; simp only [UInt64.reduceToNat] at e1; omega
    rw [ite_eq_right_of_not hne, e1]

/-- **`muOf` is the wiring's `μ`**, and it is below 64 (never the refusal value 255). -/
theorem muOf_eq : muOf (Model env) = UInt64.ofNat (decode env.w).mu ∧ (decode env.w).mu < 64 := by
  unfold muOf Wiring.mu
  rw [legacyFlat_eq hw]
  cases hnl : (decode env.w).legacyFlat
  · simp only [Bool.false_eq_true, ite_false]
    rcases hok.2.2.2.2.2.2.2.2.2.2.2 with h | ⟨h62, hS⟩
    · rw [hnl] at h; exact absurd h (by decide)
    have h62' : ∀ k : UInt64, (0 : UInt64).toNat ≤ k.toNat → k.toNat < (nItems (Model env)).toNat →
        itemVars (Model env) k ≠ 255 → (itemVars (Model env) k).toNat ≤ 62 := by
      intro k _ hk hv
      have hk' : k.toNat < nItemsW (decode env.w) := by rw [← nItems_toNat hw]; exact hk
      cases h : itemAt (decode env.w) k.toNat with
      | none => exact absurd (vars_of_none hw k hk' h) hv
      | some it => have := vars_of_some hw hok hnl k hk' it h; omega
    have hS' : (0 : UInt64).toNat + sizeRest (H := Model env) (nItems (Model env)) 0 ≤ 2 ^ 63 := by
      rw [sizeRest_eq hw hok hnl]; simpa using hS
    have hsz : (sizeFrom (Model env) (nItems (Model env)) 0 0).toNat = sizeSum (decode env.w).plan := by
      rw [sizeFrom_eq _ 0 0 h62' hS', sizeRest_eq hw hok hnl]; simp
    generalize sizeFrom (Model env) (nItems (Model env)) 0 0 = sz at hsz
    have hb : ceilLog2 (max (sizeSum (decode env.w).plan) 1) ≤ 63 :=
      ceilLog2_le _ _ (by have : 1 ≤ 2 ^ 63 := Nat.one_le_two_pow; omega)
    have hne : ¬ (sz == 0xFFFFFFFFFFFFFFFF) = true := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, hsz]; simp only [UInt64.reduceToNat]; omega
    rw [ite_eq_right_of_not hne]
    refine ⟨eq_ofNat ?_, by omega⟩
    rw [clog_toNat]
    congr 1
    by_cases h0 : sz.toNat = 0
    · have : sz = 0 := UInt64.toNat_inj.mp h0
      subst this
      simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat]; omega
    · have : (sz == 0) = false := by
        rw [Bool.eq_false_iff]; intro e; rw [beq_iff_eq] at e; subst e; exact h0 rfl
      rw [this]; simp only [Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]
    obtain ⟨e0, e1, -⟩ := decode_len env.w
    have h0 := cnt_lt hw 0 (by decide); have h1 := cnt_lt hw 1 (by decide)
    have c0 := cnt_toNat (env := env) 0 (by decide); have c1 := cnt_toNat (env := env) 1 (by decide)
    simp only [UInt64.reduceToNat] at c0 c1
    have hb : ceilLog2 ((decode env.w).equal.length + (decode env.w).fixed.length) ≤ 33 :=
      ceilLog2_le _ _ (by rw [e0, e1]; omega)
    refine ⟨eq_ofNat ?_, by omega⟩
    rw [clog_toNat, u_add (by rw [c0, c1]; omega), c0, c1, e0, e1]

end mu

end Dsig.Verifier.WiringCWords
