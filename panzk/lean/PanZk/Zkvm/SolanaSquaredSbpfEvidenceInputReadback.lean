-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCoverage

/-! A fresh record's entire logical span can be read back. When a cell is
present, its address identifies the checked segment even for an unchanged
value. Absence forces equality by the two counts. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords len i : Word} {rows : List Touched}

private theorem monotone (mem : Heap) (p : Word) {k m : Nat} (le : k ≤ m) :
    recordStart mem p k ≤ recordStart mem p m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [recordStart]; omega

private theorem Visit.at_record {s : Word} {t : Touched} {k : Nat}
    (v : Visit mem p base s t) (table : InputTable mem p base end_ lastWords len)
    (inp : isInputWord t = true) (lo : recordStart mem p k ≤ (wordPosition t).toNat)
    (hi : (wordPosition t).toNat < recordStart mem p (k+1))
    (bound : k < (places mem p).toNat) : s = recordPtr base k := by
  obtain ⟨a,b⟩ := v.inRange inp
  cases v.cursor with
  | head =>
    rw [table.head] at b
    change (wordPosition t).toNat < 1 at b
    have one := monotone mem p (Nat.zero_le k)
    rw [recordStart] at one
    omega
  | tail =>
    rw [table.tail] at a
    change end_.toNat ≤ _ at a
    rw [table.records.endAt] at a
    have := monotone mem p (show k+1 ≤ _ from bound)
    omega
  | @recAt m less =>
    have mn : (w64 m).toNat = m := w64_toNat (by have := table.records.bound; omega)
    have r := table.records.record (i := w64 m) (by rwa [mn])
    dsimp only at r
    rw [mn] at r
    rw [r.1] at a
    rw [r.2.1] at b
    by_cases lt : m < k
    · have := monotone mem p (show m+1 ≤ k from lt)
      omega
    by_cases gt : k < m
    · have := monotone mem p (show k+1 ≤ m from gt)
      omega
    rw [show m = k by omega]

theorem InputCoverage.cell (cov : InputCoverage mem p base rows)
    (table : InputTable mem p base end_ lastWords len) (sizes : InputSizes mem p)
    (hi : i.toNat < (places mem p).toNat)
    (fresh : firstAtKey mem p (placeKey mem p i) = i)
    (j : Nat) (hj : j < accountWords mem (cellsAtKey mem p (placeKey mem p i))) :
    let addr := 4 * 2^32 + 8 * (recordStart mem p i.toNat + j)
    let cell := accountCell mem p (placeKey mem p i, j)
    (∀ t ∈ rows, t.addr.toNat = addr → cell = (t.before, t.after)) ∧
    ((∀ t ∈ rows, t.addr.toNat ≠ addr) → cell.2 = cell.1) := by
  obtain ⟨row, size⟩ := table.records.rows i.toNat hi
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at row
  let c := cellsAtKey mem p (placeKey mem p i)
  obtain ⟨sz, lim, _, upper⟩ := cellSpan_value (sizes _ row.index).1 (sizes _ row.index).2
  have r := table.records.record hi
  dsimp only at r
  have lt : recordStart mem p i.toNat + j < recordStart mem p (i.toNat+1) := by
    rw [recordStart, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [recordWords, fresh, Nat.lt_irrefl, ↓reduceIte]
    omega
  dsimp only
  constructor
  · intro t ht addr
    have top : recordStart mem p (i.toNat+1) < 2^29 := by rw [← r.2.1]; exact r.2.2.2
    have inp : isInputWord t = true := by
      rw [isInputWord, decide_eq_true_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, addr]
      omega
    have pos : (wordPosition t).toNat = recordStart mem p i.toNat + j := by
      rw [position_value, addr]
      omega
    obtain ⟨s, visit⟩ := cov.visits.all t ht
    have which := visit.at_record table inp (by rw [pos]; omega) (by rw [pos]; exact lt) hi
    subst s
    let g := segmentAt mem (recordPtr base i.toNat)
    have fields : g.size = cellSpan mem c ∧ g.ptr = c := by
      unfold g
      rw [row.segment]
      simp only [placeSegment, fresh, Nat.lt_irrefl, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    have span : g.size.toNat = accountWords mem c := by rw [fields.1]; exact sz
    obtain ⟨width, nt⟩ := g.width_small (by rw [span]; exact Nat.lt_of_le_of_lt lim (by decide))
    have off : g.offset t = w64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [Segment.offset, BitVec.toNat_sub, pos, show g.start.toNat = _ from r.1, w64_toNat (by omega)]
      omega
    have inside : g.inside t = true := by
      have stop : g.stop.toNat = recordStart mem p (i.toNat+1) := r.2.1
      have fit : j < 2^64 := by omega
      simp only [Segment.inside, Segment.here, inp, off, w64_toNat fit, width, span, stop,
        pos, lt, show j < accountWords mem c from hj, decide_true, Bool.and_self]
    have checked : CheckedWord mem g t := visit.checked
    have count : g.counts t = true := by simp [Segment.counts, inside, nt]
    have old := checked.before
    rw [Segment.old, ite_eq_left inside] at old
    have val : mem (g.ptr + g.offset t) = (t.before, t.after) :=
      Prod.ext old.symm (checked.after count).symm
    rw [fields.2, off] at val
    exact val
  · intro miss
    apply Classical.byContradiction
    intro ne
    obtain ⟨t, ht, written⟩ := cov.covers _ (mem_differences row.index hj ne)
    have atWord := written.address
    dsimp only at atWord
    rw [fresh] at atWord
    exact miss t ht atWord

/-- Account references are logical indices. Even if advice aliases two
heap pointers, a guest address cannot witness two distinct logical changes. -/
theorem InputWrite.unique {t u : Touched} {c d : CellIndex}
    (a : InputWrite mem p t c) (b : InputWrite mem p u d)
    (sizes : InputSizes mem p) (eq : t.addr.toNat = u.addr.toNat) : c = d := by
  have stop {x : CellIndex} {r : Touched} (w : InputWrite mem p r x) :
      recordStart mem p (firstAtKey mem p x.1).toNat + x.2 <
      recordStart mem p ((firstAtKey mem p x.1).toNat+1) := by
    obtain ⟨i, ib, wi⟩ := List.mem_flatMap.mp w.valid
    obtain ⟨j, jb, rfl⟩ := List.mem_map.mp wi
    have bi := List.mem_range.mp ib
    have small : (BitVec.ofNat 64 i).toNat < (keyCount mem (inputMsg mem p)).toNat := by
      have := (keyCount mem (inputMsg mem p)).isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact bi
    have lim := (cellSpan_value (sizes _ small).1 (sizes _ small).2).2.2.2
    have lt := List.mem_range.mp (List.mem_filter.mp jb).1
    rw [recordStart, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [recordWords, w.key, Nat.lt_irrefl, ↓reduceIte]
    omega
  have x := stop a
  have y := stop b
  rw [a.address, b.address] at eq
  have first : firstAtKey mem p c.1 = firstAtKey mem p d.1 := by
    apply BitVec.eq_of_toNat_eq
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro gt
      have := monotone mem p (show (firstAtKey mem p d.1).toNat+1 ≤ (firstAtKey mem p c.1).toNat from gt)
      omega
    · apply Nat.le_of_not_gt
      intro gt
      have := monotone mem p (show (firstAtKey mem p c.1).toNat+1 ≤ (firstAtKey mem p d.1).toNat from gt)
      omega
  rw [first] at eq
  exact Prod.ext (a.key.symm.trans ((congrArg (placeKey mem p) first).trans b.key)) (by omega)

#assert_std_axioms InputCoverage.cell InputWrite.unique

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
