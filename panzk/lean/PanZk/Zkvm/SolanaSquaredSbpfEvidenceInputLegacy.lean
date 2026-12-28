-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCoverage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailSpec

/-! A word view of the aligned legacy input. Positions here denote physical
record locations, including the one-word records of repeated references.
The bounds on the last word are byte bounds, even for an unaligned end. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords len dataAt : Word} {key : Dg}

/-- The old-column padding checks. Neither the post-state nor the live bytes
of the pre-state are constrained here. -/
def InputPadding (mem : Heap) (p : Word) : Prop :=
  ∀ a : Word, a.toNat < (keyCount mem (inputMsg mem p)).toNat →
    let c := cellsAtKey mem p a
    let l := (cellLengths mem c).1
    ∀ j, 11 + l.toNat / 8 ≤ j → j < accountWords mem c →
      let raw := (mem (c + BitVec.ofNat 64 j)).1
      if j < 11 + (l.toNat + 7) / 8 then raw &&& ~~~(byteShlSpec 1#64 l - 1#64) = 0#64
      else raw = 0#64

def legacyDataWord (mem : Heap) (c : Word) (j : Nat) : Word :=
  let l := (cellLengths mem c).1
  let raw := (mem (c + BitVec.ofNat 64 j)).1
  if j < 11 + l.toNat / 8 then raw
  else if j < 11 + (l.toNat + 7) / 8 then raw &&& (byteShlSpec 1#64 l - 1#64)
  else 0#64

def legacyRecordWord (mem : Heap) (p i : Word) (j : Nat) : Word :=
  let a := placeKey mem p i
  let first := firstAtKey mem p a
  if first.toNat < i.toNat then first
  else if j + 1 = recordWords mem p i then 0xffffffffffffffff#64
  else legacyDataWord mem (cellsAtKey mem p a) j

/-- The data length, followed by the instruction bytes concatenated with
the four words of the program key. -/
def legacyTailWord (mem : Heap) (p dataAt len : Word) (key : Dg) (j : Nat) : Word :=
  if j = 0 then len else tailWord mem (inputMsg mem p) dataAt len key (BitVec.ofNat 64 (j-1))

inductive LegacyWord (mem : Heap) (p dataAt len : Word) (key : Dg) : Nat → Word → Prop where
  | head : LegacyWord mem p dataAt len key 0 (places mem p)
  | record (k j : Nat) (hk : k < (places mem p).toNat)
      (hj : j < recordWords mem p (BitVec.ofNat 64 k)) :
      LegacyWord mem p dataAt len key (recordStart mem p k + j)
        (legacyRecordWord mem p (BitVec.ofNat 64 k) j)
  | tail (j : Nat) (hj : 8 * j < len.toNat + 40) :
      LegacyWord mem p dataAt len key (recordStart mem p (places mem p).toNat + j)
        (legacyTailWord mem p dataAt len key j)

private theorem masked {x m : Word} (h : x &&& ~~~m = 0#64) : x = x &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have v := congrArg (fun w : Word => w.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_zero] at v
  rw [BitVec.getLsbD_and]
  cases hx : x.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

theorem InputPadding.old (pad : InputPadding mem p) {a : Word}
    (ha : a.toNat < (keyCount mem (inputMsg mem p)).toNat)
    {j : Nat} (hj : j < accountWords mem (cellsAtKey mem p a)) :
    (mem (cellsAtKey mem p a + BitVec.ofNat 64 j)).1 =
      legacyDataWord mem (cellsAtKey mem p a) j := by
  unfold legacyDataWord
  dsimp only
  split
  · rfl
  · rename_i ge
    have ok := pad a ha j (Nat.le_of_not_lt ge) hj
    dsimp only at ok
    split at ok
    · rename_i lt
      rw [ite_eq_left lt]
      exact masked ok
    · rename_i nlt
      rw [ite_eq_right nlt]
      exact ok

/-- A record's logical cell has this old word even when the machine never
touched it. The last physical word (rent) lies beyond the logical span. -/
theorem InputPadding.cell {i : Word} (pad : InputPadding mem p) (sizes : InputSizes mem p)
    (layout : RecordLayout mem p base end_) (hi : i.toNat < (places mem p).toNat)
    (fresh : firstAtKey mem p (placeKey mem p i) = i)
    (j : Nat) (hj : j < accountWords mem (cellsAtKey mem p (placeKey mem p i))) :
    LegacyWord mem p dataAt len key (recordStart mem p i.toNat + j)
      (accountCell mem p (placeKey mem p i, j)).1 := by
  have row := (layout.rows i.toNat hi).1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at row
  have ok := sizes _ row.index
  have upper := (cellSpan_value ok.1 ok.2).2.2.2
  have lt : j+1 < recordWords mem p i := by
    simp only [recordWords, fresh, Nat.lt_irrefl, ↓reduceIte]
    omega
  have word := LegacyWord.record (mem := mem) (p := p) (dataAt := dataAt)
    (len := len) (key := key) i.toNat j hi (by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact Nat.lt_of_succ_lt lt)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, legacyRecordWord, fresh,
    Nat.lt_irrefl, Nat.ne_of_lt lt, ↓reduceIte] at word
  rw [accountCell, pad.old row.index hj]
  exact word

private theorem offset_nat {s : Segment} {t : Touched} (h : s.start.toNat ≤ (wordPosition t).toNat) :
    (wordPosition t).toNat = s.start.toNat + (s.offset t).toNat := by
  rw [Segment.offset, BitVec.toNat_sub]
  have := (wordPosition t).isLt
  omega

private theorem record_old {i start : Word} {t : Touched}
    (sizes : InputSizes mem p) (pad : InputPadding mem p)
    (ha : (placeKey mem p i).toNat < (keyCount mem (inputMsg mem p)).toNat)
    (s : Segment) (shape : s = placeSegment mem p i start)
    (here : s.here t = true) (j : Nat) (off : (s.offset t).toNat = j)
    (endAt : (wordPosition t + 1#64 = s.stop) ↔ j + 1 = recordWords mem p i)
    (old : t.before = s.old mem t) :
    t.before = legacyRecordWord mem p i j := by
  simp only [old, Segment.old, Segment.inside, here, off, Bool.and_true, decide_eq_true_eq,
    legacyRecordWord, ↓reduceIte]
  split
  · rename_i inCell
    have e := sizes _ ha
    obtain ⟨sz, lim, _, upper⟩ := cellSpan_value e.1 e.2
    unfold placeSegment at shape
    dsimp only at shape
    split at shape
    · rw [shape] at inCell
      simp [Segment.width] at inCell
    · rename_i fresh
      rw [ite_eq_right fresh]
      have small : s.size.toNat = accountWords mem (cellsAtKey mem p (placeKey mem p i)) := by rw [shape]; exact sz
      have eq := (s.width_small (by rw [small]; exact Nat.lt_of_le_of_lt lim (by decide))).1.trans small
      have lt := Nat.lt_of_lt_of_eq inCell eq
      have notLast : j + 1 ≠ recordWords mem p i := by
        simp only [recordWords, fresh, ↓reduceIte]
        omega
      rw [ite_eq_right notLast, show s.offset t = BitVec.ofNat 64 j by
        rw [← off, BitVec.ofNat_toNat, BitVec.setWidth_eq], shape]
      exact pad.old ha lt
  · rename_i outside
    unfold placeSegment at shape
    dsimp only at shape
    split at shape
    · rename_i dup
      rw [ite_eq_left dup, shape]
      simp [Segment.width]
    · rename_i fresh
      have e := sizes _ ha
      obtain ⟨sz, lim, lower, _⟩ := cellSpan_value e.1 e.2
      have small : s.size.toNat = accountWords mem (cellsAtKey mem p (placeKey mem p i)) := by rw [shape]; exact sz
      have eq := (s.width_small (by rw [small]; exact Nat.lt_of_le_of_lt lim (by decide))).1.trans small
      have nz : s.width ≠ 0#64 := by
        intro h
        rw [h] at eq
        change 0 = _ at eq
        omega
      simp only [nz, fresh, endAt, ↓reduceIte, legacyDataWord, Nat.not_lt.mpr
        (show 11 + ((cellLengths mem (cellsAtKey mem p (placeKey mem p i))).1.toNat + 7) / 8 ≤ j by omega),
        Nat.not_lt.mpr (show 11 + (cellLengths mem (cellsAtKey mem p (placeKey mem p i))).1.toNat / 8 ≤ j by omega)]

structure TailChecked (mem : Heap) (p lastWords dataAt len : Word) (key : Dg) : Prop where
  length : (mem lastWords).1 = len
  checked : ∃ ret, TailOk mem 0#64 (inputMsg mem p) ([lastWords+1#64,dataAt,len] ++ key.words) ret

theorem TailChecked.word (h : TailChecked mem p lastWords dataAt len key) (small : len.toNat < 2^32)
    (j : Nat) (hj : 8*j < len.toNat + 40) :
    (mem (lastWords + BitVec.ofNat 64 j)).1 = legacyTailWord mem p dataAt len key j := by
  cases j with
  | zero => simpa [legacyTailWord] using h.length
  | succ i =>
    obtain ⟨ret, ht⟩ := h.checked
    have eq : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w : (mem (lastWords + 1#64 + BitVec.ofNat 64 i)).1 =
        tailWord mem (inputMsg mem p) dataAt len key (BitVec.ofNat 64 i) :=
      ht.2 small _ (Nat.zero_le _) (show 8*(BitVec.ofNat 64 i).toNat < len.toNat + 32 by omega)
    rw [show i+1 = 1+i by omega, BitVec.ofNat_add, ← BitVec.add_assoc, Nat.add_comm 1 i]
    exact w

/-- An input lookup can read only a count, a record word or a length/data/key
word. The checked segment pointer disappears from the result. -/
theorem Visit.legacy {s : Word} {t : Touched} (visit : Visit mem p base s t)
    (table : InputTable mem p base end_ lastWords len)
    (sizes : InputSizes mem p) (pad : InputPadding mem p)
    (tr : TailChecked mem p lastWords dataAt len key)
    (inp : isInputWord t = true)
    (bound : 8 * (wordPosition t).toNat < 8 * end_.toNat + len.toNat + 40) :
    LegacyWord mem p dataAt len key (wordPosition t).toNat t.before := by
  obtain ⟨lo, hi⟩ := visit.inRange inp
  have here : (segmentAt mem s).here t = true := by simp [Segment.here, inp, hi]
  have off := offset_nat (s := segmentAt mem s) (t := t) lo
  have old := visit.checked.before
  cases visit.cursor with
  | head =>
    rw [table.head] at hi old
    change (wordPosition t).toNat < 1 at hi
    have z : (wordPosition t).toNat = 0 := by omega
    have e : t.before = places mem p := by
      simpa [Segment.old, Segment.inside, Segment.here, Segment.width, inp, z] using old
    rw [z, e]
    exact .head
  | @recAt k hk =>
    obtain ⟨row, _⟩ := table.records.rows k hk
    have kn : (BitVec.ofNat 64 k).toNat = k := by
      have := table.records.bound
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have r := table.records.record (i := BitVec.ofNat 64 k) (by rwa [kn])
    dsimp only at r
    rw [kn, recordStart] at r
    let g := segmentAt mem (recordPtr base k)
    let j := (g.offset t).toNat
    have pos : (wordPosition t).toNat = recordStart mem p k + j := by rw [off, r.1]
    have lt : j < recordWords mem p (BitVec.ofNat 64 k) := by omega
    have last : wordPosition t + 1#64 = g.stop ↔ j + 1 = recordWords mem p (BitVec.ofNat 64 k) := by
      rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold g
      omega
    have e := record_old sizes pad row.index g row.segment here j rfl last old
    rw [pos, e]
    exact .record k j hk lt
  | tail =>
    rw [table.tail] at old off here
    let g := tailSegment end_ lastWords len
    let j := (g.offset t).toNat
    change (wordPosition t).toNat = end_.toNat + j at off
    have hj : 8*j < len.toNat + 40 := by omega
    have inside : g.inside t = true := by
      unfold Segment.inside
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, here⟩
      change j < (tailSegment end_ lastWords len).width.toNat
      rw [(tailSegment_fields table.small end_ lastWords).1]
      omega
    have eq : g.offset t = BitVec.ofNat 64 j := by
      unfold j
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change t.before = g.old mem t at old
    rw [Segment.old, ite_eq_left inside, eq] at old
    have e := old.trans (tr.word table.small j hj)
    rw [off, table.records.endAt, e]
    exact .tail j hj

theorem InputCoverage.before {machine ret n dict : Word} {sponge : SpongeRel}
    {H : Comp} {Q : Asked}
    (cov : InputCoverage mem p base (dictRowsFrom mem dict 0 n.toNat))
    (table : InputTable mem p base end_ lastWords len)
    (sizes : InputSizes mem p) (pad : InputPadding mem p)
    (tr : TailChecked mem p lastWords dataAt len key)
    (run : SparseLifted mem sponge machine ret) (hs : IsComp H Q sponge)
    (hd : dict = machine + (mem (machine + 9#64)).2) (hn : n = (mem (machine + 9#64)).1)
    (inputLen : (mem (machine + 20#64)).2 = (end_ <<< 3) + (len + 40#64))
    (t : Touched) (ht : t ∈ dictRowsFrom mem dict 0 n.toNat) :
    if isInputWord t then LegacyWord mem p dataAt len key (wordPosition t).toNat t.before
    else t.before = 0#64 := by
  obtain ⟨s, v⟩ := cov.visits.all t ht
  split
  · rename_i inp
    apply v.legacy table sizes pad tr inp
    have addr := position_address inp (dictRows_aligned mem dict 0 n.toNat t ht)
    have lt := (run.rows hs hd hn).2 t ht (by omega)
    rw [inputLen, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat] at lt
    have small := table.small
    have fits := table.records.fits
    have b := table.records.bound
    omega
  · rename_i other
    simpa [Segment.old, Segment.inside, Segment.here, other] using v.checked.before

#assert_std_axioms InputPadding.old InputPadding.cell TailChecked.word Visit.legacy InputCoverage.before

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
