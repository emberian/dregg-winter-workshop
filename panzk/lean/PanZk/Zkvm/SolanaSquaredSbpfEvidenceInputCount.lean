-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputWalk

/-! Count logical cells by message key index and offset. A heap pointer by
itself need not distinguish two accounts. The first reference to a key
fixes the only physical input address at which its cell can be counted. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords len : Word}

def accountWords (mem : Heap) (cells : Word) :=
  let l := cellLengths mem cells
  11 + (max l.1.toNat l.2.toNat + 7) / 8

/-- The two length checks on every account from region 31. -/
def InputSizes (mem : Heap) (p : Word) : Prop :=
  ∀ a : Word, a.toNat < (keyCount mem (inputMsg mem p)).toNat →
    let l := cellLengths mem (cellsAtKey mem p a)
    l.1.toNat < 2^23 ∧ l.2.toNat ≤ l.1.toNat + 10240

theorem cellSpan_value {c : Word} (h : (cellLengths mem c).1.toNat < 2^23)
    (h' : (cellLengths mem c).2.toNat ≤ (cellLengths mem c).1.toNat + 10240) :
    (cellSpan mem c).toNat = accountWords mem c ∧ accountWords mem c ≤ 1050000 ∧
    11 + ((cellLengths mem c).1.toNat + 7) / 8 ≤ accountWords mem c ∧
    accountWords mem c ≤ 1291 + ((cellLengths mem c).1.toNat + 7) / 8 := by
  have ha := roundedWords_value (len := (cellLengths mem c).1) (by omega)
  have hb := roundedWords_value (len := (cellLengths mem c).2) (by omega)
  simp only [cellSpan, accountWords, BitVec.toNat_add, BitVec.toNat_ofNat]
  split <;> omega

theorem Segment.width_small (s : Segment) (h : s.size.toNat < 2^32) :
    s.width.toNat = s.size.toNat ∧ s.isTail = false := by
  constructor
  · rw [width, BitVec.toNat_and, show (0xffffffff#64).toNat = 2^32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  · have e : s.size >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
    rw [isTail, e]; rfl

theorem tailSegment_fields (small : len.toNat < 2^32) (end_ lastWords : Word) :
    (tailSegment end_ lastWords len).width.toNat = (len.toNat + 39) / 8 + 1 ∧
    (tailSegment end_ lastWords len).isTail = true := by
  have size : (tailSize len).toNat = (len.toNat + 39) / 8 + 1 := by
    simp only [tailSize, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  have small' : (tailSize len).toNat < 2^32 := by omega
  constructor
  · change ((tailSize len ^^^ 0x100000000#64) &&& 0xffffffff#64).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_xor, show (0xffffffff#64).toNat = 2^32-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt small',
      show (0x100000000#64).toNat = 2^32 by decide, Nat.mod_self, Nat.xor_zero, size]
  · change ((tailSize len ^^^ 0x100000000#64) >>> 32).getLsbD 0 = true
    have bit : (tailSize len).getLsbD 32 = false := by
      rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow small']
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    change ((tailSize len).getLsbD 32 ^^ true) = true
    rw [bit]; rfl

abbrev CellIndex := Word × Nat

def accountCell (mem : Heap) (p : Word) (c : CellIndex) :=
  mem (cellsAtKey mem p c.1 + BitVec.ofNat 64 c.2)

def differentAt (mem : Heap) (p : Word) (a : Word) : List CellIndex :=
  let cells := cellsAtKey mem p a
  ((List.range (accountWords mem cells)).filter fun j =>
    decide ((accountCell mem p (a,j)).2 ≠ (accountCell mem p (a,j)).1)).map (fun j => (a,j))

def differences (mem : Heap) (p : Word) : List CellIndex :=
  (List.range (keyCount mem (inputMsg mem p)).toNat).flatMap
    (fun i => differentAt mem p (BitVec.ofNat 64 i))

theorem mem_differences {a : Word} {j : Nat} (ha : a.toNat < (keyCount mem (inputMsg mem p)).toNat)
    (hj : j < accountWords mem (cellsAtKey mem p a))
    (diff : (accountCell mem p (a,j)).2 ≠ (accountCell mem p (a,j)).1) :
    (a,j) ∈ differences mem p := by
  refine List.mem_flatMap.mpr ⟨a.toNat, List.mem_range.mpr ha, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true diff⟩, rfl⟩

structure InputWrite (mem : Heap) (p : Word) (t : Touched) (c : CellIndex) : Prop where
  valid : c ∈ differences mem p
  place : (firstAtKey mem p c.1).toNat < (places mem p).toNat
  key : placeKey mem p (firstAtKey mem p c.1) = c.1
  address : t.addr.toNat = 4 * 2^32 +
    8 * (recordStart mem p (firstAtKey mem p c.1).toNat + c.2)
  values : accountCell mem p c = (t.before, t.after)

/-- No sorted list can count the same logical cell twice. -/
private theorem numbered {rows : List Touched}
    (order : rows.Pairwise fun a b => a.addr.toNat < b.addr.toNat)
    (writes : ∀ t ∈ rows, ∃ c, InputWrite mem p t c) :
    ∃ ids : List CellIndex, ids.Nodup ∧ ids.length = rows.length ∧ ids ⊆ differences mem p ∧
      ∀ c ∈ ids, ∃ t ∈ rows, InputWrite mem p t c := by
  induction rows with
  | nil => exact ⟨[], by simp, rfl, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨lt, ord⟩ := List.pairwise_cons.mp order
    obtain ⟨c, hc⟩ := writes t List.mem_cons_self
    obtain ⟨ids, nd, eq, incl, w⟩ := ih ord fun u hu => writes u (List.mem_cons_of_mem _ hu)
    have fresh : c ∉ ids := by
      intro h
      obtain ⟨u, hu, hw⟩ := w c h
      exact Nat.ne_of_lt (lt u hu) (hc.address.trans hw.address.symm)
    refine ⟨c :: ids, List.nodup_cons.mpr ⟨fresh, nd⟩, by simp [eq], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc.valid
      exact incl hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨t, List.mem_cons_self, hc⟩
      obtain ⟨u, hu, hw⟩ := w x hx
      exact ⟨u, List.mem_cons_of_mem _ hu, hw⟩

theorem Visit.write {s : Word} {t : Touched}
    (visit : Visit mem p base s t) (table : InputTable mem p base end_ lastWords len)
    (sizes : InputSizes mem p) (aligned : t.addr.toNat % 8 = 0)
    (changed : (segmentAt mem s).change t = true) :
    ∃ c, InputWrite mem p t c := by
  simp only [Segment.change, Bool.and_eq_true, decide_eq_true_eq] at changed
  obtain ⟨counts, diff⟩ := changed
  have new := visit.checked.after counts
  simp only [Segment.counts, Bool.and_eq_true, Bool.not_eq_true'] at counts
  obtain ⟨inside, nt⟩ := counts
  have raw : t.before = (mem ((segmentAt mem s).ptr + (segmentAt mem s).offset t)).1 := by
    simpa only [Segment.old, inside, ↓reduceIte] using visit.checked.before
  simp only [Segment.inside, Segment.here, Bool.and_eq_true, decide_eq_true_eq] at inside
  obtain ⟨bound, input, _⟩ := inside
  have addr := position_address input aligned
  have ge := (visit.inRange input).1
  cases visit.cursor with
  | head =>
    rw [table.head] at bound
    simp [Segment.width] at bound
  | tail =>
    rw [table.tail, (tailSegment_fields table.small end_ lastWords).2] at nt
    contradiction
  | @recAt k hk =>
    have kn : (BitVec.ofNat 64 k).toNat = k := by
      have := table.records.bound
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨row, _⟩ := table.records.rows k hk
    let a := placeKey mem p (BitVec.ofNat 64 k)
    let c := cellsAtKey mem p a
    let seg := segmentAt mem (recordPtr base k)
    let offset := seg.offset t
    have ha : a.toNat < (keyCount mem (inputMsg mem p)).toNat := row.index
    have fresh : firstAtKey mem p a = BitVec.ofNat 64 k := by
      have le : (firstAtKey mem p a).toNat ≤ (BitVec.ofNat 64 k).toNat := row.earlier
      by_cases lt : (firstAtKey mem p a).toNat < (BitVec.ofNat 64 k).toNat
      · rw [row.segment] at bound
        simp only [placeSegment, show (firstAtKey mem p (placeKey mem p (BitVec.ofNat 64 k))).toNat <
          (BitVec.ofNat 64 k).toNat from lt, ↓reduceIte, Segment.width, BitVec.zero_and] at bound
        exact absurd bound (Nat.not_lt_zero _)
      exact BitVec.eq_of_toNat_eq (by omega)
    have shape : seg = ⟨BitVec.ofNat 64 (recordStart mem p k),
        BitVec.ofNat 64 (recordStart mem p k) + roundedWords (cellLengths mem c).1 + 1292#64,
        cellSpan mem c, c⟩ := by
      rw [show seg = _ from row.segment, placeSegment]
      dsimp only
      rw [show firstAtKey mem p (placeKey mem p (BitVec.ofNat 64 k)) = _ from fresh]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rfl
    have ptr : seg.ptr = c := by rw [shape]
    have span : seg.width.toNat = accountWords mem c := by
      obtain ⟨sz, lim, _⟩ := cellSpan_value (sizes a ha).1 (sizes a ha).2
      have hsz : seg.size.toNat = accountWords mem c := by rw [shape]; exact sz
      exact (seg.width_small (by rw [hsz]; exact Nat.lt_of_le_of_lt lim (by decide))).1.trans hsz
    have loc : seg.start.toNat = recordStart mem p k := by
      have r := table.records.record (i := BitVec.ofNat 64 k) (by rwa [kn])
      dsimp only at r
      rw [kn] at r
      exact r.1
    have val : accountCell mem p (a,offset.toNat) = (t.before,t.after) := by
      change mem (c + BitVec.ofNat 64 offset.toNat) = _
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← ptr]
      exact Prod.ext raw.symm new.symm
    have diff' : (accountCell mem p (a,offset.toNat)).2 ≠ (accountCell mem p (a,offset.toNat)).1 := by
      rw [val]; exact Ne.symm diff
    refine ⟨(a,offset.toNat), mem_differences ha (by rw [← span]; exact bound) diff',
      ?_, ?_, ?_, val⟩
    · change (firstAtKey mem p a).toNat < _
      rwa [fresh, kn]
    · change placeKey mem p (firstAtKey mem p a) = a
      rw [fresh]
    · change t.addr.toNat = 4 * 2^32 + 8 * (recordStart mem p (firstAtKey mem p a).toNat + offset.toNat)
      have eq : offset.toNat = (wordPosition t).toNat - seg.start.toNat := by
        change (wordPosition t - seg.start).toNat = _
        rw [BitVec.toNat_sub]
        have := (wordPosition t).isLt
        change seg.start.toNat ≤ _ at ge
        omega
      rw [fresh, kn, eq, ← loc]
      change seg.start.toNat ≤ _ at ge
      omega

/-- At most one count per logical cell, and equal counts cover every differing
cell, including those of keys absent from the instruction. -/
theorem Visits.count {rows : List Touched} {k : Nat} (v : Visits mem p base rows k)
    (table : InputTable mem p base end_ lastWords len) (sizes : InputSizes mem p)
    (order : rows.Pairwise fun a b => a.addr.toNat < b.addr.toNat)
    (aligned : ∀ t ∈ rows, t.addr.toNat % 8 = 0) :
    k ≤ rows.length ∧ k ≤ (differences mem p).length ∧
    ((differences mem p).length ≤ k →
      ∀ c ∈ differences mem p, ∃ t ∈ rows, InputWrite mem p t c) := by
  obtain ⟨writes, sub, size, seen⟩ := v.changed
  obtain ⟨ids, nd, len, incl, cert⟩ := numbered (mem := mem) (p := p) (order.sublist sub)
    (fun t ht => by
      obtain ⟨_, visit, counted⟩ := seen t ht
      exact visit.write table sizes (aligned t (sub.subset ht)) counted)
  have le := nd.length_le_of_subset incl
  refine ⟨by rw [← size]; exact sub.length_le, by omega, fun eq c hc => ?_⟩
  obtain ⟨t, ht, hw⟩ := cert c (full_coverage nd incl (by omega) hc)
  exact ⟨t, sub.subset ht, hw⟩

#assert_std_axioms cellSpan_value Visit.write Visits.count

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
