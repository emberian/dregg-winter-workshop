-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputLayout
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTouches

/-! A strictly ordered dictionary cannot go backwards after a segment skip.
Every input row therefore lies inside the interval used by its comparison. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords len : Word}

def tailSize (len : Word) := ((len + 39#64) >>> 3) + 1#64
def tailSegment (end_ lastWords len : Word) : Segment :=
  ⟨end_, 0x20000000#64, tailSize len ^^^ 0x100000000#64, lastWords⟩

/-- Precisely the count segment, the result of position and the tail segment
that runOne checks. The count word is also the zero-account case. -/
structure InputTable (mem : Heap) (p base end_ lastWords len : Word) : Prop where
  records : RecordLayout mem p base end_
  head : segmentAt mem base = ⟨0#64, 1#64, 0#64, places mem p⟩
  tail : segmentAt mem (recordPtr base (places mem p).toNat) = tailSegment end_ lastWords len
  small : len.toNat < 2^32

/-- The next interval is never chosen by advice. It is two cells further. -/
inductive Cursor (mem : Heap) (p base : Word) : Word → Prop
  | head : Cursor mem p base base
  | recAt {k : Nat} : k < (places mem p).toNat → Cursor mem p base (recordPtr base k)
  | tail : Cursor mem p base (recordPtr base (places mem p).toNat)

theorem position_value (t : Touched) :
    (wordPosition t).toNat = t.addr.toNat % 2^32 / 8 := by
  rw [wordPosition, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
    show (0xffffffff#64).toNat = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem position_address {t : Touched} (inp : isInputWord t = true) (aligned : t.addr.toNat % 8 = 0) :
    t.addr.toNat = 4 * 2^32 + 8 * (wordPosition t).toNat := by
  have eq := of_decide_eq_true (show decide (t.addr >>> 32 = 4#64) = true from inp)
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h
  rw [position_value]
  omega

theorem dictRows_aligned (mem : Heap) (dict : Word) (i m : Nat) :
    ∀ t ∈ dictRowsFrom mem dict i m, t.addr.toNat % 8 = 0 := by
  induction m generalizing i with
  | zero => simp [dictRowsFrom]
  | succ m ih =>
    intro t ht
    rw [dictRowsFrom] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · change (SbpfWordSem.alignW (mem (dict + (BitVec.ofNat 64 i <<< 1))).1).toNat % 8 = 0
      rw [SbpfWordSem.alignW_toNat]
      omega
    exact ih _ _ ht

private theorem InputTable.advance (table : InputTable mem p base end_ lastWords len)
    {s : Word} (current : Cursor mem p base s)
    (lt : (segmentAt mem s).stop.toNat < 2^29) :
    Cursor mem p base (s + 2#64) ∧
      (segmentAt mem (s + 2#64)).start.toNat = (segmentAt mem s).stop.toNat := by
  have atIndex : ∀ k, k ≤ (places mem p).toNat →
      Cursor mem p base (recordPtr base k) ∧
      (segmentAt mem (recordPtr base k)).start.toNat = recordStart mem p k := by
    intro k le
    rcases Nat.eq_or_lt_of_le le with rfl | lt'
    · exact ⟨.tail, by rw [table.tail]; exact table.records.endAt⟩
    obtain ⟨row, size⟩ := table.records.rows k lt'
    have b := table.records.bound
    refine ⟨.recAt lt', ?_⟩
    rw [row.segment, placeSegment]
    dsimp only
    split <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases current with
  | head =>
    rw [table.head]
    exact atIndex 0 (Nat.zero_le _)
  | @recAt k hk =>
    have v : recordPtr base (k+1) = recordPtr base k + 2#64 := by
      unfold recordPtr
      rw [show 2*(k+1)+2 = 2*k+2+2 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← v]
    obtain ⟨c, eq⟩ := atIndex (k+1) hk
    have kn : (BitVec.ofNat 64 k).toNat = k := by
      have := table.records.bound
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have r := table.records.record (i := BitVec.ofNat 64 k) (by rwa [kn])
    dsimp only at r
    rw [kn] at r
    exact ⟨c, eq.trans r.2.1.symm⟩
  | tail =>
    rw [table.tail] at lt
    exact False.elim ((by decide : ¬ (0x20000000#64).toNat < 2^29) lt)

structure Visit (mem : Heap) (p base s : Word) (t : Touched) : Prop where
  cursor : Cursor mem p base s
  checked : CheckedWord mem (segmentAt mem s) t
  inRange : isInputWord t = true →
    (segmentAt mem s).start.toNat ≤ (wordPosition t).toNat ∧
    (wordPosition t).toNat < (segmentAt mem s).stop.toNat

/-- The count is the length of a sublist of the ordered rows. Each row in
the sublist has a concrete checked account segment and changed cell. -/
structure Visits (mem : Heap) (p base : Word) (rows : List Touched) (k : Nat) : Prop where
  all : ∀ t ∈ rows, ∃ s, Visit mem p base s t
  changed : ∃ writes : List Touched, writes.Sublist rows ∧ writes.length = k ∧
    ∀ t ∈ writes, ∃ s, Visit mem p base s t ∧ (segmentAt mem s).change t = true

theorem TouchWalk.visits {s : Word} {rows : List Touched} {k : Nat}
    (walk : TouchWalk mem s rows k) (table : InputTable mem p base end_ lastWords len)
    (cur : Cursor mem p base s)
    (ordered : rows.Pairwise fun a b => a.addr.toNat < b.addr.toNat)
    (align : ∀ t ∈ rows, t.addr.toNat % 8 = 0)
    (low : ∀ t ∈ rows, isInputWord t = true →
      (segmentAt mem s).start.toNat ≤ (wordPosition t).toNat) :
    Visits mem p base rows k := by
  induction walk with
  | nil => exact ⟨by simp, [], .slnil, rfl, by simp⟩
  | @skip s t ts k skip _ ih =>
    simp only [Segment.skip, Bool.and_eq_true, decide_eq_true_eq] at skip
    obtain ⟨next, eq⟩ := table.advance cur (by have h := position_value t; omega)
    refine ih next ordered align ?_
    intro u hu inp
    rw [eq]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact skip.2
    have a := position_address skip.1 (align t List.mem_cons_self)
    have b := position_address inp (align u (List.mem_cons_of_mem _ hu))
    have lt := (List.pairwise_cons.mp ordered).1 u hu
    omega
  | @read s t ts k check _ ih =>
    have v : Visit mem p base s t := by
      refine ⟨cur, check, fun inp => ⟨low t List.mem_cons_self inp, ?_⟩⟩
      have miss := check.stay
      simpa [Segment.skip, inp] using miss
    obtain ⟨all, writes, sub, count, changed⟩ := ih cur (List.pairwise_cons.mp ordered).2
      (fun u hu => align u (List.mem_cons_of_mem _ hu))
      (fun u hu => low u (List.mem_cons_of_mem _ hu))
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨s, v⟩
      exact all u hu
    cases e : (segmentAt mem s).change t with
    | false => exact ⟨writes, sub.cons _, by simp [count], changed⟩
    | true =>
      refine ⟨t :: writes, sub.cons₂ _, by simp [count, Nat.add_comm], ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨s, v, e⟩
      exact changed u hu

#assert_std_axioms dictRows_aligned position_address TouchWalk.visits

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
