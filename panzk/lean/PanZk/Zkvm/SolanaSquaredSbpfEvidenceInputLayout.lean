-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPosition

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

/-- The record takes one word for a duplicate. A fresh record has eleven
header words, the original data rounded up, 1280 growth words and rent. -/
def recordWords (mem : Heap) (p i : Word) : Nat :=
  let a := placeKey mem p i
  if (firstAtKey mem p a).toNat < i.toNat then 1 else
    ((cellLengths mem (cellsAtKey mem p a)).1.toNat + 7) / 8 + 1292

def recordStart (mem : Heap) (p : Word) : Nat → Nat
  | 0 => 1
  | k + 1 => recordStart mem p k + recordWords mem p (BitVec.ofNat 64 k)

def recordPtr (base : Word) (k : Nat) := base + BitVec.ofNat 64 (2*k + 2)

private theorem ptr_succ (base : Word) (k : Nat) :
    recordPtr base (k+1) = recordPtr base k + 2#64 := by
  unfold recordPtr
  rw [show 2*(k+1)+2 = 2*k+2+2 by omega, BitVec.ofNat_add, BitVec.add_assoc]

theorem roundedWords_value {len : Word} (h : len.toNat < 2^32) :
    (roundedWords len).toNat = (len.toNat + 7) / 8 := by
  simp only [roundedWords, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem PlaceOk.stop {p i start seg : Word} (row : PlaceOk mem p i start seg)
    (small : start.toNat < 2^29) :
    (placeSegment mem p i start).stop.toNat = start.toNat + recordWords mem p i ∧
    0 < recordWords mem p i ∧ recordWords mem p i ≤ 1050000 := by
  have len := row.size
  have eq := roundedWords_value (len := (cellLengths mem (cellsAtKey mem p (placeKey mem p i))).1)
    (by omega)
  unfold placeSegment recordWords
  dsimp only
  split <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, eq] <;> omega

/-- Starting from the real first segment, the exact offsets and stop are
natural numbers. The bound excludes both a wrapped word index and an input
long enough to reach the next virtual address region. -/
private theorem Positions.layout {p i start seg ret base : Word}
    (rows : Positions mem p i start seg ret)
    (lt : i.toNat < (places mem p).toNat) (bound : (places mem p).toNat < 128)
    (hs : start.toNat = recordStart mem p i.toNat)
    (hg : seg = recordPtr base i.toNat)
    (small : start.toNat ≤ 1 + 1050000*i.toNat) :
    ret.toNat = recordStart mem p (places mem p).toNat ∧
    ret.toNat ≤ 1 + 1050000*(places mem p).toNat ∧
    ∀ k, i.toNat ≤ k → k < (places mem p).toNat →
      PlaceOk mem p (BitVec.ofNat 64 k) (BitVec.ofNat 64 (recordStart mem p k)) (recordPtr base k) ∧
      recordStart mem p k ≤ 1 + 1050000*k := by
  induction rows with
  | @more i start seg ret row cont _ ih =>
    have add : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨finish, _, size⟩ := row.stop (by omega)
    have eq : (placeSegment mem p i start).stop.toNat = recordStart mem p (i+1#64).toNat := by
      rw [finish, hs, add, recordStart, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨r, b, rest⟩ := ih cont eq (by rw [hg, add, ptr_succ]) (by omega)
    refine ⟨r, b, fun k hk kl => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | lt'
    · refine ⟨?_, by omega⟩
      rw [← hs, ← hg, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact row
    exact rest k (by omega) kl
  | @last i start seg row last =>
    have add : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨finish, _, size⟩ := row.stop (by omega)
    have end_ : (places mem p).toNat = i.toNat + 1 := by omega
    refine ⟨?_, by omega, fun k hk kl => ?_⟩
    · rw [end_, finish, hs, recordStart, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [show k = i.toNat by omega]
      refine ⟨?_, by omega⟩
      rw [← hs, ← hg, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact row

structure RecordLayout (mem : Heap) (p base ret : Word) : Prop where
  bound : (places mem p).toNat < 128
  endAt : ret.toNat = recordStart mem p (places mem p).toNat
  fits : ret.toNat ≤ 1 + 1050000*(places mem p).toNat
  rows : ∀ k, k < (places mem p).toNat →
    PlaceOk mem p (BitVec.ofNat 64 k) (BitVec.ofNat 64 (recordStart mem p k)) (recordPtr base k) ∧
      recordStart mem p k ≤ 1 + 1050000*k

/-- The zero-account path in runOne makes no position call and starts the tail at 1. -/
theorem recordLayout_of_position {p base ret : Word} (bound : (places mem p).toNat < 128)
    (checked : if places mem p = 0#64 then ret = 1#64
      else PositionOk mem 0#64 p [1#64, base + 2#64] ret) : RecordLayout mem p base ret := by
  split at checked
  · rename_i eq
    subst ret
    refine ⟨bound, by rw [eq]; rfl, by rw [eq]; decide, ?_⟩
    intro k hk
    rw [eq] at hk
    exact absurd hk (Nat.not_lt_zero k)
  · rename_i ne
    have pos : 0 < (places mem p).toNat := Nat.pos_of_ne_zero (fun h => ne (BitVec.eq_of_toNat_eq h))
    have trace : Positions mem p 0#64 1#64 (base + 2#64) ret := checked
    obtain ⟨e, s, rows⟩ := trace.layout (base := base) pos bound rfl rfl (by decide)
    exact ⟨bound, e, s, fun k hk => rows k (Nat.zero_le k) hk⟩

/-- The advice index is precisely the earliest position of this key. In
particular two fresh records cannot be charged to the same key index. -/
theorem RecordLayout.first {p base ret i : Word} (h : RecordLayout mem p base ret)
    (hi : i.toNat < (places mem p).toNat) :
    let a := placeKey mem p i
    let first := firstAtKey mem p a
    first.toNat ≤ i.toNat ∧ placeKey mem p first = a ∧
      ∀ j : Word, j.toNat < first.toNat → placeKey mem p j ≠ a := by
  have here := (h.rows i.toNat hi).1
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at here
  refine ⟨here.earlier, here.same, ?_⟩
  intro j hj same
  have earlier := here.earlier
  have row := (h.rows j.toNat (by omega)).1.earlier
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, same] at row
  exact Nat.not_lt_of_ge row hj

theorem RecordLayout.record {p base ret i : Word} (h : RecordLayout mem p base ret)
    (hi : i.toNat < (places mem p).toNat) :
    let s := segmentAt mem (recordPtr base i.toNat)
    s.start.toNat = recordStart mem p i.toNat ∧
    s.stop.toNat = recordStart mem p (i.toNat+1) ∧
    s.start.toNat < s.stop.toNat ∧ s.stop.toNat < 2^29 := by
  obtain ⟨row, lo⟩ := h.rows i.toNat hi
  have b := h.bound
  have small : (BitVec.ofNat 64 (recordStart mem p i.toNat)).toNat = recordStart mem p i.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨stop, pos, size⟩ := row.stop (by omega)
  have start : (segmentAt mem (recordPtr base i.toNat)).start.toNat = recordStart mem p i.toNat := by
    rw [row.segment, placeSegment]
    dsimp only
    split <;> exact small
  dsimp only
  refine ⟨start, ?_⟩
  rw [start, row.segment, stop, recordStart, small]
  exact ⟨rfl, by omega, by omega⟩

#assert_std_axioms recordLayout_of_position RecordLayout.first RecordLayout.record

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
