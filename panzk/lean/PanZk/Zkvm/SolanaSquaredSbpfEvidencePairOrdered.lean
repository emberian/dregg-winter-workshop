-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairCursors
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTailBytes

/-! Convert both replies to natural offsets without wraparound. Region 35
binds each byte at the invocation's own last segment to that slice of the
posted message. All positions here still include the domain prefix. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {p msg program pos nacc len dataAt next changes : Word}

private theorem lowSeven (x y : Nat) (h : x < 2^7) : x ^^^ (2^7 * y) = x + 2^7 * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ h,Nat.testBit_two_pow_mul]
  by_cases hi : i < 7
  · simp [hi,Nat.not_le.2 hi]
  · simp [hi,Nat.le_of_not_lt hi,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

theorem longLength (x y : Word) (h : y.toNat < 128) :
    ((x &&& 127#64) ^^^ (y <<< 7)).toNat = x.toNat % 128 + 128 * y.toNat := by
  rw [BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show (127#64).toNat = 2^7-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show y.toNat * 2^7 < 2^64 by omega),Nat.mul_comm y.toNat,
    lowSeven _ _ (Nat.mod_lt _ (by decide))]

theorem Cursor.bounds (c : Cursor mem msg program pos nacc len dataAt next)
    (small : pos.toNat ≤ 4141) :
    len.toNat < 16384 ∧ pos.toNat + 3 + nacc.toNat ≤ dataAt.toNat ∧
    dataAt.toNat ≤ pos.toNat + 4 + nacc.toNat ∧ next.toNat = dataAt.toNat + len.toNat := by
  obtain ⟨valid,length,atData⟩ := c.size
  have hn := c.small
  rw [c.stop,BitVec.toNat_add]
  split at length <;> rename_i h
  · rw [ite_eq_left h] at atData
    rw [length,longLength _ _ (valid h).2,atData]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := (valid h).2
    omega
  · rw [ite_eq_right h] at atData
    rw [length,atData]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

/-- The invocation stores its last-segment pointer where the outer
header stores the byte count. -/
def tailPtr (mem : Heap) (p : Word) := (mem (p + 2#64)).2

def tailByte (mem : Heap) (p : Word) (i : Nat) : BitVec 8 :=
  inputByte (mem (tailPtr mem p + 1#64 + w64 (i/8))).1 (i%8)

theorem Invocation.tailChecked (inv : Invocation H Q mem sponge p msg program pos next changes) :
    TailChecked mem p (tailPtr mem p) inv.dataAt inv.len inv.key := by
  obtain ⟨r,fi,fo,call⟩ := inv.layout.tail
  refine ⟨inv.layout.length,r,?_⟩
  rw [inv.message]
  exact pairTail_provides _ call rfl rfl rfl

theorem Invocation.data (inv : Invocation H Q mem sponge p msg program pos next changes)
    (small : pos.toNat ≤ 4141) (i : Nat) (hi : i < inv.len.toNat) :
    tailByte mem p i = (byteAtSpec mem msg (w64 (inv.dataAt.toNat+i))).setWidth 8 := by
  obtain ⟨bound,_,_,stop⟩ := inv.cursor.bounds small
  have fit : inv.dataAt.toNat + inv.len.toNat < 2^64 := by rw [← stop]; exact next.isLt
  have lim : inv.len.toNat < 2^32 := by omega
  obtain ⟨r,h⟩ := inv.tailChecked.checked
  rw [inv.message] at h
  have atWord : (mem (tailPtr mem p + 1#64 + w64 (i/8))).1 =
      tailWord mem msg inv.dataAt inv.len inv.key (w64 (i/8)) :=
    h.2 lim _ (Nat.zero_le _) (show 8*(w64 (i/8)).toNat < inv.len.toNat + 32 by rw [w64_toNat (by omega)]; omega)
  rw [tailByte,atWord,tailWord_inRange _ _ _ _ _ _ _ (by omega) (by omega) lim fit,
    show 8*(i/8)+i%8 = i by omega,ite_eq_left hi,MlDsaBook.w64_add,w64_of]

theorem startAt_nat {n : Word} (small : n.toNat < 128) :
    (startAt n).toNat = 45 + 32*n.toNat := by
  simp only [startAt,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

structure Ordered (r : Paired H Q mem sponge p) : Prop where
  first : 45 + 32*(keysOf mem p).toNat < r.mid.toNat
  second : r.mid.toNat < (byteCount mem p).toNat + 8
  cut : r.first.dataAt.toNat + r.first.len.toNat = r.mid.toNat
  eof : r.second.dataAt.toNat + r.second.len.toNat = (byteCount mem p).toNat + 8
  dataA : ∀ i < r.first.len.toNat, tailByte mem (leftPtr mem p) i =
    (byteAtSpec mem (inputMsg mem p) (w64 (r.first.dataAt.toNat+i))).setWidth 8
  dataB : ∀ i < r.second.len.toNat, tailByte mem (rightPtr mem p) i =
    (byteAtSpec mem (inputMsg mem p) (w64 (r.second.dataAt.toNat+i))).setWidth 8
  units : (mem (leftPtr mem p)).2.toNat ≤ 200000 ∧ (mem (rightPtr mem p)).2.toNat ≤ 200000 ∧
    (mem (leftPtr mem p)).2.toNat + (mem (rightPtr mem p)).2.toNat ≤ 400000

theorem Paired.ordered (r : Paired H Q mem sponge p) : Ordered r := by
  have cap := r.bound
  have up := r.upper
  have begin_ := startAt_nat up
  have small : (startAt (keysOf mem p)).toNat ≤ 4141 := by omega
  have stop : (byteCount mem p + 8#64).toNat = (byteCount mem p).toNat + 8 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have mid := r.beforeEnd
  have small' : r.mid.toNat ≤ 4141 := by omega
  obtain ⟨_,low,_,cut⟩ := r.first.cursor.bounds small
  have eof := (r.second.cursor.bounds small').2.2.2
  exact ⟨by omega,by omega,cut.symm,eof.symm.trans stop,r.first.data small,r.second.data small',
    r.first.meter,r.second.meter,Nat.add_le_add r.first.meter r.second.meter⟩

theorem ordered_of_runPair (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (ok : r.status = 0#64) (idEq : r.region = 45#64) (arity : r.carry.length = 4) :
    ∃ q : Paired H Q mem sponge r.arg0, Ordered q := by
  obtain ⟨q⟩ := runPair_cursors hs _ run ok idEq arity
  exact ⟨q,q.ordered⟩

#assert_std_axioms longLength Cursor.bounds Invocation.tailChecked Invocation.data startAt_nat
  Paired.ordered ordered_of_runPair

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
