import RvLift.Elf
import RvLift.Arx.Lift

/-!
# The code and read-only bytes of an ELF, for the lifter

`Elf.imageByte` is a byte of the loaded image (each segment's file bytes, zero-filled to its
memory size, zero outside the segments), `Elf.codeWord` the 32-bit word at an address of it, and
`Elf.romByte` a byte of a segment that is not writable (text and read-only data), `none`
elsewhere. `Elf.cfgOf` is the lifter's configuration for a region of that program; a region's
receiver computes the same configuration from the ELF. `initMem_eq`: when the segments fit the
address space and do not overlap (`Elf.imageOk`, which `Elf.parse` checks), the specification's
initial memory is the image.
-/

namespace RvLift
open RvLift.Isa RvLift.Arx

/-- Byte `a` of a segment's image, if the segment holds it. -/
def Segment.byteAt (seg : Segment) (a : Word) : Option (BitVec 8) :=
  if seg.vaddr.toNat ≤ a.toNat ∧ a.toNat < seg.vaddr.toNat + seg.memsz.toNat then
    let o := a.toNat - seg.vaddr.toNat
    some (if o < seg.data.size then (seg.data.get! o).toBitVec else 0)
  else none

/-- Byte `a` of the loaded image (zero outside the segments). -/
def Elf.imageByte (e : Elf) (a : Word) : BitVec 8 := (e.segments.findSome? (·.byteAt a)).getD 0

/-- A byte of the image in a segment that is not writable. -/
def Elf.romByte (e : Elf) (a : Word) : Option (BitVec 8) :=
  if e.segments.any (fun s => s.flags &&& PF_W == 0 && (s.byteAt a).isSome) then some (e.imageByte a) else none

/-- The 32-bit word at `a` of the loaded image. -/
def Elf.codeWord (e : Elf) (a : Word) : BitVec 32 := Mem.read32 e.imageByte a

/-- The lifter's configuration for a region of `e` with inputs `srcs` and known registers. -/
def Elf.cfgOf (e : Elf) (srcs : List Src) (known : List (Reg × Word)) : Cfg :=
  { code := e.codeWord, rom := e.romByte, srcs, known }

end RvLift

theorem ByteArray.toList_loop_eq (bs : ByteArray) : ∀ (i : Nat) (r : List UInt8),
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro i r
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    have hL : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    rw [ByteArray.toList.loop, if_pos h, ih, List.drop_eq_getElem_cons hL]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    show bs.get! i = _
    obtain ⟨d⟩ := bs
    show d[i]! = _
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
    simp
  | case2 i r h =>
    have hL : bs.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [ByteArray.toList.loop, if_neg h]
    simp [List.drop_eq_nil_of_le hL]

theorem ByteArray.toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, ByteArray.toList_loop_eq]

theorem ByteArray.get!_eq (bs : ByteArray) (o : Nat) (h : o < bs.size) : bs.get! o = bs.data.toList[o]'(by
    rw [Array.length_toList]; exact h) := by
  obtain ⟨d⟩ := bs
  show d[o]! = _
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  simp

namespace RvLift
open RvLift.Isa RvLift.Isa.Mem

theorem writeBytes_apply : ∀ (bs : List (BitVec 8)) (m : Mem) (a x : Word), bs.length ≤ 2 ^ 64 →
    m.writeBytes a bs x = if (x - a).toNat < bs.length then bs.getD (x - a).toNat 0 else m x
  | [], m, a, x, _ => by simp [Mem.writeBytes]
  | b :: bs, m, a, x, hl => by
    simp only [Mem.writeBytes]
    rw [writeBytes_apply bs _ (a + 1) x (by simp at hl; omega)]
    have e : (x - (a + 1)).toNat = ((x - a).toNat + 2 ^ 64 - 1) % 2 ^ 64 := by
      have h1 : (1 : Word).toNat = 1 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, h1]; omega
    by_cases h0 : x = a
    · subst h0; simp [Mem.write8, e]
      intro h; simp at hl; omega
    · have hne : (x - a).toNat ≠ 0 := by
        intro h; apply h0; have := BitVec.eq_of_toNat_eq (x := x - a) (y := 0) (by simpa using h); bv_omega
      have e' : (x - (a + 1)).toNat = (x - a).toNat - 1 := by rw [e]; have := (x - a).isLt; omega
      simp only [Mem.write8, h0, ite_false, e', List.length_cons]
      by_cases hlt : (x - a).toNat < bs.length + 1
      · rw [if_pos (by omega), if_pos hlt]
        obtain ⟨k, hk⟩ : ∃ k, (x - a).toNat = k + 1 := ⟨(x - a).toNat - 1, by omega⟩
        rw [hk]; simp
      · rw [if_neg (by omega), if_neg hlt]
end RvLift

namespace RvLift
open RvLift.Isa RvLift.Isa.Mem

/-- A segment's bytes fit the address space and its file bytes fit its memory size. -/
def Segment.fits (s : Segment) : Bool := s.data.size ≤ s.memsz.toNat && s.vaddr.toNat + s.memsz.toNat ≤ 2 ^ 64

def Segment.apart (s t : Segment) : Bool :=
  s.vaddr.toNat + s.memsz.toNat ≤ t.vaddr.toNat || t.vaddr.toNat + t.memsz.toNat ≤ s.vaddr.toNat

/-- The segments fit and do not overlap (`Elf.parse` checks this). -/
def Elf.imageOk (e : Elf) : Bool := e.segments.all Segment.fits && e.segments.Pairwise (fun s t => s.apart t)

theorem seg_write (seg : Segment) (h : seg.fits = true) (m : Mem) (x : Word) :
    m.writeBytes seg.vaddr.toBitVec (seg.image.map UInt8.toBitVec) x =
      match seg.byteAt x with | some b => b | none => m x := by
  simp only [Segment.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsz : seg.data.toList.length = seg.data.size := by
    rw [ByteArray.toList_eq, Array.length_toList]; rfl
  have hlen : (seg.image.map UInt8.toBitVec).length = seg.memsz.toNat := by
    simp only [Segment.image, List.length_map, List.length_append, List.length_replicate, hsz]; omega
  rw [writeBytes_apply _ _ _ _ (by rw [hlen]; omega), hlen]
  have hx := x.isLt
  have hv : seg.vaddr.toBitVec.toNat = seg.vaddr.toNat := rfl
  have e1 : (x - seg.vaddr.toBitVec).toNat = (x.toNat + 2 ^ 64 - seg.vaddr.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, hv]; omega
  unfold Segment.byteAt
  by_cases hin : seg.vaddr.toNat ≤ x.toNat ∧ x.toNat < seg.vaddr.toNat + seg.memsz.toNat
  · have e2 : (x - seg.vaddr.toBitVec).toNat = x.toNat - seg.vaddr.toNat := by rw [e1]; omega
    rw [if_pos (by rw [e2]; omega), if_pos hin]
    simp only [e2]
    simp only [Segment.image, List.map_append, List.map_replicate]
    by_cases hd : x.toNat - seg.vaddr.toNat < seg.data.size
    · simp only [hd, ite_true]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hsz]; exact hd)]
      rw [ByteArray.get!_eq _ _ hd, ByteArray.toList_eq]
      simp only [Array.getElem_toList, List.getElem?_map, Array.getElem?_toList]
      rw [Array.getElem?_eq_getElem hd]; rfl
    · simp only [hd, ite_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hsz]; omega)]
      simp only [List.length_map, hsz, List.getElem?_replicate]
      split <;> simp
  · rw [if_neg (by rw [e1]; omega), if_neg hin]

theorem initMem_fold : ∀ (segs : List Segment) (m : Mem) (x : Word), segs.all Segment.fits = true →
    segs.Pairwise (fun s t => s.apart t = true) →
    segs.foldl (fun m seg => m.writeBytes seg.vaddr.toBitVec (seg.image.map UInt8.toBitVec)) m x =
      (segs.findSome? (·.byteAt x)).getD (m x)
  | [], m, x, _, _ => rfl
  | seg :: segs, m, x, hf, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rw [initMem_fold segs _ x hf.2 hp.2, seg_write seg hf.1, List.findSome?_cons]
    cases hb : seg.byteAt x with
    | none => rfl
    | some b =>
      have hnone : segs.findSome? (·.byteAt x) = none := by
        rw [List.findSome?_eq_none_iff]
        intro t ht
        have hap := hp.1 t ht
        unfold Segment.byteAt at hb ⊢
        split at hb
        · rename_i hin
          rw [if_neg]
          simp only [Segment.apart, Bool.or_eq_true, decide_eq_true_eq] at hap
          omega
        · cases hb
      simp [hnone]

theorem initMem_eq (e : Elf) (h : e.imageOk = true) (x : Word) : e.initMem x = e.imageByte x := by
  simp only [Elf.imageOk, Bool.and_eq_true] at h
  unfold Elf.initMem Elf.imageByte
  rw [initMem_fold _ _ x h.1 (List.pairwise_iff_forall_sublist.2 fun hs => by
    have := List.pairwise_iff_forall_sublist.1 (List.Pairwise.imp (fun h => by simpa using h) (by simpa using h.2)) hs
    exact this)]
end RvLift
