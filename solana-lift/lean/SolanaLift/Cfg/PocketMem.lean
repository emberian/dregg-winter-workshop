-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Ir.SlotSpecMem
import Trjitt.Emit.MemAndCallSim.Arena
import Dsig.Piop.MemTwist
import Dsig.Tactics.StdAxioms

/-! Aligned cells within a mapped region. Locate the entire guest access before
rounding to cells. A partial last cell is zero padded. A neighbouring account
is never a source for its padding. -/
namespace SolanaLift.Cfg.Pocket
open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.Emit.MemAndCallSim
open Dsig.Piop.MemTwist

set_option autoImplicit false

def base (o : Nat) := o / 8 * 8
def high (o : Nat) (w : MemWidth) :=
  if o % 8 + w.bytes.toNat > 8 then base o + 8 else base o

theorem aligned (o : Nat) (w : MemWidth) :
    base o % 8 = 0 ∧ high o w % 8 = 0 := by
  unfold high base
  split <;> omega

theorem safe_high {o n : Nat} {w : MemWidth} (h : o + w.bytes.toNat ≤ n) :
    high o w < n ∧ (o % 8 + w.bytes.toNat ≤ 8 → high o w = base o) := by
  have := memWidth_bytes_pos w
  unfold high base
  split <;> omega

def octet (f : Nat → UInt8) : MemRegion :=
  ⟨0, ⟨Array.ofFn (fun i : Fin 8 => f i.val)⟩, false⟩

theorem octet_get (f : Nat → UInt8) (i : Nat) (hi : i < 8) :
    (octet f).data.get! i = f i := by
  change (Array.ofFn (fun j : Fin 8 => f j.val))[i]! = _
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp

def pack (f : Nat → UInt8) := readRegionBytes (octet f) .b8 0

theorem unpack (f : Nat → UInt8) (i : Nat) (hi : i < 8) :
    u64ByteLE (pack f) i = f i := by
  apply UInt8.eq_of_toBitVec_eq
  rw [u64ByteLE_toBitVec _ i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', pack, readRegionBytes_getLsbD _ _ _ _ (by omega)]
  simp [show i * 8 + j < 8 * 8 by omega, show (i * 8 + j) / 8 = i by omega,
    show (i * 8 + j) % 8 = j by omega, octet_get f i hi, hj]

def padded (b : ByteArray) (i : Nat) : UInt8 := if i < b.size then b.get! i else 0

theorem padded_eq (b : ByteArray) (i : Nat) : padded b i = b.get! i := by
  unfold padded
  split
  · rfl
  · exact (get!_oob b i ‹_›).symm

def cell (b : ByteArray) (k : Nat) : UInt64 := pack fun i => padded b (k + i)

def gather (o : Nat) (w : MemWidth) (lo hi : UInt64) : UInt64 :=
  readRegionBytes (octet fun i =>
    let j := o % 8 + i
    if j < 8 then u64ByteLE lo j else u64ByteLE hi (j - 8)) w 0

theorem gather_eq (r : MemRegion) (o : Nat) (w : MemWidth) :
    gather o w (cell r.data (base o)) (cell r.data (high o w)) = readRegionBytes r w o := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [gather, readRegionBytes_getLsbD _ _ _ _ hi, readRegionBytes_getLsbD _ _ _ _ hi]
  by_cases h : i < w.bytes.toNat * 8
  · rw [Nat.zero_add, octet_get _ _ (by omega)]
    have := memWidth_bytes_pos w
    dsimp only [cell]
    split
    · rw [unpack _ _ (by omega), padded_eq, show base o + (o % 8 + i / 8) = o + i / 8 by unfold base; omega]
    · rw [unpack _ _ (by omega), padded_eq,
        show high o w + (o % 8 + i / 8 - 8) = o + i / 8 by unfold high base; split <;> omega]
  · simp [h]

/-- A masked store on a single aligned word. -/
def patch (o : Nat) (w : MemWidth) (v : UInt64) (k : Nat) (old : UInt64) :=
  pack fun j => if o ≤ k+j ∧ k+j < o+w.bytes.toNat then u64ByteLE v (k+j-o)
                else u64ByteLE old j

def ops (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) : List (TOp Nat 64) :=
  let op := fun k => let old := cell b k
                     TOp.mk k old.toBitVec (patch o w v k old).toBitVec
  if high o w = base o then [op (base o)] else [op (base o), op (high o w)]

theorem patch_eq (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64)
    (h : o + w.bytes.toNat ≤ b.size) (k : Nat) :
    patch o w v k (cell b k) = cell (writeBytesLE b o w v) k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold patch
  conv => rhs; unfold cell pack
  rw [pack, readRegionBytes_getLsbD _ _ _ _ hi,
    readRegionBytes_getLsbD _ _ _ _ hi, Nat.zero_add, octet_get _ _ (by omega),
    octet_get _ _ (by omega)]
  rw [cell, unpack _ _ (by omega), padded_eq, padded_eq, byteArray_get!_writeBytesLE _ _ _ _ h]

theorem ports_valid (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) :
    Reads (fun k => (cell b k).toBitVec) [] (ops b o w v) := by
  unfold ops
  dsimp only
  split
  · exact ⟨rfl, trivial⟩
  · rename_i h
    simp [Reads, val, Ne.symm h]

def load (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a : UInt64) :=
  (locateAll cfg m w.bytes a).map fun (l,o) =>
    let b := (getLoc m l).data
    gather o w (cell b (base o)) (cell b (high o w))

theorem load_eq (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a : UInt64) :
    load cfg m w a = m.loadWithCfg cfg w a := by
  rw [load, loadWithCfg_eq_locateAll]
  cases locateAll cfg m w.bytes a with
  | none => rfl
  | some p => exact congrArg some (gather_eq (getLoc m p.1) p.2 w)

theorem load_flat (m : GuestMem) (w : MemWidth) (a : UInt64) :
    load {} m w a = m.load w a := load_eq {} m w a

theorem store_cells (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64)
    (h : o + w.bytes.toNat ≤ b.size) (k : Nat) (hk : k % 8 = 0) :
    val (fun a => (cell b a).toBitVec) (ops b o w v) k =
      (cell (writeBytesLE b o w v) k).toBitVec := by
  have away (hl : k ≠ base o) (hh : k ≠ high o w) :
      cell (writeBytesLE b o w v) k = cell b k := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold cell pack
    rw [readRegionBytes_getLsbD _ _ _ _ hi, readRegionBytes_getLsbD _ _ _ _ hi,
      Nat.zero_add, octet_get _ _ (by omega), octet_get _ _ (by omega),
      padded_eq, padded_eq, byteArray_get!_writeBytesLE _ _ _ _ h]
    have := memWidth_bytes_pos w
    rw [ite_eq_right (by unfold high base at *; split at hh <;> omega)]
  by_cases hl : k = base o
  · subst k
    unfold ops
    dsimp only
    split
    · simp [val, TOp.inc, ← BitVec.xor_assoc, patch_eq b o w v h]
    · rename_i hn
      simp [val, TOp.inc, hn, ← BitVec.xor_assoc, patch_eq b o w v h]
  by_cases hh : k = high o w
  · subst k
    simp [ops, hl, Ne.symm hl, val, TOp.inc, ← BitVec.xor_assoc, patch_eq b o w v h]
  rw [away hl hh]
  unfold ops
  dsimp only
  split <;> simp [val, Ne.symm hl, Ne.symm hh]

/-- For each successful store the located backing region has exactly these
new aligned cells. The location check includes writable and rodata priority. -/
theorem store_eq (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a v : UInt64) :
    m.storeWithCfg cfg w a v =
      (locateAll cfg m w.bytes a).bind (fun p => storeAtAll m p.1 p.2 w v) ∧
    ∀ l o, locateAll cfg m w.bytes a = some (l,o) →
      let b := (getLoc m l).data
      Reads (fun k => (cell b k).toBitVec) [] (ops b o w v) ∧
      ∀ k, k % 8 = 0 → val (fun x => (cell b x).toBitVec) (ops b o w v) k =
        (cell (writeBytesLE b o w v) k).toBitVec := by
  refine ⟨storeWithCfg_eq_locateAll .., fun l o ho => ⟨ports_valid .., ?_⟩⟩
  exact store_cells _ _ _ _ (locateAll_bound _ _ _ _ _ _ ho).1

def tag (a : UInt64) : Nat := a.toNat / 2^32

/-- Addresses in spaces 3 and 4 cannot select a canonical stack. -/
theorem no_alias {r : MemRegion} (hr : r.vaddr = 0x200000000)
    (hs : r.data.size ≤ 2^32) {a : UInt64} (ha : tag a = 3 ∨ tag a = 4)
    (w : MemWidth) : r.offsetOf a w.bytes = none := by
  have := memWidth_bytes_pos w
  unfold tag at ha
  unfold MemRegion.offsetOf
  split
  · rename_i ge
    dsimp only
    rw [uint64_sub_toNat_of_le ge, hr]
    simp only [show (0x200000000 : UInt64).toNat = 8589934592 by decide]
    split <;> first | rfl | omega
  · rfl

def flush (m : GuestMem) (s : MemRegion) := {m with stack := s}

/-- Hoist a complete dirty stack past a dynamic store. This holds also on
failed stores. No condition is needed on the number of mapped windows. -/
theorem commute (m : GuestMem) (s : MemRegion) (w : MemWidth) (a v : UInt64)
    (h₁ : m.stack.offsetOf a w.bytes = none) (h₂ : s.offsetOf a w.bytes = none) :
    (flush m s).store w a v = (m.store w a v).map (fun n => flush n s) := by
  simp only [flush, GuestMem.store, h₁, h₂]
  cases m.input.offsetOf a w.bytes
  · cases m.heap.offsetOf a w.bytes
    · by_cases he : m.extRegions.isEmpty = true
      · simp [he]
      · simp only [he, ↓reduceIte]
        cases m.rodata.offsetOf a w.bytes
        · cases storeExtRegions m.extRegions w a v <;> rfl
        · rfl
    · by_cases hh : m.heap.writable = true <;> simp [hh]
  · by_cases hi : m.input.writable = true <;> simp [hi]

theorem dynamic_stack (m n : GuestMem) (w : MemWidth) (a v : UInt64)
    (hr : m.stack.vaddr = 0x200000000) (hs : m.stack.data.size ≤ 2^32)
    (ha : tag a = 3 ∨ tag a = 4) (h : m.store w a v = some n) :
    n.stack = m.stack := by
  simp only [GuestMem.store, no_alias hr hs ha w] at h
  repeat' first | split at h | cases h; rfl | contradiction

theorem forward (m n : GuestMem) (w : MemWidth) (a v : UInt64) (o : Nat)
    (ha : m.stack.offsetOf a w.bytes = some o)
    (hn : n.stack = {m.stack with data := writeBytesLE m.stack.data o w v}) :
    n.load w a = some (maskWidth w v) := by
  have he : n.stack.offsetOf a w.bytes = some o := by
    rw [hn]
    simpa only [MemRegion.offsetOf, writeBytesLE_size] using ha
  have h := readRegionBytes_writeBytesLE m.stack o w v (memRegion_offsetOf_bounds ha)
  rw [← hn] at h
  cases w <;> simp only [GuestMem.load, he, readRegionBytes] at * <;> simp [h]

#assert_std_axioms load_eq load_flat store_eq no_alias commute dynamic_stack forward

end SolanaLift.Cfg.Pocket
