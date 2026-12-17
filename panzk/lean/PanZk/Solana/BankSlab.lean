import PanZk.Passkey.Sha256Chain
import PanZk.Solana.Account

/-!
# The Solana bank hash as AND rows

Agave's ordinary bank hash (no hard-fork suffix, `consensus/src/delta.rs::authenticate`):
`SHA-256(SHA-256(parent ‖ LE64 signatures ‖ last blockhash) ‖ lattice vector)`, the vector
written as 1024 little-endian `u16` (`serialize`, `bankHash`).

`bankRows acc b`: the inner hash (72 bytes, two compressions) from word `b`, the outer hash
(2080 bytes, 33 compressions) from `outerBase b`, eight rows naming the inner digest as the outer
message's first eight words, and two byte-link rows per coordinate taking the outer message's
lattice bytes from the low 16 bits of the accumulator words `acc i`.

`bankRows_sound`: for every satisfying trace, the outer chain's output is
`SHA-256(SHA-256(inner message) ‖ serialize raw)` where the inner message is the 72 bytes the
trace's inner message words hold and `raw i` is the low 16 bits of `acc i`. With the inner
message words public (parent hash, signature count, last blockhash), that is `bankHash`.
-/

namespace PanZk.Solana.BankSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd oIdx)
open PanZk.Passkey.Sha256Words (beByte vget list_ext_getD getD_take digestBytes_getD length_digestBytes)
open PanZk.Passkey.Sha256Chain

set_option autoImplicit false

/-! ## Specification -/

/-- A lattice vector: 1024 coordinates in `Z/2^16`. -/
abbrev Raw := Fin 1024 → Fin 65536

/-- The 2048 bytes Agave hashes: each coordinate as a little-endian `u16`. -/
def serialize (r : Raw) : List UInt8 :=
  List.ofFn fun j : Fin 2048 =>
    let x := (r ⟨j.val / 2, by omega⟩).val
    UInt8.ofNat (if j.val % 2 = 0 then x % 256 else x / 256)

theorem serialize_length (r : Raw) : (serialize r).length = 2048 := by
  simp only [serialize, List.length_ofFn]

def le64 (x : UInt64) : List UInt8 := PanZk.Solana.leBytes 8 x.toNat

/-- `delta.rs::authenticate`. -/
def bankHash (parent : List UInt8) (signatures : UInt64) (last : List UInt8) (r : Raw) : List UInt8 :=
  sha256 (sha256 (parent ++ le64 signatures ++ last) ++ serialize r)

/-! ## Rows -/

def outerBase (b : Nat) : Nat := b + 936 * 2

/-- The bank hash's output region. -/
def digestBase (b : Nat) : Nat := outerBase b + 936 * 32

/-- Outer message word `j < 8` is inner digest word `j`. -/
def innerLinkRows (b : Nat) : List SlabAndRow :=
  (List.range 8).map fun j => SlabAndRow.eqLin (wd (mIdx (outerBase b) j)) (wd (oIdx (b + 936) j))

/-- Outer message byte `32 + q` is byte `q mod 2` (little-endian) of coordinate `q / 2`. -/
def rawLinkRows (acc : Fin 1024 → Nat) (b : Nat) : List SlabAndRow :=
  (List.range 2048).map fun q =>
    linkByteRow (mIdx (outerBase b) ((32 + q) / 4)) ((32 + q) % 4)
      (acc ⟨q / 2 % 1024, Nat.mod_lt _ (by decide)⟩) (3 - q % 2)

/-- Words `b .. b + bankWords - 1`. -/
def bankWords : Nat := 936 * 35

def bankRows (acc : Fin 1024 → Nat) (b : Nat) : List SlabAndRow :=
  hashRows b 1 72 ++ hashRows (outerBase b) 32 2080 ++ innerLinkRows b ++ rawLinkRows acc b

/-- The lattice vector a trace's accumulator words hold. -/
def rawOf (w : Nat → BitVec 64) (acc : Fin 1024 → Nat) : Raw := fun i =>
  ⟨(w (acc i)).toNat % 65536, Nat.mod_lt _ (by decide)⟩

/-- The 72-byte inner message a trace holds. -/
def innerOf (w : Nat → BitVec 64) (b : Nat) : List UInt8 := (msgBytes b 2 w).take 72

theorem u_toNat (x : BitVec 64) : (u x).toNat = x.toNat % 2 ^ 32 := by
  simp [u, BitVec.toNat_setWidth]

theorem beByte_low (x : BitVec 64) :
    beByte (u x) 3 = UInt8.ofNat (x.toNat % 65536 % 256) ∧
    beByte (u x) 2 = UInt8.ofNat (x.toNat % 65536 / 256) := by
  simp only [beByte, u_toNat]
  constructor <;> congr 1 <;> omega

theorem bankRows_sound (acc : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ bankRows acc b, r.Sat w) :
    digestBytes (outVec (digestBase b) w) =
      sha256 (sha256 (innerOf w b) ++ serialize (rawOf w acc)) := by
  have h1 : ∀ r ∈ hashRows b 1 72, r.Sat w := fun r hr =>
    h r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have h2 : ∀ r ∈ hashRows (outerBase b) 32 2080, r.Sat w := fun r hr =>
    h r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have h3 : ∀ r ∈ innerLinkRows b, r.Sat w := fun r hr =>
    h r (List.mem_append_left _ (List.mem_append_right _ hr))
  have h4 : ∀ r ∈ rawLinkRows acc b, r.Sat w := fun r hr => h r (List.mem_append_right _ hr)
  have inner := hashRows_sound b 1 72 w (by decide) h1
  have outer := hashRows_sound (outerBase b) 32 2080 w (by decide) h2
  rw [digestBase, ← outer, innerOf, inner]
  refine congrArg sha256 ?_
  apply list_ext_getD
  · rw [List.length_take, length_msgBytes, List.length_append, length_digestBytes, serialize_length]
    decide
  · intro p hp
    rw [List.length_take, length_msgBytes] at hp
    rw [getD_take _ _ _ (by omega), msgBytes_getD _ _ _ _ (by omega)]
    by_cases lo : p < 32
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_left (by rw [length_digestBytes]; exact lo),
        digestBytes_getD _ _ lo]
      have row := h3 _ (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)
      have e := (eqLin_sat_iff w _ _).1 row
      rw [eval_word, eval_word] at e
      rw [show mIdx (outerBase b) (p / 4) = mIdx (outerBase b) (p / 4) from rfl, e]
      simp [outVec, vget, show p / 4 < 8 by omega]
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_right (by rw [length_digestBytes]; omega),
        length_digestBytes]
      have row := h4 _ (List.mem_map.2 ⟨p - 32, List.mem_range.2 (by omega), rfl⟩)
      have e := linkByteRow_sound (Nat.mod_lt _ (by decide)) (by omega) row
      rw [show 32 + (p - 32) = p by omega] at e
      rw [e]
      simp only [serialize, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show p - 32 < 2048 by omega, ↓reduceDIte, Option.getD_some, rawOf]
      rw [show (⟨(p - 32) / 2 % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = ⟨(p - 32) / 2, by omega⟩
        from Fin.ext (by simp only; omega)]
      by_cases ev : (p - 32) % 2 = 0
      · simp only [ev, ↓reduceIte, Nat.sub_zero, (beByte_low _).1]
      · simp only [ev, ↓reduceIte, show 3 - (p - 32) % 2 = 2 by omega, (beByte_low _).2]

/-- With the inner message words holding the parent hash, the signature count and the last
blockhash, the output is Agave's bank hash of the accumulator's lattice vector. -/
theorem bankRows_hash (acc : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ bankRows acc b, r.Sat w) {parent last : List UInt8} {signatures : UInt64}
    (inner : innerOf w b = parent ++ le64 signatures ++ last) :
    digestBytes (outVec (digestBase b) w) = bankHash parent signatures last (rawOf w acc) := by
  rw [bankRows_sound acc b w h, inner]
  rfl

/-! ## The emitted circuit -/

/-- The accumulator words of `bankCircuit`: after the hash regions. -/
def bankAcc (i : Fin 1024) : Nat := bankWords + i.val

/-- The bank hash of a lattice vector. Public words: the 18 inner message words (parent hash,
signature count, last blockhash), the 1024 accumulator words, the 8 output words. -/
def bankCircuit : SlabCircuit where
  numWords := bankWords + 1024
  pubIoWords := (List.range 18).map (mIdx 0) ++ (List.finRange 1024).map bankAcc ++
    (List.range 8).map (oIdx (digestBase 0))
  andRows := bankRows bankAcc 0

/-- **What the emitted circuit says.** -/
theorem bankCircuit_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : bankCircuit.Sat pubIo w) :
    digestBytes (outVec (digestBase 0) w) = sha256 (sha256 (innerOf w 0) ++ serialize (rawOf w bankAcc)) :=
  bankRows_sound bankAcc 0 w (fun r hr => h.2.2.1 r (List.mem_append_right _ hr))

end PanZk.Solana.BankSlab
