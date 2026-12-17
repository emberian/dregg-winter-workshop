import PanZk.Passkey.Sha256ArxChain
import PanZk.Solana.Account

/-!
# The Solana bank hash

Agave's ordinary bank hash (no hard-fork suffix, `consensus/src/delta.rs::authenticate`):
`SHA-256(SHA-256(parent ‖ LE64 signatures ‖ last blockhash) ‖ lattice vector)`, the vector
written as 1024 little-endian `u16` (`serialize`, `bankHash`).

Every SHA-256 compression is an instance of `Dsig.Curves.Sha256Arx.prog` (`bankInsts`), run by the
circuit's add-rotate-xor block: the inner hash (72 bytes, two compressions) and the outer hash
(2080 bytes, 33 compressions), whose first eight message words are the inner digest's output
words themselves. The AND rows (`bankRows`) pin the initial hash value, the padding of both
messages, and take the outer message's lattice bytes from the low 16 bits of the accumulator words
`acc i`, two byte-link rows per coordinate.

`bankRows_sound`: on every trace satisfying the rows and the instances, the outer chain's output
is `SHA-256(SHA-256(inner message) ‖ serialize raw)` where the inner message is the 72 bytes the
trace's inner message words hold and `raw i` is the low 16 bits of `acc i`. With the inner
message words public (parent hash, signature count, last blockhash), that is `bankHash`.

Words from `b`: the initial hash value (8), the inner message (32), the inner outputs (16), the
outer message past the inner digest (520), the outer outputs (264).
-/

namespace PanZk.Solana.BankSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabArx (SlabArxCircuit)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd)
open PanZk.Passkey.Sha256Words (beByte vget list_ext_getD getD_take digestBytes_getD length_digestBytes)
open PanZk.Passkey.Sha256Chain (linkByteRow linkByteRow_sound)
open PanZk.Passkey.Sha256ArxChain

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

/-! ## Words, rows and instances -/

/-- The initial hash value, both hashes. -/
def ivWord (b i : Nat) : Nat := b + i

/-- Inner message word `j < 32`. -/
def innerMsg (b j : Nat) : Nat := b + 8 + j

/-- The inner chain's outputs. -/
def innerOut (b : Nat) : Nat := b + 40

/-- Outer message word `j < 528`: the inner digest for `j < 8`. -/
def outerMsg (b j : Nat) : Nat := if j < 8 then innerOut b + 8 + j else b + 56 + (j - 8)

/-- The outer chain's outputs; the bank hash is the last eight. -/
def outerOut (b : Nat) : Nat := b + 576

/-- The bank hash's eight output words. -/
def digestBase (b : Nat) : Nat := outerOut b + 8 * 32

/-- Words `b .. b + bankWords - 1`. -/
def bankWords : Nat := 840

/-- Message byte `32 + q` of the chain whose message word `j` is `mw j` is byte `q mod 2`
(little-endian) of coordinate `q / 2`: the message is 32 bytes, then `serialize` of the vector the
accumulator words hold (`rawLink_msg`). The bank hash's outer message is one; the Join program of
the bank fold opens a parent's vector with another (`PanZk.Solana.FoldJoin`). -/
def rawLinkRows (acc : Fin 1024 → Nat) (mw : Nat → Nat) : List SlabAndRow :=
  (List.range 2048).map fun q =>
    linkByteRow (mw ((32 + q) / 4)) ((32 + q) % 4)
      (acc ⟨q / 2 % 1024, Nat.mod_lt _ (by decide)⟩) (3 - q % 2)

def bankRows (acc : Fin 1024 → Nat) (b : Nat) : List SlabAndRow :=
  hashRows (ivWord b) (innerMsg b) 72 2 ++ hashRows (ivWord b) (outerMsg b) 2080 33 ++
    rawLinkRows acc (outerMsg b)

/-- The 35 SHA-256 compressions. -/
def bankInsts (b : Nat) : List (List Nat × List Nat) :=
  chainInsts (ivWord b) (innerMsg b) (innerOut b) 2 ++ chainInsts (ivWord b) (outerMsg b) (outerOut b) 33

/-- The bank hash a trace's output words hold. -/
def digestOf (b : Nat) (w : Nat → BitVec 64) : Vector UInt32 8 := outVec (outerOut b) 32 w

/-- The lattice vector a trace's accumulator words hold. -/
def rawOf (w : Nat → BitVec 64) (acc : Fin 1024 → Nat) : Raw := fun i =>
  ⟨(w (acc i)).toNat % 65536, Nat.mod_lt _ (by decide)⟩

/-- The 72-byte inner message a trace holds. -/
def innerOf (w : Nat → BitVec 64) (b : Nat) : List UInt8 := (msgBytes (innerMsg b) 2 w).take 72

theorem u_toNat (x : BitVec 64) : (u x).toNat = x.toNat % 2 ^ 32 := by
  simp [u, BitVec.toNat_setWidth]

theorem beByte_low (x : BitVec 64) :
    beByte (u x) 3 = UInt8.ofNat (x.toNat % 65536 % 256) ∧
    beByte (u x) 2 = UInt8.ofNat (x.toNat % 65536 / 256) := by
  simp only [beByte, u_toNat]
  constructor <;> congr 1 <;> omega

/-- **The raw link.** The 2080 message bytes of a 33-block chain whose words carry
`rawLinkRows acc mw` are its first 32 bytes, then `serialize` of the vector `acc` holds. -/
theorem rawLink_msg (acc : Fin 1024 → Nat) (mw : Nat → Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ rawLinkRows acc mw, r.Sat w) :
    (msgBytes mw (32 + 1) w).take 2080 = (msgBytes mw (32 + 1) w).take 32 ++ serialize (rawOf w acc) := by
  apply list_ext_getD
  · rw [List.length_take, length_msgBytes, List.length_append, List.length_take, length_msgBytes,
      serialize_length]
    decide
  · intro p hp
    rw [List.length_take, length_msgBytes] at hp
    rw [getD_take _ _ _ (by omega), msgBytes_getD _ _ _ _ (by omega)]
    by_cases lo : p < 32
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_left (by rw [List.length_take, length_msgBytes]; omega),
        getD_take _ _ _ lo, msgBytes_getD _ _ _ _ (by omega)]
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_right (by rw [List.length_take, length_msgBytes]; omega),
        List.length_take, length_msgBytes, show min 32 (64 * (32 + 1)) = 32 from rfl]
      have row := h _ (List.mem_map.2 ⟨p - 32, List.mem_range.2 (by omega), rfl⟩)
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

/-- **The bank hash.** On every trace satisfying the rows and the compression instances, the
output words are SHA-256 of the inner digest and the serialized lattice vector the accumulator
words hold. The instances are discharged by `bankCircuit`'s add-rotate-xor block. -/
theorem bankRows_sound (acc : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ bankRows acc b, r.Sat w) (hs : ∀ x ∈ bankInsts b, ShaSat w x) :
    digestBytes (digestOf b w) = sha256 (sha256 (innerOf w b) ++ serialize (rawOf w acc)) := by
  have h1 : ∀ r ∈ hashRows (ivWord b) (innerMsg b) 72 (1 + 1), r.Sat w := fun r hr =>
    h r (List.mem_append_left _ (List.mem_append_left _ hr))
  have h2 : ∀ r ∈ hashRows (ivWord b) (outerMsg b) 2080 (32 + 1), r.Sat w := fun r hr =>
    h r (List.mem_append_left _ (List.mem_append_right _ hr))
  have h4 : ∀ r ∈ rawLinkRows acc (outerMsg b), r.Sat w := fun r hr => h r (List.mem_append_right _ hr)
  have inner := hash_sound w (ivWord b) (innerMsg b) (innerOut b) 72 1 (by decide) h1
    (fun x hx => hs x (List.mem_append_left _ hx))
  have outer := hash_sound w (ivWord b) (outerMsg b) (outerOut b) 2080 32 (by decide) h2
    (fun x hx => hs x (List.mem_append_right _ hx))
  rw [digestOf, ← outer, rawLink_msg acc (outerMsg b) w h4, innerOf, inner]
  refine congrArg sha256 (congrArg (· ++ serialize (rawOf w acc)) ?_)
  apply list_ext_getD
  · rw [List.length_take, length_msgBytes, length_digestBytes]
    decide
  · intro p hp
    rw [List.length_take, length_msgBytes] at hp
    rw [getD_take _ _ _ (by omega), msgBytes_getD _ _ _ _ (by omega), digestBytes_getD _ _ (by omega)]
    simp [outVec, vget, outerMsg, show p / 4 < 8 by omega]

/-- With the inner message words holding the parent hash, the signature count and the last
blockhash, the output is Agave's bank hash of the accumulator's lattice vector. -/
theorem bankRows_hash (acc : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ bankRows acc b, r.Sat w) (hs : ∀ x ∈ bankInsts b, ShaSat w x)
    {parent last : List UInt8} {signatures : UInt64}
    (inner : innerOf w b = parent ++ le64 signatures ++ last) :
    digestBytes (digestOf b w) = bankHash parent signatures last (rawOf w acc) := by
  rw [bankRows_sound acc b w h hs, inner]
  rfl

/-! ## The emitted circuit -/

/-- The accumulator words of `bankCircuit`: after the hash words. -/
def bankAcc (i : Fin 1024) : Nat := bankWords + i.val

/-- The bank hash of a lattice vector: the AND rows, and one add-rotate-xor block of
`Sha256Arx.prog` running the 35 compressions. Public words: the 18 inner message words (parent
hash, signature count, last blockhash), the 1024 accumulator words, the 8 output words. -/
def bankCircuit : SlabArxCircuit where
  base :=
    { numWords := bankWords + 1024
      pubIoWords := (List.range 18).map (innerMsg 0) ++ (List.finRange 1024).map bankAcc ++
        (List.range 8).map (digestBase 0 + ·)
      andRows := bankRows bankAcc 0 }
  arx := [⟨32, Dsig.Curves.Sha256Arx.prog, bankInsts 0⟩]

/-- **What the emitted circuit says.** -/
theorem bankCircuit_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : bankCircuit.Sat pubIo w) :
    digestBytes (digestOf 0 w) = sha256 (sha256 (innerOf w 0) ++ serialize (rawOf w bankAcc)) :=
  bankRows_sound bankAcc 0 w (fun r hr => h.1.2.2.1 r (List.mem_append_right _ hr))
    (h.2 _ (List.mem_singleton_self _))

example : bankCircuit.WF := by
  unfold SlabArxCircuit.WF Dsig.Compiler.SlabArx.ArxBlock.WF; decide +kernel

end PanZk.Solana.BankSlab
