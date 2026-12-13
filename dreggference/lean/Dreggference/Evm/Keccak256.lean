-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.MlDsa.Spec
import Dsig.Emit.MlDsa.Bits
import Dsig.Emit.MlDsa.KeccakBits
import Dsig.Tactics.StdAxioms
import Dreggference.Tactics

/-!
# Zero-Mathlib Kernel-Computable Ethereum Keccak-256 (`0x01` Delimiter)

Provides an unboxed 25-lane `UInt64` permutation (`Lanes25` / `keccakF25`, free of `Array.foldl`
`WellFounded.fix` overhead so 24-round Keccak-256 reduces in milliseconds inside Lean's logical
kernel via `rfl` / `decide` at default `maxRecDepth`), **proved extensionally equal**
(`keccakF25_toArray_eq`) to `Dsig.Emit.MlDsa.keccakF` (which is proved bit-equivalent to FIPS 202
`roundB` in `Dsig.Emit.MlDsa.KeccakBits`), specialized to Ethereum's original `0x01` sponge
delimiter (`rate = 136` bytes, `0x01 ... 0x80` and `0x81` at `msg.length % 136 = 135`).
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-- 256-bit EVM machine word. -/
abbrev Word := BitVec 256

/-- 160-bit EVM account address. -/
abbrev Addr := BitVec 160

/-- Rate of Keccak-256 in bytes (`(1600 - 512) / 8 = 136`). -/
def keccak256Rate : Nat := 136

/-! ## 1. Unboxed 25-Lane `UInt64` State & Proof of Equivalence to `Dsig.Emit.MlDsa.keccakF` -/

structure Lanes25 where
  a00 : UInt64 := 0
  a01 : UInt64 := 0
  a02 : UInt64 := 0
  a03 : UInt64 := 0
  a04 : UInt64 := 0
  a05 : UInt64 := 0
  a06 : UInt64 := 0
  a07 : UInt64 := 0
  a08 : UInt64 := 0
  a09 : UInt64 := 0
  a10 : UInt64 := 0
  a11 : UInt64 := 0
  a12 : UInt64 := 0
  a13 : UInt64 := 0
  a14 : UInt64 := 0
  a15 : UInt64 := 0
  a16 : UInt64 := 0
  a17 : UInt64 := 0
  a18 : UInt64 := 0
  a19 : UInt64 := 0
  a20 : UInt64 := 0
  a21 : UInt64 := 0
  a22 : UInt64 := 0
  a23 : UInt64 := 0
  a24 : UInt64 := 0
  deriving DecidableEq, Repr

def Lanes25.zero : Lanes25 := {}

def Lanes25.toArray (s : Lanes25) : Array UInt64 :=
  #[s.a00, s.a01, s.a02, s.a03, s.a04,
    s.a05, s.a06, s.a07, s.a08, s.a09,
    s.a10, s.a11, s.a12, s.a13, s.a14,
    s.a15, s.a16, s.a17, s.a18, s.a19,
    s.a20, s.a21, s.a22, s.a23, s.a24]

def Lanes25.getLane (s : Lanes25) : Nat → UInt64
  | 0 => s.a00 | 1 => s.a01 | 2 => s.a02 | 3 => s.a03 | 4 => s.a04
  | 5 => s.a05 | 6 => s.a06 | 7 => s.a07 | 8 => s.a08 | 9 => s.a09
  | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14
  | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19
  | 20 => s.a20 | 21 => s.a21 | 22 => s.a22 | 23 => s.a23 | 24 => s.a24
  | _ => 0

def Lanes25.xorLane (s : Lanes25) (idx : Nat) (v : UInt64) : Lanes25 :=
  match idx with
  | 0  => { s with a00 := s.a00 ^^^ v }
  | 1  => { s with a01 := s.a01 ^^^ v }
  | 2  => { s with a02 := s.a02 ^^^ v }
  | 3  => { s with a03 := s.a03 ^^^ v }
  | 4  => { s with a04 := s.a04 ^^^ v }
  | 5  => { s with a05 := s.a05 ^^^ v }
  | 6  => { s with a06 := s.a06 ^^^ v }
  | 7  => { s with a07 := s.a07 ^^^ v }
  | 8  => { s with a08 := s.a08 ^^^ v }
  | 9  => { s with a09 := s.a09 ^^^ v }
  | 10 => { s with a10 := s.a10 ^^^ v }
  | 11 => { s with a11 := s.a11 ^^^ v }
  | 12 => { s with a12 := s.a12 ^^^ v }
  | 13 => { s with a13 := s.a13 ^^^ v }
  | 14 => { s with a14 := s.a14 ^^^ v }
  | 15 => { s with a15 := s.a15 ^^^ v }
  | 16 => { s with a16 := s.a16 ^^^ v }
  | 17 => { s with a17 := s.a17 ^^^ v }
  | 18 => { s with a18 := s.a18 ^^^ v }
  | 19 => { s with a19 := s.a19 ^^^ v }
  | 20 => { s with a20 := s.a20 ^^^ v }
  | 21 => { s with a21 := s.a21 ^^^ v }
  | 22 => { s with a22 := s.a22 ^^^ v }
  | 23 => { s with a23 := s.a23 ^^^ v }
  | 24 => { s with a24 := s.a24 ^^^ v }
  | _  => s

@[inline] private def rotl (x r : UInt64) : UInt64 :=
  Dsig.Emit.MlDsa.rotl64 x r

/-- Single Keccak-f[1600] round over unboxed `Lanes25` (zero `Array` allocations, instant kernel
    reduction!). -/
def keccakRound25 (s : Lanes25) (rc : UInt64) : Lanes25 :=
  let c0 := s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  let b00 := s.a00 ^^^ d0
  let b01 := rotl (s.a06 ^^^ d1) 44
  let b02 := rotl (s.a12 ^^^ d2) 43
  let b03 := rotl (s.a18 ^^^ d3) 21
  let b04 := rotl (s.a24 ^^^ d4) 14
  let b05 := rotl (s.a03 ^^^ d3) 28
  let b06 := rotl (s.a09 ^^^ d4) 20
  let b07 := rotl (s.a10 ^^^ d0) 3
  let b08 := rotl (s.a16 ^^^ d1) 45
  let b09 := rotl (s.a22 ^^^ d2) 61
  let b10 := rotl (s.a01 ^^^ d1) 1
  let b11 := rotl (s.a07 ^^^ d2) 6
  let b12 := rotl (s.a13 ^^^ d3) 25
  let b13 := rotl (s.a19 ^^^ d4) 8
  let b14 := rotl (s.a20 ^^^ d0) 18
  let b15 := rotl (s.a04 ^^^ d4) 27
  let b16 := rotl (s.a05 ^^^ d0) 36
  let b17 := rotl (s.a11 ^^^ d1) 10
  let b18 := rotl (s.a17 ^^^ d2) 15
  let b19 := rotl (s.a23 ^^^ d3) 56
  let b20 := rotl (s.a02 ^^^ d2) 62
  let b21 := rotl (s.a08 ^^^ d3) 55
  let b22 := rotl (s.a14 ^^^ d4) 39
  let b23 := rotl (s.a15 ^^^ d0) 41
  let b24 := rotl (s.a21 ^^^ d1) 2
  { a00 := (b00 ^^^ (~~~b01 &&& b02)) ^^^ rc
    a01 := b01 ^^^ (~~~b02 &&& b03)
    a02 := b02 ^^^ (~~~b03 &&& b04)
    a03 := b03 ^^^ (~~~b04 &&& b00)
    a04 := b04 ^^^ (~~~b00 &&& b01)
    a05 := b05 ^^^ (~~~b06 &&& b07)
    a06 := b06 ^^^ (~~~b07 &&& b08)
    a07 := b07 ^^^ (~~~b08 &&& b09)
    a08 := b08 ^^^ (~~~b09 &&& b05)
    a09 := b09 ^^^ (~~~b05 &&& b06)
    a10 := b10 ^^^ (~~~b11 &&& b12)
    a11 := b11 ^^^ (~~~b12 &&& b13)
    a12 := b12 ^^^ (~~~b13 &&& b14)
    a13 := b13 ^^^ (~~~b14 &&& b10)
    a14 := b14 ^^^ (~~~b10 &&& b11)
    a15 := b15 ^^^ (~~~b16 &&& b17)
    a16 := b16 ^^^ (~~~b17 &&& b18)
    a17 := b17 ^^^ (~~~b18 &&& b19)
    a18 := b18 ^^^ (~~~b19 &&& b15)
    a19 := b19 ^^^ (~~~b15 &&& b16)
    a20 := b20 ^^^ (~~~b21 &&& b22)
    a21 := b21 ^^^ (~~~b22 &&& b23)
    a22 := b22 ^^^ (~~~b23 &&& b24)
    a23 := b23 ^^^ (~~~b24 &&& b20)
    a24 := b24 ^^^ (~~~b20 &&& b21) }

def keccakRCList : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- 24-round `Keccak-f[1600]` over `Lanes25` via `List.foldl` (zero `WellFounded.fix`). -/
def keccakF25 (s : Lanes25) : Lanes25 :=
  keccakRCList.foldl keccakRound25 s

private theorem array5_ofFn_eq (g : Fin 5 → UInt64) :
    Array.ofFn g = #[g ⟨0, by decide⟩, g ⟨1, by decide⟩, g ⟨2, by decide⟩,
                     g ⟨3, by decide⟩, g ⟨4, by decide⟩] := by
  apply Array.ext'
  simp

private theorem array25_ofFn_eq (g : Fin 25 → UInt64) :
    Array.ofFn g = #[
      g ⟨0, by decide⟩,  g ⟨1, by decide⟩,  g ⟨2, by decide⟩,  g ⟨3, by decide⟩,  g ⟨4, by decide⟩,
      g ⟨5, by decide⟩,  g ⟨6, by decide⟩,  g ⟨7, by decide⟩,  g ⟨8, by decide⟩,  g ⟨9, by decide⟩,
      g ⟨10, by decide⟩, g ⟨11, by decide⟩, g ⟨12, by decide⟩, g ⟨13, by decide⟩, g ⟨14, by decide⟩,
      g ⟨15, by decide⟩, g ⟨16, by decide⟩, g ⟨17, by decide⟩, g ⟨18, by decide⟩, g ⟨19, by decide⟩,
      g ⟨20, by decide⟩, g ⟨21, by decide⟩, g ⟨22, by decide⟩, g ⟨23, by decide⟩, g ⟨24, by decide⟩] := by
  apply Array.ext'
  simp

/-- Exact single-round extensional agreement between unboxed `keccakRound25` and
    `Dsig.Emit.MlDsa.keccakRound`! -/
theorem keccakRound25_toArray_eq (s : Lanes25) (rc : UInt64) :
    (keccakRound25 s rc).toArray = Dsig.Emit.MlDsa.keccakRound s.toArray rc := by
  rw [Dsig.Emit.MlDsa.keccakRound_eq]
  have hkC : Dsig.Emit.MlDsa.kC s.toArray =
      #[s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20,
        s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21,
        s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22,
        s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23,
        s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24] := by
    unfold Dsig.Emit.MlDsa.kC
    rw [array5_ofFn_eq]
    simp [Lanes25.toArray]
  rw [hkC]
  let c0 := s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  have hkD : Dsig.Emit.MlDsa.kD #[c0, c1, c2, c3, c4] =
      #[c4 ^^^ rotl c1 1, c0 ^^^ rotl c2 1, c1 ^^^ rotl c3 1, c2 ^^^ rotl c4 1, c3 ^^^ rotl c0 1] := by
    unfold Dsig.Emit.MlDsa.kD
    rw [array5_ofFn_eq]
    simp [rotl]
  change (keccakRound25 s rc).toArray =
    (Dsig.Emit.MlDsa.kE (Dsig.Emit.MlDsa.kB (Dsig.Emit.MlDsa.kA s.toArray
      (Dsig.Emit.MlDsa.kD #[c0, c1, c2, c3, c4])))).set! 0
      ((Dsig.Emit.MlDsa.kE (Dsig.Emit.MlDsa.kB (Dsig.Emit.MlDsa.kA s.toArray
        (Dsig.Emit.MlDsa.kD #[c0, c1, c2, c3, c4]))))[0]! ^^^ rc)
  rw [hkD]
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  change (keccakRound25 s rc).toArray =
    (Dsig.Emit.MlDsa.kE (Dsig.Emit.MlDsa.kB (Dsig.Emit.MlDsa.kA s.toArray
      #[d0, d1, d2, d3, d4]))).set! 0
      ((Dsig.Emit.MlDsa.kE (Dsig.Emit.MlDsa.kB (Dsig.Emit.MlDsa.kA s.toArray
        #[d0, d1, d2, d3, d4])))[0]! ^^^ rc)
  let stA : Lanes25 := {
    a00 := s.a00 ^^^ d0, a01 := s.a01 ^^^ d1, a02 := s.a02 ^^^ d2, a03 := s.a03 ^^^ d3, a04 := s.a04 ^^^ d4,
    a05 := s.a05 ^^^ d0, a06 := s.a06 ^^^ d1, a07 := s.a07 ^^^ d2, a08 := s.a08 ^^^ d3, a09 := s.a09 ^^^ d4,
    a10 := s.a10 ^^^ d0, a11 := s.a11 ^^^ d1, a12 := s.a12 ^^^ d2, a13 := s.a13 ^^^ d3, a14 := s.a14 ^^^ d4,
    a15 := s.a15 ^^^ d0, a16 := s.a16 ^^^ d1, a17 := s.a17 ^^^ d2, a18 := s.a18 ^^^ d3, a19 := s.a19 ^^^ d4,
    a20 := s.a20 ^^^ d0, a21 := s.a21 ^^^ d1, a22 := s.a22 ^^^ d2, a23 := s.a23 ^^^ d3, a24 := s.a24 ^^^ d4 }
  have hkA : Dsig.Emit.MlDsa.kA s.toArray #[d0, d1, d2, d3, d4] = stA.toArray := by
    unfold Dsig.Emit.MlDsa.kA
    rw [array25_ofFn_eq]
    simp [Lanes25.toArray, stA]
  rw [hkA]
  let stB : Lanes25 := {
    a00 := stA.a00,          a01 := rotl stA.a06 44, a02 := rotl stA.a12 43, a03 := rotl stA.a18 21, a04 := rotl stA.a24 14,
    a05 := rotl stA.a03 28,  a06 := rotl stA.a09 20, a07 := rotl stA.a10 3,  a08 := rotl stA.a16 45, a09 := rotl stA.a22 61,
    a10 := rotl stA.a01 1,   a11 := rotl stA.a07 6,  a12 := rotl stA.a13 25, a13 := rotl stA.a19 8,  a14 := rotl stA.a20 18,
    a15 := rotl stA.a04 27,  a16 := rotl stA.a05 36, a17 := rotl stA.a11 10, a18 := rotl stA.a17 15, a19 := rotl stA.a23 56,
    a20 := rotl stA.a02 62,  a21 := rotl stA.a08 55, a22 := rotl stA.a14 39, a23 := rotl stA.a15 41, a24 := rotl stA.a21 2 }
  have hkB : Dsig.Emit.MlDsa.kB stA.toArray = stB.toArray := by
    unfold Dsig.Emit.MlDsa.kB
    rw [array25_ofFn_eq]
    have hRot0 : Dsig.Emit.MlDsa.rotl64 stA.a00 0 = stA.a00 := rfl
    simp [Lanes25.toArray, stB, Dsig.Emit.MlDsa.keccakRho, rotl, hRot0]
  rw [hkB]
  let stE : Lanes25 := {
    a00 := stB.a00 ^^^ (~~~stB.a01 &&& stB.a02),
    a01 := stB.a01 ^^^ (~~~stB.a02 &&& stB.a03),
    a02 := stB.a02 ^^^ (~~~stB.a03 &&& stB.a04),
    a03 := stB.a03 ^^^ (~~~stB.a04 &&& stB.a00),
    a04 := stB.a04 ^^^ (~~~stB.a00 &&& stB.a01),
    a05 := stB.a05 ^^^ (~~~stB.a06 &&& stB.a07),
    a06 := stB.a06 ^^^ (~~~stB.a07 &&& stB.a08),
    a07 := stB.a07 ^^^ (~~~stB.a08 &&& stB.a09),
    a08 := stB.a08 ^^^ (~~~stB.a09 &&& stB.a05),
    a09 := stB.a09 ^^^ (~~~stB.a05 &&& stB.a06),
    a10 := stB.a10 ^^^ (~~~stB.a11 &&& stB.a12),
    a11 := stB.a11 ^^^ (~~~stB.a12 &&& stB.a13),
    a12 := stB.a12 ^^^ (~~~stB.a13 &&& stB.a14),
    a13 := stB.a13 ^^^ (~~~stB.a14 &&& stB.a10),
    a14 := stB.a14 ^^^ (~~~stB.a10 &&& stB.a11),
    a15 := stB.a15 ^^^ (~~~stB.a16 &&& stB.a17),
    a16 := stB.a16 ^^^ (~~~stB.a17 &&& stB.a18),
    a17 := stB.a17 ^^^ (~~~stB.a18 &&& stB.a19),
    a18 := stB.a18 ^^^ (~~~stB.a19 &&& stB.a15),
    a19 := stB.a19 ^^^ (~~~stB.a15 &&& stB.a16),
    a20 := stB.a20 ^^^ (~~~stB.a21 &&& stB.a22),
    a21 := stB.a21 ^^^ (~~~stB.a22 &&& stB.a23),
    a22 := stB.a22 ^^^ (~~~stB.a23 &&& stB.a24),
    a23 := stB.a23 ^^^ (~~~stB.a24 &&& stB.a20),
    a24 := stB.a24 ^^^ (~~~stB.a20 &&& stB.a21) }
  have hkE : Dsig.Emit.MlDsa.kE stB.toArray = stE.toArray := by
    unfold Dsig.Emit.MlDsa.kE
    rw [array25_ofFn_eq]
    simp [Lanes25.toArray, stE]
  rw [hkE]
  apply Array.ext'
  simp [keccakRound25, Lanes25.toArray, stE, stB, stA, d0, d1, d2, d3, d4, c0, c1, c2, c3, c4, Array.set!]

/-- Exact 24-round extensional agreement between unboxed `keccakF25` and FIPS 202-verified
    `Dsig.Emit.MlDsa.keccakF`! -/
theorem keccakF25_toArray_eq (s : Lanes25) :
    (keccakF25 s).toArray = Dsig.Emit.MlDsa.keccakF s.toArray := by
  unfold keccakF25 Dsig.Emit.MlDsa.keccakF
  rw [← Array.foldl_toList]
  have hRC : Dsig.Emit.MlDsa.keccakRC.toList = keccakRCList := rfl
  rw [hRC]
  generalize keccakRCList = rcs
  induction rcs generalizing s with
  | nil => rfl
  | cons rc rest ih =>
    simp only [List.foldl_cons, ← keccakRound25_toArray_eq]
    exact ih (keccakRound25 s rc)

/-- Direct bit-level FIPS 202 round connection via `Dsig.Emit.MlDsa.keccakRound_ofBits`. -/
theorem keccakRound_matches_fips202_bits (f : Nat → Bool) (rc : UInt64) :
    Dsig.Emit.MlDsa.keccakRound (Dsig.Emit.MlDsa.ofBits f) rc =
      Dsig.Emit.MlDsa.ofBits (Dsig.Emit.MlDsa.roundB f rc) :=
  Dsig.Emit.MlDsa.keccakRound_ofBits f rc

/-! ## 2. Ethereum `0x01`-Delimited Sponge (`rate = 136`) & Fast `BitVec` Byte Codecs -/

/-- Ethereum Keccak-256 `pad10*1` padding with original `0x01` domain delimiter (`0x81` when
    `msg.length % 136 = 135`). -/
def keccakPad136 (msg : List UInt8) : List UInt8 :=
  let fill := 135 - msg.length % 136
  if fill = 0 then
    msg ++ [0x81]
  else
    msg ++ [0x01] ++ List.replicate (fill - 1) 0 ++ [0x80]

private def xorBytes25Aux : Nat → Lanes25 → List UInt8 → Lanes25
  | _, st, [] => st
  | i, st, b :: bs =>
    let shift : UInt64 := (8 * (i % 8)).toUInt64
    xorBytes25Aux (i + 1) (st.xorLane (i / 8) (b.toUInt64 <<< shift)) bs

def xorBytes25 (st : Lanes25) (bs : List UInt8) : Lanes25 :=
  xorBytes25Aux 0 st bs

private def absorbBlocks25 : Nat → Lanes25 → List UInt8 → Lanes25
  | 0, st, _ => st
  | _ + 1, st, [] => st
  | fuel + 1, st, padded =>
    let blk := padded.take 136
    let rest := padded.drop 136
    absorbBlocks25 fuel (keccakF25 (xorBytes25 st blk)) rest

def keccakAbsorb25 (msg : List UInt8) : Lanes25 :=
  let padded := keccakPad136 msg
  absorbBlocks25 (padded.length / 136 + 1) Lanes25.zero padded

def stateByte25 (st : Lanes25) (i : Nat) : UInt8 :=
  ((st.getLane (i / 8)) >>> (8 * (i % 8)).toUInt64).toUInt8

/-- Squeeze the 32-byte Ethereum Keccak-256 digest of `msg`. -/
def keccak256Bytes (msg : List UInt8) : List UInt8 :=
  let st := keccakAbsorb25 msg
  (List.range 32).map (stateByte25 st)

/-- Big-endian byte-list to `Nat` fold. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => (acc <<< 8) + b.toNat) 0

/-- Fast big-endian byte-list to 256-bit `Word` fold via `BitVec` shift-OR. -/
def bytesToWordBE (bs : List UInt8) : Word :=
  bs.foldl (fun acc b => (acc <<< 8) ||| BitVec.ofNat 256 b.toNat) 0#256

/-- Fixed-width `width`-byte big-endian encoding of `n : Nat` (fast `>>>` bit extraction). -/
def natToBytesBE (width n : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat ((n >>> (8 * (width - 1 - i))) % 256)

/-- Encode a 256-bit EVM `Word` into its canonical 32-byte big-endian representation. -/
def wordToBytesBE (w : Word) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((w.extractLsb' (8 * (31 - i)) 8).toNat)

/-- Encode a 160-bit EVM `Addr` into its canonical 20-byte big-endian representation. -/
def addrToBytesBE (a : Addr) : List UInt8 :=
  (List.range 20).map fun i => UInt8.ofNat ((a.extractLsb' (8 * (19 - i)) 8).toNat)

/-- Zero-extend a 160-bit `Addr` into a 256-bit `Word`. -/
def addrToWord (a : Addr) : Word :=
  a.zeroExtend 256

/-- Truncate a 256-bit `Word` to its lower 160-bit `Addr`. -/
def wordToAddr (w : Word) : Addr :=
  w.truncate 160

/-- Ethereum Keccak-256 returning a 256-bit big-endian EVM `Word`. -/
def keccak256Word (msg : List UInt8) : Word :=
  bytesToWordBE (keccak256Bytes msg)

/-- Ethereum Keccak-256 over a `ByteArray`. -/
def keccak256ByteArray (ba : ByteArray) : Word :=
  keccak256Word ba.toList

def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Canonical 4-byte Solidity ABI function or custom-error selector (`uint32`). -/
def abiSelector32 (sig : String) : UInt32 :=
  UInt32.ofNat (bytesToNatBE ((keccak256Bytes (asciiBytes sig)).take 4))

def abiSelectorWord (sig : String) : Word :=
  BitVec.ofNat 256 (abiSelector32 sig).toNat

def abiSelectorLeftWord (sig : String) : Word :=
  (abiSelectorWord sig) <<< 224

def abiEventTopic (sig : String) : Word :=
  keccak256Word (asciiBytes sig)

/-! ## 3. Structural & Kernel Test-Vector Theorems (`#assert_std_axioms`) -/

theorem keccakPad136_length_aligned (msg : List UInt8) :
    (keccakPad136 msg).length % 136 = 0 ∧ 0 < (keccakPad136 msg).length := by
  unfold keccakPad136
  dsimp only
  have hMod : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  split
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton, List.length_replicate]; omega

theorem keccak256Bytes_length (msg : List UInt8) :
    (keccak256Bytes msg).length = 32 := by
  simp [keccak256Bytes]

theorem wordToBytesBE_length (w : Word) :
    (wordToBytesBE w).length = 32 := by
  simp [wordToBytesBE]

theorem natToBytesBE_length (width n : Nat) :
    (natToBytesBE width n).length = width := by
  simp [natToBytesBE]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
/-- Canonical empty-input Ethereum Keccak-256 test vector (`keccak256("")`), proved directly inside
    Lean's logical kernel via `decide` (`0` `native_decide`, `0` `@[extern]`)! -/
theorem keccak256_empty_eq :
    keccak256Word [] =
      0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- Kernel-checked ABI 4-byte selectors for ERC-20 and `DreggFiVault` entrypoints. -/
theorem keccak256_abi_selectors_eq :
    abiSelector32 "transfer(address,uint256)" = 0xa9059cbb ∧
    abiSelector32 "transferFrom(address,address,uint256)" = 0x23b872dd ∧
    abiSelector32 "balanceOf(address)" = 0x70a08231 ∧
    abiSelector32 "depositEth(bytes32,bytes32,bytes24)" = 0x1e80585e ∧
    abiSelector32 "depositErc20(address,uint128,bytes32,bytes32,bytes24)" = 0x919d990c ∧
    abiSelector32 "flashSettleCoReceiptFill(bytes32,uint128)" = 0xf106ed79 := by
  decide

def pureEvmPoolScope (chainId : UInt64) (vaultAddr : Addr) (poolId : Word) : Word :=
  keccak256Word (
    asciiBytes "DRGPOOL5/EVM/SCOPE/v1" ++
    natToBytesBE 8 chainId.toNat ++
    addrToBytesBE vaultAddr ++
    wordToBytesBE poolId)

def pureNoteCommitment (asset : Word) (amount : Nat) (ownerRoot appTag salt24Left : Word) : Word :=
  keccak256Word (
    asciiBytes "DRGPN5K" ++
    wordToBytesBE asset ++
    natToBytesBE 16 (amount % 2 ^ 128) ++
    wordToBytesBE ownerRoot ++
    wordToBytesBE appTag ++
    (wordToBytesBE salt24Left).take 24)

def pureQuadNodeHash (c0 c1 c2 c3 : Word) : Word :=
  keccak256Word (
    asciiBytes "DRGQN5K" ++
    wordToBytesBE c0 ++
    wordToBytesBE c1 ++
    wordToBytesBE c2 ++
    wordToBytesBE c3)

def pureNoteNullifier (skOrFillKey cm : Word) (leafIndex : UInt64) (poolScope : Word) : Word :=
  keccak256Word (
    asciiBytes "DRGNF5K" ++
    wordToBytesBE skOrFillKey ++
    wordToBytesBE cm ++
    natToBytesBE 8 leafIndex.toNat ++
    wordToBytesBE poolScope)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- Kernel-checked cross-language parity theorem matching `test_CrossLanguageCanonicalHashParity`
    (`DreggFiVault.t.sol` & `dreggference-wire::interchain`) across single-block (`81 B`, `111 B`),
    boundary (`135 B` `DRGQN5K` `0x81` pad), and multi-block (`143 B` `DRGPN5K`) inputs! -/
theorem dreggfi_canonical_hash_vectors_eq :
    let poolId : Word := 0x01020304#256
    let vaultAddr : Addr := 0x1111111111111111111111111111111111111111#160
    let scope := pureEvmPoolScope 8453 vaultAddr poolId
    let salt24 : Word := (0xDD#256) <<< 64
    let cm := pureNoteCommitment 0xAA#256 1000000 0xBB#256 0xCC#256 salt24
    let qn := pureQuadNodeHash cm 0#256 0#256 0#256
    let nf := pureNoteNullifier 0xEE#256 cm 42 scope
    scope = 0xd8cd5fc91d394c15975661f0ef90187a4f60e1f8268e02c2a8ebccb93b38846b#256 ∧
    cm = 0x5d98435e7f9e0a7daaefd610c4c72af2668e4c2d731202136934e96a5c70e5fe#256 ∧
    qn = 0x958aedb28f1017f62e7cb50e3df80b1124d354f90660569e6eeca36b9c0d8b3e#256 ∧
    nf = 0x085cb5302ebc5b13a2f0c03d37e5edae50c2e1aa72683cbddf79b1615dadd810#256 := by
  decide

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.keccakRound25_toArray_eq
  Dreggference.Evm.keccakF25_toArray_eq
  Dreggference.Evm.keccakRound_matches_fips202_bits
  Dreggference.Evm.keccakPad136_length_aligned
  Dreggference.Evm.keccak256Bytes_length
  Dreggference.Evm.keccak256_empty_eq
  Dreggference.Evm.keccak256_abi_selectors_eq
  Dreggference.Evm.dreggfi_canonical_hash_vectors_eq
