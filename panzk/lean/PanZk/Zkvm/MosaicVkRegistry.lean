-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.MosaicVk
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Zkvm.SolanaSquaredBounty
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.MosaicVkRegistry` — Open-World `SSQMOSVK1` Key Registration on `SolanaSquared` Without Finite `CycleKeyList`

Connects `Dsig.Compiler.MosaicVk`'s canonical `32`-byte `SSQMOSVK1` verification keys
`vk = TurboSHAKE256("SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root, 0x1F, 32)`
directly to `PanZk.Zkvm.SolanaSquared` (`VkAccount`, venue clearing legs, and `.zolean`
supercompiler bounty contracts):

1. **Injective Domain-Separated `Digest50` Embedding (`mosaicVkToDigest50`)**:
   Embeds any `32`-byte `SSQMOSVK1` verification key into `SolanaSquared.Digest` (`Digest50`)
   under the 2-word `"SSQMOSVK1"` header `(0x4B56534F4D515353, 0x31)` (`mosaicVkToDigest50_inj`).
2. **Computable `SlabCircuit.Sat` Checker (`checkBaseSat`, `checkBaseSat_eq_true_iff`)**:
   Total, `Classical.choice`-free boolean checker equivalent to `SlabCircuit.Sat`.
3. **Unbounded Digest-Keyed Backend (`mosaicDynamicBackend`)**:
   Any `(Mosaic/SLBC, SLRN)` program passing `admitsMosaicRegistration` registers into an open-world
   list/map of `MosaicRegisteredProgram`s by its `SSQMOSVK1` digest alone — with **zero** finite
   `CycleKeyList` selector coordinates (`0` selector degree blowup, `0` re-keying of existing
   `VkAccount`s on new program registration: `mosaicDynamicBackend_append_preserves`).
4. **End-to-End `SolanaSquared` `VkAccount` Leg Theorem (`mosaicVkAccount_leg_sound`)**:
   When an accepted leg executes on a `VkAccount` keyed by `p.vkDigest`, the deterministic `SLRN`
   witness synthesized by `p.circuit.run` satisfies `p.circuit.Sat (legPubWords st)` and uniquely
   determines every satisfying witness of `p.circuit`.
-/

namespace PanZk.Zkvm.MosaicVkRegistry

set_option autoImplicit false

open Dsig
open Dsig.Compiler.SlabCircuit Dsig.Compiler.MosaicVk
open Dsig.Piop.MosaicGbf2Acc
open PanZk.Zkvm.SolanaSquared

/-! ## 1. Injective `"SSQMOSVK1"` `32`-Byte VK $\hookrightarrow$ `50`-Byte `SolanaSquared.Digest` -/

/-- Little-endian `u64` word `"SSQMOSVK"`. -/
def mosVkTagWord0 : BitVec 64 := 0x4B56534F4D515353#64

/-- Little-endian `u64` word `'1'` (`0x31`). -/
def mosVkTagWord1 : BitVec 64 := 0x0000000000000031#64

/-- Pack 4 little-endian bytes into a `Nat < 2^32`. -/
def packU32LE : List UInt8 → Nat
  | [b0, b1, b2, b3] => b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat
  | _ => 0

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  apply UInt8.eq_of_toBitVec_eq
  show BitVec.ofNat 8 b.toBitVec.toNat = b.toBitVec
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem packU32LE_lt (bs : List UInt8) : packU32LE bs < 2 ^ 32 := by
  match bs with
  | [b0, b1, b2, b3] =>
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    have h2 : b2.toNat < 256 := b2.toBitVec.isLt
    have h3 : b3.toNat < 256 := b3.toBitVec.isLt
    dsimp only [packU32LE]
    omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [packU32LE]
    decide

private theorem encU32LE_packU32LE (bs : List UInt8) (h : bs.length = 4) :
    encU32LE (packU32LE bs) = bs := by
  match bs, h with
  | [b0, b1, b2, b3], _ =>
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    have h2 : b2.toNat < 256 := b2.toBitVec.isLt
    have h3 : b3.toNat < 256 := b3.toBitVec.isLt
    unfold packU32LE encU32LE
    have e0 : (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 256 = b0.toNat := by omega
    have e1 : (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 256 % 256 = b1.toNat := by omega
    have e2 : (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 65536 % 256 = b2.toNat := by omega
    have e3 : (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 16777216 % 256 = b3.toNat := by omega
    rw [e0, e1, e2, e3]
    change [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat, UInt8.ofNat b3.toNat] = _
    simp only [uint8_ofNat_toNat]

/-- Pack 8 little-endian bytes into a `BitVec 64` via two 32-bit halves. -/
def packWord64LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (packU32LE (bs.take 4) + 2 ^ 32 * packU32LE (bs.drop 4))

/-- Unpack a `BitVec 64` into 8 little-endian bytes via `encU64LE`. -/
def unpackWord64LE (w : BitVec 64) : List UInt8 :=
  encU64LE w.toNat

theorem unpackWord64LE_packWord64LE (bs : List UInt8) (h : bs.length = 8) :
    unpackWord64LE (packWord64LE bs) = bs := by
  let lo := packU32LE (bs.take 4)
  let hi := packU32LE (bs.drop 4)
  have hLo : lo < 2 ^ 32 := packU32LE_lt _
  have hHi : hi < 2 ^ 32 := packU32LE_lt _
  have hSum : lo + 2 ^ 32 * hi < 2 ^ 64 := by omega
  unfold unpackWord64LE packWord64LE encU64LE
  change encU32LE ((BitVec.ofNat 64 (lo + 2 ^ 32 * hi)).toNat % 2 ^ 32) ++
    encU32LE ((BitVec.ofNat 64 (lo + 2 ^ 32 * hi)).toNat / 2 ^ 32 % 2 ^ 32) = bs
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSum]
  have eLo : (lo + 2 ^ 32 * hi) % 2 ^ 32 = lo := by omega
  have eHi : (lo + 2 ^ 32 * hi) / 2 ^ 32 % 2 ^ 32 = hi := by omega
  rw [eLo, eHi]
  dsimp only [lo, hi]
  rw [encU32LE_packU32LE (bs.take 4) (by rw [List.length_take, h]; omega),
      encU32LE_packU32LE (bs.drop 4) (by rw [List.length_drop, h]),
      List.take_append_drop]

/-- Embed a `32`-byte `SSQMOSVK1` verification key into `SolanaSquared.Digest` (`Digest50`). -/
def mosaicVkToDigest50 (vk32 : List UInt8) : Digest :=
  Digest50.ofWords
    mosVkTagWord0
    mosVkTagWord1
    (packWord64LE (vk32.take 8))
    (packWord64LE ((vk32.drop 8).take 8))
    (packWord64LE ((vk32.drop 16).take 8))
    (packWord64LE ((vk32.drop 24).take 8))
    0#64

/-- Recover the `32`-byte `SSQMOSVK1` key from a `Digest50` if its header matches `"SSQMOSVK1"`. -/
def mosaicVkOfDigest50? (d : Digest) : Option (List UInt8) :=
  match d.toWords with
  | [t0, t1, w0, w1, w2, w3, t6] =>
    if t0 == mosVkTagWord0 && t1 == mosVkTagWord1 && t6 == 0#64 then
      some (unpackWord64LE w0 ++ unpackWord64LE w1 ++ unpackWord64LE w2 ++ unpackWord64LE w3)
    else none
  | _ => none

theorem mosaicVkOfDigest50_toDigest50 (vk32 : List UInt8) (hLen : vk32.length = 32) :
    mosaicVkOfDigest50? (mosaicVkToDigest50 vk32) = some vk32 := by
  unfold mosaicVkToDigest50 mosaicVkOfDigest50?
  rw [Digest50.toWords_ofWords]
  have hAnd : (0#64 &&& 0xFFFF#64 : BitVec 64) = 0#64 := rfl
  rw [hAnd]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [unpackWord64LE_packWord64LE _ (by rw [List.length_take, hLen]; omega),
      unpackWord64LE_packWord64LE _ (by rw [List.length_take, List.length_drop, hLen]; omega),
      unpackWord64LE_packWord64LE _ (by rw [List.length_take, List.length_drop, hLen]; omega),
      unpackWord64LE_packWord64LE _ (by rw [List.length_take, List.length_drop, hLen]; omega)]
  congr 1
  have s1 := List.take_append_drop 8 vk32
  have s2 := List.take_append_drop 8 (vk32.drop 8)
  have s3 := List.take_append_drop 8 (vk32.drop 16)
  have hDrop24 : ((vk32.drop 24).take 8) = vk32.drop 24 :=
    List.take_of_length_le (by rw [List.length_drop, hLen]; omega)
  simp only [List.drop_drop] at s2 s3
  rw [hDrop24, List.append_assoc, List.append_assoc, s3, s2, s1]

/-- **Injectivity of `mosaicVkToDigest50` on `32`-Byte `SSQMOSVK1` Verification Keys**. -/
theorem mosaicVkToDigest50_inj {vk₁ vk₂ : List UInt8}
    (h₁ : vk₁.length = 32) (h₂ : vk₂.length = 32)
    (hEq : mosaicVkToDigest50 vk₁ = mosaicVkToDigest50 vk₂) :
    vk₁ = vk₂ := by
  have r₁ := mosaicVkOfDigest50_toDigest50 vk₁ h₁
  have r₂ := mosaicVkOfDigest50_toDigest50 vk₂ h₂
  rw [hEq] at r₁
  exact Option.some.inj (r₁.symm.trans r₂)

/-! ## 2. Total Computable `SlabCircuit.Sat` Checker (Zero `Classical.choice`) -/

def checkAndRow (r : SlabAndRow) (w : Nat → BitVec 64) : Bool :=
  ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w) == 0#64

def checkMulRow (r : SlabMul64Row) (w : Nat → BitVec 64) : Bool :=
  (r.lhs.eval w).toNat * (r.rhs.eval w).toNat ==
    (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat

def checkShoutRead (tables : List ShoutTableDecl) (rd : ShoutReadRow)
    (w : Nat → BitVec 64) : Bool :=
  match tables[rd.tableId]? with
  | none => false
  | some decl =>
    (rd.vals.length == decl.tupleWords) &&
    decide ((rd.addr.eval w).toNat < 2 ^ decl.addrBits) &&
    (List.range rd.vals.length).all fun j =>
      if hj : j < rd.vals.length then
        (rd.vals[j]'hj).eval w == decl.entryWord w (rd.addr.eval w).toNat j
      else true

/-- Computable boolean satisfaction check equivalent to `SlabCircuit.Sat c pubIo w`. -/
def checkBaseSat (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  (pubIo.length == c.pubIoWords.length) &&
  (c.pubIoWords.map w == pubIo) &&
  c.allAndRows.all (checkAndRow · w) &&
  c.mulRows.all (checkMulRow · w) &&
  c.allShoutReads.all (checkShoutRead c.shoutTables · w)

theorem checkBaseSat_eq_true_iff (c : SlabCircuit) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) :
    checkBaseSat c pubIo w = true ↔ c.Sat pubIo w := by
  unfold checkBaseSat SlabCircuit.Sat
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hLen, hMap⟩, hAnd⟩, hMul⟩, hRd⟩
    refine ⟨hLen, ?_, ?_, ?_, ?_⟩
    · intro k hk hkw
      have hElem := congrArg (fun l => l[k]?) hMap
      rw [List.getElem?_map, List.getElem?_eq_getElem hkw, List.getElem?_eq_getElem hk] at hElem
      exact Option.some.inj hElem
    · intro r hr
      have := hAnd r hr
      unfold checkAndRow SlabAndRow.Sat at *
      exact beq_iff_eq.mp this
    · intro r hr
      have := hMul r hr
      unfold checkMulRow SlabMul64Row.Sat at *
      exact beq_iff_eq.mp this
    · intro rd hrd
      have hOne := hRd rd hrd
      unfold checkShoutRead ShoutReadRow.Sat at *
      cases hTab : c.shoutTables[rd.tableId]? with
      | none => rw [hTab] at hOne; cases hOne
      | some decl =>
        rw [hTab] at hOne
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hOne
        refine ⟨decl, rfl, hOne.1.1, hOne.1.2, fun j hj => ?_⟩
        have hJ := hOne.2 j hj
        rw [dite_eq_left hj] at hJ
        exact beq_iff_eq.mp hJ
  · rintro ⟨hLen, hPub, hAnd, hMul, hRd⟩
    refine ⟨⟨⟨⟨hLen, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · apply List.ext_getElem (by rw [List.length_map, hLen])
      intro k hk1 hk2
      rw [List.getElem_map]
      exact hPub k hk2 (by rw [← hLen]; exact hk2)
    · intro r hr
      unfold checkAndRow
      exact beq_iff_eq.mpr (hAnd r hr)
    · intro r hr
      unfold checkMulRow
      exact beq_iff_eq.mpr (hMul r hr)
    · intro rd hrd
      obtain ⟨decl, hTab, hVLen, hAddr, hVals⟩ := hRd rd hrd
      unfold checkShoutRead
      rw [hTab]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        List.mem_range]
      refine ⟨⟨hVLen, hAddr⟩, fun j hj => ?_⟩
      rw [dite_eq_left hj]
      exact beq_iff_eq.mpr (hVals j hj)

/-! ## 3. Arbitrary-VK `(Mosaic/SLBC, SLRN)` Registry & `SolanaSquared` Backend -/

/-- Canonical public-word projection of a `SolanaSquared.LegStatement` (`before` 7 words +
`after` 7 words + `nonce` + `slot` = 16 `BitVec 64` words). -/
def legPubWords (st : LegStatement) : List (BitVec 64) :=
  st.before.toWords ++ st.after.toWords ++
    [BitVec.ofNat 64 st.nonce, BitVec.ofNat 64 st.slot]

@[simp] theorem legPubWords_length (st : LegStatement) :
    (legPubWords st).length = 16 := by
  simp [legPubWords]

/-- Registered `(Mosaic/SLBC, SLRN)` program entry (pure call-free `SLBC` + `SLRN` schedule +
`MosaicSubcubeDesc` + `Π_GBF2` structure root) admitted strictly by `SSQMOSVK1` digest. -/
structure MosaicRegisteredProgram where
  circuit          : Dsig.Compiler.SlabCall.Circuit
  inputs           : List Nat
  defs             : List Dsig.Compiler.SlabCall.Def
  desc             : MosaicSubcubeDesc
  gbfStructureRoot : List UInt8
  noCalls          : circuit.calls = []
  admitted         : admitsMosaicRegistration circuit (fun _ => none) inputs defs desc gbfStructureRoot = true

namespace MosaicRegisteredProgram

/-- Canonical `32`-byte `SSQMOSVK1` verification key of `p`. -/
def vk32 (p : MosaicRegisteredProgram) : List UInt8 :=
  deriveMosaicVk p.desc p.gbfStructureRoot

/-- Canonical `50`-byte `SolanaSquared.Digest` key of `p`. -/
def vkDigest (p : MosaicRegisteredProgram) : Digest :=
  mosaicVkToDigest50 p.vk32

/-- Synthesize the deterministic witness trace from `adviceWords` on `p.inputs`. -/
def synthesizeWitness (p : MosaicRegisteredProgram) (adviceWords : List (BitVec 64)) :
    Nat → BitVec 64 :=
  p.circuit.run (fun _ => none) p.defs (fun i => adviceWords.getD i 0#64)

/-- Verify a `SolanaSquared.LegStatement` against `p` using `adviceWords`. -/
def verifyLeg (p : MosaicRegisteredProgram) (st : LegStatement)
    (adviceWords : List (BitVec 64)) : Bool :=
  checkBaseSat p.circuit.base (legPubWords st) (p.synthesizeWitness adviceWords)

end MosaicRegisteredProgram

/-- Open-world dynamic `(Mosaic/SLBC, SLRN)` registry: arbitrary size, zero finite `CycleKeyList`
selector coordinates. -/
abbrev MosaicDynamicRegistry := List MosaicRegisteredProgram

/-- Lookup a registered program by its `SolanaSquared.Digest` key. -/
def lookupMosaicProgram (reg : MosaicDynamicRegistry) (vk : Digest) :
    Option MosaicRegisteredProgram :=
  reg.find? (fun p => p.vkDigest == vk)

/-- Wrap any base `SolanaSquared.Backend P` with open-world `SSQMOSVK1` `(Mosaic/SLBC, SLRN)`
dispatch: any `VkAccount` whose `vk` is registered in `reg` verifies via `p.verifyLeg` without
editing any finite `CycleKeyList`! -/
def mosaicDynamicBackend {P : Type} (reg : MosaicDynamicRegistry)
    (adviceOf : P → List (BitVec 64)) (base : Backend P) : Backend P where
  builtin  := base.builtin
  bytecode := base.bytecode
  ordered  := base.ordered
  leg vk st prf :=
    match lookupMosaicProgram reg vk with
    | some p => p.verifyLeg st (adviceOf prf)
    | none => base.leg vk st prf
  handover := base.handover
  floor    := base.floor
  stuck    := base.stuck

/-- **Open-World Registration Monotonicity (`mosaicDynamicBackend_append_preserves`)**:
Appending new `(Mosaic/SLBC, SLRN)` programs `extra` to `reg` never alters verification for any
`VkAccount` whose `vk` is already in `reg` (or distinct from `extra`'s keys), requiring zero
`CycleKeyList` selector growth or account re-keying! -/
theorem mosaicDynamicBackend_append_preserves {P : Type}
    (reg extra : MosaicDynamicRegistry) (adviceOf : P → List (BitVec 64)) (base : Backend P)
    (vk : Digest) (st : LegStatement) (prf : P)
    (stable : (∃ p, lookupMosaicProgram reg vk = some p) ∨ (∀ q ∈ extra, q.vkDigest ≠ vk)) :
    (mosaicDynamicBackend (reg ++ extra) adviceOf base).leg vk st prf =
      (mosaicDynamicBackend reg adviceOf base).leg vk st prf := by
  dsimp only [mosaicDynamicBackend, lookupMosaicProgram]
  rw [List.find?_append]
  cases found : List.find? (fun p => p.vkDigest == vk) reg with
  | some _ => rfl
  | none =>
    have hFresh := stable.resolve_left (by
      rintro ⟨p, hp⟩
      unfold lookupMosaicProgram at hp
      rw [found] at hp
      contradiction)
    dsimp only [Option.or]
    have hNone : List.find? (fun p => p.vkDigest == vk) extra = none := by
      rw [List.find?_eq_none]
      intro q hq hBeq
      exact hFresh q hq (beq_iff_eq.mp hBeq)
    rw [hNone]

/-- Even a second entry with the very same key cannot replace the first match.
Here suffix freshness is false, so the registered-key case is essential. -/
#tooth tooth_duplicate_registration_preserves :
    ∀ {P : Type} (p q : MosaicRegisteredProgram) (adviceOf : P → List (BitVec 64)) (base : Backend P)
    (st : LegStatement) (prf : P), q.vkDigest = p.vkDigest →
    (¬ ∀ r ∈ [q], r.vkDigest ≠ p.vkDigest) ∧
    (mosaicDynamicBackend [p, q] adviceOf base).leg p.vkDigest st prf =
      p.verifyLeg st (adviceOf prf) := by
  intro P p q adviceOf base st prf same
  have first : lookupMosaicProgram [p] p.vkDigest = some p := by
    simp [lookupMosaicProgram]
  refine ⟨fun fresh => fresh q List.mem_cons_self same, ?_⟩
  exact (mosaicDynamicBackend_append_preserves [p] [q] adviceOf base p.vkDigest st prf
    (.inl ⟨p, first⟩)).trans (by simp only [mosaicDynamicBackend, first])

/-- **Accepted `SSQMOSVK1` Leg Soundness & Deterministic Witness Synthesis
(`mosaicVkAccount_leg_sound`)**:
Whenever `mosaicDynamicBackend` accepts a leg on a `VkAccount` under a registered `SSQMOSVK1` key
`p.vkDigest` (`lookupMosaicProgram reg vk = some p`), the `SLRN`-synthesized witness satisfies
`p.circuit.Sat (legPubWords st)` AND uniquely determines every satisfying witness of `p.circuit`! -/
theorem mosaicVkAccount_leg_sound {P : Type}
    (reg : MosaicDynamicRegistry) (adviceOf : P → List (BitVec 64)) (base : Backend P)
    (vk : Digest) (st : LegStatement) (prf : P) (p : MosaicRegisteredProgram)
    (hLookup : lookupMosaicProgram reg vk = some p)
    (hOk : (mosaicDynamicBackend reg adviceOf base).leg vk st prf = true) :
    let w := p.synthesizeWitness (adviceOf prf)
    p.vkDigest = vk ∧
    p.desc.valid = true ∧
    p.vk32.length = 32 ∧
    p.circuit.Sat (legPubWords st) w ∧
    (∀ (wOther : Nat → BitVec 64),
      p.circuit.Sat (legPubWords st) wOther →
      (∀ i ∈ p.inputs, (adviceOf prf).getD i 0#64 = wOther i) →
      ∀ k, k < p.circuit.base.numWords → w k = wOther k) := by
  intro w
  dsimp only [mosaicDynamicBackend] at hOk
  rw [hLookup] at hOk
  dsimp only at hOk
  have hVkEq : p.vkDigest = vk := by
    have hPred : (p.vkDigest == vk) = true :=
      List.find?_some (p := fun q : MosaicRegisteredProgram => q.vkDigest == vk) hLookup
    exact beq_iff_eq.mp hPred
  have hBaseSat : p.circuit.base.Sat (legPubWords st) w :=
    (checkBaseSat_eq_true_iff p.circuit.base (legPubWords st) w).mp hOk
  have hFullSat : p.circuit.Sat (legPubWords st) w :=
    ⟨hBaseSat, fun b hb => by rw [p.noCalls] at hb; cases hb⟩
  have hFn : Dsig.Compiler.SlabCall.FnOkOn p.circuit (fun _ => none) (fun _ _ => True) := by
    intro _ _ _ _ hSome
    cases hSome
  have hAdmSound := admitsMosaicRegistration_sound p.circuit (fun _ => none) hFn
    p.inputs p.defs p.desc p.gbfStructureRoot p.admitted
  refine ⟨hVkEq, hAdmSound.2.1, hAdmSound.2.2.2.1, hFullSat, ?_⟩
  intro wOther hOtherSat hInputs k hk
  exact hAdmSound.2.2.2.2.2 (legPubWords st) wOther (fun i => (adviceOf prf).getD i 0#64)
    hOtherSat (fun _ _ _ _ _ _ _ => trivial) hInputs k hk

/-! ## 4. Concrete `SolanaSquared` `(Mosaic/SLBC, SLRN)` Registration Witness & `#tooth` -/

/-- Minimal 16-public-word state-step `(Mosaic/SLBC, SLRN)` circuit for a `SolanaSquared`
`VkAccount`: enforces `after_word0 = before_word0 & mask_word` (`w7 = w0 & w16`, where words
`0..15` are `legPubWords st` and word `16` is the private/advice mask input!). -/
def stepMaskCircuit : Dsig.Compiler.SlabCall.Circuit where
  base := {
    numWords    := 17
    pubIoWords  := List.range 16
    andRows     := [⟨SlabLin.word 0, SlabLin.word 16, SlabLin.word 7⟩]
    mulRows     := []
    shoutTables := []
    shoutReads  := []
  }
  calls := []

/-- `SLRN` schedule computing `after_word0` (`word 7`) from `(before_word0, advice_mask)`. -/
def stepMaskDefs : List Dsig.Compiler.SlabCall.Def := [.row 7 0]

def stepMaskInputs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def stepMaskRegisteredProgram : MosaicRegisteredProgram where
  circuit          := stepMaskCircuit
  inputs           := stepMaskInputs
  defs             := stepMaskDefs
  desc             := deriveCircuitMosaicDesc stepMaskCircuit
  gbfStructureRoot := deriveCircuitGbfRoot stepMaskCircuit
  noCalls          := rfl
  admitted         := by
    rw [← admitsMosaicRegistrationBits_eq]
    kernel_decide

/-- **`#tooth` — Tampered `after` Commitment on Registered `SSQMOSVK1` `VkAccount` Is Rejected
(`mosaicBackend_forged_after_rejected_tooth`)**. -/
#tooth mosaicBackend_forged_after_rejected_tooth :
    let p := stepMaskRegisteredProgram
    let before := Digest50.ofWords 0xFF00#64 0#64 0#64 0#64 0#64 0#64 0#64
    let forgedAfter := Digest50.ofWords 0xFFFF#64 0#64 0#64 0#64 0#64 0#64 0#64
    let st : LegStatement := ⟨0#400, 1#400, 0, 10, before, forgedAfter, []⟩
    let advice : List (BitVec 64) :=
      before.toWords ++ forgedAfter.toWords ++ [0#64, 10#64, 0x0FF0#64]
    let baseBe : Backend (List (BitVec 64)) := {
      builtin := fun _ _ => false
      bytecode := fun _ _ => false
      leg := fun _ _ _ => false
      handover := fun _ _ _ _ _ _ => false
      floor := fun _ _ _ => false
    }
    (mosaicDynamicBackend [p] id baseBe).leg p.vkDigest st advice = false := by
  kernel_decide

/-- Genuine inhabited witness registering `stepMaskRegisteredProgram` by `SSQMOSVK1` digest in
`mosaicDynamicBackend`, verifying a valid `LegStatement` (`0xFF00 & 0x0FF0 = 0x0F00`), and
discharging every premise of `mosaicVkAccount_leg_sound` without any `CycleKeyList`! -/
theorem mosaicVkRegistry_solanaSquared_witness :
    let p := stepMaskRegisteredProgram
    let before := Digest50.ofWords 0xFF00#64 0#64 0#64 0#64 0#64 0#64 0#64
    let honestAfter := Digest50.ofWords 0x0F00#64 0#64 0#64 0#64 0#64 0#64 0#64
    let st : LegStatement := ⟨0#400, 1#400, 0, 10, before, honestAfter, []⟩
    let advice : List (BitVec 64) :=
      before.toWords ++ honestAfter.toWords ++ [0#64, 10#64, 0x0FF0#64]
    let baseBe : Backend (List (BitVec 64)) := {
      builtin := fun _ _ => false
      bytecode := fun _ _ => false
      leg := fun _ _ _ => false
      handover := fun _ _ _ _ _ _ => false
      floor := fun _ _ _ => false
    }
    lookupMosaicProgram [p] p.vkDigest = some p ∧
    mosaicVkOfDigest50? p.vkDigest = some p.vk32 ∧
    (mosaicDynamicBackend [p] id baseBe).leg p.vkDigest st advice = true ∧
    p.circuit.Sat (legPubWords st) (p.synthesizeWitness advice) := by
  intro p before honestAfter st advice baseBe
  have hLook : lookupMosaicProgram [p] p.vkDigest = some p := by
    unfold lookupMosaicProgram
    simp only [List.find?_cons, beq_self_eq_true]
  have hLeg : (mosaicDynamicBackend [p] id baseBe).leg p.vkDigest st advice = true := by
    kernel_decide
  have hSound := mosaicVkAccount_leg_sound [p] id baseBe p.vkDigest st advice p hLook hLeg
  exact ⟨hLook, mosaicVkOfDigest50_toDigest50 p.vk32 (deriveMosaicVk_length _ _),
    hLeg, hSound.2.2.2.1⟩

#assert_std_axioms
  unpackWord64LE_packWord64LE
  mosaicVkOfDigest50_toDigest50
  mosaicVkToDigest50_inj
  checkBaseSat_eq_true_iff
  mosaicDynamicBackend_append_preserves
  tooth_duplicate_registration_preserves
  mosaicVkAccount_leg_sound
  mosaicBackend_forged_after_rejected_tooth
  mosaicVkRegistry_solanaSquared_witness

end PanZk.Zkvm.MosaicVkRegistry
